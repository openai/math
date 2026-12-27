module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Calculus
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskFrac
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.DiskSoft

/-!
# Disk substitutions and evaluations
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open IsLocalRing
open scoped LocalIntAlgebra

variable {q : Nat.Primes}

instance : Responsive q (DiskPos q) := Soft.disk_responsive q

instance : HenselianLocalRing (DiskPos q) := Responsive.henselian q

namespace DiskPos

lemma X_mem : (X : DiskPos q) ∈ maximalIdeal _ := center_zero.mp center_X

lemma eval_X_left (f : DiskPos q) : eval (R := DiskPos q) ⟨X,X_mem⟩ f = f :=
  DFunLike.congr_fun (eq_eval (.id _ _) _ rfl).symm f

lemma center_eval (x : maximalIdeal (DiskPos q)) (f : DiskPos q) :
    center (eval x f) = center f :=
  residue_eval center (.id _) center_algebraMap x (center_zero.mpr x.property) f

end DiskPos

variable {F : Type} [NormedField F] [IsUltrametricDist F]

/-- Bundle an element of norm less than one. -/
def smallArg (x : F) (hx : ‖x‖ < 1) : maximalIdeal (LocalInt F) :=
  ⟨⟨x,hx.le⟩,LocalInt.mem_maximalIdeal_iff.mpr hx⟩

@[simp] lemma coe_smallArg (x : F) (hx : ‖x‖ < 1) : (smallArg x hx).val.val = x := rfl

lemma normArg (x : maximalIdeal (LocalInt F)) : ‖x.val.val‖ < 1 :=
  LocalInt.mem_maximalIdeal_iff.mp x.property

variable [NormedAlgebra (Cp q) F] [CompleteSpace F]

private def fieldSoft : Soft q (LocalInt F) :=
  Soft.ofComplete (fun x => x.property) (fun _ => LocalInt.mem_maximalIdeal_iff.symm)

instance : Responsive q (LocalInt F) :=
  fieldSoft.responsive

namespace DiskPos

lemma redHom_eval (x : maximalIdeal (LocalInt F)) (f : DiskPos q) :
    redHom F (eval x f) = algebraMap (kq q) _ (center f) :=
  residue_eval (redHom F) _ (fun a =>
    (red_int _).unique ((red_int a).map_alg F) rfl)
    x (redHom_zero.mpr (normArg x)) f

lemma hasSum_eval (x : maximalIdeal (LocalInt F)) (f : DiskPos q) :
    HasSum (fun n => algebraMap _ _ (f.coeff n) * x.val ^ n) (eval x f) :=
  fieldSoft.hasSum x f

end DiskPos

namespace Disk

local notation "ι" => algebraMap (DiskPos q) (Disk q)

attribute [local instance] LocalInt.scalarTower

/-- Evaluate at a point in the open unit disk. -/
@[no_expose]
def eval (x : F) (hx : ‖x‖ < 1) : Disk q →ₐ[Cp q] F :=
  DiskPos.extend ((IsScalarTower.toAlgHom _ _ _).comp (DiskPos.eval (smallArg x hx)))

lemma eval_pos (x : F) (hx : ‖x‖ < 1) (f : DiskPos q) :
    eval x hx (ι f) = (DiskPos.eval (smallArg x hx) f).val := DiskPos.extend_apply _ _

lemma eval_arg (x : maximalIdeal (LocalInt F)) (f : DiskPos q) :
    eval _ (normArg x) (ι f) = (DiskPos.eval x f).val := eval_pos ..

variable (x : F) (hx : ‖x‖ < 1)

@[simp] lemma eval_X : eval x hx (X : Disk q) = x := by
  rw [← DiskPos.toDisk_X, eval_pos, DiskPos.eval_X]; rfl

lemma red_eval (f : DiskPos q) :
    Red (eval x hx (ι f)) (algebraMap (kq q) _ (DiskPos.center f)) := by
  rw [eval_pos, ← DiskPos.redHom_eval (smallArg x hx)]
  exact red_int _

lemma norm_eval_eq (f : DiskPos q) :
    ‖eval x hx (ι f)‖ = 1 ↔ IsUnit f :=
  by rw [(red_eval x hx f).norm_iff, Ne, map_eq_zero, ← DiskPos.center_ne]

lemma scale_pos (f : Disk q) :
    ∃ a : Cp q, ∃ g : DiskPos q, a • ι g = f ∧ ‖a‖ = ‖f‖ :=
  let ⟨n,_h,e,hh,hc⟩ := normalize f
  let ⟨g,eg⟩ := DiskPos.range.mpr hh.le
  ⟨coeff n f,g,eg.symm ▸ e,hc⟩

lemma norm_eval_le (f : Disk q) : ‖eval x hx f‖ ≤ ‖f‖ := by
  obtain ⟨a,g,rfl,h⟩ := scale_pos f
  rw [map_smul,norm_smul,← h]
  exact mul_le_of_le_one_right (norm_nonneg _) (red_eval x hx g).le

lemma hasSum_eval (f : Disk q) :
    HasSum (fun n => algebraMap _ _ (f.coeff n) * x ^ n) (eval x hx f) := by
  obtain ⟨a,g,rfl,_⟩ := scale_pos f
  rw [map_smul, eval_pos]
  simp only [map_smul (coeff _),DiskPos.coeff_toDisk,smul_eq_mul,map_mul,mul_assoc]
  rw [Algebra.smul_def]
  exact ((DiskPos.hasSum_eval (smallArg x hx) g).map (algebraMap (LocalInt F) F)
    continuous_subtype_val).mul_left _

lemma eval_zero (f : Disk q) (h : ‖(0 : F)‖ < 1 := by simp) :
    eval (0 : F) h f = algebraMap _ _ (f.coeff 0) := by
  rw [← (hasSum_eval _ h f).tsum_eq,
    tsum_eq_single 0 (by intro n hn; rw [zero_pow hn, mul_zero]), pow_zero,mul_one]

lemma eq_eval (φ : Disk q →ₐ[Cp q] F)
    (hb : ∀ f, ‖φ (ι f)‖ ≤ 1) (h : φ X = x) :
    φ = eval x hx := by
  let g : DiskPos q →ₐ[ballCp q] LocalInt F := {
    toFun := fun f => ⟨_,hb f⟩
    map_zero' := Subtype.ext (by simp)
    map_one' := Subtype.ext (by simp)
    map_add' := fun _ _ => Subtype.ext (by simp)
    map_mul' := fun _ _ => Subtype.ext (by simp)
    commutes' := fun a => Subtype.ext (by
      change φ _ = _
      rw [DiskPos.toDisk_algebraMap,φ.commutes]; rfl)
  }
  have e := DiskPos.eq_eval g (smallArg x hx) (Subtype.ext (by
    change φ _ = _
    rw [DiskPos.toDisk_X,h]; rfl))
  apply AlgHom.ext
  intro f
  obtain ⟨a,b,rfl,_⟩ := scale_pos f
  rw [map_smul,map_smul, eval_pos, ← e]; rfl

lemma eval_scalar {a : Cp q} (ha : ‖a‖ < 1) (e : algebraMap _ F a = x) (f : Disk q) :
    eval x hx f = algebraMap _ _ (eval a ha f) := by
  let φ := (Algebra.ofId _ F).comp (eval (q := q) a ha)
  have : φ = eval x hx := eq_eval _ _ _ (fun g => by
    change ‖algebraMap _ _ (eval a ha _)‖ ≤ _
    rw [norm_algebraMap']
    exact (red_eval a ha g).le) (by simpa [φ])
  rw [← this]; rfl

lemma solve (g : DiskPos q) (hg : IsUnit (g.coeff 1)) (b : F)
    (hb : ‖algebraMap (Cp q) F (g.coeff 0) - b‖ < 1) :
    ∃! x : F, ∃ h : ‖x‖ < 1, eval x h (ι g) = b := by
  have hb' : ‖b‖ ≤ 1 :=
    NA.le ((norm_sub_rev ..).trans_le hb.le) ((norm_algebraMap' F _).trans_le (g.coeff 0).property)
  obtain ⟨x,hx,hu⟩ := DiskPos.solve g hg (⟨b,hb'⟩ : LocalInt F)
    (LocalInt.mem_maximalIdeal_iff.mpr hb)
  refine ⟨x.val.val, ⟨normArg x,(eval_arg x g).trans (congrArg Subtype.val hx)⟩, ?_⟩
  rintro y ⟨h,hy⟩
  rw [eval_pos] at hy
  rw [← hu (smallArg y h) (Subtype.ext hy)]; rfl

/-- Substitute a positive series with small constant coefficient. -/
@[no_expose]
def subst (g : maximalIdeal (DiskPos q)) : Disk q →ₐ[Cp q] Disk q :=
  DiskPos.extend (DiskPos.inj.comp (DiskPos.eval g))

variable (g : maximalIdeal (DiskPos q))

lemma subst_pos (f : DiskPos q) : subst g (ι f) = ι (DiskPos.eval g f) :=
  DiskPos.extend_apply _ _

@[simp] lemma subst_X : subst g X = ι g := by
  rw [← DiskPos.toDisk_X,subst_pos,DiskPos.eval_X]

lemma norm_subst_le (f : Disk q) : ‖subst g f‖ ≤ ‖f‖ := by
  obtain ⟨a,b,rfl,h⟩ := scale_pos f
  rw [map_smul,norm_smul,← h,subst_pos]
  exact mul_le_of_le_one_right (norm_nonneg _) (DiskPos.norm_le_one _)

lemma eval_small : ‖eval x hx (ι g)‖ < 1 :=
  lt_of_le_of_ne (red_eval _ _ _).le (mt (norm_eval_eq _ _ _).mp g.property)

lemma eval_subst (f : Disk q) :
    eval x hx (subst g f) = eval _ (eval_small x hx g) f :=
  DFunLike.congr_fun (eq_eval _ _ ((eval x hx).comp (subst g))
    (fun z => (norm_eval_le _ _ _).trans ((norm_subst_le _ _).trans z.norm_le_one)) (by simp)) f

end Disk

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
