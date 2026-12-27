module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.Eval
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.BlockLift
import Mathlib.RingTheory.PrincipalIdealDomainOfPrime

/-!
# Splitting on the disk
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open IsLocalRing

variable {q : Nat.Primes}

namespace DiskPos

def linear (a : ballCp q) : DiskPos q := X - algebraMap _ _ a

lemma side_linear (a : ballCp q) (ha : ‖a‖ < 1) :
    side (linear a) = PowerSeries.X := by
  rw [linear,map_sub,side_X,side_algebraMap,redHom_zero.mpr ha,map_zero,sub_zero]

lemma linear_division (a : maximalIdeal (ballCp q)) (f : DiskPos q) :
    linear a.val ∣ f - algebraMap _ _ (eval a f) := by
  have h := divide (f := linear a.val)
    ((side_linear _ (normArg a)).trans_ne PowerSeries.X_ne_zero) f
  rw [side_linear _ (normArg a),PowerSeries.order_X,ENat.toNat_one] at h
  obtain ⟨c,z,e⟩ := h
  rw [Fin.sum_univ_one,Fin.val_zero,pow_zero,mul_one] at e
  rw [e,map_add,map_mul,linear,map_sub,eval_X, AlgHom.commutes, AlgHom.commutes,
    Algebra.algebraMap_self_apply,Algebra.algebraMap_self_apply,sub_self,zero_mul,add_zero,
    add_sub_cancel_left]
  exact dvd_mul_right ..

end DiskPos

namespace Disk

def linear (a : Cp q) : Disk q := X - algebraMap _ _ a

local notation "ι" => algebraMap (DiskPos q) (Disk q)

lemma linear_pos (a : ballCp q) : ι (DiskPos.linear a) = linear a := by
  simp [DiskPos.linear,linear,DiskPos.toDisk_algebraMap]

lemma linear_ne (a : Cp q) : linear a ≠ 0 :=
  fun h => one_ne_zero (α := Cp q) (by
    simpa [linear,coeff_X,coeff_algebraMap] using congrArg (coeff 1) h)

lemma linear_gq (σ : Gq q) (a : Cp q) : σ • linear a = linear (σ • a) := by
  rw [linear,linear,smul_sub, gq_X,gq_algebraMap]

lemma linear_eval {F : Type} [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (Cp q) F] [CompleteSpace F]
    (x : F) (hx : ‖x‖ < 1) (a : Cp q) :
    eval x hx (linear a) = x - algebraMap _ _ a := by
  simp [linear]

lemma linear_unit (a : Cp q) : IsUnit (linear a) ↔ 1 ≤ ‖a‖ := by
  constructor
  · intro h
    by_contra! ha
    exact (h.map (eval a ha)).ne_zero (by simp [linear_eval])
  · intro ha
    have hn : a ≠ 0 := norm_pos_iff.mp (one_pos.trans_le ha)
    let b : ballCp q := ⟨a⁻¹,show ‖a⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ ha⟩
    have h : IsUnit (DiskPos.X * algebraMap (ballCp q) (DiskPos q) b - 1) :=
      DiskPos.center_ne.mp (by simp)
    have g := h.map ι
    rw [map_sub,map_one,map_mul,DiskPos.toDisk_X,DiskPos.toDisk_algebraMap] at g
    have e : algebraMap (Cp q) (Disk q) a * algebraMap (Cp q) _ b = 1 := by
      rw [← map_mul, show a * b = 1 from mul_inv_cancel₀ hn, map_one]
    exact isUnit_of_mul_isUnit_left (by rw [linear,sub_mul,e]; exact g)

lemma linear_norm (a : Cp q) (ha : ‖a‖ < 1) : ‖linear a‖ = 1 := by
  let b := (smallArg a ha).val
  exact (linear_pos b ▸ DiskPos.side_ne.mp ((DiskPos.side_linear b ha).trans_ne PowerSeries.X_ne_zero))

lemma linear_division (a : Cp q) (ha : ‖a‖ < 1) (f : Disk q) :
    linear a ∣ f - algebraMap _ _ (eval a ha f) := by
  obtain ⟨d,g,rfl,_⟩ := scale_pos f
  have h := map_dvd ι (DiskPos.linear_division (smallArg a ha) g)
  rw [linear_pos,map_sub,DiskPos.toDisk_algebraMap] at h
  rw [Algebra.smul_def,map_mul,AlgHom.commutes,Algebra.algebraMap_self_apply,map_mul,
    eval_pos,← mul_sub]
  exact dvd_mul_of_dvd_right h _

lemma linear_dvd (a : Cp q) (ha : ‖a‖ < 1) (f : Disk q) :
    linear a ∣ f ↔ eval a ha f = 0 := by
  constructor
  · rintro ⟨_,rfl⟩; simp [linear_eval]
  · intro h
    simpa [h] using linear_division a ha f

lemma linear_prime (a : Cp q) (ha : ‖a‖ < 1) : Prime (linear a) :=
  ⟨linear_ne _,mt (linear_unit a).mp ha.not_ge,
    fun x y => by simp [linear_dvd a ha]⟩

lemma normalize_pos (f : Disk q) :
    ∃ c : Cp q, ∃ g : DiskPos q, c • ι g = f ∧ DiskPos.side g ≠ 0 ∧ ‖c‖ = ‖f‖ := by
  obtain ⟨n,h,e,hh,hc⟩ := normalize f
  obtain ⟨g,rfl⟩ := DiskPos.range.mpr hh.le
  exact ⟨_,g,e,DiskPos.side_ne.mpr hh,hc⟩

open scoped RingTheory

lemma finite_quotient (I : Ideal (Disk q)) (hi : I ≠ ⊥) :
    Module.Finite (Cp q) (Disk q ⧸ I) := by
  obtain ⟨y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hi
  let φ := Ideal.Quotient.mkₐ (Cp q) I
  obtain ⟨a,f,rfl,hf,_⟩ := normalize_pos y
  have ha : a ≠ 0 := by rintro rfl; simp at hn
  have h : φ (ι f) = 0 :=
    (smul_eq_zero.mp (show a • φ (ι f) = 0 from
      (map_smul φ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr hy))).resolve_left ha
  let r (i : Fin (DiskPos.side f).order.toNat) := φ X ^ i.val
  refine ⟨Submodule.fg_def.mpr ⟨_,Set.finite_range r,top_unique (fun x _ => ?_)⟩⟩
  obtain ⟨w,rfl⟩ := Ideal.Quotient.mkₐ_surjective (Cp q) I x
  obtain ⟨c,b,rfl,_⟩ := scale_pos w
  obtain ⟨d,z,e⟩ := DiskPos.divide hf b
  change φ _ ∈ _
  rw [map_smul,e,map_add,map_add,map_mul,map_mul,h,zero_mul,add_zero,map_sum,map_sum]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro i _
  rw [map_mul,map_pow,DiskPos.toDisk_X,DiskPos.toDisk_algebraMap,map_mul,map_pow,
    φ.commutes,← Algebra.smul_def]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

lemma prime_point (I : Ideal (Disk q)) (h : I.IsPrime) (hi : I ≠ ⊥) :
    ∃ a : Cp q, ‖a‖ < 1 ∧ I = Ideal.span {linear a} := by
  have := finite_quotient I hi
  let φ := Ideal.Quotient.mkₐ (Cp q) I
  obtain ⟨a,ha⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := Cp q)).2 (φ X)
  have hm : φ (linear a) = 0 := by rw [linear,map_sub,φ.commutes,ha,sub_self]
  have hs : ‖a‖ < 1 := lt_of_not_ge (fun g => (((linear_unit a).mpr g).map φ).ne_zero hm)
  refine ⟨a,hs,le_antisymm ?_ ((I.span_singleton_le_iff_mem).mpr (Ideal.Quotient.eq_zero_iff_mem.mp hm))⟩
  intro f hf
  have hf' : φ f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hf
  rw [Ideal.mem_span_singleton,linear_dvd a hs]
  have g := map_dvd φ (linear_division a hs f)
  rwa [hm,map_sub,hf',φ.commutes,zero_dvd_iff,zero_sub,neg_eq_zero,map_eq_zero] at g

instance : IsPrincipalIdealRing (Disk q) :=
  IsPrincipalIdealRing.of_prime_ne_bot fun I h hi =>
    let ⟨a,_,e⟩ := prime_point I h hi
    ⟨linear a,e⟩

/-- Nonunits vanish at some point. -/
lemma zero_exists {f : Disk q} (hf : ¬IsUnit f) :
    ∃ a : Cp q, ∃ ha : ‖a‖ < 1, eval a ha f = 0 := by
  by_cases h : f = 0
  · exact ⟨0,by simp,by simp [h]⟩
  obtain ⟨I,hI,hf⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp hf)
  rw [Ideal.span_singleton_le_iff_mem] at hf
  obtain ⟨a,ha,rfl⟩ := prime_point I hI.isPrime (by rintro rfl; exact h hf)
  exact ⟨a,ha,(linear_dvd a ha f).mp (Ideal.mem_span_singleton.mp hf)⟩

lemma wf_dvd : WellFounded (DvdNotUnit : Disk q → _ → Prop) := wellFounded_dvdNotUnit

/-- Disk preparation: every nonzero is generated multiplicatively by units
and linear factors from small points. -/
lemma induct {P : Disk q → Prop}
    (unit : ∀ f, IsUnit f → P f)
    (step : ∀ a, ‖a‖ < 1 → ∀ g, g ≠ 0 → P g → P (linear a * g))
    (f : Disk q) : f ≠ 0 → P f := by
  induction f using wf_dvd.induction with
  | h f ih =>
    intro hf
    by_cases h : IsUnit f
    · exact unit f h
    obtain ⟨a,ha,e⟩ := zero_exists h
    obtain ⟨g,rfl⟩ := (linear_dvd a ha f).mpr e
    have hg := right_ne_zero_of_mul hf
    exact step _ ha g hg (ih g ⟨hg,_,(linear_prime a ha).not_isUnit,mul_comm ..⟩ hg)

/-- The only obstruction to injectivity of a scalar algebra hom is hitting a point. -/
lemma injective {R : Type*} [CommRing R] [IsDomain R] (φ : Disk q →+* R)
    (hx : ∀ a : Cp q, ‖a‖ < 1 → φ X ≠ φ (algebraMap _ _ a)) :
    Function.Injective φ := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra h
  obtain ⟨a,ha,e⟩ := prime_point _ (RingHom.ker_isPrime _) h
  have : linear a ∈ RingHom.ker φ := e ▸ Ideal.mem_span_singleton_self _
  rw [RingHom.mem_ker,linear,map_sub,sub_eq_zero] at this
  exact hx a ha this

lemma eval_injective {F : Type} [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (Cp q) F] [CompleteSpace F]
    (x : F) (hx : ‖x‖ < 1) (ht : Transcendental (Cp q) x) :
    Function.Injective (eval (q := q) x hx) :=
  injective (eval x hx).toRingHom (fun a _ => by
    simpa using show x ≠ algebraMap _ _ a by
      rintro rfl
      exact ht (isAlgebraic_algebraMap a))

end Disk

lemma norm_le_of_integral {R F : Type*} [CommRing R] [NormedField F] [IsUltrametricDist F]
    [Algebra R F] (hb : ∀ y, ‖algebraMap R F y‖ ≤ 1) {x : F}
    (hx : IsIntegral R x) : ‖x‖ ≤ 1 := by
  let φ : R →+* LocalInt F := (algebraMap R F).codRestrict (localSubring F) hb
  let := φ.toAlgebra
  have : IsScalarTower R (LocalInt F) F := .of_algebraMap_eq (fun _ => rfl)
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := LocalInt F))
  exact y.property

instance : IsIntegrallyClosed (DiskPos q) := by
  rw [isIntegrallyClosed_iff (DiskFrac q)]
  intro x hx
  have h := norm_le_of_integral DiskFrac.norm_posDisk_le hx
  obtain ⟨y,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hx.tower_top (A := Disk q))
  rw [DiskFrac.norm_disk] at h
  obtain ⟨z,rfl⟩ := DiskPos.range.mpr h
  exact ⟨z,IsScalarTower.algebraMap_apply ..⟩

namespace DiskFrac

variable {F : Type} [NormedField F] [IsUltrametricDist F]
    [NormedAlgebra (Cp q) F] [CompleteSpace F]

/-- Evaluate the fraction field at a small transcendental. -/
@[no_expose]
def eval (x : F) (hx : ‖x‖ < 1) (ht : Transcendental (Cp q) x) :
    DiskFrac q →ₐ[Cp q] F :=
  IsFractionRing.liftAlgHom (Disk.eval_injective x hx ht)

variable (x : F) (hx : ‖x‖ < 1) (ht : Transcendental (Cp q) x)

@[simp] lemma eval_disk (f : Disk q) :
    eval x hx ht (algebraMap _ _ f) = Disk.eval x hx f :=
  IsFractionRing.lift_algebraMap (g := (Disk.eval x hx).toRingHom) (Disk.eval_injective x hx ht) _

open scoped LocalIntAlgebra in
lemma eval_pos (f : DiskPos q) :
    eval x hx ht (algebraMap _ _ f) = (DiskPos.eval (smallArg x hx) f).val := by
  rw [IsScalarTower.algebraMap_apply _ (Disk q),eval_disk,Disk.eval_pos]

end DiskFrac
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
