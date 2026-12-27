module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII.Actions
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilBasic
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.Label
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DescentProps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.FiberProd
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RingPushout.TensorMore

/-!
# Sign twists: the simultaneous kernels in restriction of scalars
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
open Common CategoryTheory Function
open BSDSpec.P8.VII

variable {K F : Type} [Field K] [Field F] [Algebra K F]
  (A : AV K)

local notation "G" => Gal(F/K)

structure Form (χ : Char G) where
  B : AV K
  φ : B.toGS.bc (algebraMap K F) ≅ A.toGS.bc (algebraMap K F)
  gal (g : G) : φ.hom.gal g = (χ g : ℤ) • φ.hom

def trivialForm : Form A (1 : Char G) where
  B := A
  φ := .refl _
  gal g := by simp

variable [PerfectField K] [FiniteDimensional K F]

variable (F) in
abbrev Weil : AV K :=
  (A.bc (algebraMap K F)).res K

local notation "W" => Weil F A

abbrev label (g : G) : (W).toGS ⟶ (W).toGS := A.toGS.resLabel F g

lemma label_one : label A (1 : G) = 𝟙 _ := map_one (A.toGS.resLabel F)

lemma label_mul (g h : G) : label A (g*h) = label A h ≫ label A g :=
  map_mul (A.toGS.resLabel F) g h

abbrev eval : (W).toGS.HomOver A.toGS F :=
  (A.bc (algebraMap K F)).resEval K

variable {S : Type} [CommRing S]

private lemma eval_bcMap (i : F →+* S) {f : K →+* S}
    (h : i.comp (algebraMap K F) = f) :
    (eval A).bcMap i h = A.toGS.resBCoord f i h := by
  subst f
  exact (A.toGS.resBCoord_eq i).symm

lemma eval_gal (g : G) :
    (eval A).gal g = (label A g).baseChange F ≫ eval A :=
  (eval_bcMap A _ g.toAlgHom.comp_algebraMap).trans
    (A.toGS.resLabel_resEval g).symm

lemma bijective (i : F →+* S) [IsGalois K F] :
    Bijective (fun x g => (eval A).app i
      ((label A g).app (i.comp (algebraMap K F)) x)) := by
  let e := GS.isoPt (A.toGS.resBSplit (RingPushout.galois K F)) i
  refine (congrArg Bijective ?_).mp e.bijective
  funext x g
  exact congrArg (fun f : (W).toGS.HomOver A.toGS F => f.app i x)
    (A.toGS.resLabel_resEval g).symm

namespace Form

variable {A} {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)

def β : T.B.Hom W := GS.resLift T.φ.hom

lemma β_eval :
    T.β.baseChange F ≫ eval A = T.φ.hom :=
  GS.resLift_resEval _

lemma β_label (g : G) : T.β ≫ label A g = (χ g : ℤ) • T.β := by
  refine GS.res_hom_ext ?_
  change (T.β ≫ label A g).baseChange F ≫ eval A =
    GS.NatHom.baseChange ((χ g : ℤ) • T.β) F ≫ eval A
  rw [GS.NatHom.comp_baseChange, Category.assoc, ← eval_gal, GS.NatHom.zsmul_baseChange,
    Preadditive.zsmul_comp, β_eval, ← T.gal, ← T.β_eval, GS.NatHom.comp_gal,
    GS.NatHom.baseChange_gal]

lemma β_label_app (f : K →+* S) (g : G) (x : T.B.pt f) :
    (label A g).app f (T.β.app f x) = (χ g : ℤ) • (T.β.app f x) :=
  congr($(T.β_label g).app f x)

end Form

namespace Models

variable (χ : BSDSpec.P8.VII.Char Gal(F/K))

private def relations : (W).toGS ⟶ GS.pi fun _ : G => (W).toGS :=
  GS.piLift fun g => label A g - (χ g : ℤ) • 𝟙 _

private abbrev obj := GS.ker (relations A χ)

private abbrev inc : obj A χ ⟶ (W).toGS := GS.kerι (relations A χ)

private abbrev pr : (obj A χ).HomOver A.toGS F := (inc A χ).baseChange F ≫ eval A

private lemma criterion {f : K →+* S} (x : (W).toGS.pt f) :
    x ∈ ((relations A χ).app f).ker ↔ ∀ g, (label A g).app f x = (χ g : ℤ) • x :=
  (funext_iff.trans (forall_congr' fun _ => sub_eq_zero))

private lemma inc_label (g : G) :
    inc A χ ≫ label A g = (χ g : ℤ) • inc A χ :=
  GS.hom_ext fun f x => (criterion A χ (f := f) x.val).mp x.property g

private lemma gal (g : G) :
    (pr A χ).gal g = (χ g : ℤ) • pr A χ := by
  unfold pr
  rw [GS.NatHom.comp_gal, GS.NatHom.baseChange_gal, eval_gal, ← Category.assoc,
    ← GS.NatHom.comp_baseChange, inc_label, GS.NatHom.zsmul_baseChange,
    Preadditive.zsmul_comp]

variable [IsGalois K F]

private lemma pr_bijective (i : F →+* S) : Bijective ((pr A χ).app i) := by
  let f := i.comp (algebraMap K F)
  let k (x : (W).toGS.pt f) (g : G) :=
    (eval A).app i ((label A g).app f x)
  have inside (x : (obj A χ).pt f) (g : G) :
      k x.val g = (χ g : ℤ) • (eval A).app i x.val := by
    unfold k
    rw [(criterion A χ _).mp x.property, map_zsmul]
  constructor
  · intro x y h
    refine Subtype.ext ((bijective A i).1 (funext fun g => ?_))
    exact (inside x g).trans ((congrArg ((χ g : ℤ) • ·) h).trans (inside y g).symm)
  · intro y
    obtain ⟨x, hx⟩ := (bijective A i).2 fun g => (χ g : ℤ) • y
    have hx : ∀ g, k x g = (χ g : ℤ) • y := congrFun hx
    refine ⟨⟨x, (criterion A χ _).mpr fun g => (bijective A i).1 (funext fun h => ?_)⟩, ?_⟩
    · dsimp only
      rw [map_zsmul, map_zsmul]
      change (eval A).app i ((label A g ≫ label A h).app f x) = (χ g : ℤ) • k x h
      rw [← label_mul]
      change k x (h*g) = _
      rw [hx, hx, map_mul, Units.val_mul, ← mul_smul, mul_comm]
    · have := hx 1
      unfold k at this
      change (eval A).app i x = y
      simpa [label_one] using this

private lemma iso : IsIso (pr A χ) :=
  (GS.isoOfBijective (pr A χ) (pr_bijective A χ)).isIso_hom

end Models
open Models

variable [IsGalois K F]

lemma exists_form (χ : Char G) : Nonempty (Form A χ) := by
  have := iso A χ
  have := GS.IsAV.of_iso (asIso (pr A χ))
  exact ⟨⟨⟨obj A χ, GS.IsAV.of_bc _ (algebraMap K F)⟩, asIso (pr A χ), gal A χ⟩⟩

namespace Form
variable {A} {χ : BSDSpec.P8.VII.Char Gal(F/K)} (T : Form A χ)

private lemma β_obj : ∃ e : T.B.toGS ≅ obj A χ, e.hom ≫ inc A χ = T.β := by
  let f := GS.kerLift (u := relations A χ) T.β <| GS.hom_ext fun i x =>
    (criterion A χ _).mpr fun g => T.β_label_app i g x
  have e : f.baseChange F ≫ pr A χ = T.φ.hom := T.β_eval
  have : IsIso (f.baseChange F ≫ pr A χ) := by rw [e]; infer_instance
  have := iso A χ
  have : IsIso (f.bc (algebraMap K F)) :=
    IsIso.of_isIso_comp_right (f.baseChange F) (pr A χ)
  have := GS.isIso_of_bc f (algebraMap K F)
  exact ⟨asIso f, rfl⟩

lemma β_injective (f : K →+* S) : Injective (T.β.app f) := by
  obtain ⟨e, h⟩ := T.β_obj
  rw [← h]
  exact Subtype.val_injective.comp (GS.isoPt e f).injective

lemma β_range (f : K →+* S) {x : (W).pt f}
    (h : ∀ g, (label A g).app f x = (χ g : ℤ) • x) :
    ∃ y, T.β.app f y = x := by
  obtain ⟨e, h'⟩ := T.β_obj
  rw [← h']
  obtain ⟨y, hy⟩ := (GS.isoPt e f).surjective ⟨x, (criterion A χ _).mpr h⟩
  exact ⟨y, congrArg Subtype.val hy⟩

instance : Mono T.β where
  right_cancellation _ _ e := GS.hom_ext fun f x =>
    T.β_injective f congr($(e).app f x)

lemma factors {Z : GS K} (u : Z ⟶ (W).toGS)
    (h : ∀ g, u ≫ label A g = (χ g : ℤ) • u) :
    ∃ f : Z ⟶ T.B.toGS, f ≫ T.β = u := by
  obtain ⟨e, h'⟩ := T.β_obj
  let f := GS.kerLift (u := relations A χ) u <| GS.hom_ext fun i x =>
    (criterion A χ (u.app i x)).mpr fun g => congr($(h g).app i x)
  exact ⟨f ≫ e.inv, by rw [← h', Category.assoc, Iso.inv_hom_id_assoc]; rfl⟩

omit [IsGalois K F] in
lemma resPts_β (x : T.B.pts K) :
    (A.bc (algebraMap K F)).resPts K (T.β.onPts K x) =
      T.φ.hom.onBase (T.B.toGS.map (algebraMap K F) rfl x) :=
  GS.resPt_resLift T.φ.hom (f := .id K) (i := .id F) (algebraMap _ _) rfl x

omit [IsGalois K F] in
lemma retract [Algebra K S] (i : F →ₐ[K] S) :
    ∃ f, T.β.baseChange S ≫ f = 𝟙 _ := by
  refine ⟨(eval A ≫ T.φ.inv).mapOver i, ?_⟩
  rw [← T.β.baseChange_mapOver i, ← GS.NatHom.comp_mapOver, ← Category.assoc,
    β_eval, Iso.hom_inv_id, GS.NatHom.id_mapOver]

omit [IsGalois K F] [PerfectField K] [FiniteDimensional K F] in
lemma gal_inv (g : G) :
    T.φ.inv.gal g = (χ g : ℤ) • T.φ.inv := by
  have h := GS.NatHom.comp_gal T.φ.inv T.φ.hom g
  rw [Iso.inv_hom_id, GS.NatHom.id_gal, T.gal, Preadditive.comp_zsmul] at h
  rw [← cancel_mono T.φ.hom, Preadditive.zsmul_comp, Iso.inv_hom_id, h, smul_smul, sign_sq,
    one_smul]

omit [PerfectField K] [FiniteDimensional K F] in
lemma descend {L : Type} [Field L] [Algebra K L] [Algebra L F]
    [IsScalarTower K L F] [Normal K L] (ψ : Char Gal(L/K))
    (h : ∀ g : G, ψ (g.restrictNormal L) = χ g) :
    ∃ e : T.B.toGS.bc (algebraMap K L) ≅ A.toGS.bc (algebraMap K L),
      e.hom.extendOver F = T.φ.hom ∧
      ∀ s, e.hom.gal s = (ψ s : ℤ) • e.hom := by
  have : IsGalois L F := .tower_top_of_isGalois K L F
  have trivial (s : Gal(F/L)) : χ (s.restrictScalars K) = 1 := by
    rw [← h, show (s.restrictScalars K).restrictNormal L = 1 from ?_, map_one]
    exact AlgEquiv.ext fun x => (algebraMap L F).injective <|
      ((s.restrictScalars K).restrictNormal_commutes L x).trans (s.commutes x)
  obtain ⟨f,hf⟩ := GS.hom_descent_extendOver L T.φ.hom fun s => by simp [T.gal, trivial]
  obtain ⟨g,hg⟩ := GS.hom_descent_extendOver L T.φ.inv fun s => by simp [T.gal_inv, trivial]
  refine ⟨⟨f, g, GS.extendOver_injective (L := F) ?_, GS.extendOver_injective (L := F) ?_⟩,
    hf, ?_⟩
  · simp [hf, hg]
  · simp [hf, hg]
  intro s
  obtain ⟨t, rfl⟩ := AlgEquiv.restrictNormalHom_surjective F s
  apply GS.extendOver_injective (L := F)
  change (f.gal (t.restrictNormal L)).extendOver F =
    GS.NatHom.extendOver ((ψ (t.restrictNormal L) : ℤ) • f) F
  have : (f.gal (t.restrictNormal L)).extendOver F = (f.extendOver F).gal t := by
    unfold GS.NatHom.extendOver GS.NatHom.gal
    rw [GS.NatHom.mapOver_mapOver, GS.NatHom.mapOver_mapOver]
    exact congrArg _ (AlgHom.ext fun x => t.restrictNormal_commutes L x)
  rw [this, h, GS.NatHom.zsmul_extendOver, hf, T.gal]

lemma retraction : ∃ f : (W).Hom T.B,
    f ≫ T.β = ∑ g, (χ g : ℤ) • label A g := by
  apply T.factors
  intro g
  rw [Preadditive.sum_comp, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun h => ?_
  rw [Equiv.coe_mulLeft, Preadditive.zsmul_comp, smul_smul, map_mul, label_mul, Units.val_mul,
    ← mul_assoc, sign_sq, one_mul]

def trace : (W).Hom T.B := T.retraction.choose

lemma trace_β : T.trace ≫ T.β = ∑ g, (χ g : ℤ) • label A g :=
  T.retraction.choose_spec

lemma β_trace_β [DecidableEq (Char G)] {ψ : Char G} (U : Form A ψ) :
    T.β ≫ U.trace ≫ U.β = if ψ = χ then Nat.card G • T.β else 0 := by
  rw [trace_β, Preadditive.comp_sum]
  simp only [Preadditive.comp_zsmul, β_label, smul_smul]
  rw [← Finset.sum_smul, sum_sign_mul]
  split <;> simp

lemma β_trace : T.β ≫ T.trace = Nat.card G • 𝟙 _ := by
  classical
  rw [← cancel_mono T.β, Category.assoc, β_trace_β, _root_.ite_eq_left rfl,
    Preadditive.nsmul_comp, Category.id_comp]

lemma β_trace_zero {ψ : Char G} (U : Form A ψ) (h : χ ≠ ψ) : T.β ≫ U.trace = 0 := by
  classical
  rw [← cancel_mono U.β, Category.assoc, β_trace_β, _root_.ite_eq_right (Ne.symm h), Limits.zero_comp]

end Form

variable {A} (T : ∀ χ : BSDSpec.P8.VII.Char Gal(F/K), Form A χ)

lemma sum_trace_β (b : Binary G) :
    ∑ χ, ((T χ).trace ≫ (T χ).β) = Nat.card G • 𝟙 _ := by
  classical
  simp_rw [Form.trace_β]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, b.sum_char]
  simp [ite_smul, label_one]

lemma isogeny_pair (b : Binary G) :
    ∃ (f : (AV.pi fun χ => (T χ).B).Hom W), ∃ g,
      f ≫ g = Nat.card G • 𝟙 _ ∧ g ≫ f = Nat.card G • 𝟙 _ := by
  let J := fun χ => (T χ).B.toGS
  let f := ∑ χ, GS.piπ J χ ≫ (T χ).β
  let g := GS.piLift fun χ => (T χ).trace
  refine ⟨f, g, ?_, ?_⟩
  · change f ≫ g = Nat.card G • 𝟙 (GS.pi J)
    apply GS.pi_ext
    intro χ
    rw [Category.assoc, GS.piLift_π, Preadditive.nsmul_comp, Category.id_comp]
    unfold f
    rw [Preadditive.sum_comp, Finset.sum_eq_single χ]
    · rw [Category.assoc, Form.β_trace, Preadditive.comp_nsmul, Category.comp_id]
    · intro ψ _ h
      rw [Category.assoc, Form.β_trace_zero _ _ h, Limits.comp_zero]
    · simp
  · change g ≫ f = _
    unfold f
    rw [Preadditive.comp_sum]
    exact sum_trace_β T b

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.VII
