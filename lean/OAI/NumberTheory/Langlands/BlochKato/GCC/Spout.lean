module

public import OAI.NumberTheory.Langlands.BlochKato.GCC.TiltAPI
public import OAI.NumberTheory.Langlands.BlochKato.GCC.PALift
public import OAI.NumberTheory.Langlands.BlochKato.GCC.Absolute
import OAI.NumberTheory.Langlands.BlochKato.GCC.Roof.Extend
import OAI.NumberTheory.Langlands.LieUnits
import Mathlib.Topology.Algebra.ClopenNhdofOne
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
Extend a kernel representation from the compact group over a number field.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.GCC

namespace Spout

open Langlands

open TopologicalSpace Langlands.FRep

variable {G : Type} [Group G] [TopologicalSpace G] [GalCompact G] [SecondCountableTopology G]
variable {H : Type} [Group H] [TopologicalSpace H] (j : H ≃ₜ* (roof G).ker)
variable {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)

set_option backward.isDefEq.respectTransparency.types false in
def lens (U : Subgroup (AbsGal ℚ)) (h : IsOpen (U : Set (AbsGal ℚ))) :
    ((roof G).sub U h).ker ≃ₜ* (roof G).ker where
  toFun k := ⟨k.1.1, congrArg Subtype.val k.2⟩
  invFun k := ⟨⟨k.1, (roof G).mem_tab.mpr
    (by rw [show (roof G).π k.1 = 1 from k.2]; exact U.one_mem)⟩,
    Subtype.ext k.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

def incl (j : H ≃ₜ* (roof G).ker) (e : ClosureHom ℚ F) : H →ₜ* KF G e where
  toFun x := ⟨(j x).1, (mem_KF G e _).mpr ⟨1, (map_one _).trans (j x).property.symm⟩⟩
  map_one' := Subtype.ext (congrArg (fun y : (roof G).ker => y.val) (map_one j))
  map_mul' _ _ := Subtype.ext (congrArg (fun y : (roof G).ker => y.val) (map_mul j _ _))
  continuous_toFun := (continuous_subtype_val.comp j.continuous).subtype_mk _

lemma incl_gal (x : H) : KF.gal G e (incl j e x) = 1 :=
  e.injective_galMap e.finite (by rw [KF.galMap_gal, map_one]; exact (j x).property)

lemma incl_incl {E : Type} [Field E] [NumberField E] (f : ClosureHom F E) (x : H) :
    (MotionArc.incl (ι := e) G f rfl).mapK (incl j (f.comp e) x) = incl j e x :=
  Subtype.ext (by rw [MotionArc.coe_mapK, MotionArc.incl_k, one_mul, inv_one, mul_one]; rfl)

private lemma extend {A : Type} [Group A] [TopologicalSpace A] [IsLie A] (p : H →ₜ* A)
    (U : Subgroup (AbsGal ℚ)) (o : IsOpen (U : Set (AbsGal ℚ))) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (e : ClosureHom ℚ F),
      e.range.Normal ∧ e.range ≤ U ∧ ∃ q : KF G e →ₜ* A,
      (∀ x, q (incl j e x) = p x) ∧ ∀ g, ∃ x, q g = p x := by
  obtain ⟨V, hv, b, c, r, i⟩ := (roof G).expand
    (p.toMonoidHom.comp j.symm.toMulEquiv.toMonoidHom) (p.continuous.comp j.symm.continuous)
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (o.inter hv) ⟨U.one_mem, V.one_mem⟩
  obtain ⟨F, _, _, e, h⟩ := exists_range _ N.isOpen
  have u : e.range ≤ U ∧ e.range ≤ V := by
    rw [h]; exact ⟨fun _ hx => (n hx).1, fun _ hx => (n hx).2⟩
  let a : KF G e →ₜ* (roof G).tab V :=
    (KF.subtype G e).codRestrict _ (fun g => u.2 ((mem_KF G e g).mp g.2))
  refine ⟨F, _, inferInstance, e, by rw [h]; infer_instance, u.1,
    ContinuousMonoidHom.comp ⟨b, c⟩ a, fun x => ?_, fun g => ?_⟩
  · exact (i (j x) (a (incl j e x)) rfl).trans (congrArg p (j.symm_apply_apply x))
  · obtain ⟨y, hy⟩ := r (show b (a g) ∈ b.range from ⟨_, rfl⟩)
    exact ⟨j.symm y, hy.symm⟩

private lemma circle_lie : IsLie Circle := IsLie.of_injective Circle.toUnits
  (Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr continuous_subtype_val)
  (fun _ _ h => Circle.coe_injective (congrArg Units.val h))

lemma extend_chars (s : Set (H →ₜ* Circle)) (fin : s.Finite)
    (U : Subgroup (AbsGal ℚ)) (o : IsOpen (U : Set (AbsGal ℚ))) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (e : ClosureHom ℚ F),
      e.range.Normal ∧ e.range ≤ U ∧
        ∀ χ ∈ s, ∃ ψ : KF G e →ₜ* Circle, ∀ x, ψ (incl j e x) = χ x := by
  have := circle_lie
  have := fin.fintype
  let p : H →ₜ* (s → Circle) := {
    toFun := fun x i => i.val x
    map_one' := funext (fun i => map_one i.val)
    map_mul' := fun _ _ => funext (fun i => map_mul i.val _ _)
    continuous_toFun := continuous_pi (fun i => i.val.continuous)}
  obtain ⟨F, _, _, e, n, l, q, h, -⟩ := extend j p U o
  refine ⟨F, _, inferInstance, e, n, l, fun χ m => ?_⟩
  let i : s := ⟨χ, m⟩
  exact ⟨⟨(Pi.evalMonoidHom _ i).comp q.toMonoidHom, (continuous_apply i).comp q.continuous⟩,
    fun x => congrFun (h x) i⟩

lemma agree (χ ψ : KF G e →ₜ* Circle) (same : ∀ x, χ (incl j e x) = ψ (incl j e x)) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E) (f : ClosureHom F E),
      ∀ g, χ ((MotionArc.incl (ι := e) G f rfl).mapK g) = ψ ((MotionArc.incl G f rfl).mapK g) := by
  let p := χ / ψ
  have := circle_lie
  obtain ⟨U, u, test⟩ := IsLie.nss_zpow Circle
  obtain ⟨W, w, o, m⟩ := mem_nhds_iff.mp u
  have closed : IsClosed (KF.gal G e '' (p ⁻¹' Wᶜ)) :=
    (KF.gal G e).continuous.isClosedMap _ (o.isClosed_compl.preimage p.continuous)
  have hm : 1 ∈ (KF.gal G e '' (p ⁻¹' Wᶜ))ᶜ := by
    rintro ⟨g, h, r⟩
    obtain ⟨x, hx⟩ := j.surjective
      ⟨g.val, by change GalCompact.gal G g = 1; rw [← KF.galMap_gal, r, map_one]⟩
    have eq : incl j e x = g := Subtype.ext ((congrArg (fun y : (roof G).ker => y.val)) hx)
    have pg : p g = 1 := div_eq_one.mpr (eq ▸ same x)
    exact h (by rwa [pg])
  obtain ⟨N, n⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one closed.isOpen_compl hm
  obtain ⟨E, _, _, f, r⟩ := exists_range _ N.isOpen
  let a := MotionArc.incl (ι := e) G f rfl
  have near g : p (a.mapK g) ∈ U := by
    apply w
    by_contra h
    have b : KF.gal G e (a.mapK g) ∈ f.range := by rw [MotionArc.gal_mapK]; exact ⟨_, rfl⟩
    rw [r] at b
    exact n b ⟨a.mapK g, h, rfl⟩
  refine ⟨E, _, inferInstance, f, fun g => div_eq_one.mp (test (p (a.mapK g)) (fun z => ?_))⟩
  rw [← map_zpow, ← map_zpow]
  exact near _

open scoped Matrix.Norms.Operator in
private lemma extend_rep {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (α : Representation ℂ H V) (hc : (FRep.of α).IsContinuous) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (e : ClosureHom ℚ F)
      (β : Representation ℂ (KF G e) V), (FRep.of β).IsContinuous ∧
      (∀ x, β (incl j e x) = α x) ∧ ∀ g, ∃ x, β g = α x := by
  let b := Module.finBasis ℂ V
  let B := LinearMap.toMatrixAlgEquiv b
  let p : H →ₜ* (Matrix (Fin (Module.finrank ℂ V)) (Fin (Module.finrank ℂ V)) ℂ)ˣ :=
    ⟨(B.toAlgHom.toMonoidHom.comp α).toHomUnits,
     Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr (hc.matrix b)⟩
  obtain ⟨F, _, _, e, -, -, q, i, r⟩ := extend j p ⊤ isOpen_univ
  let β : Representation ℂ (KF G e) V := B.symm.toAlgHom.toMonoidHom.comp
    ((Units.coeHom _).comp q.toMonoidHom)
  have be g : B (β g) = (q g).val := B.apply_symm_apply _
  have eq {g x} (a : q g = p x) : β g = α x := B.injective (by rw [be, a]; rfl)
  refine ⟨F, _, inferInstance, e, β, (isContinuous_iff_matrix b).mpr ?_,
    fun x => eq (i x), fun g => ?_⟩
  · change Continuous (fun g => B (β g))
    simp only [be]
    exact Units.continuous_val.comp q.continuous
  · obtain ⟨x, h⟩ := r g; exact ⟨x, eq h⟩

open Module
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

omit [Group H] in
private lemma weak {f : H → Module.End ℂ V} (hc : ∀ v, Continuous (fun x => f x v))
    (ℓ : (Module.End ℂ V) →ₗ[ℂ] ℂ) : Continuous (fun x => ℓ (f x)) := by
  let b := finBasis ℂ V
  let s i := LinearMap.smulRightₗ (M := V) (b.coord i)
  have eq T : ℓ T = ∑ i, (ℓ.comp (s i)) (T (b i)) := by
    simp only [LinearMap.comp_apply, ← map_sum]
    refine congrArg ℓ (LinearMap.ext fun v => ?_)
    rw [LinearMap.sum_apply]
    change T v = ∑ i, b.repr v i • T (b i)
    simp_rw [← map_smul, ← map_sum, b.sum_repr]
  simp only [eq]
  exact continuous_finsetSum _
    (fun _ _ => LinearMap.continuous_of_finiteDimensional _ |>.comp (hc _))

include j in
lemma projective (hp : TabProjective G) : ProjectiveLift H := by
  intro V _ _ _ α hc fixed
  let A : Representation ℂ H (Module.End ℂ V) := {
    toFun := fun x => (α x).toLinearMap
    map_one' := by simp
    map_mul' := by intros; rw [map_mul]; rfl}
  obtain ⟨F, _, _, e, β, c, i, r⟩ := extend_rep j A (fun T => weak (hc T))
  have b : EndFixed β := by
    constructor
    · intro g T U
      obtain ⟨x, h⟩ := r g
      rw [h]; exact map_mul (α x) _ _
    · intro T h
      refine fixed T (fun x => ?_)
      change A x T = _
      rw [← i, h]
  have fix {E : Type} [Field E] [NumberField E] (f : ClosureHom F E) :
      EndFixed (β.comp (MotionArc.incl (ι := e) G f rfl).mapK.toMonoidHom) := by
    refine ⟨fun g => b.1 _, fun T h => fixed T (fun x => ?_)⟩
    change A x T = _
    rw [← i, ← incl_incl j e f]
    exact h _
  obtain ⟨E, _, _, f, ρ, h, q⟩ := hp e β c b fix
  let B := LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ V
  refine ⟨(B.toMonoidHom.comp ρ.asGroupHom).comp (incl j (f.comp e)).toMonoidHom, ?_, ?_⟩
  · intro v
    exact (h.orbit v).comp (incl _ _).continuous
  · intro x
    refine AlgEquiv.ext (fun T => ?_)
    change Representation.linHom ρ ρ (incl j _ x) T = A x T
    rw [q, ← i, ← incl_incl j e f]
    rfl

end Spout
end OAI.NumberTheory.Langlands.BlochKato.GCC
