module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Honest
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord.Ops
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Averaging descent

A morphism after restriction to the algebraic mesh has finite range
(for honest systems). We can thus rationally average to descend,
e.g., lifts. All primes descend with the *same* average.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
open scoped TensorProduct
open ExtQ Mesh Function

variable {X Y : Cord meshQ} {f : GalAbs ℚ → (X.space →ₗ[ℚ] Y.space)}

theorem Hom.alg_comm (hf : X.algRes.Hom Y.algRes f) (ℓ g v x) :
    (f (g*v)).baseChange ℂ (X.fly (.gal ℓ g (joinsQ _)) x) =
      Y.fly (.gal ℓ g (joinsQ _)) ((f v).baseChange ℂ x) :=
  hf.comm (.gal ℓ g (joinsAlg v g)) x

theorem Hom.alg_congr (hf : X.algRes.Hom Y.algRes f) (g) {v w : GalAbs ℚ}
    (h : f v = f w) : f (g*v) = f (g*w) := by
  apply inj_bc ℂ
  refine LinearMap.ext fun x => ?_
  obtain ⟨x,rfl⟩ := (X.fly (.gal default g (joinsQ _))).surjective x
  rw [hf.alg_comm, hf.alg_comm, h]

theorem Hom.alg_gal (hf : X.algRes.Hom Y.algRes f)
    (hx : X.Honest) (hy : Y.Honest) (ℓ g v) :
    ∀ x, (f (g*v)).baseChange _ (X.gal ℓ g x) =
      Y.gal ℓ g ((f v).baseChange _ x) :=
  ((hx.flight ℓ g).comm_iff (hy.flight ℓ g)).mp (hf.alg_comm ℓ g v)

theorem Hom.locallyConstant (hf : X.algRes.Hom Y.algRes f)
    (hx : X.Honest) (hy : Y.Honest) : IsLocallyConstant f := by
  have := (Module.finBasis ℚ (X.space →ₗ[ℚ] Y.space)).equivFun.injective.countable
  let ℓ : Nat.Primes := default
  have closed a : IsClosed {g | f g = a} := by
    have eq (g) : f g = a ↔ ∀ x (e : Module.Dual ℚ_[ℓ.val] _),
        e (Y.gal ℓ g ((f 1).baseChange _ x)) = e (a.baseChange _ (X.gal ℓ g x)) := by
      simp_rw [← hf.alg_gal hx hy, mul_one]
      constructor
      · rintro rfl x e; rfl
      · intro h
        apply inj_bc ℚ_[ℓ.val]
        refine LinearMap.ext fun y => ?_
        obtain ⟨x,rfl⟩ := (hx.flight ℓ g).bijective.surjective y
        rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℚ_[ℓ.val]]
        simpa only [map_sub, sub_eq_zero] using h x
    simp_rw [eq, _root_.Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun e =>
      isClosed_eq (hy.cont ℓ _ e) (hx.cont ℓ x (e ∘ₗ a.baseChange _))
  obtain ⟨a, v, hv⟩ := nonempty_interior_of_iUnion_of_closed closed (by ext; simp)
  apply (IsLocallyConstant.iff_exists_open f).mpr
  intro w
  let g := v*w⁻¹
  have hw : g*w ∈ interior {r | f r = a} := by simpa [g] using hv
  refine ⟨(g * ·) ⁻¹' interior {r | f r = a},
    isOpen_interior.preimage (continuous_const.mul continuous_id), hw, fun z hz => ?_⟩
  have ez : f (g*z) = a := show g*z ∈ {r | f r = a} from interior_subset hz
  have ew : f (g*w) = a := show g*w ∈ {r | f r = a} from interior_subset hw
  simpa using hf.alg_congr g⁻¹ (ez.trans ew.symm)

theorem Hom.finite_range (hf : X.algRes.Hom Y.algRes f)
    (hx : X.Honest) (hy : Y.Honest) : (Set.range f).Finite :=
  (hf.locallyConstant hx hy).range_finite

private theorem permute (hf : X.algRes.Hom Y.algRes f) (g : GalAbs ℚ) :
    ∃ e : Equiv.Perm (Set.range f), ∀ v, (e ⟨f v, v, rfl⟩).val = f (g*v) := by
  choose v hv using fun a : Set.range f => a.property
  let k (g) (a : Set.range f) : Set.range f := ⟨f (g * v a), _, rfl⟩
  refine ⟨⟨k g, k g⁻¹, ?_, ?_⟩, fun _ => hf.alg_congr g (hv _)⟩
  · intro a
    apply Subtype.ext
    apply (hf.alg_congr g⁻¹ (show f (v (k g a)) = f (g * v a) from hv _)).trans
    rw [inv_mul_cancel_left, hv]
  · intro a
    apply Subtype.ext
    apply (hf.alg_congr g (show f (v (k g⁻¹ a)) = f (g⁻¹ * v a) from hv _)).trans
    rw [mul_inv_cancel_left, hv]

theorem Hom.sum_range (hf : X.algRes.Hom Y.algRes f) [Fintype (Set.range f)] :
    X.HomQ Y (∑ a : Set.range f, a.val) where
  comm e x := by
    rw [← LinearMap.baseChangeHom_apply, map_sum,
      LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
    rcases e with ⟨g,h,k,a⟩
    obtain ⟨e,he⟩ := permute hf g
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl ?_
    rintro ⟨_,v,rfl⟩ -
    rw [he]
    exact hf.comm ⟨g,joinsAlg v g,k,a⟩ x

/-- Descent from the full algebraic-point mesh, preserving any given
linear constraint. -/
theorem Hom.descend (hf : X.algRes.Hom Y.algRes f) (hfin : (Set.range f).Finite)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (p : (X.space →ₗ[ℚ] Y.space) →ₗ[ℚ] V) {c} (h : ∀ v, p (f v) = c) :
    ∃ a, X.HomQ Y a ∧ p a = c := by
  let := hfin.fintype
  let n : ℚ := Fintype.card (Set.range f)
  refine ⟨n⁻¹ • ∑ a : Set.range f, a.val, hf.sum_range.smul _, ?_⟩
  have eq (a : Set.range f) : p a.val = c := by rcases a with ⟨_,v,rfl⟩; exact h v
  simp only [map_smul, map_sum, eq, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Descend a lift of an arbitrary map through an arbitrary projection. -/
theorem Hom.descend_lift (hf : X.algRes.Hom Y.algRes f)
    (hx : X.Honest) (hy : Y.Honest) {V : Type*} [AddCommGroup V] [Module ℚ V]
    (p : Y.space →ₗ[ℚ] V) {c} (h : ∀ v, p ∘ₗ f v = c) :
    ∃ a, X.HomQ Y a ∧ p ∘ₗ a = c :=
  hf.descend (hf.finite_range hx hy) (LinearMap.llcomp _ _ _ _ p) h

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Cord
