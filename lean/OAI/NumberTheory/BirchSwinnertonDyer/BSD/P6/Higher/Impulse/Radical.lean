module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Impulse
public import OAI.NumberTheory.BirchSwinnertonDyer.Semisimple
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Semisimple.Tensor

/-!
# Invariant lifting via semisimple quotient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Plate Filter Module
open scoped Topology

namespace Impulse

open Function _root_.Representation Representation
open scoped RepNotation

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]

theorem tap_cocycle (t : Impulse) (r : GalAbs ℚ → End ℂ V) (c : GalAbs ℚ → V)
    (hc : ∀ g h, c (g*h) = c g + r g (c h)) (g) :
    (t.turn g).tap c = r g (t.tap c) - kick r (t.turn g) (c g) := by
  rw [eq_sub_iff_add_eq]
  apply test_rows; intro e
  rw [map_add, row_tap, row_kick, ← LinearMap.comp_apply, row_tap]
  change t.apply (fun x => e (c (g*x*g⁻¹))) +
    t.apply (fun x => e (r (g*x*g⁻¹) (c g))) = _
  rw [← plus]
  simp_rw [← map_add, ← hc, inv_mul_cancel_right, hc g, map_add]
  rw [plus, const, zero_add]
  rfl

private theorem linHom_ss
    {v : Representation ℂ (GalAbs ℚ) V}
    {w : Representation ℂ (GalAbs ℚ) W}
    (hv : v.IsSemisimpleRepresentation) (hw : w.IsSemisimpleRepresentation) :
    (v.linHom w).IsSemisimpleRepresentation := by
  have ss : (v.dual.tprod w).IsSemisimpleRepresentation :=
    BSDSpec.Trace.Rho.Semisimple.tprod
      (A := .of v.dual) (B := .of w) hv.dual hw
  exact ss.congr (.dualTensorHom ..)

private theorem kick_equiv (r : Representation ℂ (GalAbs ℚ) V)
    (g) (t : Impulse) : kick r (t.turn g) = r.linHom r g (kick r t) :=
  LinearMap.ext (kick_turn _ _
    (H := ⊤) (Eventually.of_forall fun _ => trivial)
    ⟨map_one _, fun _ _ _ _ => map_mul r _ _⟩ trivial)

variable {ι : Type} [Finite ι] {M : ι → Type}
  [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] [∀ i, FiniteDimensional ℂ (M i)]

/-- Invariant lifting. Consider some semisimple representations, plus
an optional 1-dimensional character. That is the reductive part.
Now consider also an extension by one of those representations.

If every impulse vanishing on the reductive part
vanishes also on the extension, we see
the extension is a subrepresentation of a tensor
construction on the reductive part, so splits.
Here we use that some impulse acts invertibly. -/
theorem fixed_lift (r : ∀ i, Representation ℂ (GalAbs ℚ) (M i))
    (ss : ∀ i, (r i).IsSemisimpleRepresentation) (χ : GalAbs ℚ →* ℂ)
    (i) (hi : ∃ t, Injective (kick (r i) t))
    (c : GalAbs ℚ → M i) (hc : ∀ g h, c (g*h) = c g + r i g (c h))
    (h : ∀ t, (∀ j, kick (r j) t = 0) → t.apply χ = 0 → t.tap c = 0) :
    ∃ v, ∀ g, c g = r i g v - v := by
  let σ := (Representation.pi (fun j => (r j).linHom (r j))).prod
    (Representation.trivial ℂ (GalAbs ℚ) ℂ)
  let b : Impulse →ₗ[ℂ] ℂ := ⟨⟨fun t => t.apply χ, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let a := (LinearMap.pi fun j => kick (r j)).prod b

  have he (g) (t : Impulse) : a (t.turn g) = σ g (a t) := by
    refine Prod.ext (funext fun j => kick_equiv (r j) g t) ?_
    change t.apply (fun x => χ (g*x*g⁻¹)) = t.apply χ
    congr; funext x
    rw [map_mul, map_mul, mul_comm _ (χ x), mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  let L : Subrepresentation σ := ⟨a.range, by rintro g _ ⟨t, rfl⟩; exact ⟨_, he g t⟩⟩
  let k : Impulse →ₗ[ℂ] L.toSubmodule := a.rangeRestrict
  have surj : Surjective k := a.surjective_rangeRestrict
  have eqv (g) (t : Impulse) : k (t.turn g) = L.toRepresentation g (k t) :=
    Subtype.ext (he g t)
  have span (g) (l : L.toSubmodule) : ∃ t : Impulse, k t = L.toRepresentation g⁻¹ l ∧ k (t.turn g) = l := by
    obtain ⟨t, ht⟩ := surj (L.toRepresentation g⁻¹ l)
    exact ⟨t, ht, by rw [eqv, ht]; simp⟩

  -- Extension action thus descends
  obtain ⟨B, hB⟩ : ∃ B : L.toSubmodule →ₗ[ℂ] M i, ∀ t, B (k t) = t.tap c := by
    obtain ⟨s, hs⟩ := k.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr surj)
    refine ⟨tap.flip c ∘ₗ s, fun t => ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.flip_apply]
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
    have e : k (s (k t) - t) = 0 := by rw [map_sub, ← LinearMap.comp_apply, hs]; simp
    exact h _ (congrFun (congrArg Prod.fst (congrArg Subtype.val e)))
      (congrArg Prod.snd (congrArg Subtype.val e))

  -- Embed Vᵢ via action
  let J : M i →ₗ[ℂ] L.toSubmodule →ₗ[ℂ] M i :=
    (LinearMap.proj i ∘ₗ LinearMap.fst .. ∘ₗ L.toSubmodule.subtype).flip
  let τ := L.toRepresentation.linHom (r i)
  have Je (g v) : J (r i g v) = τ g (J v) := by
    ext l
    obtain ⟨t, ht, ht'⟩ := span g l
    change _ = r i g (J v (L.toRepresentation g⁻¹ l))
    rw [← ht, ← ht']
    change kick (r i) (t.turn g) (r i g v) = r i g (kick (r i) t v)
    rw [kick_equiv]
    change r i g (kick (r i) t (r i g⁻¹ (r i g v))) = _
    simp
  have inj : Injective J := by
    obtain ⟨t, ht⟩ := hi
    exact fun _ _ eq => ht (DFunLike.congr_fun eq (k t))
  have ss' : τ.IsSemisimpleRepresentation :=
    linHom_ss ((show σ.IsSemisimpleRepresentation from .prod
      (.pi fun j => linHom_ss (ss j) (ss j)) .trivial).sub L) (ss i)

  -- Extension splits in semisimple quotient
  have eq (g) : J (c g) = τ g B - B := by
    ext l
    obtain ⟨t, ht, ht'⟩ := span g l
    change _ = r i g (B (L.toRepresentation g⁻¹ l)) - B l
    rw [← ht, ← ht', hB, hB, tap_cocycle t (r i) c hc g, sub_sub_cancel]
    rfl
  obtain ⟨f, hf⟩ := ss'.leftInverse (.ofLinearMap J Je) inj
  refine ⟨f B, fun g => ?_⟩
  calc
    c g = f (J (c g)) := (hf _).symm
    _ = _ := by rw [eq, map_sub, f.comm]

end Impulse

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher
