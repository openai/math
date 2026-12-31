module

public import OAI.ArithmeticGeometry.Langlands.BranchAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Case
public import OAI.NumberTheory.Langlands.Digit.OrdinaryModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Bin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.SlotWindow
import OAI.NumberTheory.Langlands.FirstInk
import OAI.ArithmeticGeometry.Langlands.OrderFree

/-!
# The short interval congruence takes precisely a power of the evaluation kernel

Side conditions/reference for the statement in `RealizationInterval`.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open ArithmeticGeometry.Langlands
open Digit OrdFrame Filter

variable {o : OrdFrame} {F : GField} {p : Nat.Primes}
  (b : Bin F) (ι : F →+* Cp p) (m : Axes o) (W : Width o) {H : ℝ}

local notation "T" => AinfOrder p F

/-- The literal congruence ideal occurring in the band theorem.

Variable `u` here is minus log of radius; twist is `j=-k`. -/
theorem Bin.slotIdeal_explicit [BoxBranchAPI] (i : ℕ) (u : ℝ) :
    slotIdeal ι b.profile 0 H i u =
      (⨅ k : ℤ, ⨅ _ : u + k * Real.log (p : ℕ) ∈ Set.Ioc b.x b.y,
        RingHom.ker (AinfOrder.eval p
          (ι.comp (b.g⁻¹).toRingEquiv.toRingHom) (-k))) ^ ⌈i.factorial * b.h⌉₊ ⊔
      Ideal.span {boxScale p T (roundDepth p i.factorial H u)} := by
  let K (k : ℤ) := RingHom.ker (AinfOrder.eval p (readColor ι b.g) (-k))
  simp only [slotIdeal, Pi.zero_apply, pow_zero, one_mul, boxSlice]
  change _ = (⨅ k : ℤ, ⨅ _ : u + k * logP p ∈ Set.Ioc b.x b.y, K k) ^ b.q i ⊔ _
  simp only [← mem_hits]
  rcases (hits p u b.x b.y).eq_empty_or_nonempty with h | ⟨k,h⟩
  · rw [b.miss ι i h, h]
    have h1 : (⊤ : Ideal T) ^ b.q i = ⊤ := by rw [← Ideal.one_eq_top, one_pow]
    simp [boxPair_one_left, h1]
  · have he : K k = Ideal.span {seed ι (k,b.g)} := by
      ext t
      rw [Ideal.mem_span_singleton]
      exact ((BoxBranchAPI.branch ..).dvd t).symm
    rw [b.hit ι i h, hit_only (b.length_bound p) h]
    simp [he, Ideal.span_singleton_pow, boxPair, Ideal.span_insert]

/-- And it gives a finitely generated step model. Further, `slotV_round`
says it is literally between the rounded standard shifts. -/
theorem slotV_model {X : Profile F.G} (v : ℕ → ℕ) (hx : X.Step) (hH : 0 ≤ H) :
    o.digitScale.Model (slotV ι m W X v H) := by
  refine ⟨slotV_valid ι m W v hx hH, ?_⟩
  filter_upwards [depth_nonneg (o:=o) (p:=p) hH] with i hi
  refine ⟨(slotIdeal_step ι v hx i).map _, ?_, ?_⟩
  · exact fun u _ => ⟨0,_,ink_between _ _ (hi u) (boxPair_right _ _) le_rfl⟩
  · intro u _
    have h : (slotIdeal ι X v H i u).FG :=
      Submodule.fg_span ((Set.finite_singleton _).insert _)
    exact ((Submodule.fg_pi (fun _ => h)).restrictScalars).map _

theorem Bin.slot_model (hH : 0 ≤ H) :
    o.digitScale.Model (slot ι m W b.profile H) :=
  slotV_model ι m W 0 b.step hH

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First
