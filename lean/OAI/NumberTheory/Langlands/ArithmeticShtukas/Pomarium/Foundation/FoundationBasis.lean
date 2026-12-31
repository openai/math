module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation.FoundationSky
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Approximation
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background.Convergence
import OAI.NumberTheory.Langlands.Price.IsIntegral.HeartLength
import OAI.NumberTheory.Langlands.Probe.Angles

/-!
# Tree basis and polar properties on a station ray

Now enough to check:
* probe display witnesses (`Optics`), and exactness of evaluations;
* purity on the active seeds at positive widths.

The remaining requirement is generation; this comes from the station's
generation ticket by using the degree sum as a budget. Thus we allow
the dimension bound to grow even though we have unary boxes.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation

open ArithmeticGeometry.Langlands

open _root_.CategoryTheory UpperHalfPlane

/-- Weaken a slot dimension bound, retaining the box estimates. -/
private theorem weaken {T : Type} {w : T → ℝ} {X : Slot w} {d d' : ℕ} {b}
    (h : X.Boxes d b) (le : d ≤ d') : X.Boxes d' b := by
  have le' : (d : ℝ) ≤ d' := by exact_mod_cast le
  have r (z : ℍ) x : d * Slot.angle z x ≤ d' * Slot.angle z x :=
    mul_le_mul_of_nonneg_right le' (Probe.angle_pos z.2 x).le
  have l (z : ℍ) x : d * (1 - Slot.angle z x) ≤ d' * (1 - Slot.angle z x) :=
    mul_le_mul_of_nonneg_right le' (sub_nonneg.mpr (Probe.angle_lt_one z.2 x).le)
  refine ⟨h.exact, ?_, ?_, h.eval_cost, ?_, ?_⟩
  · exact fun t g _ k => h.eval_ge t g (k.trans_le (sub_le_sub_left (r ..) _))
  · exact fun t g => X.Q.low_mono (h.eval_low t g) (add_le_add le_rfl (l ..))
  · intro z x _ _ hr hδ
    obtain ⟨s, hs, f⟩ := h.recover_lower z x hr hδ
    refine ⟨s, hs, fun A p _ he g => le_trans ?_ (f A p he g)⟩
    exact (X.P z).monotone_mass_lower _ (sub_le_sub le_rfl (add_le_add (l ..) le_rfl))
  · intro z x _ _ hr hδ
    obtain ⟨s, hs, f⟩ := h.recover_upper z x hr hδ
    refine ⟨s, hs, fun A p _ he g => le_trans ?_ (f A p he g)⟩
    exact (X.P z).antitone_mass_upper _ (add_le_add le_rfl (add_le_add (r ..) le_rfl))

open LatticeModifications Cache Emission Supply Tree Shuttle Flight
open Probe

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}

theorem sufficient [TicketLaw] [PricingAPI] [FundingAPI] [SkyAPI] [SkyCalmAPI]
    {p₀ s d} (age : x.Age U p₀ s d F m)
    {H : F → ℚ} (pos : ∀ i, 0 < H i)
    {D : Stand.Gleaner x U m} (h : D.Good 1) (L : ℚ)
    (p : ℚ → (Stand.test x U F m).Packet) :
    let N := node x U F m H D p
    let S := Seed x U F m H
    letI := h.metal.integral.iMeasured
    Optics N.P N.Q h.metal.complete N.Γ →
    (∀ r, TriCat.Exact (N.Γ r)) →
    (∀ {y X} (r : ℚ), S y X → 0 < y + (r : ℝ) → N.Pure r X) →
    ∃ g, N.Basis S g ∧ Polar L N := by
  intro N S opt ex positive
  let := h.metal.integral.iMeasured
  have := h.metal.integral.iMeasured_complete h.metal.complete
  have zeroth : N.Q.Zeroth N.H := h.metal.integral.iMeasured_zeroth
  obtain ⟨g, b, boxes⟩ := opt.boxes ex
  let n := ∑ i : F, s i.val.1
  refine ⟨max g n, ?_, opt.polar ex zeroth L⟩
  refine Background.basis_of_rank ⟨b, weaken boxes (le_max_left ..)⟩ zeroth positive ?_
  intro c t z _ _ tc angle high
  have le : (n : ℝ) ≤ ↑(max g n) := Nat.cast_le.mpr (le_max_right ..)
  have cl : Background.Closed (N.Raw S c) := ⟨.zero, .ext, .susp⟩
  refine Background.approximation_ray age.gift pos tc ?_ high cl ?_
  · exact (mul_le_mul_of_nonneg_right le (angle_pos z.2 t).le).trans_lt angle
  · exact fun _ hy a width => .seed hy ⟨a, width, rfl⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Pomarium.Foundation
