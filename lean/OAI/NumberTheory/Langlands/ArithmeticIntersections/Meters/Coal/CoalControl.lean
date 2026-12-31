module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.CoalMark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Echo

/-!
# Control fixation
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Measurements Epoch Filter Cuts Lineup Real
open scoped SG
variable {rawFog : UFrame ℕ} [RawFree rawFog]
variable {p : ℕ} [Fact p.Prime] {N : Type} {e : Epoch p N}

open ProbabilityTheory
variable {C : Ac.{0}} [Tensor C] [Rows C]
variable {L : LabelCat C Floor} [L.Law]
variable {w : Stand L e} {k : w.film.price.Recovery}

variable (sc : w.Scans k)
include sc
variable [VerticalSystem] [TestAPI] [Nontrivial N]

theorem control {S T : Floor} (g : GA (S ⋄₉ T) (S ⋄₉ T))
    (hg : ∀ᶠ s in haze.f, ∀ x, (g.rep s x).1 = x.1)
    {x y} (hy : 0 ≤ y) (hx : y ≤ x) :
    k.S.act (L.sensorMap g) (stove w k S T x y) = stove w k S T x y := by
  rw [stove_clip sc S T (hy.trans hx) hy]
  have t := (pay e S (hy.trans hx)).tame.pair (pay e T hy).tame
  refine sc.gate g t t ?_
  filter_upwards [hg,g.allows] with s h ⟨f,_,he⟩
  rw [he]
  have h' : ∀ u, (f u).1 = u.1 := by erw [← he]; exact h
  exact emit_fire _ _ f h' y (mono_fire _ _ hy hx)

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
