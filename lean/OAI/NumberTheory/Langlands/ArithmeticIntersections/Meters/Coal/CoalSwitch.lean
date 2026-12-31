module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.CoalExchange
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Coal.CoalWaiver
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stand.Scans.WaiverScan

/-!
# Equal mass gives a swap
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

namespace Coal

open Measurements Epoch Filter Cuts Lineup Real
open scoped SG
variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Patchwork Specs

variable {S T : Floor}

lemma forward (h : mass S = mass T)
    (q : ∀ᶠ s in haze.f, Nat.card (T.flat s) ≤ Nat.card (S.flat s)) :
    ∃ g : GA (S ⋄₉ T) (S ⋄₉ T), Exchanges g := by
  choose f hf he using fun s => rescue (X := S.flat s) (Y := T.flat s)
  let g : GA (S ⋄₉ T) (S ⋄₉ T) := Gate.total f (fun _ => Floor.allows _ _ _ _)
  have m : g.Mark (fun s => f s) := rfl
  refine ⟨g,Gate.same (m.seq m) (mark_id _) ?_,?_⟩
  · exact .of_forall hf
  intro p _ N _ _ _ _ e C _ _ L _ w k sc x hx
  let v := pan e S T x 0
  let u := pan e S T 0 x
  have V : e.Tame norming v := (pay e S hx).tame.pair (pay e T le_rfl).tame
  have U : e.Tame norming u := (pay e S le_rfl).tame.pair (pay e T hx).tame
  have E : w.mark k (S ⋄₉ T) (pull f v) = w.mark k (S ⋄₉ T) u :=
    sc.waived _ (V.pull f) U (waive e h f (q.mono he) hx)
  rw [stove_clip sc S T le_rfl hx, stove_clip sc S T hx le_rfl]
  change k.S.act _ (w.mark k _ u) = _
  rw [← E]
  refine sc.gate g (V.pull f) V ?_
  filter_upwards [m.ae] with s j
  rw [funext j]; rfl

theorem switch (h : mass S = mass T) :
    ∃ g : GA (S ⋄₉ T) (S ⋄₉ T), Exchanges g := by
  have q : ∀ᶠ s in haze.f, Nat.card (T.flat s) ≤ Nat.card (S.flat s) ∨
      Nat.card (S.flat s) ≤ Nat.card (T.flat s) := .of_forall fun _ => le_total ..
  rcases Ultrafilter.eventually_or.mp q with q|q
  · exact forward h q
  obtain ⟨_,e⟩ := forward h.symm q
  exact ⟨_,e.conj⟩

end Coal
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
