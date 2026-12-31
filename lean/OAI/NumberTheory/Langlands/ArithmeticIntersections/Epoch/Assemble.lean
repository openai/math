module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Bands
public import OAI.NumberTheory.Langlands.RankUL.WindowUL
import OAI.NumberTheory.Langlands.RankUL.IsHeightUL.PaysUL
import OAI.NumberTheory.Langlands.RankPP.Window.WindowBasic
import OAI.NumberTheory.Langlands.RankUL.WindowUL.WindowULRect
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch.Source.SourceIndisc

/-!
# Assembly with horizons

Produce an indiscernible stage given arithmetic slots (`Seed`), arithmetic
stabilization and the indicated ultraproduct for placed epochs.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch

open Packet EpochWire Filter
open scoped Topology

variable {R : Arith} {P : PrimePlaces R}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  {m : PrimeMotion P G}
  {B : Wires R} {O : Outcome B}
  {V : Space} (U : Space.UL orderFrame (fun _ => O.space) V)
  {hm : m.Valid} {E : Seed B m}
  {j i : ℝ} {b : Cell G} {d : ℝ} {W : V.Window}

private theorem match_slots (hW : U.WindowUL (band hm O j i b d) W)
    (hi : i < j) (p : Pack) (s t : Strip G) {a : ℝ}
    (hs : s.age ≤ a) (ht : t.age ≤ a)
    (gs : (E.source O).good p a s.cell)
    (gt : (E.source O).good p a t.cell)
    (hd : 0 < d) :
    let x := (E.source O).slots U p (.single i s.profile)
    let y := (E.source O).slots U p (.single j t.profile)
    (MatchEarly s t b d → W.sp x ≤ W.sp y) ∧
    (MatchLate t s b d → W.sp y ≤ W.sp x) := by
  have h := ((E.wire_good p).close a).choose_spec.2 s t hs ht gs.1 gt.1 b d hd
  dsimp only
  rw [Source.slots_single, Source.slots_single]
  have he (u) : clock u j - sep j i u = clock u i := by simp [sep, hi]
  constructor
  · intro hst
    rw [← W.gap_eq_zero]
    refine tendsto_nhds_unique (hW.tendsto_wgap _ _) ?_
    have hz := gap_zero hm O j i (h.1 hst)
    simp only [he] at hz
    exact hz
  · intro hts
    rw [← W.gap_eq_zero]
    refine tendsto_nhds_unique (hW.tendsto_wgap _ _) ?_
    have hz := gap_zero hm O j i (h.2 hts)
    simp only [he] at hz
    exact hz

theorem assemble_full [T2Space G] [SecondCountableTopology G]
    (hm : m.Valid) (hh : m.Horizon) (E : Seed B m)
    (hex : ∀ W : Place → O.space.Window, ∀ c : ℝ,
      Tendsto (fun u => (W u).scale) orderFrame.f (𝓝 c) →
      ∃ w, Nonempty (U.WindowUL W w)) :
    ∃ T : Stage G ℝ V, T.Indisc ∧ T.slot = (E.source O).slots U ∧
      T.gauge = (E.source O).gauges U ∧ T.good = (E.source O).good ∧
      ∀ j i b d, Nonempty (U.WindowUL (band hm O j i b d) (T.horizon j i b d)) := by
  let A := E.source O
  choose horizon wh using fun j i b d =>
    hex (band hm O j i b d) _ (band_scale hm O hh ..)
  let w j i b d := Classical.choice (wh j i b d)
  let T : Stage G ℝ V := {
    slot := A.slots U
    mds := A.mds U
    slot_smul := A.slots_smul U
    gauge := A.gauges U
    good := A.good
    fine := A.fine
    fresh := A.fresh U
    fee := A.slots_fee U
    horizon := horizon
    scale := by
      intro i j _ c d hd
      rw [tendsto_nhds_unique (w j i c d).tendsto_scale (band_scale hm O hh ..), max_eq_left hd]
    rect := by
      intro i j _ c d _
      exact RankUL.WindowUL.rect (w j i c d) (.of_forall (band_rect hm O j i c d))
    depth := by
      intro i j _ c x y hx hy
      exact RankUL.WindowUL.depth (w ..) (w ..) (w ..)
        (.of_forall (band_depth hm O j i c hx hy))
    pays := by
      intro j κ _ i c d hi _ hc
      exact RankUL.IsHeightUL.pays
        (W := fun u k => band hm O j (i k) (c k) (d k) u)
        (w := fun _ _ => 1) (U.gauge_ul (A.rebase j))
        (fun k => w ..) (fun _ => tendsto_const_nhds) (band_pays hm O E j i c d hi hc)
    early := by
      intro i j hi p s t a hs ht gs gt c d hd he
      exact (match_slots U (w ..) hi p s t hs ht gs gt hd).1 he
    late := by
      intro i j hi p s t a hs ht gs gt c d hd hl
      exact (match_slots U (w ..) hi p t s ht hs gt gs hd).2 hl
  }
  exact ⟨T, A.indisc U T rfl rfl, rfl, rfl, rfl, wh⟩

theorem assemble [T2Space G] [SecondCountableTopology G]
    (hm : m.Valid) (hh : m.Horizon) (E : Seed B m)
    (hex : ∀ W : Place → O.space.Window, ∀ c : ℝ,
      Tendsto (fun u => (W u).scale) orderFrame.f (𝓝 c) →
      ∃ w, Nonempty (U.WindowUL W w)) :
    ∃ T : Stage G ℝ V, T.Indisc ∧ T.slot = (E.source O).slots U ∧
      T.gauge = (E.source O).gauges U := by
  obtain ⟨T, hT, hs, hg, _⟩ := assemble_full U hm hh E hex
  exact ⟨T, hT, hs, hg⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Epoch
