module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.TokenMake
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.LogicMakeCheck -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Relay.LogicRelayCheck -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Dac.Blue.LogicChecks -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ladder.EpochRatePrice -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Tactic.Generic

-- internal

/-!
# Token hardware check
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token

set_option autoImplicit false

open scoped Price Tactic.Generic

/-- Build plus more detailed specifications, including enumeration
of non-supply gates. -/
structure Pass [Epoch] (t : ℋ Token) : Prop extends Valid t where
  build : Build t.out.zone t.region 0 {t.out} depth t.layout
  chain : Relay.LinePass t.line
  hops : Ev (∀ g ∈ t.layout, ¬ g.zone.Supply →
    ∃ j < t.line.count, g = (t.line.hop j).gate)
  quiet : Ev (∀ g ∈ t.layout,
    g.detect = false ∧ ∀ a, ¬ g.Printing a)

/-- A token hardware request checks out: reserve and global amplification requirements
are legal for the line. Now wire DAC and line together. -/
theorem pass : Usually (∀ t : ℋ Token, Valid t → Pass t) := /-impl-/ by
  generic e =>
    have : Ladder := demand% ladder
    have d := demand% Dac.build
    intro t v
    have nb : Ev (t.out.zone ≠ .bank) :=
      v.zone.mono fun h e => h (.inl e)
    have line : Ev (Relay.Ends t.leaf t.out reserve ∧ t.line.Timing) := by
      have ht := Dac.Blue.tick_delay (10^6 * Ep.s) (by price)
      evt [ht, nb, v.floor, v.upper, v.weak, v.uncut] with ht hn hf hu hw hc
      have lo : Ep.b ≤ t.out.price := le_trans (by unfold Zone.floor; split <;> price only) hf
      have fund : t.out.zone.floor ≤ Dac.U + 4 * Ep.ε := by price only [hf, hu]
      have accepts : t.leaf.Accept t.out.zone :=
        ⟨hn, fun e => (hn e).elim, fun h => (by cases h), fun _ => fund⟩
      have emits : t.out.Emit t.out.zone :=
        ⟨rfl, by simp [hc], by simp [hw], lo, by price only [hu], fun _ => hf⟩
      change Ep.delay t.line.ticks ∈ _ at ht
      refine ⟨⟨accepts, rfl, ?_, hn, emits, by price only⟩, ⟨?_, by price only [ht]⟩⟩
      · change Dac.U + 4 * Ep.ε ≤ _; price only
      · change 500 * (Ep.b + |Dac.U + 4 * Ep.ε - t.out.price|) ≤ _
        price only [ht, lo, hu]
    obtain ⟨ends, timing⟩ := Ev.and_iff.mp line
    have l : Relay.LinePass t.line := Relay.Good.pass ⟨ends, timing, fun _ _ => v.cfg _⟩
    have b := d t.dacRegion t.leafId
    have b' := b.scope_mono (z' := t.out.zone) nb
    have build : Build t.out.zone t.region 0 {t.out} depth t.layout := by
      refine Build.seq_all (x₁ := 0) (d₁ := Relay.depth) (l₁ := t.line.layout)
        b' ?_ (Ev.all ?_) ?_
      · simp only [add_zero]
        exact l.build
      · intro; price
      · evt []
        simp [FreshWires, leafId, Dac.output, t.region.slot_mem]
    have hops : Ev (∀ g ∈ t.layout, ¬ g.zone.Supply →
        ∃ j < t.line.count, g = (t.line.hop j).gate) := by
      have aux (z : Zone) : z.Sub .dac → z.Supply := by
        cases z <;> simp [Zone.Sub, Zone.Supply]
      evt [b.scope, l.nonBank] with b l
      intro g hg hn
      rcases Multiset.mem_add.mp hg with h | h
      · exact (hn (aux _ (b _ h))).elim
      exact l _ h (fun e => hn (.inl e))
    refine ⟨v, build, l, hops, Ev.forall_iff.mpr fun g => Ev.imp_iff.mpr fun hg => ?_⟩
    evt [hops, hg, (build.gate g hg).discipline] with hops hg dg
    by_cases hz : g.zone.Supply
    · have hz : g.zone ≠ .bus ∧ ∀ i, g.zone ≠ .send i := by
        rcases hz with h | h <;> simp [h]
      refine ⟨Bool.eq_false_iff.mpr (fun h => hz.1 (dg.detect h)), ?_⟩
      rintro a ⟨i, h⟩
      exact hz.2 i (dg.prints a i h)
    obtain ⟨j, _, he⟩ := hops _ hg hz
    rw [he]
    refine ⟨rfl, ?_⟩
    simp [Gate.Printing, Gate.Prints, Relay.Hop.emits]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.Token
