module

public import OAI.NumberTheory.Langlands.BlochKato.Slate.Grids
import OAI.NumberTheory.Langlands.ScoreComplete
import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.Concave.Moreau

/-! Passing the pullback estimate from ledgers to slates. -/

public section

namespace OAI.NumberTheory.Langlands.BlochKato.Slate

open HS Section

section
variable {X H : Type} [MetricSpace X] [Zero X] [CompleteSpace X] [CAT0 X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {D : DegreePair X} {w w' : X → H} {c : ℝ}

omit [Zero X] in
private theorem trace_congr (h : Trace D w c) (he : Set.EqOn w w' D.dom) :
    Trace D w' c where
  reserve := h.reserve
  stable := by
    intro a b ha hb x y hy
    rw [← he hy, ← he ((D.mix a b).prox_mem zero_lt_one x)]
    exact h.stable ha hb x hy
  pays := by
    intro a b ha hb
    have eq : w ∘ joint D a b = w' ∘ joint D a b :=
      funext fun x => he ((D.mix a b).prox_mem zero_lt_one x)
    rw [← eq]
    intro n v
    exact h.pays ha hb v

omit [CompleteSpace X] [CAT0 X] in
private theorem guard_congr (h : Guard D w c) (he : Set.EqOn w w' D.dom) :
    Guard D w' c := by
  intro a b u v ha hb ht x z ε hz hε hs l p q hp hq
  rw [Guard.credit, ← he hz]
  exact h _ _ _ _ ha hb ht x z ε hz hε hs l p q hp hq
end

theorem api_of_grids (g : Grids) (p : Ledger.Theorem) : API where
  trialFacts := g.trial
  projection := g.project
  pull := by
    intro D F _ L S H _ _ _ d c h hr
    obtain ⟨w,hw⟩ := p _ (g.ledger_valid h hr)
    have b := g.project S
    have hw' : F.Response d w :=
      { point := by
          intro n C hc s hs
          rw [hw.point C hc hs]
          simp only [ledger, sub_sub_sub_cancel_right]
        tendsto := by
          intro ι u l x hu
          apply hw.tendsto _ _ hu.lim
          · exact (b.tendsto_iff hu.lim hu.mem.1 (hu.event.mono fun _ h => h.1)).mpr
              (hu.values false)
          · exact (b.tendsto_iff hu.lim hu.mem.2 (hu.event.mono fun _ h => h.2)).mpr
              (hu.values true)
          · exact b.dom.symm ▸ hu.mem
          · change ∀ᶠ i in l, u i ∈ S.pair.dom
            rw [b.dom]
            exact hu.event }
    have eq : Set.EqOn w (F.lift d) S.pair.dom := by
      rw [b.dom]
      exact hw'.unique hw'.lift (g.trial F)
    exact ⟨hw'.lift, trace_congr hw.trace eq, guard_congr hw.guard eq⟩

end OAI.NumberTheory.Langlands.BlochKato.Slate
