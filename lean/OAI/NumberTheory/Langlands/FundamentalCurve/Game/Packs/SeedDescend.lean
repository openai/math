module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Packs.SeedStable
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CutCompare
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Relax

/-! # Descent and approval of the seed clock -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game.Packs
open CategoryTheory Context Sites Forms

variable {k : Type} [Field k] {G : Ground} {A : Arena G}
  {g : Game G k} {s : Scores A g.R} [s.Play g.model]
  {C : (g.stage (free G.Z 1)).ClockSeed} (h : g.Packs s C)
  (rules : g.OperatorRules s)
include h rules

variable [HaveComponent k]

theorem approved_stack {M : Markings (g.stack (free G.Z 1))}
    (hm : M.Matches (g.origin _) C.clock.r) :
    Clock.component C.clock ∈ M.approvals.approved (g.origin _) := by
  have kchart := (g.stage (free G.Z 1)).recordChart.rowChart
  refine hm.approved kchart.reaches (kchart.descends_iff.mpr (fun i => ?_))
  have hm' := hm.map ((g.stage _).recordChart.step i)
  change Component.map (baseMap ((g.stage _).recordChart.step i)).unop _ = _
  rw [Record.Chart.base_step] at hm' ⊢
  exact h.stable_row rules i (hm.dvd_pow hm') (hm'.dvd_pow hm)

variable [(g.curve false).TubeLaw]
  {M : Markings ((g.curve false).stage true (free G.Z 1))}
  (hm : M.Matches (g.board false true _) C.clock.r)

include hm

theorem descends_curve :
    Descends (Component.presheaf _)
      (X := g.board false true (free G.Z 1)) (Clock.component C.clock) := by
  let c := free G.Z 2
  let Q := Cut.quotient g (g.seam (c.coord 0) (c.coord 1))
  refine Q.descends_unary (Cut.ker_quotient _) ?_ (g.plan _) (g.plan _) ?_
  · intro i
    have he : (baseMap (g.boardRow (res := false) (sep := true) i)).unop = _ :=
      congrArg CommAlgCat.ofHom (g.coeff_boardRow i)
    have hm' := hm.map (g.boardRow i)
    change Component.map (baseMap (g.boardRow i)).unop _ = _
    rw [he] at hm' ⊢
    exact h.stable_row rules i (hm.dvd_pow hm') (hm'.dvd_pow hm)
  · have he {u v : c ⟶ free G.Z 1} (p : g.Plan v) (hmeld : Q.Meld u v) :
        (baseMap (Q.arrow p hmeld)).unop = _ :=
      congrArg CommAlgCat.ofHom (Q.coeff_arrow p hmeld)
    have hi {u v : c ⟶ free G.Z 1} (p : g.Plan v) (hmeld : Q.Meld u v) :
        M.Matches (Q.point u) (fun i => Q.val (g.map p (C.clock.r i))) := by
      have e := hm.map (Q.arrow p hmeld)
      rw [he] at e
      exact e
    change Component.map (baseMap (Q.arrow _ (Q.refl _))).unop _ =
      Component.map (baseMap (Q.arrow _ (Q.meld_pair (Cut.ker_quotient _)))).unop _
    rw [he,he]
    let u := (c.coord 0).toOne
    let v := (c.coord 1).toOne
    exact h.stable_cut rules (M := M) (X := Q.point u) (g.plan u) (g.plan v) Q.val Q.onto
      (hi _ (Q.refl _))
      (hi _ (Q.meld_pair (Cut.ker_quotient _)))

theorem approved_curve (r : Bool)
    (N : Markings ((g.curve r).stage true (free G.Z 1)))
    (hn : N.Matches (g.board r true _) C.clock.r) :
    Clock.component C.clock ∈ N.approvals.approved (g.board r true _) := by
  have reach : ∀ X, Nonempty (X ⟶ g.board r true (free G.Z 1)) :=
    fun _ => ⟨g.hit _⟩
  apply hn.approved reach
  have hd := h.descends_curve rules hm
  cases r
  · exact hd
  apply descends_of_equal reach
  intro X a b
  let R := g.relaxStage true (free G.Z 1)
  have he := hd.equal (R.map a) (R.map b)
  change Component.map (baseMap (R.map a)).unop _ =
    Component.map (baseMap (R.map b)).unop _ at he
  rw [R.base_map, R.base_map] at he
  exact he

end OAI.NumberTheory.Langlands.FundamentalCurve.Game.Packs
