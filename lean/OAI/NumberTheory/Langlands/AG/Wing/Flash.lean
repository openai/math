module

public import OAI.NumberTheory.Langlands.AG.BlowupAPI
public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.Wing.Real
import OAI.NumberTheory.Langlands.AG.RoseProjective
import OAI.NumberTheory.Langlands.AG.PerfectionPoint

/-! # Clean geometry and transport through perfection -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG.Wing

open _root_.CategoryTheory Space QC

open perfection (proj)

variable {k : Type} [Field k] {X D : Space k} {ι : Type}
  (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

/-- Dense perfected rose is the universal blowup, over a perfected base. -/
lemma Stem.blowup [ChartedAPI k] [StampAPI] [Finite ι]
    (u : Stem X ι) {a : D ⟶ X}
    (ext : ∀ {Z : Space k} [IsPerfect p Z] {g h : Z ⟶ D}, g ≫ a = h ≫ a → g = h)
    (b : u.S.perfection p ⟶ D) (e : b ≫ a = proj p _ ≫ u.s)
    (hx : Charted D) (hs : Charted (u.S.perfection p))
    (hd : Dense (u.ideal.pull (b ≫ a)).good) :
    IsBlowup (u.ideal.pull a) b where
  target := hx
  domain := hs
  fg := (QIdeal.fg_span u.x).pull a
  principal := by
    rw [← QIdeal.pull_comp, e, QIdeal.pull_comp, ← u.ideal_stamp]
    exact u.stamp.principal.pull _
  dense := hd
  universal := by
    intro Z g hz hp hd
    obtain ⟨s, q, hr⟩ := StampAPI.exists_stamp hz ((QIdeal.fg_span u.x).pull (g ≫ a)) hp hd
    have := hz.isPerfect p
    let r := Blowup.Route.ofRegular s hr q.symm
    refine ⟨perfection.homLift p (Rose.lift r), ext ?_, ?_⟩
    · rw [Category.assoc, e]; rfl
    · intro l hl
      have w : (l ≫ proj p _) ≫ u.s = g ≫ a := by
        rw [← show l ≫ b = g from hl, Category.assoc, Category.assoc, e]
      exact perfection.hom_ext p (Rose.eq_lift r _ w hr)

variable [ChowBM k] [Biv (Space k)] [Orientation k] [ChowModelAPI k]

omit [Biv (Space k)] [Orientation k] in
lemma proj_prop [Good X] : BProper (proj p X) :=
  (bequiv_of_model (PerfectEquiv.proj p X)).proper

omit [Biv (Space k)] [Orientation k] in
lemma perf_prop [BMLaws (Space k)] [ProperCancel (Space k)] [Good D] [Good X] {i : D ⟶ X} (hi : BProper i) : BProper (i.perfection p) := by
  refine BProper.of_comp ?_ (proj_prop p).rep
  rw [i.perfection_proj p]
  exact (proj_prop p).comp hi

variable [FlatCyclesAPI k]

lemma push_proj [Good D] [Good X] {i : D ⟶ X} (hi : BProper i) :
    Cy.push (proj p X) (Cy.push (i.perfection p) (Cy.fundPerf p D)) =
      Cy.push i (Cy.fund D) := by
  rw [← Cy.push_comp (perf_prop p hi) (proj_prop p), i.perfection_proj p,
    Cy.push_comp (proj_prop p) hi, Cy.push_fundPerf]

lemma perf_push [Good D] [Good X] {i : D ⟶ X} (hi : BProper i)
    (e : Cy.push i (Cy.fund D) = Cy.fund X) :
    Cy.push (i.perfection p) (Cy.fundPerf p D) = Cy.fundPerf p X :=
  (Cy.push_proj_bijective p).1 (by rw [push_proj p hi, Cy.push_fundPerf, e])

variable [QPFlatAPI k]

lemma perf_cuts [FlatAPI k] [TotalChowAPI k] {K : Line X} {s : K.sheaf.Sec}
    {i : D ⟶ X} {n : ℕ} (hx : Body X (n+1)) (hd : Body D n)
    (c : Cuts s i) (e : Cy.eCut s (Cy.fund X) = Cy.push i (Cy.fund D)) :
    Cy.eCut (s.pull (proj p X)) (Cy.fundPerf p X) =
      Cy.push (i.perfection p) (Cy.fundPerf p D) := by
  have := hx.good
  have := hd.good
  apply (Cy.push_proj_bijective p).1
  rw [push_proj p c.closed.bproper, ← Cy.eCut_push_of (proj_prop p) K.isLine s
    (hx.perfFull p).graded isClosed_univ Cy.supported_univ, Cy.push_fundPerf, e]
  rw [Set.univ_inter, c.range, Nat.cast_add, add_sub_cancel_right]
  exact hd.bound _

variable [ChartedAPI k] [StampAPI] [AmpleAPI] [Grass.API] [ProjB.CellAPI]

lemma Stem.Clean.bright [FlatAPI k] [TotalChowAPI k] {u : Stem X ι} {d}
    (h : u.Clean d) (hf : u.Fresh d) : u.Bright p := by
  have w : d - 1 + 1 = d := Nat.sub_add_cancel h.pos
  have := h.finite
  have := h.body_S.good
  have := h.body_X.good
  refine ⟨Stem.blowup p u (perfection.hom_ext p) _ (u.s.perfection_proj p)
    (hf.base.qp.perfection p).charted (hf.strict.qp.perfection p).charted ?_,
    perf_push p h.proper hf.push_s,
    perf_cuts p (w.symm ▸ h.body_S) h.body_D u.cuts_s hf.cut_ds,
    perf_cuts p (w.symm ▸ h.body_Q) h.body_D u.cuts_q hf.cut_dq⟩
  rw [u.s.perfection_proj p, QIdeal.pull_comp, ← u.ideal_stamp, QIdeal.good_pull]
  exact h.stamp_dense.preimage (PerfectEquiv.proj p _).isHomeomorph.isOpenMap

end OAI.NumberTheory.Langlands.AG.Wing
