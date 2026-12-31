module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Station
public import OAI.NumberTheory.Langlands.LMS.Tits
public import OAI.NumberTheory.Langlands.LMS.Shadow
public import OAI.NumberTheory.Langlands.LMS.DeterminationAPI
public import OAI.NumberTheory.Langlands.LMS.JAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Lens
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.Budget
import OAI.NumberTheory.Langlands.LMS.PullSect
import OAI.NumberTheory.Langlands.LMS.PullMore

/-!
# Station satisfies budget and browser conditions

For browsing, pull target sections, evaluate good representatives, and
use shadow lemma to obtain sample convergence filter. Tail tightness of
linked families therefore also transfers to give good representatives.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]
open Raw
variable {P : Raw I C} {L : LabelCat C P.stack} [L.Law] {i : I}
variable {R : Printer P L}

variable (S : Station P L)

namespace Station

theorem screen [TitsTheory.{0}] [HaveTitsDisintegration.{0,0}] (i : I) :
    Nonempty (Screen S i) := by
  let t (e) := (TitsTheory.exists_tits ((S.D i).site e)).some
  obtain ⟨d⟩ := exists_tits_disintegration (S.D i).d (S.tits i) t
  exact ⟨{
    tits := t
    d := d.toDisintegration
    ray := fun x r _ => (d.rel_iff ..).mp (d.rel_rep x) r
  }⟩

variable {D : Ac.{0}} [Tensor D] [Rows D] {F : RowFun L.cat D}
  {B : LMS D} {Ω : Type} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

def lens
    {fb : Ω → LMS D}
    (b : (B.pull F).Sections μ (fun e => (fb e).pull F))
    (r : (S.T i).Rel (B.pull F)) (hc : r.AllClosed)
    (e : Ω) (h : EvalShadow (S.D i).d b r e) :
    Lens S i F (fb e) where
  has x u := ∃ y, r.has x y ∧ b.Good y ∧ b.rep y e = u
  zero A := ⟨_, r.zero A, b.good_zero A, b.rep_zero_exact A e⟩
  act := by
    rintro _ _ _ _ ⟨_, hx, hy, rfl⟩ a
    exact ⟨_, r.act hx a, hy.act a, hy.rep_act a e⟩
  shift := by
    rintro _ _ _ ⟨_, hx, hy, rfl⟩ t
    exact ⟨_, r.shift hx t, hy.shift t, hy.rep_shift t e⟩
  sum := by
    rintro _ _ _ _ _ _ ⟨_, hx, hy, rfl⟩ ⟨_, hx', hy', rfl⟩ a
    exact ⟨_, r.sum hx hx' a, hy.sum hy' a, hy.rep_sum hy' a e⟩
  mul := by
    rintro _ _ _ _ _ _ ⟨_, hx, hy, rfl⟩ ⟨_, hx', hy', rfl⟩
    exact ⟨_, r.mul hx hx', hy.mul hy', hy.rep_mul hy' e⟩
  meet := by
    rintro _ _ _ _ _ ⟨_, hx, hy, rfl⟩ ⟨_, hx', hy', rfl⟩
    exact ⟨_, hc.inf hx hx', hy.inf hy', hy.rep_inf hy' e⟩
  base := h.filter
  le := h.le_ae
  dist_sample := by
    rintro _ _ _ _ _ ⟨_, hx, hy, rfl⟩ ⟨_, hx', hy', rfl⟩
    exact h.tendsto_dist hx hx' hy hy'
  gap_sample := by
    rintro _ _ _ _ _ ⟨_, hx, hy, rfl⟩ ⟨_, hx', hy', rfl⟩
    exact h.tendsto_gap hx hx' hy hy'

theorem browser [RelTheory.{0}] [HaveShadows.{0,0,0}]
    (loc : (S.T i).Rel (B.pull F)) (hi : loc.Isometric) [μ.IsOpenPosMeasure]
    {fb : Ω → LMS D} (hp : ∀ e, (fb e).Pure)
    (sec : B.Sections μ fb) (hb : sec.AllBounded) (e : Ω) :
    Nonempty (S.world.Browser i loc sec e) := by
  obtain ⟨r, le, hr, hc⟩ := RelTheory.extend loc hi
  let b := sec.restrictRows F
  obtain ⟨h⟩ := exists_evalShadow (S.D i).d b hr e
  refine ⟨Lens.browser loc sec e (S.lens b r hc e h) ?_⟩
  intro a A ha x z y hx hy
  have g := h.good (hb.restrictRows F) (le hy) ((S.D i).tail hx)
  exact ⟨g, y, le hy, g, rfl⟩

public theorem good [Fintype I] [Nonempty I] [TitsTheory.{0}] [JTheory.{0}]
    [HaveTitsDisintegration.{0,0}] [RelTheory.{0}] [HaveShadows.{0,0,0}] :
    S.world.Good where
  budget := S.budget S.screen
  browser := by
    intro i D _ _ F B loc hi Ω _ _ _ _ μ _ _ fb hp sec hb e
    exact S.browser loc hi hp sec hb e

end Station

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node
