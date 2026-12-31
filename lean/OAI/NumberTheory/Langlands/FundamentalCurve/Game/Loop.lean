module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Port
public import OAI.NumberTheory.Langlands.Rules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.CurveRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.GraphRules
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Stencil

/-!
# Graph stamp at the port from chart rules
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open HeckeLFunctions Align Sites Context CompactlySupported
variable {G : Ground} {k : Type} [Field k] {g : Game G k}
variable {A : Arena G} {σ : Scores A g.R}
variable {w : Bay G}

open _root_.CategoryTheory
variable [ContinuousConstSMul G.Z G.Pt]
variable (c : g.CurveRules σ) (r : g.OrderRules σ)
include c

lemma graph_ord (b : Pattern G.Z) :
    ((g.powerMarking false σ true w.perm (.graph PairIdx.two)).ord b).on (g.raft w)
      = g.graphIdeal ⊥ b := by
  have idd : pair (coord w.perm.ctx (0 : Fin 2)) (coord w.perm.ctx (1 : Fin 2)) =
      𝟙 w.perm.ctx := pair_coord _ ⊥
  change (((g.plane false true).ord b).restrict
    ((g.curve false).sub true (pair (coord w.perm.ctx _) (coord w.perm.ctx _)))).on _ = _
  erw [idd,Frame.sub_id]
  exact c.plane_board false true b

include r

public lemma stamp_loop [g.GraphRules] {x} {a b p q : w.Disc}
    (h : g.Gate a.face b.face (p := ⊥) x)
    (e : p.Inside a) (e' : b.Inside q) :
    Stamp (g.manifest σ w) (g.raft w) w.support x (w.graph p) (w.graph q) := by
  have pq : p.Inside q := (e.trans h.outer).trans e'
  refine stamp_piece (r.powerFracs false true w.perm) w.support (.graph PairIdx.two)
    (w.ink p) (w.ink q) (stamp_marks (s := p.face.foot) (t := q.face.foot) (p := p.cc) (q := q.cc) (r.powerFracs ..)
      p.supp.le p.nn ?_ q.supp.le q.nn ?_ pq.sub) q.fits
  · rw [p.bulge, graph_ord c]
    exact g.mem_graphIdeal (h.tests.soft e)
  · rw [q.bulge, graph_ord c]
    exact fun _ hy => h.dvd (g.graphIdeal_anti _ e'.2.le hy)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
