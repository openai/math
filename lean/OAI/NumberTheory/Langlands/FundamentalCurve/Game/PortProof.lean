module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Loop
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.OperatorRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryOrders
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Cadence
import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Stencil
import OAI.NumberTheory.Langlands.FundamentalCurve.Game.BoardSub
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Unary stamp using charts
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open HeckeLFunctions Align Sites Context CompactlySupported
variable {G : Ground} {k : Type} [Field k] {g : Game G k}
variable {A : Arena G} {σ : Scores A g.R}
variable {w : Bay G}

variable [ContinuousConstSMul G.Z G.Pt]
variable [σ.Play g.model]
variable (c : g.CurveRules σ) (r : g.OrderRules σ) (o : g.OperatorRules σ)
variable (l : (g.stage (free G.Z 1)).Localizes 1 σ)

include c o l

local notation "M" => g.powerMarking false σ true w.perm

lemma bracket (i : Fin 2) {p q : C_c(G.Pt, ℝ)} (h : Gap w.C p q) (hp : 0 ≤ p) :
    ∃ x : g.Chart w.perm.ctx, g.Cadence σ i x p q ∧
    x ∈ (((M (.unary i)).ord (.bulge w.C p)).on (g.raft w)) ∧
    ∀ y ∈ (((M (.unary i)).ord (.bulge w.C q)).on (g.raft w)), x ∣ y := by
  let v := g.plan (coord w.perm.ctx i).toOne
  have e (f) :
      (((M (.unary i)).ord f).on (g.raft w)) =
        ((g.stage (free G.Z 1)).unaryIdeal 1 σ f).map (g.map v) := by
    rw [← c.line_board false true]
    exact g.restrict_sub_on _ v
  rw [e,e]
  obtain ⟨_,a,b⟩ := h.middle
  obtain ⟨x,hx⟩ := l.gate (a.envelope hp).cutoff (b.envelope (hp.trans a.le))
  refine ⟨g.map v x,?_,Ideal.mem_map_of_mem _ (Shadow.Stage.pass_mem (hx.pass (a.envelope hp))), ?_⟩
  · obtain ⟨u,eu,d,k⟩ := hx.2
    refine cadence o eu ?_ v
    have s : σ.Strict u.val := eu ▸ l.strict x
    refine ⟨⟨s.rat,?_,fun j _ => s.ok j⟩, ⟨(σ.unit u).rat s.rat,?_,k⟩⟩
    · intro j
      rw [← eu]
      refine le_trans ?_ (hx.1 j)
      exact EReal.coe_le_coe_iff.mpr ((a.le j).trans (le_max_left ..))
    · intro j
      simpa only [Pi.neg_apply,EReal.coe_neg,
        Pattern.bulge_of_nonneg _ (hp.trans h.le)] using d j
  · have le : ((g.stage _).unaryIdeal 1 σ (.bulge w.C q)).map (g.map v) ≤
        Ideal.span {g.map v x} :=
      Ideal.map_le_iff_le_comap.mpr (fun _ hy =>
        Ideal.mem_span_singleton.mpr (map_dvd (g.map v) (l.dvd_of_mem hx hy)))
    exact fun _ hy => Ideal.mem_span_singleton.mp (le hy)

include r

public theorem port [g.GraphRules] : g.Port σ w where
  law := (r.powerOK false true w.perm).law
  loop := stamp_loop c r
  leg {x} i u he {p q m n} a b d hp hu := by
    have cad : g.Cadence σ i x m n := ⟨_,hu,he⟩
    have hn := hp.trans (a.trans b).le
    obtain ⟨_,lo,height,_⟩ := bracket c o l i a hp
    obtain ⟨_,hi,_,inv⟩ := bracket c o l i d hn
    refine stamp_piece (r.powerFracs _ _ w.perm) w.support (.unary i)
      ⟨p,Set.subset_univ _⟩ ⟨q,Set.subset_univ _⟩
      (stamp_marks (p := p) (q := q) (r.powerFracs ..) a.left hp ?_ d.right (hn.trans d.le) ?_ le_rfl)
      (show w.C ≤ w.C from le_rfl)
    · obtain ⟨_,e⟩ := Cadence.dvd o lo cad le_rfl
      exact e.symm ▸ Ideal.mul_mem_right _ _ height
    · exact fun _ hy => (Cadence.dvd o cad hi le_rfl).trans (inv _ hy)

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
