module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.CrossingTest.TablesTransfer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Parallel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.AgentUpper

/-!
# Applications of single-crossing transfer: parallel separation and motion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

open Player CrossingTest

lemma Gap.dist_self {H : Type} (g : Gap H) (a : H × ℝ) : g.dist a a = 0 := by
  simp [dist,self]

namespace Player

open Combinatorics.Langlands

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {S L K : Label I}
variable {ε z : ℝ} {P : Player w L}

private lemma hit_of_plus {x : Offer C H (S ×ₗ L)} (hs : Slack w.t S ε) (hx : P.permits x)
    (h : Plus w x.sum (0,0) z) : P.Hit ε z := by
  obtain ⟨U,V,m,r,a,b,c,win⟩ := h
  let g : Gate S L := ⟨⟨U,V,r⟩,fun i s _ => m i s⟩
  rw [← Offer.sum_pair, Offer.win_sum_iff] at win
  exact ⟨_,hs,_,hx.mul (agent_permits (g := g) ⟨a,b,c⟩ (fun _ _ _ _ _ => rfl)),win⟩

theorem par_hi (two : Crossing.TwoOrders.{0,0}) {Q : Player w K}
    (h : (P.par Q).Hit ε z) : ∃ u v, z = u+v ∧ P.Hit ε u ∧ Q.Hit ε v := by
  obtain ⟨_,hs,_,h,win⟩ := hit_par_iff.mp h
  obtain ⟨_,_,hx,hy,rfl⟩ := permits_par.mp h
  rw [← Offer.win_sum_iff, Offer.par_sum] at win
  obtain ⟨_,_,e,a,b⟩ := transfer two ((P*_).legal hx).sum (Q.legal hy).sum (0,0) (0,0) hs win
  rw [Gap.dist_self, mul_zero, sub_zero] at e
  exact ⟨_,_,e.symm,(hit_of_plus hs hx a).unpad,hit_of_plus hs hy b⟩

private lemma neg_of_plus {g : Gate S L} {x} (hs : Slack w.t S ε) (hg : g.Valid w.t)
    (h : Plus w (g.offer C x) x z) : z < 0 := by
  obtain ⟨U,V,m,r,a,b,c,win⟩ := h
  let g' : Gate S L := ⟨⟨U,V,r⟩,fun i s l => m i (s,l)⟩
  exact agent_click_neg <| (agent_mul w x (⊥ : Info L) ⊥).click
    ⟨_,hs,_,(agent_permits hg fun _ _ _ _ => congrArg _).mul
      (agent_permits (g := g') ⟨a,b,c⟩ fun _ _ _ _ => congrArg _),win⟩

theorem move_click (two : Crossing.TwoOrders.{0,0}) {x} (y) {p : Info L} {h}
    (hp : Small w.t p.quotient h) (a : (P * agent w x p).Click ε z) :
    (P * agent w y p).Click ε (z-(ε+h)*w.g.dist x y) := by
  obtain ⟨S,hs,_,⟨d,_,hd,⟨g,hg,reads,rfl⟩,rfl⟩,win⟩ := a
  have reads' : g.Reads ((⊥ : Info p.quotient).pull p.read) :=
    fun i s _ _ e => reads i s (p.read_eq.mp e)
  obtain ⟨k,_,rfl⟩ := Gate.of_reads_pull p.read reads'
  have hk : k.Valid w.t := hg
  let f : (S ×ₗ L).Arr (S ×ₗ p.quotient) := fun i l => (l.1,p.read i l.2)
  have A := (P.legal hd).grouped f
  have B := hk.legal w.k x
  have w₁ := (d.win_grouped_pair f (k.offer C x)).mpr win
  obtain ⟨u,v,e,ng,U,V,m,r,a,b,c,hv⟩ := transfer two B A x y (hs.by_small hp)
    ((Offer.twin_comm A B).win (A.pair B) (B.pair A) w₁)
  have n := neg_of_plus hs hk ng
  let g' : Gate S L := ⟨⟨U,V,r⟩,fun i s l => m i (s,p.read i l)⟩
  have read : g'.Reads p := fun i s _ _ r =>
    congrArg (fun l => m i (s,l)) (p.read_eq.mpr r)
  rw [Offer.win_grouped_pair] at hv
  rw [← e]
  refine Click.mono ?_ le_rfl (add_le_of_nonpos_left n.le)
  exact ⟨_,hs,_,hd.mul (agent_permits ⟨a,b,c⟩ read),hv⟩

end Player

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
