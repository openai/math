module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.TablesAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Scatter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Offer.Gather
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tickets

/-!
# Separating a stacked agent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Overt

variable {I : Type} {C : Ac.{0}} [Tensor C] [QLinear C] {H : Type} [Zero H]
variable {w : World I C H} {L S : Label I} {p q : Info L}

abbrev query (S : Label I) (p : Info L) := S ×ₗ p.quotient

abbrev ask (S : Label I) (p q : Info L) : (S ×ₗ L).Arr (query S p ×ₗ query S q) :=
  fun i l => ((l.1,p.read i l.2),(l.1,q.read i l.2))

omit [Zero H] in
lemma descend {t} (u : Stack S L) (hu : u.Valid t p q) (h : H) (a b) :
    ∃ d : Tape (query S p) (query S q),
      d.Valid t ∧ u.offer C h a b = (d.offer C h a b).pull (ask S p q) := by
  choose A hA using fun i s => Gate.descend (p.read i) (u.mA i s)
    (fun _ _ e => hu.readA i s (p.read_eq.mp e))
  choose B hB using fun i s => Gate.descend (q.read i) (u.mB i s)
    (fun _ _ e => hu.readB i s (q.read_eq.mp e))
  refine ⟨⟨u.src,u.mid,u.tgt,u.rateA,u.rateB,fun i l => A i l.1 l.2,
    fun i l => B i l.1 l.2⟩, ⟨hu.gateA,hu.gateB⟩,
    congrArg (Offer.mk _) (funext fun i => funext fun l => ?_)⟩
  exact congrArg ((u.src.box i).mat C _) (congrArg₂ (·*·)
    (hB i l.1 l.2).symm (hA i l.1 l.2).symm)

private abbrev untuck (S T L : Type) : ((S × T) × L) ≃ ((S × L) × T) where
  toFun x := ((x.1.1,x.2),x.1.2)
  invFun x := ((x.1.1,x.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {h : H} {a b z ε : ℝ} {P : Player w L}

private lemma exploit {x : Offer C H (S ×ₗ L)} (hx : P.permits x) (hs : Slack w.t S ε)
    {U V} {m : Stroke (query S p) (query S q) U V} {ρ} (hm : m.Valid w.t ρ)
    (win : ((x.grouped (ask S p q)).pair (m.offer C h a b)).Win w z) :
    (P * (agent w (h,a) p * agent w (h,b) q)).Click (ε+ρ) z := by
  let y := (m.openOffer C h a b).pull (K := (S ×ₗ L) ×ₗ m.S) fun i l =>
    (ask S p q i l.1,l.2)
  rw [Offer.win_grouped_pair] at win
  change (x.pair y.sum).Win w z at win
  rw [← Offer.pair_sum, Offer.win_sum_iff] at win
  let A : Gate (S ×ₗ m.S) L :=
    ⟨m.left.toFlow,fun i s l => m.A i s.2 (s.1,p.read i l)⟩
  let B : Gate (S ×ₗ m.S) L :=
    ⟨m.right.toFlow,fun i s l => m.B i s.2 (s.1,q.read i l)⟩
  have readA : A.Reads p := fun i s _ _ e =>
    congrArg (fun k => m.A i s.2 (s.1,k)) (p.read_eq.mpr e)
  have readB : B.Reads q := fun i s _ _ e =>
    congrArg (fun k => m.B i s.2 (s.1,k)) (q.read_eq.mpr e)
  exact ⟨_,hs.by_small hm.small,_,
    (P.adapt hx (T := S ×ₗ m.S) (fun _ => Prod.fst)).mul
      ((agent_permits (g := A) hm.left readA).mul (agent_permits (g := B) hm.right readB)),
    (Offer.win_equiv (K := (S ×ₗ m.S) ×ₗ L) _ (fun _ => untuck ..)).mpr win⟩

private lemma room {z' δ} (hz : z < z') (he : δ < ε) (d : ℝ) :
    ∃ ρ > 0, δ + ρ ≤ ε ∧ z ≤ z'-d*ρ := by
  have h : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have k : Tendsto (fun x => z'-d*x) (𝓝[>] (0:ℝ)) (𝓝 z') := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds (x := z') |>.sub (h.const_mul d)
  obtain ⟨ρ,hr,hp,hq⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x from self_mem_nhdsWithin).and
    ((h.eventually (gt_mem_nhds (sub_pos.mpr he))).and (k.eventually (lt_mem_nhds hz)))).exists
  exact ⟨ρ,hr,(lt_sub_iff_add_lt'.mp hp).le,le_of_lt hq⟩

theorem unstack (plans : HasPlans w.t w.k) (ml : Modest w.t L) (ab : a ≤ b)
    (c : (P * stacked w h a b p q).Click ε z) :
    (P * (agent w (h,a) p * agent w (h,b) q)).Click ε z := by
  obtain ⟨v,hv,S,s,_,⟨x,_,hx,⟨u,hu,rfl⟩,rfl⟩,win⟩ := c.higher
  obtain ⟨d,hd,e⟩ := descend (C := C) u hu h a b
  obtain ⟨δ,hδ,s⟩ := s.shrink
  obtain ⟨ρ,hr,cost,price⟩ := room hv hδ (b-a)
  have small (p : Info L) : Modest w.t (query S p) :=
    s.small.modest.prod (p.modest ml)
  rw [e, ← Offer.win_grouped_pair] at win
  obtain ⟨_,_,_,hm,g⟩ := scatter plans (small p) (small q) ab hr
    ((P.legal hx).grouped _) hd win
  exact (exploit hx s hm g).mono cost price

end Overt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
