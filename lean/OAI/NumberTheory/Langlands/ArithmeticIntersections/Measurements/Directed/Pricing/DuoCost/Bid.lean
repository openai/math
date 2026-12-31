module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Job
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Agent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Coherence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Absorb
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Tickets

/-!
# Two-port cost bids

Work at times 0 and d. A job hit amounts to two palm strategies indexed
by a shared small label. Poker at (0,0) can be absorbed on the left.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace DuoCost

open scoped NNReal

variable {I : Type} {C : Ac.{0}} [Tensor C]
variable (t : Timer I) {A B : C} {H : Type}

abbrev shot (f : Mor A B) : Arr (port t A) (port t B) :=
  fun i => (phase t i).map fun _ => f

abbrev shots (L : Label I) (f : Mor A B) : Payload L (port t A) (port t B) :=
  fun i _ => shot t f i

abbrev single (f : Mor A B) : Unit → Mor A B := fun _ => f

lemma shots_load (c e d) (f : Mor A B) :
    shots t _ f = load t (.leaf A 0 c) (.leaf B d e) (single f) := by
  funext i l
  change shot t f i = aid _ ≫ₐ shot t f i ≫ₐ aid _
  rw [Mor.seq_aid,Mor.aid_seq]

lemma shots_temp (k : Kit C) (L : Label I) (f : Mor A B) :
    (shots t L f).Temp t k := by
  obtain ⟨a,b⟩ := budget_load t (.leaf A 0 0) (.leaf B 0 0) (single f) k
  rw [← shots_load] at b
  exact ⟨a,.of_forall fun i _ => b i (fun _ => ())⟩

variable {t} {k : Kit C}

abbrev Sender (t : Timer I) (L : Label I) (A : C) := Palm .send L (port t A)
abbrev Taker (t : Timer I) (L : Label I) (A : C) := Palm .take L (port t A)

variable (c e : ℝ≥0) (d : ℝ) (f : Mor A B) {L : Label I}

abbrev bid (p : Sender t L A) (q : Taker t L B) : Offer C H L :=
  Probe.attach (shots t L f) (p.place 0 c) (q.place d e)

lemma legal {p : Sender t L A} {q : Taker t L B} (a : p.Valid t k) (b : q.Valid t k) :
    (bid c e d f p q (H := H)).Legal t k :=
  Probe.legal_attach (shots_temp ..) (a.legal ..) (b.legal ..)

lemma parcel_bid (p : Sender t L A) (q : Taker t L B) :
    parcel t (.leaf A 0 c) (.leaf B d e) (single f)
      (p.place 0 c (H := H)) (q.place d e) =
      (bid c e d f p q).pull fun _ => Prod.fst := by
  unfold parcel
  rw [← shots_load]

variable [QLinear C] [Zero H] (w : World I C H)

abbrev booth :=
  job w (.leaf A 0 c) (.leaf B d e) (single f)

def Buy (ε z : ℝ) :=
  ∃ L, Slack w.t L ε ∧ ∃ (p : Sender w.t L A) (q : Taker w.t L B),
    p.Valid w.t w.k ∧ q.Valid w.t w.k ∧ (bid c e d f p q).Win w z

variable {c e d f w} {ε z : ℝ}

lemma Buy.hit (h : Buy c e d f w ε z) : (booth c e d f w).Hit ε z := by
  obtain ⟨S,s,p,q,a,b,h⟩ := h
  apply Player.Click.hit
  unfold booth
  refine ⟨S,s,_,parcel_permits (w := w) (P := .leaf A 0 c) (Q := .leaf B d e) (single f)
    (Panel.leaf A 0 c a) (Panel.leaf B d e b),?_⟩
  rw [parcel_bid]
  let proj (i) : (S ×ₗ words w.t Unit) i ≃ S i :=
    ⟨Prod.fst, fun x => (x,fun _ => ()), fun _ => rfl, fun _ => rfl⟩
  exact (Offer.win_equiv _ proj).mpr h

private lemma buy_absorb {S : Label I} (s : Slack w.t (S ×ₗ L) ε)
    {g : Gate S L} (v : g.Valid w.t)
    {p : Sender w.t (S ×ₗ L) A} {q : Taker w.t (S ×ₗ L) B}
    (a : p.Valid w.t w.k) (b : q.Valid w.t w.k)
    (h : ((g.offer C (0,0)).pair (bid c e d f p q)).Win w z) :
    Buy c e d f w ε z := by
  obtain ⟨p',a',r⟩ := a.absorb (w := w) v 0 c
  have ok := v.legal w.k ((0,0) : H × ℝ)
  have twin : ((g.offer C (0,0)).pair (bid c e d f p q)).Twin w (bid c e d f p' q) :=
    (Probe.attach_prepend_left _ (a.legal ..) (b.legal ..) ok).trans
      (Probe.Same.attach r (b.legal .. |>.same) _)
  exact ⟨_,s,p',q,a',b,twin.win (ok.pair (legal c e d f a b))
    (legal c e d f a' b) h⟩

lemma buy_of_hit (h : (booth c e d f w).Hit ε z) : Buy c e d f w ε z := by
  obtain ⟨S,s,_,⟨_,_,⟨g,v,_,rfl⟩,⟨x,y,bx,by',rfl⟩,rfl⟩,win⟩ :=
    (Player.Sim.comm ..).click h
  obtain ⟨p,a,rfl⟩ := bx.as_leaf
  obtain ⟨q,b,rfl⟩ := by'.as_leaf
  rw [parcel_bid] at win
  let r : (S ×ₗ words w.t Unit).Arr S := fun _ => Prod.fst
  refine buy_absorb ?_ v (a.pull r) (b.pull r) win
  simpa using s.by_small (small_words w.t Unit)

end DuoCost

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
