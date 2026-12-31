module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.Overt.Stroke

/-!
# Tape: old stack in grouped form
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

namespace Overt

variable {I : Type}

structure Tape (J K : Label I) where
  src : Block I
  mid : Block I
  tgt : Block I
  rateA : ℝ
  rateB : ℝ
  A (i : I) : J i → Matrix (mid.box i).Ix (src.box i).Ix ℚ
  B (i : I) : K i → Matrix (tgt.box i).Ix (mid.box i).Ix ℚ

variable {J K : Label I} {U V : Duo I}
variable (C : Ac.{0}) [Tensor C] [QLinear C] {H : Type} (h : H) (a b : ℝ)

namespace Tape

variable (d : Tape J K)

abbrev left : Flow I := ⟨d.src,d.mid,d.rateA⟩
abbrev right : Flow I := ⟨d.mid,d.tgt,d.rateB⟩

structure Valid (t : Timer I) (d : Tape J K) : Prop where
  left : d.left.Valid t
  right : d.right.Valid t

abbrev bill := a*d.rateA + b*d.rateB

abbrev offer : Offer C H (J ×ₗ K) where
  src := d.src.rack h
  tgt := d.tgt.rack h
  rate := d.rateA + d.rateB
  bill := d.bill a b
  run i l := (d.src.box i).mat C (d.tgt.box i) (d.B i l.2 * d.A i l.1)

lemma Valid.legal {t d} (hd : Valid t (J := J) (K := K) d) (k : Kit C) :
    (d.offer C h a b).Legal t k :=
  Offer.legal_free ⟨hd.left.src,hd.right.tgt,hd.left.rate.trans hd.right.rate⟩
    (.of_forall fun _ _ => k.free_mat ..)

end Tape

namespace Stroke

variable (p : Stroke J K U V)

abbrev bill := a*p.rateA + b*p.rateB

abbrev openOffer : Offer C H ((J ×ₗ K) ×ₗ p.S) :=
  ((p.left.offer C (h,a)).pull (K := (J ×ₗ K) ×ₗ p.S) (fun _ l => (l.2,l.1.1))).pair
    ((p.right.offer C (h,b)).pull fun _ l => (l.2,l.1.2))

abbrev offer := (p.openOffer C h a b).sum

variable {p} {t : Timer I} {ε : ℝ}

lemma Valid.legal (hp : p.Valid t ε) (k : Kit C) :
    (p.offer C h a b).Legal t k :=
  ((hp.left.legal k _).pull _ |>.pair ((hp.right.legal k _).pull _)).sum

omit [Tensor C] [QLinear C] in
lemma Valid.cancel {q : Stroke J K V U} (hp : p.Valid t ε) (hq : q.Valid t ε) :
    p.bill a b + q.bill a b = 0 := by
  have x : q.rateA = -p.rateA := hq.left.rate.unique hp.left.rate.symm
  have y : q.rateB = -p.rateB := hq.right.rate.unique hp.right.rate.symm
  unfold bill
  rw [x,y]; ring

end Stroke

/-- The y-step total offer. -/
abbrev together (d : Tape J K) (p : Stroke J K U V) :=
  (p.offer C h a b).pair (d.offer C h a b)

lemma legal {d : Tape J K} {p : Stroke J K U V} {t ε} (hd : d.Valid t)
    (hp : p.Valid t ε) (k : Kit C) :
    (together C h a b d p).Legal t k :=
  (hp.legal C h a b k).pair (hd.legal C h a b k)

end Overt

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing
