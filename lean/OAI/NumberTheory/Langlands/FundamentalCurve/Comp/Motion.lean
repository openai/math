module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Comp.Reed
public import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.PrimeBasic

/-! Depth estimates for smaller boxes and some arrow conveniences. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open ArithmeticIntersections Arith
open scoped Ac
variable {B : Base} {L : ℝ}

variable (I : Box L) (p : Nat.Primes)

lemma quiet (u) : 0 ≤ I.lowerDepth p u :=
  mul_nonneg (le_max_right ..) I.band.lower_pos.le

lemma muffled {u} (n : 0 ≤ u) : 0 ≤ I.upperDepth p u :=
  mul_nonneg (add_nonneg n (mul_nonneg I.pos.le (logPrime_pos _).le)) I.band.upper_pos.le

variable {I} {K : Box L}

lemma lower_depth (l : K ≤ I) (u) : I.lowerDepth p u ≤ K.lowerDepth p u := by
  have i := I.band.lower_pos
  have a := l.2
  have b : I.band.lower ≤ K.band.lower := Real.exp_monotone l.1.1
  have c := logPrime_pos p
  unfold Box.lowerDepth
  gcongr

lemma upper_depth (l : K ≤ I) {u} (n : 0 ≤ u) : K.upperDepth p u ≤ I.upperDepth p u := by
  have i := K.band.upper_pos
  have z := I.pos
  have a := l.2
  have b : K.band.upper ≤ I.band.upper := Real.exp_monotone l.1.2
  have c := logPrime_pos p
  unfold Box.upperDepth
  gcongr

variable {C : Ac} [Abel C] {X Y : C}

def pinch (S : Sb X) (T : Sb Y) (f : Mor X Y) : Mor S.obj T.obj :=
  open Classical in if h : f.Sends S T then h.restrict else 0


variable {S : Sb X} {T : Sb Y} {f : Mor X Y}

lemma pinch_incl (h : f.Sends S T) :
    pinch S T f ≫ₐ T.incl = S.incl ≫ₐ f := by
  simp [pinch,h]

lemma pinch_inv (h : f.Sends S T) {g} (k : Mor.Sends g T S) (a : f ≫ₐ g = aid _) :
    pinch S T f ≫ₐ pinch T S g = aid _ :=
  S.incl_monic.cancel.mp (by
    rw [Mor.seq_assoc,pinch_incl k,←Mor.seq_assoc,pinch_incl h,
      Mor.seq_assoc,a,Mor.seq_aid,Mor.aid_seq])

variable {R : Arith}

def enact (A B : R.Bundle) (f : Mor A.gen B.gen) : Mor A.obj B.obj :=
  open Classical in if h : A.Integral B f then h.lift else 0

lemma enacted {A B : R.Bundle} {f} (h : A.Integral B f) :
    A.map B (enact A B f) = f := by simp [enact,h]

lemma Damped.travels {A T : B.R.Bundle} {f p lo hi} (d : Damped A T f p lo hi)
    (l : 0 ≤ lo) : A.Integral T f :=
  Bundle.budget_zero.mp (d.down.mono (by
    rw [Place.twist_neg,neg_nonpos]
    exact Place.twist_nonneg _ l))

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
