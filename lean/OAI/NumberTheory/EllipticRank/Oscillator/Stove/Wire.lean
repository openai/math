module
public import OAI.NumberTheory.EllipticRank.Oscillator.Stove.Tree
public import OAI.NumberTheory.RankCircuits.NSA.RSum

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Stove
open Arena.Pt

variable {A : Arena topS} {V : A.Obj} {I : Obj.{0}}

def pairBill (x : Peg I → V.Pt) (p : Peg I) :=
  (x p).d (x (west p)) ^ 2 + (x p).d (x (east p)) ^ 2

open Classical in
def wireBill (x : Peg I → V.Pt) (w : Wire I) :=
  let p := ifst w
  let q := isnd w
  if p = q ∧ hot p then gauge (spot p) * pairBill x p
  else (x p).d (x q) ^ 2

theorem wire_diag (x : Peg I → V.Pt) {p} (h : hot p) :
    wireBill x (ipair p p) = gauge (spot p) * pairBill x p := by simp [wireBill,h]

theorem wire_nonneg (x : Peg I → V.Pt) (w : Wire I) : 0 ≤ wireBill x w := by
  unfold wireBill pairBill; dsimp only; split
  · exact mul_nonneg (gauge_nonneg _) (by positivity)
  · positivity

@[legal] theorem legal_wireBill : Legal (wireBill (V:=V) (I:=I)) := by
  unfold wireBill pairBill; legal

variable [Compact I]

/-- Graph energy: strong weights parent–children
packed on the diagonal; also complete graph. -/
def bill (x : Peg I → V.Pt) := topS.sum (wireBill x)

@[legal] theorem legal_bill : Legal (bill (V:=V) (I:=I)) := by unfold bill; legal

theorem bill_nonneg {x : Peg I → V.Pt} (lx : Legal x) : 0 ≤ bill x :=
  Scale.sum_nonneg (by legal) (wire_nonneg x)

variable {x y : Peg I → V.Pt}

theorem bill_cap (lx : Legal x)
    (h : ∀ p q, (x p).d (x q) ≤ cQ 940) :
    bill x ≤ cQ 960 := by
  have e (p q) : (x p).d (x q) ^ 2 ≤ cQ 941 := by rtrop [h p q,d_nonneg (x p) (x q)]
  have w (u) : wireBill x u ≤ cQ 955 := by
    unfold wireBill pairBill; dsimp only; split
    · exact (mul_le_mul (gauge_bounds _).2 (add_le_add (e _ _) (e _ _))
        (by positivity) (by rtrop)).trans (by rtrop)
    · exact (e ..).trans (by rtrop)
  refine le_trans (Scale.sum_mono (by legal) (g:=fun _ => cQ 955) (by legal) w) ?_
  rw [Scale.sum_const]
  exact (mul_le_mul_of_nonneg_right (wire_bound I) (by rtrop)).trans (by rtrop)

omit [Compact I] in
theorem wire_mono (h : ∀ p q, (y p).d (y q) ≤ (x p).d (x q))
    (u) : wireBill y u ≤ wireBill x u := by
  have e (p q) := pow_le_pow_left₀ (d_nonneg ..) (h p q) 2
  unfold wireBill pairBill; dsimp only; split
  · exact mul_le_mul_of_nonneg_left (add_le_add (e ..) (e ..)) (gauge_nonneg _)
  · exact e ..

theorem bill_mono (lx : Legal x) (ly : Legal y)
    (h : ∀ p q, (y p).d (y q) ≤ (x p).d (x q)) :
    bill y ≤ bill x :=
  Scale.sum_mono (by legal) (by legal) (wire_mono h)

theorem bill_drop (lx : Legal x) (ly : Legal y)
    (h : ∀ p q, (y p).d (y q) ≤ (x p).d (x q)) (p q) :
    (x p).d (x q) ^ 2 - (y p).d (y q) ^ 2 ≤ bill x - bill y := by
  by_cases e : p = q
  · simpa [e,sub_nonneg] using bill_mono lx ly h
  have s := Scale.single_le_sum (f:=fun u => wireBill x u - wireBill y u)
    (by legal) (fun u => sub_nonneg.mpr (wire_mono h u)) (ipair p q)
  rw [Scale.sum_sub (by legal) (by legal)] at s
  simpa [bill,wireBill,e] using s

theorem bill_single (lx : Legal x) (ly : Legal y)
    (u : Wire I) (b : topS.R) (b0 : 0 ≤ b)
    (local' : wireBill y u ≤ wireBill x u)
    (elsewhere : ∀ v, v ≠ u → wireBill y v ≤ wireBill x v + b) :
    wireBill x u - wireBill y u ≤ bill x - bill y + cQ 940 * b := by
  have s := Scale.single_le_sum (f:=fun v => wireBill x v - wireBill y v + b)
    (by legal) (fun v => by
      by_cases h : v = u
      · subst v; cash
      · cash [elsewhere v h]) u
  rw [Scale.sum_add (by legal) (by legal),Scale.sum_sub (by legal) (by legal),Scale.sum_const] at s
  unfold bill
  cash [wire_bound I]
