module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Parapet.Gauze.Nib
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Pad.Credit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.BillOps

/-!
Catalyst credit for single-use token transactions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Parapet.Gauze

open Oscillator OC Literal Filter
open scoped NNRat
variable {p : ℕ} [Fact p.Prime] {N L L' : Type}
variable [Finite L] [Finite L']

open Pad
variable {c : LocalScene p N} {P : Probe c.D.data L} {K : Kit c.s p N L}
variable {T : Stamp c.s p N L}
variable {J : Type} [Finite J] {A : Pad J}
variable {D : J → Signal p L} {B : Cargo c J}
variable {x z : ℝ} {S R : Set (Offer c.s p N L)}
variable [Process] [Helpers] [Nontrivial N] [GateAPI]
private theorem reverse {B' : Cargo c J} (lx : A.Lease B x)
    (back : A.Transfer c (-z) (B'.stock (A.coords + D)) (B.stock (A.coords + D)))
    (hk : K.Good) (hf : A.Fresh K) (v : Vehicle c K A D) (ht : T.Legal K.osc) :
    (total c P K T).shift x ≤
      total c P (((A.tax z).over c K).add (B'.stock (A.coords + D))) T := by
  change (A.tax z).Transfer c (-z) _ _ at back
  have g := back.total_le (P := P) (v.good.tax z) hk hf
    (B'.legal_over hk (v.good.tax z) (hf.tax _) v.live) ht
  rw [tax_tax, add_neg_cancel, tax_zero, lx.total hk v hf ht] at g
  exact g


theorem credit {B' : Cargo c J} {y r ε τ : ℝ} {u : Book N} {F : Tray c.s p L}
    (hk : K.Good) (ht : T.Legal K.osc) (ha : F.Legal K.osc)
    (v : Vehicle c K A D) (hf : A.Fresh K)
    (lx : A.Lease B x) (ly : A.Lease B' y)
    (hz : 0 ≤ z)
    (back : A.Transfer c (-z) (B'.stock (A.coords + D)) (B.stock (A.coords + D)))
    (help : Charge c P (A.over c K) S r)
    (forth : A.Transfer c z S R)
    (target : Nib c P
      (((A.tax z).over c K).add (B'.stock (A.coords + D) ∪ R)) u F τ)
    (gap : y + r ≤ ε + x) :
    total c P K ((F.stamp u).pair T) ≤ (total c P K T).shift (↑(ε+τ) : EReal) := by
  let U := B'.stock (A.coords + D)
  let H := (A.tax z).over c K
  have hu := B'.legal_over hk v.good hf v.live
  have tg := (v.good.tax z).over hk hf
  have th := (((A.tax z).sub_over c K).legal_stamp hk tg ht)
  have th' := ((A.sub_over c K).legal_stamp hk help.good ht)

  have diag : total c P (H.add (U ∪ R)) T ≤
      (total c P K T).shift ((y+r : ℝ) : EReal) :=
    calc
      _ ≤ total c P ((A.over c K).add (U ∪ S)) T :=
        ((transfer_self hz U).union forth).total_le v.good hk hf (hu.union help.legal) ht
      _ ≤ (total c P ((A.over c K).add U) T).shift r := by
        rw [← Kit.add_add]
        exact (help.extend Kit.sub_add (help.good.add hu)).local_bound th'
      _ = _ := by
        rw [ly.total hk v hf ht, Probe.shift_shift, EReal.coe_add]
  rw [show ε+τ = (ε+x)+τ+(-x) by ring,EReal.coe_add,EReal.coe_neg,
    ← Probe.shift_shift,← Probe.shift_le_iff,EReal.coe_add,← Probe.shift_shift]
  exact (reverse lx back hk hf v ((ha.stamp u).pair ht)).trans <|
    (total_add_mono Set.subset_union_left).trans <|
    (target.local_bound th).trans <|
    Probe.shift_mono (diag.trans (Probe.shift_mono le_rfl (EReal.coe_le_coe gap))) le_rfl

end Parapet.Gauze

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
