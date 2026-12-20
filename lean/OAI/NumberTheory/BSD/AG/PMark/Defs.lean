module

public import OAI.NumberTheory.BSD.AG.PMark.Period
public import OAI.NumberTheory.BSD.AG.Widths.Sq
import OAI.NumberTheory.BSD.AG.Widths.Row
import OAI.NumberTheory.BSD.AG.Widths.Add
public import OAI.NumberTheory.BSD.AG.Marks.Defs
public import OAI.NumberTheory.BSD.AG.Deck.Defs
public import OAI.NumberTheory.BSD.AG.Metric.TurnPt

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BSD

open RankCircuits.EC (Geo Pt)
open FMat AG

-- For performance as in Marks.Defs.
attribute [-instance] IntermediateField.instModuleSubtypeMem
  IntermediateField.instSMulSubtypeMem Subsemiring.instModuleSubtypeMem

private def pmarkAt (E : Geo) (i : Axis) (v : MarkRow) (P : Pt) (n : ℕ) : MarkVal :=
  pullM (rowAt i v)
    (deck E (n • outer i.row) (Function.update 0 i (-P)) (markZ E i ^ n))

public section

/-- Packet section at label P, row v and depth n.
Use when `AGRow t c v` and `pmarkPeriod P ∣ n`. -/
def pmark (E : Geo) (c : Color) (v : MarkRow) (P : Pt) (n : ℕ) : MarkVal :=
  if n = 0 then 1 else pmarkAt E ⟨c, false, 0⟩ v P n

@[simp] theorem pmark_zero (E : Geo) (c : Color) (v : MarkRow) (P : Pt) :
    pmark E c v P 0 = 1 := ite_eq_left rfl

theorem pmark_base (E : Geo) (c : Color) (v : MarkRow) (P : Pt) {n : ℕ} (hn : n ≠ 0) :
    let i : Axis := ⟨c, false, 0⟩
    pmark E c v P n = pullM (rowAt i v)
      (deck E (n • outer i.row) (Function.update 0 i (-P)) (markZ E i ^ n)) := ite_eq_right hn

theorem AGRow.pmark_width {t : Bool} {c : Color} {v : MarkRow} {P : Pt} {n : ℕ}
    (hv : AGRow t c v) (hn : pmarkPeriod P ∣ n) : AGWidth t (n • FMat.outer v) := by
  obtain ⟨m, rfl⟩ := (two_dvd_pmarkPeriod P).trans hn
  rw [Nat.mul_comm, mul_smul]
  exact hv.two_smul_outer.nsmul _

theorem pmarkPeriod_turn_dvd (P : Pt) : pmarkPeriod (turnPt P) ∣ pmarkPeriod P :=
  pmarkPeriod_dvd (k := addOrderOf P) (by rw [← map_nsmul, addOrderOf_nsmul_eq_zero, map_zero])

theorem pmarkPeriod_zsmul_dvd (P : Pt) (a : ℤ) : pmarkPeriod (a • P) ∣ pmarkPeriod P :=
  pmarkPeriod_dvd (k := addOrderOf P) (by rw [smul_comm, addOrderOf_nsmul_eq_zero, smul_zero])

@[expose] def pmarkRow (E : Geo) (t : Bool) (J : Scope) (c : Color) (v : MarkRow) (P : Pt) :
    Hom (stage E Kalg t J) (Curve (c.geo E)) :=
  stage.row E Kalg.I t J c v -
    (test (Curve.ofPtAt _ ShaFiniteness.alg P)).comp (stage.base E Kalg t J)

class PMarkAPI : Prop where
  pmark_mem (E : Geo) {t : Bool} {c : Color} {v : MarkRow} {P : Pt} {n : ℕ}
    (hv : AGRow t c v) (hn : pmarkPeriod P ∣ n) :
    pmark E c v P n ∈ sections E t (n • outer v)

  pmark_axis (E : Geo) (i : Axis) {P : Pt} {n : ℕ}
    (hP : IsOfFinAddOrder P) (hn : pmarkPeriod P ∣ n) :
    pmark E i.color i.row P n =
      deck E (n • outer i.row) (Function.update 0 i (-P)) (markZ E i ^ n)

  pmark_add (E : Geo) (c : Color) (v : MarkRow) {P : Pt} {n m : ℕ}
    (hn : pmarkPeriod P ∣ n) (hm : pmarkPeriod P ∣ m) :
    pmark E c v P (n + m) = pmark E c v P n * pmark E c v P m

  pmark_origin (E : Geo) {c : Color} {v : MarkRow} {n : ℕ}
    (hv : RatRow c v) (hn : 2 ∣ n) :
    pmark E c v 0 n = rowZ E c v ^ n

  pmark_neg (E : Geo) {c : Color} {v : MarkRow} {P : Pt} {n : ℕ}
    (hv : RatRow c v) (hn : pmarkPeriod P ∣ n) :
    pmark E c (-v) (-P) n = pmark E c v P n

  pullM_pmark (E : Geo) {c : Color} {v : MarkRow} (P : Pt) (n : ℕ) {A : Width}
    (hv : RatRow c v) (hA : RatBlock A) :
    pullM A (pmark E c v P n) = pmark E c (vecMul v A) P n

  pmark_eq_deck (E : Geo) {c : Color} {v : MarkRow} {i : Axis} {P : Pt} {n : ℕ}
    (hi : i.color = c) (hv : RatRow c v)
    (hP : IsOfFinAddOrder P) (hn : pmarkPeriod P ∣ n) :
    pmark E c v P n = pullM (rowAt i v)
      (deck E (n • outer i.row) (Function.update 0 i (-P)) (markZ E i ^ n))

  pmark_noBase (E : Geo) (c : Color) (v : MarkRow) {P Q : Pt} {n m : ℕ}
    (hn : pmarkPeriod P ∣ n) (hm : pmarkPeriod Q ∣ m) (hne : P ≠ Q) :
    NoBase (pmark E c v P n) (pmark E c v Q m)

  /-- In geometric coordinates, the packet section is a translated
  theta power up to line isomorphism. -/
  decode_pmark {E : Geo} {t : Bool} {c : Color} {v : MarkRow} {P : Pt} {n : ℕ} {J : Scope}
    (hv : AGRow t c v) (hn : pmarkPeriod P ∣ n) (hj : v.support ⊆ J)
    {L : Line (stage E Kalg t J)}
    (hl : stage.Rel L (stage.line E Kalg.I t J (n • outer v))) :
    ∃ u : Line.Iso (n • (Curve.θ _).pull (pmarkRow E t J c v P)) L,
      decode L (pmark E c v P n) =
        u.val * (pmarkRow E t J c v P).val (Curve.Z _) ^ n

open scoped ComplexOrder in
class PMarkTriangle : Prop where
  /-- Single-input scaling: divisibility in the ordinary graded ring of sections. -/
  pmark_scaling (E : Geo) {c : Color} {v : MarkRow} {P : Pt} {n : ℕ}
    (hv : AGRow false c v) (hn : pmarkPeriod P ∣ n) (a : ℤ) :
    ∃ r ∈ sections E false (n • outer (a • v) - n • outer v),
      pmark E c (a • v) (a • P) n = pmark E c v P n * r

  pmark_turn (E : Geo) {v : MarkRow} {P : Pt} {n : ℕ}
    (hv : AGRow false .M v) (hn : pmarkPeriod P ∣ n) :
    ∃ r ∈ sections E false (n • outer (Complex.I • v) - n • outer v),
      pmark E .M (Complex.I • v) (turnPt P) n = pmark E .M v P n * r

  /-- Two-input triangle: if output is an integer combination with
  depth at least the sum, all multiples in width W of the output packet
  belong to the sum of ideals generated by the inputs, provided a
  joint residual positivity bound for the inputs. -/
  pmark_triangle (E : Geo) {c : Color} {J : Scope} {W : Width}
    {v₁ v₂ v : MarkRow} {P₁ P₂ P : Pt} {n₁ n₂ n : ℕ}
    (h₁ : AGRow false c v₁) (h₂ : AGRow false c v₂)
    (hj₁ : v₁.support ⊆ J) (hj₂ : v₂.support ⊆ J)
    (hn₁ : pmarkPeriod P₁ ∣ n₁) (hn₂ : pmarkPeriod P₂ ∣ n₂)
    (hn : pmarkPeriod P ∣ n) (a b : ℤ)
    (hv : v = a • v₁ + b • v₂) (hP : P = a • P₁ + b • P₂) (hdepth : n₁ + n₂ ≤ n)
    (hw : RawWidth false W) (hpd : (W - n₁ • outer v₁ - n₂ • outer v₂).PD J)
    {r : MarkVal} (hr : r ∈ sections E false (W - n • outer v)) :
    ∃ r₁ ∈ sections E false (W - n₁ • outer v₁),
      ∃ r₂ ∈ sections E false (W - n₂ • outer v₂),
      pmark E c v P n * r =
        pmark E c v₁ P₁ n₁ * r₁ + pmark E c v₂ P₂ n₂ * r₂

export PMarkAPI (pmark_mem pmark_axis pmark_add pmark_origin pmark_neg
  pullM_pmark pmark_eq_deck pmark_noBase decode_pmark)
export PMarkTriangle (pmark_scaling pmark_turn pmark_triangle)

variable [PMarkAPI]

theorem pmark_mul (E : Geo) (c : Color) (v : MarkRow) {P : Pt} {n : ℕ}
    (hn : pmarkPeriod P ∣ n) (k : ℕ) :
    pmark E c v P (n * k) = pmark E c v P n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, pmark_add E c v (dvd_mul_of_dvd_left hn k) hn, ih, pow_succ]

end
end OAI.NumberTheory.BSD
