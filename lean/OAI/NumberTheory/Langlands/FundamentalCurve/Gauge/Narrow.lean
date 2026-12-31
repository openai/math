module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge.Triangle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SlopeBreak
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic

/-!
Pass to a grade of the gauge target of small slope range with replica
distance from the original gauge controlled by its self-distance.

The penalty for deviation bounds average slope; use this to find a good
target nearly maximizing a lower slope bound, then cut once more.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Gauge

open ArithmeticIntersections Arith Filter
open scoped Ac Topology

variable {R : Arith}

lemma bill_subadd (f : Gauge R) {X Y Z : R.C}
    {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p) :
    f.bill Y ≤ f.bill X + f.bill Z := by
  rw [bill, bill, bill, ← add_div]
  apply div_le_div_of_nonneg_right _ f.pos.le
  exact size_right (deg_size R) (X := X ⊗ₒ f.U.quot) (Y := Y ⊗ₒ f.U.quot)
    (R.rightExact_right _ h.exact h.epic)

lemma bill_iso (f : Gauge R) {X Y : R.C} (e : IsoA X Y) : f.bill X = f.bill Y := by
  let e' : IsoA (X ⊗ₒ f.U.quot) (Y ⊗ₒ f.U.quot) := (tRight _).iso e
  rw [bill, bill, R.deg_iso e']

namespace Cull

def price (f : Gauge R) (A : R.Bundle) (M : R.C) : ℝ :=
  R.deg M + f.mass * A.rank - 2 * f.bill M

variable {f : Gauge R} {A : R.Bundle} {M : R.C} {d t x : ℝ}

lemma price_delta (g f : Gauge R) :
    price f g.B g.U.quot = g.delta f * g.B.rank := by
  rw [price, delta_mass, pair_bill]
  unfold mass
  have := g.pos
  field_simp

lemma price_nonneg (f : Gauge R) [IsTorsion M] {p : Mor A.obj M} (hp : p.Epic) :
    0 ≤ price f A M := by
  rw [price, mass, bill]
  have := f.pos
  field_simp
  linarith [f.size_quot (deg_size R) M, size_cover (deg_size R) hp f.U.quot]

def Cheap (f : Gauge R) (d t : ℝ) (A : R.Bundle) : Prop :=
  ∃ (M : R.C) (p : Mor A.obj M), IsTorsion M ∧ p.Epic ∧ price f A M + t * A.dAbs 0 < d * A.rank

variable [Coherent R]

lemma split (s : A.Break x) (c : Cheap f d t A) :
    Cheap f d t s.high ∨ Cheap f d t s.low := by
  obtain ⟨M,p,hM,hp,h⟩ := c
  let U := (s.incl ≫ₐ p).range
  obtain ⟨q,e⟩ := s.short.epic.exists_desc (p ≫ₐ U.proj) (by
    rw [← s.short.exact.range, Mor.range_le_ker_iff, ← Mor.seq_assoc, ← Mor.range_le_ker_iff]
    simp [U])
  have hq : q.Epic := .of_seq (f := s.proj) (by rw [e]; exact hp.seq U.proj_epic)
  rcases lt_or_ge (price f s.high U.obj + t * s.high.dAbs 0) (d * s.high.rank) with a|a
  · exact .inl ⟨_, _, inferInstanceAs (IsTorsion U.obj), (s.incl ≫ₐ p).factor_epic, a⟩
  · refine .inr ⟨U.quot,q,inferInstance,hq,?_⟩
    unfold price Bundle.dAbs at a h ⊢
    rw [R.deg_exact U.short, s.weight, (s.deviations 0).1, (s.deviations 0).2] at h
    linarith [f.bill_subadd U.short]

lemma bounds (c : Cheap f d t A) (hd : 0 < d) (ht : 0 < t) :
    0 < A.rank ∧ |A.deg| < (d / t) * A.rank := by
  obtain ⟨M,p,hM,hp,h⟩ := c
  have h' : A.dAbs 0 < (d / t) * A.rank := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ ht]
    linarith [price_nonneg f hp]
  have a : |A.deg| ≤ A.dAbs 0 := by simpa using A.abs_le_dAbs 0
  exact ⟨pos_of_mul_pos_right (lt_of_le_of_lt (A.dAbs_nonneg 0) h') (div_nonneg hd.le ht.le),
    a.trans_lt h'⟩

lemma narrow (c : Cheap f d t A) (hd : 0 < d) (ht : 0 < t) {ε : ℝ} (he : 0 < ε) :
    ∃ B x, Cheap f d t B ∧ B.dAbs x ≤ ε * B.rank := by
  let S := {x | ∃ Z, Cheap f d t Z ∧ Z.dNeg x ≤ 0}
  let K := d / t
  have ne : S.Nonempty := by
    obtain ⟨s⟩ := A.exists_break (-K)
    rcases split s c with h|h
    · exact ⟨-K,_,h,s.high_zero.le⟩
    · have h' := (abs_lt.mp (bounds h hd ht).2).1
      have b := s.low.dNeg_nonneg (-K)
      rw [Bundle.dNeg, s.low_zero] at b
      change -(K * _) < _ at h'
      linarith
  have bd : BddAbove S := by
    use d / t
    rintro x ⟨Z,h,p⟩
    obtain ⟨r,h'⟩ := bounds h hd ht
    rw [← mul_le_mul_iff_left₀ r]
    rw [Bundle.dNeg] at p
    linarith [(abs_lt.mp h').2, Z.dPlus_nonneg x]
  obtain ⟨x,⟨Z,h,p⟩,hx⟩ := exists_lt_of_lt_csSup ne (sub_lt_self (sSup S) he)
  obtain ⟨s⟩ := Z.exists_break (x+ε)
  rcases split s h with h'|h'
  · have : x+ε ≤ sSup S := le_csSup bd ⟨_,h',s.high_zero.le⟩
    linarith
  refine ⟨_,x+ε,h',?_⟩
  have u := (s.negLow x).trans p
  rw [Bundle.dNeg] at u
  rw [Bundle.dAbs, Bundle.dNeg, s.low_zero]
  linarith [s.low.dPlus_nonneg x]

end Cull

open Cull

lemma narrow [Coherent R] (f : Gauge R) {ε : ℝ} (he : 0 < ε) :
    ∃ g : Gauge R, g.delta f ≤ f.delta f + ε ∧ ∃ x, g.B.dAbs x ≤ ε * g.B.rank := by
  let d := f.delta f + ε
  have hd : 0 < d := add_pos_of_nonneg_of_pos (delta_nonneg ..) he
  obtain ⟨t,ht,h⟩ : ∃ t, 0 < t ∧ t * f.B.dAbs 0 < ε * f.B.rank := by
    let t := ε * f.B.rank / (f.B.dAbs 0 + 1)
    have p := add_pos_of_nonneg_of_pos (f.B.dAbs_nonneg 0) zero_lt_one
    have ht : 0 < t := div_pos (mul_pos he f.pos) p
    have : t * (f.B.dAbs 0 + 1) = ε * f.B.rank := div_mul_cancel₀ _ p.ne'
    exact ⟨t,ht,by linarith⟩
  have c : Cheap f d t f.B :=
    ⟨_,_,f.torsion,f.U.proj_epic, by rw [price_delta]; unfold d; linarith⟩
  obtain ⟨B,x,c',hx⟩ := Cull.narrow c hd ht he
  have r := (bounds c' hd ht).1
  obtain ⟨M,p,hM,hp,k⟩ := c'
  let e := p.ker.proj_epic.iso hp (by simp)
  let g : Gauge R := ⟨B,p.ker,r,.of_iso e⟩
  have u : price f B M ≤ d * B.rank :=
    le_trans (le_add_of_nonneg_right (mul_nonneg ht.le (B.dAbs_nonneg 0))) k.le
  unfold price at u
  rw [← R.deg_iso e, ← bill_iso f e] at u
  refine ⟨g,?_,x,hx⟩
  rw [← mul_le_mul_iff_left₀ g.pos, ← price_delta]
  exact u

end OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
