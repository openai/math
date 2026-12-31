module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Seams
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.MenuCovariance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Pair.TriangleLower
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleJoin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartSupport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.Covariant.TriangleCovariance
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.TriangleOps
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.CutSize

/-!
# The triangle number on a generated exchange floor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet


open Set _root_.Filter TimeGroup _root_.MeasureTheory
open scoped Topology NNReal ENNReal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
variable {ι : Type} {S : Space}

namespace Slots

structure Floor (A : Slots G ι S) : Prop extends A.Generated where
  cov : A.Covariant

namespace Floor

variable {A : Slots G ι S} (h : A.Floor) {P Q : Chart G ι}

include h

private theorem pair (e : P.wire ≠ Q.wire) : A.Pair P Q := ⟨h.mds, h.mobile, e⟩

theorem size (e : P.wire ≠ Q.wire) (f : Profile G) :
    (A.box P Q).size (A.tri P Q f) = A.number f P.width Q.width :=
  Covariant.size h.cov e f

section
variable [Nonempty ι]

omit h in
private theorem widths (d e : ℝ) :
    ∃ P Q : Chart G ι, P.width = d ∧ Q.width = e ∧ P.wire ≠ Q.wire := by
  obtain ⟨P, pw⟩ := Chart.exists_width G ι d
  obtain ⟨Q, qw, q⟩ := (Local.singleton P.wire).exists_width G ι e
  exact ⟨P, Q, pw, qw, Ne.symm q⟩

theorem nonneg (f : Profile G) (d e : ℝ) : 0 ≤ A.number f d e := by
  obtain ⟨P, Q, rfl, rfl, s⟩ := widths (G := G) (ι := ι) d e
  rw [← h.size s]
  exact (A.has_tri ..).size_nonneg

theorem upper (f : Profile G) (d e : ℝ) :
    A.number f d e ≤ max d 0 * max e 0 := by
  obtain ⟨P, Q, rfl, rfl, s⟩ := widths (G := G) (ι := ι) d e
  rw [← h.size s, ← (h.pair s).rk_box]
  exact (A.has_tri ..).size_le

theorem left_nil (f : Profile G) {d : ℝ} (w : d ≤ 0) (e : ℝ) : A.number f d e = 0 := by
  refine le_antisymm ((h.upper ..).trans ?_) (h.nonneg ..)
  rw [max_eq_right w, zero_mul]

theorem right_nil (f : Profile G) {e : ℝ} (w : e ≤ 0) (d : ℝ) : A.number f d e = 0 := by
  refine le_antisymm ((h.upper ..).trans ?_) (h.nonneg ..)
  rw [max_eq_right w, mul_zero]

theorem zero (d e : ℝ) : A.number 0 d e = 0 := by
  obtain ⟨P, Q, rfl, rfl, s⟩ := widths (G := G) (ι := ι) d e
  rw [← h.size s, tri_zero, Ivl.size_lo]

theorem mono {f g : Profile G} (fg : f ≤ g) (d e : ℝ) :
    A.number f d e ≤ A.number g d e := by
  obtain ⟨P, Q, rfl, rfl, s⟩ := widths (G := G) (ι := ι) d e
  rw [← h.size s, ← h.size s]
  apply Ivl.size_mono
  exact A.tri_mono P Q fg

theorem dual (f : Profile G) (d e : ℝ) : A.number f.dual d e = A.number f e d := by
  obtain ⟨P, Q, rfl, rfl, s⟩ := widths (G := G) (ι := ι) d e
  rw [← h.size s, ← h.size s.symm, tri_dual, box_comm]

theorem covary (f : Profile G) (z w : TimeGroup G) (d e : ℝ) :
    A.number ((f.right z⁻¹).zoom w) (d / scale z) (e / scale w) =
      A.number f d e / (scale z * scale w) := by
  obtain ⟨P, Q, rfl, rfl, s⟩ := widths (G := G) (ι := ι) d e
  obtain ⟨P', Q', pw, qw, s'⟩ := widths (G := G) (ι := ι) (P.width / scale z) (Q.width / scale w)
  have p := mul_div_cancel₀ P.width (scale_pos z).ne'
  have q := mul_div_cancel₀ Q.width (scale_pos w).ne'
  rw [← pw] at p
  rw [← qw] at q
  rw [← pw, ← qw, ← h.size s', ← h.size s,
    Covariant.size_tri h.cov s s' z w p.symm q.symm,
    mul_div_cancel_left₀ _ (mul_pos (scale_pos z) (scale_pos w)).ne']

theorem right (f : Profile G) (z : TimeGroup G) (d e : ℝ) :
    A.number (f.right z⁻¹) (d / scale z) e = A.number f d e / scale z := by
  simpa using h.covary f z 1 d e

theorem zoom (f : Profile G) (z : TimeGroup G) (d e : ℝ) :
    A.number (f.zoom z) d (e / scale z) = A.number f d e / scale z := by
  simpa using h.covary f 1 z d e

theorem smul (f : Profile G) (c : ℝ≥0) (d e : ℝ) :
    A.number (c • f) (c * d) (c * e) = (c : ℝ)^2 * A.number f d e := by
  rcases eq_zero_or_pos c with rfl | hc
  · simp [h.zero]
  let z : TimeGroup G := (Multiplicative.ofAdd (Real.log (c : ℝ)⁻¹), 1)
  have hz : scale z = (c : ℝ)⁻¹ := Real.exp_log (by positivity)
  have eq : (f.right z⁻¹).zoom z = c • f := by
    ext x
    have t : x * z = z * x := Prod.ext (mul_comm ..) (by simp [z])
    rw [Profile.zoom_apply, Profile.right_apply, inv_inv, mul_assoc, t,
      inv_mul_cancel_left, hz, div_eq_inv_mul, inv_inv]
    rfl
  simpa only [eq, hz, div_eq_inv_mul, mul_inv_rev, inv_inv, sq] using h.covary f z z d e

end

omit h in
private theorem diff {I J : Ivl S} {X : Cut S}
    (lo : I.lo ≤ J.lo) (hi : J.hi = I.hi) (x : I.Has X) :
    J.size (X ⊔ J.lo) ≤ I.size X ∧ I.size X - J.size (X ⊔ J.lo) ≤ I.rk - J.rk := by
  constructor
  · rw [x.size_eq_gap, Ivl.size_def, ← Cut.gap_eq]
    exact Cut.gap_mono le_rfl lo
  · rw [Ivl.rk_def, Ivl.rk_def, Ivl.size_def, Ivl.size_def, hi]
    have a : X.rk ≤ (X ⊔ J.lo).rk := Cut.rk_mono' le_sup_left
    linarith

variable [Infinite ι]

theorem bounds_left (f : Profile G) {d d' : ℝ} (dd' : d ≤ d') (e : ℝ) :
    A.number f d e ≤ A.number f d' e ∧
    A.number f d' e - A.number f d e ≤ (d' - d) * max e 0 := by
  obtain ⟨P, Q, rfl, rfl, s⟩ := widths (G := G) (ι := ι) d' e
  obtain ⟨X, x⟩ := MP.exists_mass G ι (sub_nonneg.mpr dd')
  have p : (P.cut X).width = d := by rw [Chart.width_cut, x, sub_sub_cancel]
  have q : (Q.cut 0).width = Q.width := by rw [Chart.width_cut, MP.mass_zero, sub_zero]
  have s' : (P.cut X).wire ≠ (Q.cut 0).wire := s
  have k := diff (h.mds.box_cut (P := P) (Q := Q) X 0).lo_le rfl (A.has_tri P Q f)
  rw [← h.toGenerated.tri_cut s, h.size s', h.size s, (h.pair s).rk_box,
    (h.pair s').rk_box, p, q, ← sub_mul] at k
  exact ⟨k.1, k.2.trans (mul_le_mul_of_nonneg_right
    (by simp only [max_def]; split_ifs <;> linarith) (le_max_right ..))⟩

theorem bounds_right (f : Profile G) {e e' : ℝ} (ee' : e ≤ e') (d : ℝ) :
    A.number f d e ≤ A.number f d e' ∧
    A.number f d e' - A.number f d e ≤ (e' - e) * max d 0 := by
  simpa only [h.dual] using h.bounds_left f.dual ee' d

theorem lower [T2Space G] [SecondCountableTopology G] {f : Profile G} (hf : f.Jordan)
    (d e : ℝ) :
    max d 0 * max e 0 - max (d - f.moment) 0 * max (e - f.mass) 0 ≤ A.number f d e := by
  obtain ⟨P, Q, rfl, rfl, s⟩ := widths (G := G) (ι := ι) d e
  rw [← h.size s]
  exact (h.pair s).lower_tri hf

end Floor
end Slots
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
