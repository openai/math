module
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.GeometryBasic
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Cone
public import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Independent
import OAI.NumberTheory.BSD.RADCOM.C04.Jet.Triangle

/-!
# Unary clouds and the triangle rank
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Jet

open Set MeasureTheory OAI.NumberTheory.HeckeWeil.AR

variable {T : First} {E : Curve} {ι : Type} [Fintype ι] [DecidableEq ι]
    {p : Page T E ι} {w : ℝ} {B : Box} {C : Set T.Color} {P : Labels T E ι}

namespace Page.Geometry

variable (h : p.Geometry)
include h

lemma pureCut_single (hw : B.mass ≤ w) (C) (hP : Named T P) (i : ι) (d : ℝ) :
    p.pureCut w B C P (Pi.single i 1) d =
      p.front w B C i (fun g => P g i) d := by
  rw [← h.event_front, pureCut]
  apply h.event_eq_ae hw C hP (lower_pureTest ?_ _) (lower_axisTest i d)
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_axis_ne p.span i d)] with z ne
    rw [mem_pureTest_single, one_mul, mem_axisTest, lt_iff_le_and_ne, and_iff_left ne]
  · exact Pi.single_nonneg.mpr zero_le_one

variable {κ : Type} [Fintype κ]

lemma front_indep_const (hw : B.mass ≤ w) (C i)
    {P : κ → T.Color → E.Point KB} (hP : ∀ k g, P k g ∈ E.rational T.K)
    (inj : ∀ g ∈ C, Function.Injective (fun k => P k g)) {d : ℝ} (hd : 0 ≤ d)
    (sum : Fintype.card κ * d ≤ p.span i) :
    iSupIndep (fun k => p.front w B C i (P k) d) :=
  iSupIndep_iff_len.mpr (h.front_free hw C i P hP inj _ (fun _ => hd) (by simpa))

lemma len_join_front (hw : B.mass ≤ w) (C i)
    {P : κ → T.Color → E.Point KB} (hP : ∀ k g, P k g ∈ E.rational T.K)
    (inj : ∀ g ∈ C, Function.Injective (fun k => P k g)) {d : ℝ} (hd : 0 ≤ d)
    (sum : Fintype.card κ * d ≤ p.span i) :
    len (⨆ k, p.front w B C i (P k) d) =
      p.scale C * B.mass * (Fintype.card κ * d / p.span i) := by
  rw [(h.front_indep_const hw C i hP inj hd sum).len_iSup]
  cases isEmpty_or_nonempty κ
  · simp
  · have he : d ≤ p.span i := le_trans (le_mul_of_one_le_left hd
      (Nat.one_le_cast.mpr Fintype.card_pos)) sum
    simp_rw [h.len_front hw C i (hP _) ⟨hd, he⟩]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

lemma pureCut_pair_le (hw : B.mass ≤ w) (C) (hP : Named T P)
    (i j : ι) (d : ℝ) :
    p.pureCut w B C P (Pi.single i 1 + Pi.single j 1) d ≤
      p.front w B C i (fun g => P g i) d := by
  rw [← h.event_front]
  apply h.event_le_ae hw C hP (lower_pureTest ?_ d) (lower_axisTest i d)
  · filter_upwards [ae_fiber B.h p.span] with z hz
    rw [mem_pureTest_pair, mem_axisTest]
    exact fun m => le_trans (le_add_of_nonneg_right (hz.2 j).1.le) m.le
  · exact add_nonneg (Pi.single_nonneg.mpr zero_le_one) (Pi.single_nonneg.mpr zero_le_one)

lemma len_pureCut_pair (hw : B.mass ≤ w) (C) (hP : Named T P)
    {i j : ι} (hne : i ≠ j) {d : ℝ} (hd : 0 ≤ d) (hi : d ≤ p.span i) (hj : d ≤ p.span j) :
    len (p.pureCut w B C P (Pi.single i 1 + Pi.single j 1) d) =
      p.scale C * B.mass * (d^2 / (2 * p.span i * p.span j)) := by
  rw [pureCut, h.len_event hw C hP (lower_pureTest ?_ d),
    fiber_triangle h.valid.pos hne B.h_nonneg hd hi hj]
  · rw [Box.mass]
    ring
  · exact add_nonneg (Pi.single_nonneg.mpr zero_le_one) (Pi.single_nonneg.mpr zero_le_one)

/-- Pair cloud. The label on the first axis depends only on the first index.
For each first index, the second-axis labels vary injectively. -/
lemma len_triangle (hw : B.mass ≤ w) {i j : ι} (hne : i ≠ j)
    {μ : Type} [Fintype μ] {P : κ → μ → Labels T E ι}
    (hP : ∀ k l, Named T (P k l))
    (same : ∀ k l l' g, P k l g i = P k l' g i)
    (inj : ∀ l, ∀ g ∈ C, Function.Injective (fun k => P k l g i))
    (inj' : ∀ k, ∀ g ∈ C, Function.Injective (fun l => P k l g j))
    {d : ℝ} (hd : 0 ≤ d) (si : Fintype.card κ * d ≤ p.span i)
    (sj : Fintype.card μ * d ≤ p.span j) :
    len (⨆ k, ⨆ l, p.pureCut w B C (P k l) (Pi.single i 1 + Pi.single j 1) d) =
      p.scale C * B.mass *
        ((Fintype.card κ * d) * (Fintype.card μ * d) / (2 * p.span i * p.span j)) := by
  obtain _|_ := isEmpty_or_nonempty κ
  · simp
  obtain _|_ := isEmpty_or_nonempty μ
  · simp

  let x k l := p.pureCut w B C (P k l) (Pi.single i 1 + Pi.single j 1) d
  have f (k : κ) : iSupIndep (x k) := by
    refine (h.front_indep_const hw C j (P := fun l g => P k l g j)
      (fun l g => hP k l g j) (inj' k) hd sj).mono ?_
    intro l
    dsimp only [x]
    rw [add_comm]
    exact h.pureCut_pair_le hw C (hP k l) j i d

  have g : iSupIndep (fun k => ⨆ l, x k l) := by
    let o : μ := Classical.ofNonempty
    refine (h.front_indep_const hw C i (P := fun k g => P k o g i)
      (fun k g => hP k o g i) (inj o) hd si).mono ?_
    intro k
    refine iSup_le fun l => ?_
    dsimp only
    rw [funext (same k o l)]
    exact h.pureCut_pair_le hw C (hP k l) i j d
  have hi : d ≤ p.span i := le_trans (le_mul_of_one_le_left hd
    (Nat.one_le_cast.mpr Fintype.card_pos)) si
  have hj : d ≤ p.span j := le_trans (le_mul_of_one_le_left hd
    (Nat.one_le_cast.mpr Fintype.card_pos)) sj
  rw [g.len_iSup]
  simp_rw [(f _).len_iSup]
  unfold x
  simp_rw [h.len_pureCut_pair hw C (hP _ _) hne hd hi hj,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Page.Geometry

end OAI.NumberTheory.BSD.RADCOM.Jet
