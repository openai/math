module

public import OAI.NumberTheory.HeckeWeil.AR.Rank
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OAI.NumberTheory.RankCircuits.Cash

open OAI.NumberTheory.HeckeWeil.AR Set Filter Topology MeasureTheory

namespace OAI.NumberTheory.BSD.C04

open intervalIntegral in
private lemma primitive {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hb : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      (y - x) * f y ≤ g y - g x ∧ g y - g x ≤ (y - x) * f x) :
    IntervalIntegrable f volume a b ∧
    g b - g a = ∫ t in a..b, f t := by
  have hanti : AntitoneOn f (Icc a b) := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl|hxy'
    · exact le_rfl
    exact le_of_mul_le_mul_left ((hb x hx y hy hxy).1.trans (hb x hx y hy hxy).2)
      (sub_pos.mpr hxy')
  have hint {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
      IntervalIntegrable f volume x y :=
    (hanti.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hbnd (n : ℕ) (x) (hx : x ∈ Icc a b) (y) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |g y - g x - ∫ t in x..y, f t| ≤ (1 / 2)^n * (y - x) * (f x - f y) := by
    induction n generalizing x y with
    | zero =>
      have hlo : (∫ _ in x..y, f y) ≤ ∫ t in x..y, f t :=
        integral_mono_on hxy intervalIntegrable_const (hint hx hy)
          (fun t ht => hanti (Icc_subset_Icc hx.1 hy.2 ht) hy ht.2)
      have hhi : (∫ t in x..y, f t) ≤ ∫ _ in x..y, f x :=
        integral_mono_on hxy (hint hx hy) intervalIntegrable_const
          (fun t ht => hanti hx (Icc_subset_Icc hx.1 hy.2 ht) ht.1)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hlo hhi
      simp only [pow_zero, one_mul]
      cash only [hb x hx y hy hxy, hlo, hhi]
    | succ n ih =>
      have hm : (x+y)/2 ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hy.2]⟩
      rw [← integral_add_adjacent_intervals (hint hx hm) (hint hm hy), pow_succ]
      cash only [ih x hx _ hm (by linarith), ih _ hm y hy (by linarith)]
  refine ⟨hint ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩, ?_⟩
  have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
    (by norm_num) (by norm_num)).mul_const (b-a)).mul_const (f a - f b)
  simpa [sub_eq_zero] using
    ge_of_tendsto' ht (fun n => hbnd n a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab)

/-- The length formula in sandwich form. For each interior age `u` an
age-independent witness `F` across the interval must have length linear
on each prefix; it sandwiches `P`: the part on the age-u prefix is
contained in P and F together with that prefix contains P. For example if
P is the strip `⨆ u ∈ Ioo 0 h, fiber u ⊓ zone u` for decreasing `fiber`, use
`fiber u`. -/
public theorem strip_len {L : Type*} [RankLat L] {h : ℝ} (hh : 0 < h)
    (zone : ℝ → L) (hz : MonotoneOn zone (Icc 0 h))
    (V : ℝ) (hzl : ∀ t ∈ Icc 0 h, len (zone t) = t * V)
    (P : L) (hP : P ≤ zone h)
    (rate : ℝ → ℝ)
    (trap : ∀ u ∈ Ioo 0 h, ∃ F, F ⊓ zone u ≤ P ∧ P ≤ zone u ⊔ F ∧
      ∀ t ∈ Icc 0 h, len (F ⊓ zone t) = t * rate u) :
    IntervalIntegrable rate volume 0 h ∧ len P = ∫ t in 0..h, rate t := by
  let f := fun u => if u = 0 then V else if u = h then 0 else rate u
  have h0 : zone 0 = ⊥ := len_eq_zero.mp (by rw [hzl 0 ⟨le_rfl, hh.le⟩, zero_mul])
  have hf : EqOn f rate (uIoo 0 h) := by
    rw [uIoo_of_le hh.le]
    exact fun t ht => by simp [f, ht.1.ne', ht.2.ne]
  have trap' (u) (hu : u ∈ Icc 0 h) : ∃ F, F ⊓ zone u ≤ P ∧ P ≤ zone u ⊔ F ∧
      ∀ t ∈ Icc 0 h, len (F ⊓ zone t) = t * f u := by
    by_cases hz : u = 0
    · exact ⟨⊤, by simp [hz,h0], by simp, fun t ht => by simp [hzl t ht, f, hz]⟩
    by_cases he : u = h
    · subst u
      exact ⟨⊥, by simp, by simpa, fun t _ => by simp [f,hz]⟩
    simpa only [f, ite_eq_right hz, ite_eq_right he] using
      trap u ⟨lt_of_le_of_ne hu.1 (Ne.symm hz), lt_of_le_of_ne hu.2 he⟩
  suffices hb : ∀ x ∈ Icc 0 h, ∀ y ∈ Icc 0 h, x ≤ y →
      (y-x) * f y ≤ len (P ⊓ zone y) - len (P ⊓ zone x) ∧
      len (P ⊓ zone y) - len (P ⊓ zone x) ≤ (y-x) * f x by
    obtain ⟨hi, he⟩ := primitive (f := f) (g := fun t => len (P ⊓ zone t)) hh.le hb
    refine ⟨hi.congr_uIoo hf, ?_⟩
    rw [← intervalIntegral.integral_congr_uIoo hf, ← he, h0, inf_eq_left.mpr hP]
    simp
  intro x hx y hy hxy
  have hinc (U : L) : len (U ⊓ zone y) - len (U ⊓ zone x) =
      gap (U ⊓ zone y) (zone x) := by
    rw [gap_eq, inf_assoc, inf_eq_right.mpr (hz hx hy hxy)]
  rw [hinc]
  constructor
  · obtain ⟨F, hF, -, hlen⟩ := trap' y hy
    rw [sub_mul, ← hlen y hy, ← hlen x hx, hinc]
    exact gap_mono_left (le_inf hF inf_le_right) _
  · obtain ⟨F, -, hF, hlen⟩ := trap' x hx
    rw [sub_mul, ← hlen y hy, ← hlen x hx, hinc, ← gap_sup' (F ⊓ zone y),
      ← sup_inf_assoc_of_le F (hz hx hy hxy)]
    exact gap_mono_left (inf_le_inf_right _ hF) _

end OAI.NumberTheory.BSD.C04
