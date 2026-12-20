module

public import OAI.NumberTheory.BSD.RADCOM.C07.E.Trials.Separator

/-!
# Legal trial parameters
-/

@[expose] public section
open Set Filter
open scoped Quaternion Topology

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Trials

lemma δ_pos : 0 < δ := by unfold δ; positivity

namespace Width

variable (w : Width)

lemma y_pos' : (0 : ℝ) < w.y := by exact_mod_cast w.y_pos
lemma z_pos' : (0 : ℝ) < w.z := by exact_mod_cast w.z_pos
lemma a_pos' : (0 : ℝ) < w.a := by exact_mod_cast w.a_pos
lemma c_pos' : (0 : ℝ) < w.c := by exact_mod_cast w.c_pos

lemma b_pos : 0 < w.b := by
  unfold b
  have := w.y_pos'
  have := w.z_pos'
  have := δ_pos
  positivity

variable {w} {B B' : Box} {e e' l M : ℝ}

lemma legal_of_margin (he : 0 ≤ e) (hl : B.nuHi ≤ l)
    (ha : e < B.nuLo * w.a / 8) (hc : e < w.c / (8 : ℝ)) :
    w.Legal B e l := by
  refine ⟨he, hl, ?_⟩
  rw [mul_add, mul_one_div, mul_one_div]
  calc
    _ < 1/8 + 1/8 := add_lt_add
      ((div_lt_iff₀ (mul_pos B.nuLo_pos w.a_pos')).mpr (by linarith))
      ((div_lt_iff₀ w.c_pos').mpr (by linarith))
    _ = _ := by norm_num

lemma Legal.mono (h : w.Legal B e l) (hb : B'.band ≤ B.band) (he' : 0 ≤ e') (he : e' ≤ e) :
    w.Legal B' e' l := by
  have := h.nonneg
  have := w.a_pos'
  have := w.c_pos'
  refine ⟨he', (Band.nuHi_le_nuHi hb).trans h.slope, lt_of_le_of_lt ?_ h.small⟩
  gcongr

lemma legal_of_sized (hs : w.Sized B M) (hM : 0 < M) (hb : 0 < B.h)
    (he : e ∈ Icc (M * B.nuLo * B.h) (2 * M * B.nuLo * B.h)) :
    w.Legal B e (2 * B.nuLo) := by
  have pos : 0 < M * B.nuLo * B.h := by positivity
  apply legal_of_margin (pos.le.trans he.1) B.nuHi_lt_two_mul_nuLo.le
  · linarith only [he.2, pos, mul_le_mul_of_nonneg_left hs.1.1 B.nuLo_pos.le]
  · linarith only [he.2, pos, hs.2.1]

private lemma exists_rat_root (x y : ℝ) (hx : 0 < x) (hy : x < y) :
    ∃ r : ℚ, 0 < r ∧ (r : ℝ)^2 ∈ Icc x y := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (Real.sqrt_lt_sqrt hx.le hy)
  have hr : (0 : ℝ) < r := (Real.sqrt_nonneg _).trans_lt h1
  refine ⟨r, by exact_mod_cast hr, ?_, ?_⟩
  · rw [← Real.sq_sqrt hx.le]
    gcongr
  · rw [← Real.sq_sqrt (hx.trans hy).le]
    gcongr

lemma exists_sized (hM : 0 < M) (hb : 0 < B.h) :
    ∃ w : Width, w.Sized B M := by
  obtain ⟨r, hr, hr'⟩ := exists_rat_root (100 * M * B.h) (101 * M * B.h)
    (by positivity) (by gcongr; norm_num)
  obtain ⟨s, hs, hs'⟩ := exists_rat_root (100 * M * B.nuLo * B.h) (101 * M * B.nuLo * B.h)
    (by positivity) (by gcongr; norm_num)
  exact ⟨⟨r, s, hr, hs⟩, by simpa [a], by simpa [c]⟩

/-- Equal-width. -/
def diag (n : ℕ) : Width :=
  ⟨n+1, n+1, by positivity, by positivity⟩

lemma diag_y (n) : ((diag n).y : ℝ) = (n : ℝ) + 1 := by simp [diag]
lemma diag_z (n) : ((diag n).z : ℝ) = (n : ℝ) + 1 := by simp [diag]
lemma diag_a (n) : ((diag n).a : ℝ) = ((n : ℝ) + 1)^2 := by simp [diag, a]
lemma diag_c (n) : ((diag n).c : ℝ) = ((n : ℝ) + 1)^2 := by simp [diag, c]

lemma tendsto_diag : Tendsto (fun n : ℕ => ((n : ℝ)+1)^2) atTop atTop :=
  (tendsto_pow_atTop (by decide)).comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma eventually_diag_legal (he : 0 ≤ e) (hl : B.nuHi ≤ l) :
    ∀ᶠ n in atTop, (diag n).Legal B e l := by
  filter_upwards [tendsto_diag.eventually (eventually_gt_atTop (8 * e / B.nuLo)),
    tendsto_diag.eventually (eventually_gt_atTop (8 * e))] with n ha hc
  apply legal_of_margin he hl
  · rw [diag_a]
    linarith only [(div_lt_iff₀ B.nuLo_pos).mp ha]
  · rw [diag_c]; linarith only [hc]

lemma eventually_diag_legal_shift (hl : B.nuHi ≤ l)
    (hM : 0 < M) (h1 : M < B.nuLo / 8) (h2 : M < 1 / 8) (u : ℝ) :
    ∀ᶠ n in atTop, (diag n).Legal B (M * ((n : ℝ)+1)^2 + u) l := by
  filter_upwards [
    (tendsto_diag.const_mul_atTop hM).eventually (eventually_ge_atTop (-u)),
    (tendsto_diag.const_mul_atTop (sub_pos.mpr h1)).eventually (eventually_gt_atTop u),
    (tendsto_diag.const_mul_atTop (sub_pos.mpr h2)).eventually (eventually_gt_atTop u)] with n h ha hc
  apply legal_of_margin (by linarith only [h]) hl
  · rw [diag_a]; linarith only [ha]
  · rw [diag_c]; linarith only [hc]

lemma exists_legal (he : 0 ≤ e) (hl : B.nuHi ≤ l) :
    ∃ w : Width, w.Legal B e l :=
  let ⟨n, hn⟩ := (eventually_diag_legal he hl).exists
  ⟨diag n, hn⟩

end Width

namespace Cell

variable {C : Sheet} [C.Length] {c : Cell C}

lemma Good.frequently_legal (h : c.Good) {e l} (he : 0 ≤ e) (hl : c.box.nuHi ≤ l) :
    ∃ᶠ n in atTop, c.Legal ⟨n, e, l⟩ := by
  obtain ⟨w, hw⟩ := Width.exists_legal he hl
  exact (h.repeat_width w).mono fun n hn => show (c.w n).Legal _ _ _ from hn.symm ▸ hw

lemma Good.exists_legal (h : c.Good) :
    ∃ t : Trial, c.Legal t ∧ t.l * c.box.h < t.e := by
  obtain ⟨n, hn⟩ := (h.frequently_legal (e := c.box.nuHi * c.box.h + 1)
    (by positivity) le_rfl).exists
  exact ⟨_, hn, lt_add_one _⟩

end Cell

lemma D_nonneg (e l x) : 0 ≤ D e l x := by unfold D; positivity
lemma d_nonneg (e l x) : 0 ≤ d e l x := mul_nonneg (by positivity) (D_nonneg ..)
lemma D_pos {e l x} (h : l * x.2 < e) : 0 < D e l x := by
  have := sub_pos.mpr h
  unfold D; positivity

lemma d_pos {e l x} (h : l * x.2 < e) : 0 < d e l x :=
  mul_pos (by positivity) (D_pos h)

section
variable {α : Type*} [TopologicalSpace α] {e l : α → ℝ} {x : α → ℝ × ℝ}

@[fun_prop]
lemma continuous_D (he : Continuous e) (hl : Continuous l) (hx : Continuous x) :
    Continuous (fun a => D (e a) (l a) (x a)) := by
  unfold D
  exact ((he.sub (hl.mul hx.snd)).max continuous_const).div hx.fst.rexp (fun _ => by positivity)

@[fun_prop]
lemma continuous_d (he : Continuous e) (hl : Continuous l) (hx : Continuous x) :
    Continuous (fun a => d (e a) (l a) (x a)) := by
  unfold d
  fun_prop

@[fun_prop]
lemma Width.continuous_A (w : Width) (he : Continuous e) (hl : Continuous l) (hx : Continuous x) :
    Continuous (fun a => w.A (e a) (l a) (x a)) := by
  unfold Width.A
  fun_prop

end
end OAI.NumberTheory.BSD.RADCOM.Trials
