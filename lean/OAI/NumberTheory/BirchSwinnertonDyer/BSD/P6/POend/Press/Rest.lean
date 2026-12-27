module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Macro.Roll.Step

/-!
# Shifted bands and wider intervals

* Dilation (`slide`) on Sheets costs its exponent.
* A shifted marker has the tail rule at the shifted threshold.
* Shifting a grid by exact bands gives sharp (length retained)
  intervals and tail rules at shifted resolution.
* Thus we can retain a very wide interval on any wide enough band.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press

open Ad Macro Obj Rank _root_.Filter Filter

variable {p : Press}

def wind (p : Press) (q : ℝ) (n : ℕ) : ℝ := q * Real.log (p.s.k n)

def slide (q : ℝ) (x : p.Sheet) : p.Sheet :=
  x.dilate (p.wind q)

variable {x y : p.Sheet} {q r : ℝ}

lemma wind_neg (p : Press) (q : ℝ) : p.wind (-q) = -p.wind q :=
  funext fun _ => neg_mul ..

lemma wind_mono (h : q ≤ r) (n) : p.wind q n ≤ p.wind r n :=
  mul_le_mul_of_nonneg_right h (p.s.log_k_pos n).le

lemma wind_exp (p : Press) (q : ℝ) (n) : Real.exp (p.wind q n) = p.s.p q n := by
  rw [wind, ← p.s.log_p,Real.exp_log (p.s.p_pos ..)]

lemma slide_zero (x : p.Sheet) : slide 0 x = x := by
  rw [slide,show p.wind 0 = 0 from funext fun _ => zero_mul _, Roll.dilate_zero]

lemma slide_mono (q : ℝ) (h : x.full ≤ y.full) :
    (slide q x).full ≤ (slide q y).full :=
  (Roll.dilate_full_le ..).mpr h

lemma slide_congr (q : ℝ) (h : x.full = y.full) :
    (slide q x).full = (slide q y).full :=
  (Roll.dilate_full_eq ..).mpr h

lemma slide_anti (h : q ≤ r) (x : p.Sheet) :
    (slide r x).full ≤ (slide q x).full :=
  x.dilate_le_dilate (Eventually.of_forall (wind_mono h))

lemma slide_len (q : ℝ) (x : p.Sheet) :
    (slide q x).full.len = x.full.len - p.d q := by
  rw [slide, Roll.len_full_dilate]
  unfold wind
  rw [dense_smul,dense_log]
  norm_num
  dlinarith

/-! ## Marker -/

lemma seam_step (p : Press) (m n) :
    p.seam (step p.s m) n = (m - (p.ℓ : ℤ)) * p.s.m n := by
  simp only [seam,pages,Cal.band,step]
  push_cast
  ring

variable {m : ℕ}
variable {N : ℤ} {C : ℝ} {W : p.Board}

section

variable (F : p.e.Frame N C W)
include F

private lemma marker_step (q : ℝ) :
    ∃ M : p.Sheet, M.full = (slide q (W 0 0)).full ∧
      M.Cool (fun n => q * p.s.m n) ∧ M.Warm (fun n => q * p.s.m n) := by
  obtain ⟨M,h,e⟩ := F.marker
  refine ⟨slide q M,slide_congr q e,?_⟩
  have d : p.wind q = fun n => Real.log 2 * (q * p.s.m n - 0) := by
    funext n
    rw [wind,p.s.log_k]
    ring
  rw [slide,d]
  exact ⟨h.cool.dilate_to _, h.warm.dilate_to _⟩

lemma marker_upper (hm : m ≤ p.breadth) (le : q ≤ m - (p.ℓ : ℝ)) :
    (slide q (W 0 0)).restrict (p.upper (step p.s m)) =
      p.e.full.anchor _ Span.core.hi := by
  obtain ⟨M,e,_,h⟩ := marker_step F q
  refine (Roll.peek_congr e.symm _).trans (h.restrict ?_)
  filter_upwards [fits_step hm] with n hn i
  rw [upper_lo hn,seam_step]
  push_cast
  exact mul_le_mul_of_nonneg_right le (by positivity)

lemma marker_lower (hm : m ≤ p.breadth) (le : m - (p.ℓ : ℝ) ≤ q) :
    (slide q (W 0 0)).restrict (p.lower (step p.s m)) =
      p.e.full.anchor _ Span.core.lo := by
  obtain ⟨M,e,h,_⟩ := marker_step F q
  refine (Roll.peek_congr e.symm _).trans (h.restrict ?_)
  filter_upwards [fits_step hm] with n hn i
  rw [lower_hi hn,seam_step]
  push_cast
  exact mul_le_mul_of_nonneg_right le (by positivity)

lemma marker_lit (hm : m ≤ p.breadth) (le : q ≤ m - (p.ℓ : ℝ)) :
    Lit (slide q (W 0 0)) m 0 :=
  lit_of_upper hm (marker_upper F hm le)

lemma marker_dimmed (hm : m ≤ p.breadth) (le : m - (p.ℓ : ℝ) ≤ q) :
    Dimmed (slide q (W 0 0)) m 0 :=
  dimmed_of_lower hm (marker_lower F hm le)

lemma marker_bite (hm : m ≤ p.breadth) (e : q = m - (p.ℓ : ℝ)) :
    bite (slide q (W 0 0)) ⊤ = p.d (2*(p.r - q)) := by
  rw [bite_top_eq hm (marker_lit F hm e.le) (marker_dimmed F hm e.ge),breadth,e]
  push_cast
  ring_nf
end

/-! ## Retaining intervals -/

abbrev Ribbon := Strip ℕ (Fin 2)

/-- Interval retained on a ribbon. -/
abbrev Ret (A : Ribbon) (x y : p.Sheet) :=
  Sharp (·.digits A.outer) x.full y.full

lemma ret_iff (A : Ribbon) (x y : p.Sheet) :
    Ret A x y ↔
      x.full ≤ y.full ∧
      (y.restrict A).len - (x.restrict A).len = y.full.len - x.full.len := by
  rw [Roll.restrict_eq_digits,Roll.restrict_eq_digits]
  exact ⟨fun h => ⟨h.le,h.len⟩, fun h => ⟨h.1,h.2⟩⟩

variable {A B : Ribbon}

lemma ret_widen (h : Ret A x y) (w : p.e.full.Fits A.outer B.outer) :
    Ret B x y :=
  sharp_digits_of_smaller (p.e.fits_film _) w h

lemma ret_sub {u v : p.Sheet} (h : Ret A u v)
    (hx : u.full ≤ x.full) (hxy : x.full ≤ y.full) (hy : y.full ≤ v.full) :
    Ret A x y :=
  (digits_lens (p.e.fits_film A)).sub h hx hxy hy

lemma ret_trans {z : p.Sheet} (h : Ret A x y) (k : Ret A y z) : Ret A x z :=
  ⟨h.le.trans k.le, by dlinarith [h.len,k.len]⟩

lemma len_seam (x : p.Sheet) (a : ℕ → ℕ) :
    (x.restrict (p.lower a)).len + (x.restrict (p.upper a)).len = (x.restrict p.strip).len :=
  x.len_split (p.split a)

lemma upper_rest {a : ℕ → ℕ} (h : Ret (p.lower a) x y) :
    x.restrict (p.upper a) = y.restrict (p.upper a) := by
  have full := ret_widen h (p.split a).low.fits
  refine eq_of_len (Roll.peek_mono h.le _) ?_
  dlinarith [((ret_iff ..).mp h).2, ((ret_iff ..).mp full).2,
    len_seam x a, len_seam y a]

lemma lower_rest {a : ℕ → ℕ} (h : Ret (p.upper a) x y) :
    x.restrict (p.lower a) = y.restrict (p.lower a) := by
  have full := ret_widen h (p.split a).high.fits
  refine eq_of_len (Roll.peek_mono h.le _) ?_
  dlinarith [((ret_iff ..).mp h).2, ((ret_iff ..).mp full).2,
    len_seam x a, len_seam y a]

def skate (p : Press) (q : ℤ) (A : Ribbon) : Ribbon :=
  fun n i => (A n i).shift (q * p.s.m n)

lemma skate_len (q : ℤ) (A : Ribbon) (x : p.Sheet) :
    ((slide q x).restrict (p.skate q A)).len = (x.restrict A).len := by
  refine (x.peek_act ?_).len.symm
  apply Eventually.of_forall
  intro j
  have c : Real.exp (p.wind q j.1) = 2 ^ (q * (p.s.m j.1 : ℤ)) := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    rw [wind,p.s.log_k,Real.log_zpow]
    push_cast
    ring
  beta_reduce
  rw [Matrix.smul_one_eq_diagonal,c]
  exact FitsBands.diagonal (A j.1) (fun _ => q * p.s.m j.1)

lemma ret_slide (h : Ret A x y) (q : ℤ) :
    Ret (p.skate q A) (slide q x) (slide q y) := by
  rw [ret_iff] at *
  refine ⟨slide_mono _ h.1, ?_⟩
  rw [skate_len,skate_len,slide_len,slide_len,h.2]
  abel

/-! ## Band estimates -/

lemma ret_rescale {J} (h : Ret (p.e.test J) x y) (q : ℤ)
    (b : ∀ᶠ n in p.e.filter, ∀ i,
      (A n i).lo ≤ (q - J) * p.s.m n ∧ (q + J) * p.s.m n ≤ (A n i).hi) :
    Ret A (slide q x) (slide q y) := by
  refine ret_widen (ret_slide h q) ?_
  filter_upwards [p.e.eventually_fst.mpr b] with j hj i
  have e : Nat.log 2 (p.e.s j.1).k = p.s.m j.1 := Nat.log_pow (by decide) _
  change p.skate q (p.e.test J) j.1 i ≤ A j.1 i
  simp only [skate,test,testBand,e,Band.symm,Band.shift]
  constructor
  · apply (hj i).1.trans
    dsimp; exact le_of_eq (by ring)
  · apply le_trans _ (hj i).2
    dsimp; exact le_of_eq (by ring)

lemma pages_lo {q : ℤ} (h : -(p.ℓ : ℤ) ≤ q) (n) :
    (p.pages n).lo ≤ (q:ℤ) * p.s.m n := by
  simp only [pages,Cal.band,Nat.cast_mul,← neg_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma pages_hi {q : ℤ} (h : q ≤ p.r) (n) :
    q * p.s.m n ≤ (p.pages n).hi := by
  simp only [pages,Cal.band,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma held_slide {J} (h : Ret (p.e.test J) x y)
    (q : ℤ) (hl : -(p.ℓ : ℤ) ≤ q - J) (hr : q + J ≤ p.r) :
    Held (slide q x) (slide q y) :=
  ret_rescale h q (Eventually.of_forall fun _ _ => ⟨pages_lo hl _,pages_hi hr _⟩)

section

variable (F : p.e.Frame N C W)
include F

lemma ret_lo :
    Ret (p.e.test (resolution N)) (W (-N) (-N)) (W 0 0) := by
  have m := F.grid.mem F.grid.zero F.grid.zero
  exact ret_sub F.grid.retain le_rfl m.1 m.2

lemma ret_hi :
    Ret (p.e.test (resolution N)) (W 0 0) (W N N) := by
  have m := F.grid.mem F.grid.zero F.grid.zero
  exact ret_sub F.grid.retain m.1 m.2 le_rfl

lemma lit_lo (q : ℤ) (hm : m ≤ p.breadth)
    (hl : -(p.ℓ : ℤ) ≤ q - resolution N) (hr : q + resolution N ≤ m - (p.ℓ : ℤ)) :
    Lit (slide q (W (-N) (-N))) m 0 := by
  refine lit_of_upper hm
    ((upper_rest (ret_rescale (ret_lo F) q ?_)).trans (marker_upper F hm ?_))
  · filter_upwards [fits_step hm] with n hn i
    refine ⟨pages_lo hl n, ?_⟩
    rw [lower_hi hn,seam_step]
    exact mul_le_mul_of_nonneg_right hr (by positivity)
  · exact_mod_cast show q ≤ m - (p.ℓ : ℤ) by omega

lemma dimmed_hi (q : ℤ) (hm : m ≤ p.breadth)
    (hl : m - (p.ℓ : ℤ) ≤ q - resolution N) (hr : q + resolution N ≤ p.r) :
    Dimmed (slide q (W N N)) m 0 := by
  refine dimmed_of_lower hm
    ((lower_rest (ret_rescale (ret_hi F) q ?_)).symm.trans (marker_lower F hm ?_))
  · filter_upwards [fits_step hm] with n hn i
    refine ⟨?_, pages_hi hr n⟩
    rw [upper_lo hn,seam_step]
    exact mul_le_mul_of_nonneg_right hl (by positivity)
  · exact_mod_cast show m - (p.ℓ : ℤ) ≤ q by omega

lemma held_marker (H : ℕ) (hl : H ≤ p.ℓ) (hr : H ≤ p.r) :
    Held (slide H (W 0 0)) (slide (-H) (W 0 0)) := by
  rw [held_iff]
  refine ⟨slide_anti (by simp) _, ?_⟩
  rw [slide_len,slide_len]
  have a := marker_bite F (m := p.ℓ + H) (q := H)
    (by unfold breadth; omega) (by push_cast; ring)
  have b := marker_bite F (m := p.ℓ - H) (q := -H)
    (by unfold breadth; omega) (by rw [Nat.cast_sub hl]; ring)
  dlinarith [a,b,bite_top_sub (slide H (W 0 0)) (slide (-H) (W 0 0))]

lemma held_wide (H : ℕ) (hl : H + resolution N ≤ p.ℓ) (hr : H + resolution N ≤ p.r) :
    Held (slide H (W (-N) (-N))) (slide (-H) (W N N)) := by
  have a := held_slide (ret_lo F) H (by omega) (by omega)
  have b := held_slide (ret_hi F) (-H) (by omega) (by omega)
  push_cast at a b
  exact ret_trans a (ret_trans (held_marker F H (by omega) (by omega)) b)

lemma extra_bite (hl : resolution N ≤ p.ℓ) (hr : resolution N ≤ p.r) :
    bite (W 1 1) ⊤ = p.d (2*(p.r + (1:ℝ))) := by
  have h := held_slide (ret_hi F) 0 (by omega) (by omega)
  simp only [Int.cast_zero,slide_zero] at h
  have hb := marker_bite F (m := p.ℓ) (q := 0) (by unfold breadth; omega) (by simp)
  rw [slide_zero] at hb
  have le : (W 0 0).full ≤ (W 1 1).full :=
    F.grid.mono F.grid.zero.1 F.grid.zero.1 F.grid.one.2 F.grid.one.2 zero_le_one zero_le_one
  have m := ret_sub h le_rfl le (F.grid.mem F.grid.one F.grid.one).2
  have t := bite_top_sub (W 0 0) (W 1 1)
  rw [((held_iff ..).mp m).2, F.grid.len F.grid.one F.grid.one] at t
  rw [show Span.core.width = 1/2 by norm_num] at t
  dlinarith [t,hb]
end

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.POend.Press
