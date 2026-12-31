module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Support
public import OAI.Probability.Langlands.Cov.Hot
import OAI.Probability.Langlands.Cov.HotOrder

/-!
# Covariance saturation

We work directly with reward saturation in place of incidence. The one-base test suffices by concavity. Support
from saturation is a workhorse: saturated rays supply lower bounds for
the reward of *any* probe whose thermal pairing against the saturated probe
is known.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal

open Filter _root_.Matrix EN Probability.Langlands.Cov

variable {m n : Type} [Fintype m] [Fintype n]

lemma On.rank {M : Matrix n m ℂ} (h : On M) : M.rank = Fintype.card n := by
  rw [Matrix.rank, LinearMap.range_eq_top.mpr (show Function.Surjective M.mulVecLin from h)]
  simp

omit [Fintype m] in
lemma Into.rank {M : Matrix m n ℂ} (h : Into M) : M.rank = Fintype.card n := by
  rw [Matrix.rank, LinearMap.finrank_range_of_inj
    (show Function.Injective M.mulVecLin from h), Module.finrank_pi]

variable [DecidableEq m]

section
variable [DecidableEq n]

omit [DecidableEq m] in
lemma on_fromCols_one {R : Type} [CommRing R] (A : Matrix n m R) :
    On (fromCols A (1 : Matrix n n R)) := by
  simpa only [graph,neg_neg] using on_graph (-A)

omit [Fintype m] [DecidableEq m] in
lemma into_fromRows_one {R : Type} [CommRing R] (B : Matrix m n R) :
    Into (fromRows B (1 : Matrix n n R)) := by
  intro x y h
  ext i
  simpa only [fromRows_mulVec, Sum.elim_inr, one_mulVec] using congrFun h (.inr i)

end

lemma hotBound_iff (f : Point m → ℝ) (a : ℝ) (M : Matrix n m ℂ) :
    HotBound (-f) a M ↔ ∀ x s, 0 ≤ s →
      a*s*Fintype.card n ≤ f (hot x M s) - f x := by
  constructor
  · intro h x s hs
    rw [← x.frame_smul_one, hot_frame]
    have := h x.frame _ (rowProj_proj _) s hs
    simp only [Pi.neg_apply] at this
    linarith
  · intro h F H hH s hs
    rw [Pi.neg_apply,Pi.neg_apply,hH.eq_proj, ← hot_frame]
    linarith [h (F • 1) s hs]

lemma coldBound_iff (f : Point m → ℝ) (a : ℝ) (M : Matrix m n ℂ) :
    ColdBound (-f) a M ↔ ∀ x s, 0 ≤ s →
      -a*s*Fintype.card n ≤ f (cold x M s) - f x := by
  constructor
  · intro h x s hs
    rw [← x.frame_smul_one, cold_frame]
    have := h x.frame _ (rowProj_proj _) s hs
    simp only [Pi.neg_apply] at this
    linarith
  · intro h F H hH s hs
    rw [Pi.neg_apply,Pi.neg_apply,hH.eq_proj, ← cold_frame]
    linarith [h (F • 1) s hs]

variable {I : Type} {q : Filter I} {G : I → Geo finiteKit} {r : ℝ}
  {W : I → Type} [∀ i, CommRing (W i)]
  {L : I → Lab finiteKit} {t : Probes L} {j : Reward L m} {p : Ports L m W}

private lemma transfer (hj : JLaw q G r j) (hr : 0 < r)
    (ht : Moderate q G t)
    (x y : Point m) (X Y : ℝ → Point m) (b : ℝ)
    (hx : ∀ s, 0 ≤ s → b*s ≤ j t (X s) - j t x)
    (hline : ∀ s u, line y (Y s) u = Y (s*u))
    {D : ℝ} (hd : ∀ s, 0 ≤ s → dist (Y s) (X s) ≤ D)
    (s : ℝ) (hs : 0 ≤ s) :
    b*s ≤ j t (Y s) - j t y := by
  obtain ⟨c,hc⟩ := hj.exists_lip hr ht
  let E := |c| * D + (j t y - j t x)
  let d := j t (Y s) - j t y
  by_contra! hneg
  have gap : 0 < b*s - d := sub_pos.mpr hneg
  obtain ⟨z,hz⟩ := exists_gt (max 1 (E/(b*s - d)))
  obtain ⟨hz, hz'⟩ := max_lt_iff.mp hz
  have hz0 : 0 < z := by positivity
  have hy := hj.concave ht y (Y (s*z)) z⁻¹ ⟨by positivity, inv_le_one_of_one_le₀ hz.le⟩
  rw [hline,mul_inv_cancel_right₀ hz0.ne'] at hy
  have h₁ : j t (Y (s*z)) - j t y ≤ z*d := by
    rw [← inv_mul_le_iff₀ hz0]
    unfold d
    linarith only [hy]
  have h₂ : j t (X (s*z)) - j t (Y (s*z)) ≤ |c| * D :=
    ((abs_le.mp (hc _ _)).2).trans (mul_le_mul (le_abs_self c) (hd _ (by positivity))
      (Point.dist_nonneg ..) (abs_nonneg _))
  rw [div_lt_iff₀ gap] at hz'
  unfold E at hz'
  linarith only [h₁,h₂,hz',hx (s*z) (by positivity)]

lemma satHot_iff (j : Reward L m) (p : Ports L m W)
    (A : ∀ i, Matrix n m (W i)) (M : Matrix n m ℂ) :
    SatHot j p A M ↔ ∀ a, 0 ≤ a → ∀ x s, 0 ≤ s →
      a*s*Fintype.card n ≤
      j (fun i ↦ heat (p i) (A i) a) (hot x M s) - j (fun i ↦ heat (p i) (A i) a) x := by
  simp only [SatHot,hotBound_iff]

lemma satCold_iff (j : Reward L m) (p : Ports L m W)
    (A : ∀ i, Matrix m n (W i)) (M : Matrix m n ℂ) :
    SatCold j p A M ↔ ∀ a, 0 ≤ a → ∀ x s, 0 ≤ s →
      a*s*Fintype.card n ≤
      j (fun i ↦ cool (p i) (A i) a) (cold x M s) - j (fun i ↦ cool (p i) (A i) a) x := by
  simp only [SatCold,coldBound_iff,neg_neg]

variable [∀ i, Finite (W i)]

lemma SatHot.of_point (hj : JLaw q G r j) (hr : WordRate q G r W)
    {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ} (hA : ∀ᶠ i in q, On (A i))
    (x : Point m)
    (h : ∀ a, 0 ≤ a → ∀ s, 0 ≤ s → a*s*Fintype.card n ≤
      j (fun i ↦ heat (p i) (A i) a) (hot x M s) - j (fun i ↦ heat (p i) (A i) a) x) :
    SatHot j p A M := by
  rw [satHot_iff]
  intro a ha y s hs
  rw [mul_right_comm]
  refine transfer hj hr.pos (hr.moderate_heat p hA ha) x y (hot x M) (hot y M)
    _ ?_ ?_ (fun _ hu => hot_dist_le M _ _ hu) s hs
  · intro u hu; rw [mul_right_comm]; exact h a ha u hu
  · intro s u; simpa using line_hot y M 0 s u

lemma SatCold.of_point (hj : JLaw q G r j) (hr : WordRate q G r W)
    {A : ∀ i, Matrix m n (W i)} {M : Matrix m n ℂ} (hA : ∀ᶠ i in q, Into (A i))
    (x : Point m)
    (h : ∀ a, 0 ≤ a → ∀ s, 0 ≤ s → a*s*Fintype.card n ≤
      j (fun i ↦ cool (p i) (A i) a) (cold x M s) - j (fun i ↦ cool (p i) (A i) a) x) :
    SatCold j p A M := by
  rw [satCold_iff]
  intro a ha y s hs
  rw [mul_right_comm]
  refine transfer hj hr.pos (hr.moderate_cool p hA ha) x y (cold x M) (cold y M)
    _ ?_ ?_ (fun _ hu => cold_dist_le M _ _ hu) s hs
  · intro u hu; rw [mul_right_comm]; exact h a ha u hu
  · intro s u; simpa using line_cold y M 0 s u

variable [q.NeBot]

lemma SatHot.support
    {A : ∀ i, Matrix n m (W i)} {M : Matrix n m ℂ} (h : SatHot j p A M)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    (hA : ∀ᶠ i in q, On (A i)) (hM : On M)
    (ht : Moderate q G t)
    {b : ℝ} (hb : ∀ a, 0 ≤ a → ∀ᶠ i in q, Beam (G i) (heat (p i) (A i) a) (t i) (a*b*r))
    (x : Point m) {s : ℝ} (hs : 0 ≤ s) :
    s*b ≤ j t (hot x M s) - j t x := by
  rw [satHot_iff] at h
  apply hj.support hr.pos ht hs (Nat.cast_nonneg (Fintype.card n)) _ _
    (fun a ha => hr.moderate_heat p hA ha) _ (fun a ha => h a ha _ _ hs) hb
  · apply (sq_eq_sq₀ (Point.dist_nonneg ..) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simpa [hM.rank] using dist_hot_sq x M 0 s
  · intro a ha
    filter_upwards [hr.reg (n := n),hA] with i hi hiA
    rw [← hi]
    exact hiA.beam _ ha ha

lemma SatCold.support
    {A : ∀ i, Matrix m n (W i)} {M : Matrix m n ℂ} (h : SatCold j p A M)
    (hj : JLaw q G r j) (hr : WordRate q G r W)
    (hA : ∀ᶠ i in q, Into (A i)) (hM : Into M)
    (ht : Moderate q G t)
    {b : ℝ} (hb : ∀ a, 0 ≤ a → ∀ᶠ i in q, Beam (G i) (cool (p i) (A i) a) (t i) (a*b*r))
    (x : Point m) {s : ℝ} (hs : 0 ≤ s) :
    s*b ≤ j t (cold x M s) - j t x := by
  rw [satCold_iff] at h
  apply hj.support hr.pos ht hs (Nat.cast_nonneg (Fintype.card n)) _ _
    (fun a ha => hr.moderate_cool p hA ha) _ (fun a ha => h a ha _ _ hs) hb
  · apply (sq_eq_sq₀ (Point.dist_nonneg ..) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simpa [hM.rank] using dist_cold_sq x M 0 s
  · intro a ha
    filter_upwards [hr.reg (n := n),hA] with i hi hiA
    rw [← hi]
    exact hiA.beam _ ha ha

end OAI.NumberTheory.Langlands.BlochKato.Cal
