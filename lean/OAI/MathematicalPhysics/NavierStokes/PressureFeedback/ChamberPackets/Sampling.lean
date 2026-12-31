module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ChamberPackets.TransferringQCEstimates
public import OAI.Analysis.Calculus.JetBounds.Interpolation
public import OAI.Analysis.Calculus.JointSpatial.TimeDependence
import OAI.Analysis.VectorCalculus.RayIntegrals

/-!
# Sampling

QC interpolation with a very poor high-order bound. Costs are polynomial
in depth per recovered string letter. We recover through half depth
provided the ratio of crude and sharp budgets fits an exponential in
depth. We can also absorb a sampling cost if a single angular slice
is sharp and all angles are close to it in the generators' geometry:
estimate the difference from one angle to another by interpolation
against the current bound, times a small distance.

Some highlights:

* `line_tap`: abstract engine using repeated 1D interpolation
  (`Calculus.JetBounds.JetBoundOn.interp_log`) along the generators. We need only values
  reachable within a sum-of-coefficients budget (`Reach`).
* `QC.tap_value`, `QC.tap_slice`: recover generator strings
  with either sup or Hölder-jet prices.
* `QC.interp_shrink`: shrinking generators pays the interpolation cost.
* `QC.tap_dist`, `QC.tap_reach`, `QC.tap_move`: interpolated estimates
  for derivatives and differences.
* `Covers.value`, `Covers.slices`: absorption.
* `Covers.suppress`: if we can do this with pure angular generators,
  we can make *all* slices agree up to an exponentially small error.
* `Covers.of_gap`, `Camera.covers_of_shape`: our 19 angles. A large
  gap lets a short joint move advance each angle as desired to good
  accuracy; pay small pure-angle moves for exact results.

Not a Fourier support assumption in those nineteen angles; for Fourier
in the single probe, see the mode API.
-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.Calculus.JointSpatial
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace PressureFeedback.ChamberPackets
open scoped FastNormed FastVector FastPacket

variable {X B E Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {ι : Type*} {p : CostBounds} {k n : ℕ} {A C : ℝ}

/-- `Reach g z r`: move by `z` using the generators with sum of
absolute coefficients ≤ `r`. -/
inductive Reach (g : ι → X) : X → ℝ → Prop where
  | zero {d} (hd : 0 ≤ d) : Reach g 0 d
  | step {x d e} (hx : Reach g x d) (i : ι) (t : ℝ) (ht : d + |t| ≤ e) :
      Reach g (x + t • g i) e

theorem Reach.mono {g : ι → X} {x d e} (h : Reach g x d) (hd : d ≤ e) :
    Reach g x e := by
  cases h with
  | zero h => exact .zero (h.trans hd)
  | step h i t ht => exact .step h i t (ht.trans hd)

section

variable {g : ι → X}

theorem Reach.sum {κ : Type*} (s : Finset κ) (a : κ → ℝ) (j : κ → ι) :
    Reach g (∑ i ∈ s, a i • g (j i)) (∑ i ∈ s, |a i|) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (g := g) le_rfl)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, add_comm, Finset.sum_insert hi, add_comm |a i|]
    exact ih.step _ _ le_rfl

theorem Reach.repr [Fintype ι] {x r} (h : Reach g x r) :
    ∃ a : ι → ℝ, x = ∑ i, a i • g i ∧ ∑ i, |a i| ≤ r := by
  classical
  induction h with
  | zero hd => exact ⟨fun _ => 0, by simp, by simpa⟩
  | step _ i t ht ih =>
    obtain ⟨a, hx, ha⟩ := ih
    refine ⟨fun j => a j + if i = j then t else 0, ?_, ?_⟩
    · simp [hx, add_smul, Finset.sum_add_distrib, ite_smul]
    · apply le_trans (Finset.sum_le_sum fun _ _ => abs_add_le ..)
      rw [Finset.sum_add_distrib]
      simpa [apply_ite abs] using (add_le_add_left ha |t|).trans ht

/-- Test a linear map on the generators to control it on reachable vectors. -/
theorem Reach.map {x : X} {r} (h : Reach g x r)
    (L : X →L[ℝ] E) (ha : 0 ≤ A) (hg : ∀ i, ‖L (g i)‖ ≤ A) :
    ‖L x‖ ≤ r * A := by
  induction h with
  | zero hd => simpa using mul_nonneg hd ha
  | step _ i t ht ih =>
    rw [map_add, map_smul]
    refine (norm_add_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_right ht ha))
    rw [add_mul, norm_smul]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _))

theorem Reach.nonneg {z r} (h : Reach g z r) : 0 ≤ r := by
  induction h with
  | zero hd => exact hd
  | step _ i t ht ih => exact (add_nonneg ih (abs_nonneg _)).trans ht

theorem gdirs_scale (g : ι → X) (r : ℝ) (l) {f : X → E} (hf : ContDiff ℝ ∞ f) :
    gdirs (r • g) l f = fun x => r ^ l.length • gdirs g l f x := by
  funext x
  rw [gdirs_iter _ _ _ hf, gdirs_iter _ _ _ hf]
  simp [Function.comp_def, ContinuousMultilinearMap.map_smul_univ]

end

/-- Cost per recovered derivative. -/
def dirCost (n : ℕ) : ℝ := 12 * ((n : ℝ) / 2) ^ 25 * n

/-- Interpolation room: crude bound A, base bound C. -/
structure Gap (n : ℕ) (A C : ℝ) : Prop where
  large : 4 ≤ n
  base : 0 ≤ C
  cap : ((n : ℝ) + 1) * A ≤ C * Real.exp (n / 4)

theorem dirCost_ge (hn : 4 ≤ n) : (n : ℝ) ≤ dirCost n := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  exact le_mul_of_one_le_left (by positivity)
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith)))

theorem Gap.scale (h : Gap n A C) {q : ℝ} (hq : 0 ≤ q) :
    Gap n (A * q) (C * q) :=
  ⟨h.large, mul_nonneg h.base hq,
    by rw [← mul_assoc, mul_right_comm C]; exact mul_le_mul_of_nonneg_right h.cap hq⟩

/-- Cost for the first derivative at the Hölder-jet level. -/
def tapFee (k n : ℕ) : ℝ := (k + 1 : ℝ) * dirCost n

theorem dirCost_pos (hn : 4 ≤ n) : 0 < dirCost n :=
  lt_of_lt_of_le (by positivity) (dirCost_ge hn)

theorem tapFee_pos (hn : 4 ≤ n) : 0 < tapFee k n :=
  mul_pos (by positivity) (dirCost_pos hn)

theorem Gap.weaken (h : Gap n A C) {D} (hd : C ≤ D) : Gap n A D :=
  ⟨h.large, h.base.trans hd, h.cap.trans (by gcongr)⟩

/-! ## Line interpolation -/

open Metric

/-- The data are successive derivatives; no additional joint
regularity is needed here. -/
private def LineLaw (g : ι → X) (u : List ι → X → E) :=
  ∀ x i l (t : ℝ), HasDerivAt (fun s => u l (x + s • g i)) (u (i :: l) (x + t • g i)) t

section

variable {u : List ι → X → E} {g : ι → X}

/-- Crude jet of `u l` in the line variable.
On shortening the string we have more derivatives available; here we
write an explicit budget at each depth. Factorials from QC are paid
just by radius 1/n and one factor of `dirCost` per letter of `l`. -/
private theorem line_jet (hn : 4 ≤ n) (hd : LineLaw g u) (x : X) (i : ι) (t : ℝ)
    (h : ∀ l : List ι, l.length ≤ n →
      ‖u l (x + t • g i)‖ ≤ l.length.factorial * A)
    (l : List ι) (j : ℕ) (hl : j + l.length ≤ n) :
    JetBoundAt j 2 (n : ℝ)⁻¹ (fun s : ℝ => u l (x + s • g i)) t
      (((n : ℝ) + 1) * ((dirCost n) ^ l.length * A)) := by
  let f l (s : ℝ) := u l (x + s • g i)
  have der l : deriv (f l) = f (i :: l) := funext fun s => (hd x i l s).deriv
  have ff (a : ℕ) : iteratedDeriv a (f l) = f (List.replicate a i ++ l) := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [iteratedDeriv_succ, ih, der, List.replicate_succ]; rfl
  have sf : ContDiff ℝ j (f l) := by
    rw [← WithTop.coe_natCast]
    exact contDiff_of_differentiable_iteratedDeriv fun a _ => by
      rw [ff]; exact fun s => (hd x i _ s).differentiableAt
  have ha : 0 ≤ A := by simpa using (norm_nonneg _).trans (h [] (Nat.zero_le _))
  have hn' : 0 < (n : ℝ) := by positivity
  have := dirCost_pos hn
  apply (jetAt_of_terms sf.contDiffAt (fun _ => dirCost n ^ l.length * A) ?_).weaken
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    gcongr; omega
  · intro a haj
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, ff]
    have hal : a + l.length ≤ n := by omega
    have hf : ‖f (List.replicate a i ++ l) t‖ ≤ (a + l.length).factorial * A := by
      simpa [f] using h (List.replicate a i ++ l) (by simpa)
    have hw : jetWeight 2 (n : ℝ)⁻¹ a ≤ (n : ℝ)⁻¹ ^ a := by
      rw [jetWeight, max_eq_right (by positivity)]
      exact div_le_self (by positivity) (Real.one_le_rpow
        (by exact_mod_cast Nat.factorial_pos _) (by positivity))
    refine (mul_le_mul hw hf (norm_nonneg _) (by positivity)).trans ?_
    rw [inv_pow, inv_mul_le_iff₀ (by positivity), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ ha
    calc
      _ ≤ (n : ℝ) ^ (a + l.length) := by
        exact_mod_cast (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hal _)
      _ ≤ _ := by rw [pow_add]; gcongr; exact dirCost_ge hn

/-- Recover one string estimate on a reachable set. Induct with
domain shrinking by 2/n per letter. If we have recovered `u l`, interpolate
against these cheap values on every segment in one more generator to get
a cheap first derivative (`u (i :: l)`). `Gap` covers the ratio of crude
jet budget to cheap value budget; jet order still ≥ n/2, enough throughout.
`Calculus.JetBounds.JetBoundOn.interp_log` costs a factor 12 in amplitude and `(n/2)^25` on inverse
radius, hence exactly `dirCost` per letter here. -/
private theorem line_tap (hgap : Gap n A C) (hd : LineLaw g u)
    (h : ∀ x, Reach g x 1 → ∀ l : List ι, l.length ≤ n → ‖u l x‖ ≤ l.length.factorial * A)
    (h₀ : ∀ x, Reach g x 1 → ‖u [] x‖ ≤ C)
    (l : List ι) (hl : 2 * l.length ≤ n) :
    ‖u l 0‖ ≤ dirCost n ^ l.length * C := by
  have hn : (4 : ℝ) ≤ n := by exact_mod_cast hgap.large
  have := dirCost_pos hgap.large
  suffices H : ∀ x, Reach g x (1 - 2 * (n : ℝ)⁻¹ * l.length) →
      ‖u l x‖ ≤ dirCost n ^ l.length * C by
    refine H 0 (.zero ?_)
    rw [sub_nonneg, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast hl
  induction l with
  | nil => simpa
  | cons i l ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hl ⊢
    intro x hx
    have next (t : ℝ) (ht : t ∈ closedBall (0 : ℝ) (2 * (n : ℝ)⁻¹)) :
        Reach g (x + t • g i) (1 - 2 * (n : ℝ)⁻¹ * l.length) := by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
      exact hx.step i t (by linarith)
    have hf : JetBoundOn (n - l.length) 2 (n : ℝ)⁻¹ (fun s => u l (x + s • g i))
        (closedBall (0 : ℝ) (2 * (n : ℝ)⁻¹))
        (((n : ℝ) + 1) * (dirCost n ^ l.length * A)) :=
      fun t ht => line_jet hgap.large hd x i t
        (h _ ((next t ht).mono (sub_le_self _ (by positivity)))) l _ (by omega)
    have hjet := hf.interp_log (k := 1) (v := n / 4) (B := dirCost n ^ l.length * C) (by positivity)
      (by linarith) (by
        have : n ≤ 2 * (n - l.length) := by omega
        have : (n : ℝ) ≤ 2 * ((n - l.length : ℕ) : ℝ) := by exact_mod_cast this
        push_cast
        linarith)
      (by rw [mul_left_comm, mul_assoc]; exact mul_le_mul_of_nonneg_left hgap.cap (by positivity))
      (fun t ht => ih (by omega) _ (next t ht))
    have he := hjet.fderiv_le (by positivity) le_rfl
    rw [← norm_deriv_eq_norm_fderiv, (hd x i l 0).deriv, zero_smul, add_zero] at he
    refine he.trans ?_
    apply le_of_eq
    rw [pow_succ' (dirCost n) l.length, show 2 * ((n : ℝ) / 4) = n / 2 by ring]
    generalize dirCost n ^ l.length = w
    unfold dirCost
    rw [div_div_eq_mul_div, div_inv_eq_mul]
    ring

end

section

variable [CompleteSpace E] {g : ι → X} {r : ℝ}

/-- Apply `line_tap` to each weighted derivative in Y; add up.
The LineLaw comes from differentiating under `iteratedFDeriv`. -/
private theorem line_tap_jet (hgap : Gap n A C)
    {u : List ι → X → Y → E} {y : Y}
    (hd : ∀ w, LineLaw g (fun l x => u l x w))
    (hs : ∀ l, ContDiff ℝ ∞ (Function.uncurry (u l)))
    (h : ∀ x, Reach g x 1 → ∀ l : List ι, l.length ≤ n →
      JetBoundAt k 1 r (u l x) y (l.length.factorial * A))
    (h₀ : ∀ x, Reach g x 1 → JetBoundAt k 1 r (u [] x) y C)
    (l : List ι) (hl : 2 * l.length ≤ n) :
    JetBoundAt k 1 r (u l 0) y ((k + 1 : ℝ) * (dirCost n ^ l.length * C)) := by
  have hj := h 0 (.zero zero_le_one) l (by omega)
  apply (jetAt_of_terms hj.smooth (fun _ => dirCost n ^ l.length * C) ?_).weaken
  · simp
  intro j hjk
  have hw : |jetWeight 1 r j| = jetWeight 1 r j := abs_of_nonneg (jetWeight_nonneg ..)
  let v l x := jetWeight 1 r j • iteratedFDeriv ℝ j (u l x) y
  have on m x : ‖v m x‖ = jetWeight 1 r j * ‖iteratedFDeriv ℝ j (u m x) y‖ := by
    rw [show ‖v m x‖ = _ from norm_smul .., Real.norm_eq_abs, hw]
  rw [← on]
  refine line_tap hgap ?_ (fun x hx m hm => (on m x).trans_le ((h x hx m hm).term hjk))
    (fun x hx => (on [] x).trans_le ((h₀ x hx).term hjk)) l hl
  intro x i m t
  apply HasDerivAt.const_smul (jetWeight 1 r j)
    (f := fun s => iteratedFDeriv ℝ j (u m (x + s • g i)) y)
  have hc l : SpatialContDiffOn ∞ (fun s : ℝ => u l (x + s • g i)) (univ ×ˢ univ) :=
    cxOn_of_contDiff ((hs l).comp
      ((contDiff_const.add (contDiff_fst.smul contDiff_const)).prodMk contDiff_snd))
  rw [← hasDerivWithinAt_univ]
  exact time_deriv_iter (hc m) (hc (i :: m)) le_rfl ordConnected_univ isOpen_univ
    (fun w _ s _ => (hd w x i m s).hasDerivWithinAt) (mem_univ _) (mem_univ _) (nat_le_infty _)

/-- Both for pointwise jets and jets of Hölder differences.
For differences the two budgets both pick up the Hölder factor; `Gap` scales. -/
private theorem line_tap_holder (hgap : Gap n A C)
    {u : List ι → X → Y → E} {s : Set Y}
    (hd : ∀ w, LineLaw g (fun l x => u l x w))
    (hs : ∀ l, ContDiff ℝ ∞ (Function.uncurry (u l)))
    (h : ∀ x, Reach g x 1 → ∀ l : List ι, l.length ≤ n →
      EOn p k (u l x) s (l.length.factorial * A))
    (h₀ : ∀ x, Reach g x 1 → EOn p k (u [] x) s C)
    (l : List ι) (hl : 2 * l.length ≤ n) :
    EOn p k (u l 0) s ((k + 1 : ℝ) * (dirCost n ^ l.length * C)) := by
  constructor
  · exact fun y hy => line_tap_jet hgap hd hs (fun x hx m hm => (h x hx m hm).jetOn y hy)
      (fun x hx => (h₀ x hx).jetOn y hy) l hl
  intro hr y hy z hz
  rw [mul_assoc, mul_assoc]
  let v m x w := u m x (y + w) - u m x (z + w)
  refine line_tap_jet (u := v) (hgap.scale (by positivity))
    (fun w x i m t => (hd _ x i m t).sub (hd _ x i m t)) ?_ ?_
    (fun x hx => (h₀ x hx).sub_le hr y hy z hz) l hl
  · intro m
    have H (a : Y) := (hs m).comp
      (contDiff_fst.prodMk ((contDiff_const (c := a)).add contDiff_snd))
    exact (H y).sub (H z)
  · intro x hx m hm
    rw [← mul_assoc]
    exact (h x hx m hm).sub_le hr y hy z hz

end

/-! ## Recover generator bounds -/

private theorem slide_deriv {f : X → E} (hf : ContDiff ℝ ∞ f) (v x : X) (t : ℝ) :
    HasDerivAt (fun s => f (s • v + x)) (gdir v f (t • v + x)) t :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    ((hasDerivAt_smul _ _).add_const x)

section

variable {g : ι → X × B} {s : Set X} {d : Set B} {f : X × B → E}

/-- Spatial stability under the generators. -/
def Stable (g : ι → X × B) (s : Set X) : Prop :=
  ∀ i (t : ℝ), MapsTo (t • (g i).1 + ·) s s

/-- Stability along the whole line through a reachable vector. -/
theorem Stable.sweep (h : Stable g s) {z d} (hz : Reach g z d) (a : ℝ) :
    MapsTo ((a • z).1 + ·) s s := by
  induction hz with
  | zero => intro x hx; simpa
  | step _ i t _ ih =>
    rw [smul_add, ← mul_smul, Prod.fst_add, Prod.smul_fst (p := g i)]
    simp only [add_assoc]
    exact ih.comp (h i (a * t))

theorem Stable.reach (h : Stable g s) {z d} (hz : Reach g z d) :
    MapsTo (z.1 + ·) s s := by
  simpa using h.sweep hz 1

theorem Stable.scale (hs : Stable g s) (r : ℝ) : Stable (r • g) s := by
  intro i t
  simpa only [Pi.smul_apply, Prod.smul_fst, ← mul_smul] using hs i (t * r)

/-- Recover pointwise generator bounds at a box center. -/
theorem QC.tap_value (hgap : Gap n A C) (h : QC p k n g f s d A) (x : X × B)
    (hm : ∀ z, Reach g z 1 → x + z ∈ s ×ˢ d)
    (h₀ : ∀ z, Reach g z 1 → ‖f (x + z)‖ ≤ C)
    (l : List ι) (hl : 2 * l.length ≤ n) :
    ‖gdirs g l f x‖ ≤ dirCost n ^ l.length * C := by
  rw [← add_zero x]
  refine line_tap (u := fun m z => gdirs g m f (x + z)) hgap ?_
    (fun z hz m hm' => (h.bound m hm' _ (hm z hz).2).norm_le (hm z hz).1)
    h₀ l hl
  intro z i m t
  have e q : x + (z + q) = q + (x + z) := by abel
  simp_rw [e]
  exact slide_deriv (smooth_gdirs g m h.smooth) _ _ _

theorem QC.interp_value (hgap : Gap n A C) (h : QC p k n g f s univ A)
    (hs : Stable g s) (h₀ : ∀ x ∈ s, ∀ b, ‖f (x, b)‖ ≤ C)
    (l : List ι) (hl : 2 * l.length ≤ n) {x} (hx : x ∈ s) (b) :
    ‖gdirs g l f (x, b)‖ ≤ dirCost n ^ l.length * C :=
  h.tap_value hgap _ (fun z hz => by rw [add_comm]; exact ⟨hs.reach hz hx, trivial⟩)
    (fun z hz => by rw [add_comm]; exact h₀ _ (hs.reach hz hx) _) l hl

/-- Recover Hölder generator bounds at a box center. -/
theorem QC.tap_slice [CompleteSpace E] (hgap : Gap n A C) (h : QC p k n g f s d A)
    {s' : Set X} (b : B)
    (hs : ∀ z, Reach g z 1 → MapsTo (z.1 + ·) s' s)
    (hd : ∀ z, Reach g z 1 → z.2 + b ∈ d)
    (h₀ : ∀ z, Reach g z 1 → EOn p k (fun x => f (z + (x, b))) s' C)
    (l : List ι) (hl : 2 * l.length ≤ n) :
    EOn p k (slice (gdirs g l f) b) s' ((k + 1 : ℝ) * (dirCost n ^ l.length * C)) := by
  let u m z x := gdirs g m f (z + (x, b))
  rw [show slice (gdirs g l f) b = u l 0 by ext; simp [slice, u]]
  apply line_tap_holder (u := u) hgap _ _ _ h₀ l hl
  · intro x z i m t
    have e q : z + q + (x, b) = q + (z + (x, b)) := by abel
    simp_rw [u, e]
    exact slide_deriv (smooth_gdirs g m h.smooth) _ _ _
  · intro m
    exact (smooth_gdirs g m h.smooth).comp (contDiff_fst.add (contDiff_snd.prodMk contDiff_const))
  · intro z hz m hm
    exact (h.bound m hm _ (hd z hz)).shift (hs z hz)

/-- Interpolate to QC with smaller generators.
Have QC at boosted generators `r • g`; suppose we also have
cheap base slices around parameters `b ∈ d`. Then we have the cheap
QC itself (unboosted, through half depth, at `d`). The empty string
already has the cheap budget; otherwise unboosting absorbs all losses. -/
theorem QC.interp_shrink [CompleteSpace E] {r : ℝ} {m : ℕ} (hgap : Gap n A C)
    (h : QC p k n (r • g) f s univ A) (hs : Stable g s)
    (h₀ : ∀ b ∈ d, ∀ z, Reach (r • g) z 1 → EOn p k (slice f (z.2 + b)) s C)
    (hm : 2 * m ≤ n) (hr : tapFee k n ≤ r) :
    QC p k m g f s d C := by
  have hr' := (tapFee_pos hgap.large).trans_le hr
  refine ⟨hgap.base, h.smooth, fun l hl b hb => ?_⟩
  by_cases hnil : l = []
  · subst l
    simpa using h₀ b hb _ (.zero zero_le_one)
  have maps := fun z hz => (hs.scale r).reach (z := z) (d := 1) hz
  have hj := (h.tap_slice hgap b maps (fun _ _ => trivial)
    (fun z hz => (h₀ b hb z hz).shift (maps z hz)) l (by omega)).const_smul (r ^ l.length)⁻¹
  rw [gdirs_scale _ _ _ h.smooth] at hj
  simp only [slice, inv_smul_smul₀ (pow_ne_zero _ hr'.ne')] at hj
  apply hj.weaken
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity),
    ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hgap.base
  calc
    _ ≤ (tapFee k n) ^ l.length := by
      rw [tapFee, mul_pow]
      have := dirCost_pos hgap.large
      gcongr
      exact le_self_pow₀ (by simp) (List.length_pos_iff.mpr hnil).ne'
    _ ≤ r ^ l.length := pow_le_pow_left₀ (tapFee_pos hgap.large).le hr _
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast Nat.factorial_pos _)

/-! ## Moving along generators -/

variable {z : X × B} {r : ℝ}

theorem Reach.value (hz : Reach g z r) (hs : Stable g s) (hf : ContDiff ℝ ∞ f)
    (ha : 0 ≤ A) (h : ∀ i x, x.1 ∈ s → ‖gdir (g i) f x‖ ≤ A)
    {x : X × B} (hx : x.1 ∈ s) :
    dist (f (z + x)) (f x) ≤ r * A := by
  have hs' q := hs.sweep hz q hx
  rw [dist_eq_norm]
  simpa using norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun q _ => (slide_deriv hf z x q).hasDerivWithinAt)
    (fun q _ => hz.map (fderiv ℝ f (q • z + x)) ha fun i => h i _ (hs' q))

/-- Cost to move along a reachable vector if values are cheap. -/
theorem QC.tap_dist (hgap : Gap n A C) (h : QC p k n g f s univ A)
    (hs : Stable g s) (h₀ : ∀ x ∈ s, ∀ b, ‖f (x, b)‖ ≤ C)
    (hz : Reach g z r) {x : X × B} (hx : x.1 ∈ s) :
    dist (f (z + x)) (f x) ≤ r * (dirCost n * C) := by
  refine hz.value hs h.smooth (mul_nonneg (dirCost_pos hgap.large).le hgap.base) ?_ hx
  intro i y hy
  exact (h.interp_value hgap hs h₀ [i] (le_trans (by simp) hgap.large) hy y.2).trans (by simp)

theorem Reach.eOn {v} (h : Reach g v r) {b}
    (ha : 0 ≤ A) (hg : ∀ i, EOn p k (slice (gdir (g i) f) b) s A) :
    EOn p k (slice (gdir v f) b) s (r * A) := by
  induction h with
  | zero hd =>
    unfold slice gdir
    simp only [map_zero]
    exact HolderJetOn.zero.weaken (mul_nonneg hd ha)
  | step _ i t ht ih =>
    unfold slice gdir
    simp only [map_add, map_smul]
    apply (ih.add ((hg i).const_smul t)).weaken
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right ht ha

variable [CompleteSpace E]

/-- Cost of the directional derivative in a reachable vector
if slices are cheap. -/
theorem QC.tap_reach (hgap : Gap n A C) (h : QC p k n g f s univ A)
    (hs : Stable g s) (h₀ : ∀ b, EOn p k (slice f b) s C)
    (hz : Reach g z r) (b) :
    EOn p k (slice (gdir z f) b) s (r * (tapFee k n * C)) := by
  refine hz.eOn (mul_nonneg (tapFee_pos hgap.large).le hgap.base) fun i => ?_
  simpa only [List.length_singleton, pow_one, tapFee, mul_assoc] using!
    h.tap_slice hgap b (fun _ hx => hs.reach hx) (fun _ _ => trivial)
      (fun x hx => (h₀ (x.2 + b)).shift (hs.reach hx)) [i] (le_trans (by simp) hgap.large)

/-- Hence cost to move, by integrating along the segment. -/
theorem QC.tap_move (hgap : Gap n A C) (h : QC p k n g f s univ A)
    (hs : Stable g s) (h₀ : ∀ b, EOn p k (slice f b) s C)
    (hz : Reach g z r) (b) :
    EOn p k (fun x => f (z + (x, b)) - f (x, b)) s (r * (tapFee k n * C)) := by
  let w (q : ℝ) x := q • z + (x, b)
  simpa only [w, zero_smul, one_smul, zero_add] using
    HolderJetOn.path (fun q x => f (w q x)) (fun q x => gdir z f (w q x))
      (fun q x => slide_deriv h.smooth z (x, b) q)
      ((smooth_gdir z h.smooth).comp
        ((contDiff_fst.smul contDiff_const).add (contDiff_snd.prodMk contDiff_const)))
      (fun q _ => (h.tap_reach hgap hs h₀ hz ((q • z).2 + b)).shift (hs.sweep hz q))

end

/-! ## Sampling in periodic angles -/

variable {g : ι → World} {s : Set R3} {f : World → E} {r : ℝ}

/-- Short paths between any angles, allowing spatial shifts. -/
def Covers (g : ι → World) (r : ℝ) : Prop :=
  ∀ b b' : Ang, ∃ z, Reach g z r ∧ ∀ i, ∃ n : ℤ, (z.2 + b) i = b' i + n

private theorem Gap.absorb {fee} {P} (h : Gap n A C) (hr : r * fee ≤ 1 / 2)
    (hp : AbsorptionTest P) (ha : P A) (improve : ∀ D, Gap n A D → P D → P (C + r * (fee * D))) :
    P (2 * C) := by
  refine hp.absorb_half ⟨_, ha⟩ fun D hD hd => ?_
  have g := h.weaken (D := D) (by linarith [h.base])
  refine hp.mono (improve D g hd) ?_
  rw [← mul_assoc]
  linarith [mul_le_mul_of_nonneg_right hr g.base]

/-- Value sampling. A sharp bound at one angle implies nearly
as sharp a bound at every angle, by absorption: given a current
bound `D`, moving from any angle to the good one (allowing spatial shift)
costs ≤ D/2 by `QC.tap_dist`. -/
theorem Covers.value (hc : Covers g r) (hr : r * dirCost n ≤ 1 / 2) (hgap : Gap n A C)
    (h : QC p k n g f s univ A) (hs : Stable g s) (hf : Cyclic f)
    (a : Ang) (ha : ∀ x ∈ s, ‖f (x, a)‖ ≤ C) :
    ∀ b x, x ∈ s → ‖f (x, b)‖ ≤ 2 * C := by
  have price : AbsorptionTest (fun D => ∀ b x, x ∈ s → ‖f (x, b)‖ ≤ D) :=
    .all fun _ => .boundsOn _ _
  refine hgap.absorb hr price (fun b _ hx => (h.eOn (mem_univ b)).norm_le hx) ?_
  intro D g hD b x hx
  obtain ⟨z, hz, he⟩ := hc b a
  calc
    _ ≤ ‖f (z + (x, b))‖ + dist (f (z + (x, b))) (f (x, b)) := by
      simpa using dist_triangle 0 (f (z + (x, b))) (f (x, b))
    _ ≤ _ := add_le_add
      (show ‖f (z.1 + x, z.2 + b)‖ ≤ C by rw [hf _ _ _ he]; exact ha _ (hs.reach hz hx))
      (h.tap_dist g hs (fun y hy b => hD b y hy) hz hx)

/-- Hölder-jet sampling. Same absorption, now with `QC.tap_move`. -/
theorem Covers.slices [CompleteSpace E]
    (hc : Covers g r) (hr : r * tapFee k n ≤ 1 / 2) (hgap : Gap n A C)
    (h : QC p k n g f s univ A) (hs : Stable g s) (hf : Cyclic f)
    (a : Ang) (ha : EOn p k (slice f a) s C) :
    ∀ b, EOn p k (slice f b) s (2 * C) := by
  have price : AbsorptionTest (fun D => ∀ b, EOn p k (slice f b) s D) :=
    .all fun _ => HolderJetOn.priceTest
  refine hgap.absorb hr price (fun b => h.eOn (mem_univ b)) ?_
  intro D gap hD b
  obtain ⟨z, hz, he⟩ := hc b a
  have target : slice f (z.2 + b) = slice f a := funext fun x => hf x _ _ he
  have piece : EOn p k (fun x => f (z + (x, b))) s C :=
    (target.symm ▸ ha : EOn p k (slice f (z.2 + b)) s C).shift (hs.reach hz)
  simpa only [sub_sub_cancel] using! piece.sub (h.tap_move gap hs hD hz b)

/-- Pure angle generators force near independence if short paths cover.
This is where a far-field error can be made exponentially small.
Subtract a fixed slice; QC for it is immediate. -/
theorem Covers.suppress [CompleteSpace E]
    (hc : Covers g r) (hr : r * tapFee k n ≤ 1 / 2) (hgap : Gap n (A + A) C)
    (h : QC p k n g f s univ A) (hg : ∀ i, (g i).1 = 0) (hf : Cyclic f) (b a : Ang) :
    EOn p k (fun x => f (x, b) - f (x, a)) s (2 * C) := by
  have hs : Stable g s := by intro i t x hx; simpa [hg]
  rcases s.eq_empty_or_nonempty with rfl | hs'
  · exact HolderJetOn.empty
  have hu : QC p k n g (fun z => f (z.1, a)) s univ A :=
    QC.of_spatial (.id ℝ R3) hg (smooth_slice h.smooth a) (h.eOn (mem_univ a)) hs'
  refine hc.slices hr hgap (h.sub hu) hs
    (fun x b b' he => congrArg (· - f (x, a)) (hf x b b' he)) a ?_ b
  unfold slice
  simp only [sub_self]
  exact HolderJetOn.zero.weaken hgap.base

/-! ## Constructing short paths

One angle advances much faster than its predecessor along a
horizontal generator. Move along the generator to match one
angle at a time (ignoring later angles and making small errors in
earlier ones). At the end, use pure angle generators for corrections.
-/

private theorem next_angle (x y d : ℝ) (hd : d ≠ 0) :
    ∃ u : ℝ, |u| ≤ 1 / |d| ∧ ∃ n : ℤ, x + u * d = y + n := by
  let n := ⌊x - y⌋
  refine ⟨(y + n - x) / d, ?_, n, ?_⟩
  · rw [abs_div]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    unfold n
    exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x - y)],
      by linarith [Int.floor_le (x - y)]⟩
  · rw [div_mul_cancel₀ _ hd]
    ring

private theorem approximate_angles (d ε b b' : Ang) {δ : ℝ}
    (he : ∀ i, 0 ≤ ε i)
    (hl : ∀ i, d i ≠ 0) (hδ : ∀ i, 1 / |d i| ≤ δ)
    (hgap : ∀ i j, i < j → (1 / |d j|) * |d i| ≤ ε i) (l : ℕ) (h : l ≤ 19) :
    ∃ t : ℝ, |t| ≤ l * δ ∧ ∀ i : AngIdx, (i : ℕ) < l →
      ∃ z : ℤ, |t * d i + b i - (b' i + z)| ≤ l * ε i := by
  induction l with
  | zero => exact ⟨0, by simp⟩
  | succ l ih =>
    obtain ⟨t, ht, hb⟩ := ih (by omega)
    let j : AngIdx := ⟨l, h⟩
    obtain ⟨u, hu, z, hz⟩ := next_angle (t * d j + b j) (b' j) (d j) (hl j)
    rw [Nat.cast_succ]
    refine ⟨t + u, (abs_add_le ..).trans (by linarith [hδ j]), ?_⟩
    intro i hi
    rcases lt_or_eq_of_le (show (i : ℕ) ≤ l by omega) with hi | hi
    · obtain ⟨m, hm⟩ := hb i hi
      refine ⟨m, ?_⟩
      have hu' : |u * d i| ≤ ε i := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right hu (abs_nonneg _)).trans (hgap i j hi)
      rw [abs_le] at *
      constructor <;> linarith
    · obtain rfl : i = j := Fin.ext hi
      refine ⟨z, ?_⟩
      rw [abs_le]
      constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (he j), he j]

/-- The covering property if we have a generator with big
increments and good gaps, plus generators targeting individual angles.
Here `a` gives the angle increments of these individual generators;
`δ` is a smallness target for reach cost. -/
theorem Covers.of_gap (u : ι) (v : AngIdx → ι) (a : Ang) {δ : ℝ}
    (ha : ∀ i, 0 < a i) (hv : ∀ i, (g (v i)).2 = Pi.single i (a i))
    (hd : 0 ≤ δ) (hr : 400 * δ ≤ r)
    (hl : ∀ i, (g u).2 i ≠ 0)
    (hδ : ∀ i, 1 / |(g u).2 i| ≤ δ)
    (hgap : ∀ i j, i < j → (1 / |(g u).2 j|) * |(g u).2 i| ≤ δ * a i) :
    Covers g r := by
  intro b b'
  obtain ⟨t, ht, hb⟩ := approximate_angles (g u).2 (fun i => δ * a i) b b'
    (fun i => mul_nonneg hd (ha i).le) hl hδ hgap 19 le_rfl
  push_cast at ht hb
  choose z hz using fun i => hb i i.isLt
  let α i := -(t * (g u).2 i + b i - (b' i + z i)) / a i
  have ha' i : |α i| ≤ 19 * δ := by
    unfold α
    rw [abs_div, abs_neg, abs_of_pos (ha i), div_le_iff₀ (ha i),
      mul_assoc]
    exact hz i
  have ht' : (∑ i, |α i|) + |t| ≤ r := by
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha' i)
    simp [AngIdx] at hs
    linarith
  refine ⟨_, (Reach.sum Finset.univ α v).step u t ht', fun i => ⟨z i, ?_⟩⟩
  simp [Prod.snd_sum, hv, Pi.single_apply]
  rw [show α i * a i = _ from div_mul_cancel₀ _ (ha i).ne']
  ring

/-- Only angular increments, for recovering far-field smallness
from generator bounds. -/
def Camera.farGen (c : Camera p) (d : Fin c.lanes) : Gen → World
  | .inl j => (0, -c.phase d ((p.a 821)⁻¹ • unitVec j.castSucc))
  | .inr i => (0, Pi.single i (p.ra i))

namespace Camera

variable {c : Camera p}

theorem farGen_fst (d : Fin c.lanes) (i) : (c.farGen d i).1 = 0 := by
  cases i <;> rfl

theorem gen_vertical (d : Fin c.lanes) (i) : (c.gen d i).1 2 = 0 := by
  cases i with
  | inr i => rfl
  | inl j =>
    fin_cases j <;> simp [gen, unitVec]

theorem stable (d : Fin c.lanes) (z) : Stable (c.gen d) (strip p z) := by
  intro i t x hx
  simpa [strip, gen_vertical] using hx

/-- Coverage for camera-shaped generators. -/
theorem covers_of_shape (hc : c.FlatOk) (d : Fin c.lanes) {G : Gen → World} {q : ℝ}
    (hh : ∀ j : Fin 2, (G (.inl j)).2 = -c.phase d (q • unitVec j.castSucc))
    (ha : ∀ i, (G (.inr i)).2 = Pi.single i (p.ra i))
    (hp : 0 < p.a 701) (hb : 0 < p.a 800) (hq : 0 < q) (hra : ∀ i, 0 < p.ra i)
    (hr : 400 * (p.a 701)⁻¹ ≤ r)
    (hgap : p.a 701 ≤ p.a 823 * (q * (p.a 800)⁻¹)) :
    Covers G r := by
  obtain ⟨j, hj⟩ := hc.axis_big d
  let v := c.axis d (unitVec j.castSucc)
  have hv : 0 < q * |v| := mul_pos hq ((by positivity : 0 < (p.a 800)⁻¹).trans_le hj)
  have eq i : |(G (.inl j)).2 i| = |c.K i| * (q * |v|) := by
    simp [hh, phase, v, abs_mul, abs_of_pos hq]
  have lo i : p.a 701 ≤ |(G (.inl j)).2 i| := by
    rw [eq]
    apply hgap.trans
    exact mul_le_mul (hc.K_big i).le (by gcongr) (by positivity) (abs_nonneg _)
  apply Covers.of_gap (.inl j) Sum.inr p.ra hra ha (by positivity) hr
    (fun i => abs_pos.mp (hp.trans_le (lo i)))
    (fun i => by rw [one_div]; exact inv_anti₀ hp (lo i))
  intro i k hik
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (hp.trans_le (lo k)), eq, eq,
    ← mul_assoc _ _ (q * |v|), mul_le_mul_iff_left₀ hv, mul_assoc, le_inv_mul_iff₀ hp]
  exact hc.gap hik

end Camera

end PressureFeedback.ChamberPackets

end

end OAI.MathematicalPhysics.NavierStokes
