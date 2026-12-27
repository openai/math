module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.BorelCaratheodory

/-!
# Moment transfer over a block of 16 points

We estimate the contribution of a single block, away from the log singularities,
by quadratic cancellation and the cubic Taylor remainder. Coordinates scaled to
*pixel* size; distances `r` are from the potential observer. Far away: lift the
harmonic function after removing the frame quadratic to a holomorphic function,
use Borel–Carathéodory on a disk of radius comparable to the distance, then Schwarz
on slopes through order three. Near the singularity: scaled log theta norms are
uniformly bounded off smaller disks.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Heat

open Metric Complex InnerProductSpace

private def Soft (f : ℂ → ℂ) (r M : ℝ) : Prop :=
  DifferentiableOn ℂ f (ball 0 r) ∧ ∀ z ∈ ball 0 r, ‖f z‖ ≤ M

private theorem Soft.drop {f : ℂ → ℂ} {r M : ℝ} (h : Soft f r M) (hr : 0 < r) :
    Soft (dslope f 0) r (2 * M / r) := by
  refine ⟨(differentiableOn_dslope (ball_mem_nhds 0 hr)).mpr h.1, fun z hz ↦
    norm_dslope_le_div_of_mapsTo_ball h.1 (fun w hw ↦ ?_) hz⟩
  rw [mem_closedBall, dist_eq_norm_sub]
  linarith [norm_sub_le (f w) (f 0), h.2 w hw, h.2 0 (mem_ball_self hr)]

private theorem harm_cubic {u : ℂ → ℝ} {r M : ℝ} (hr : 0 < r) (hM : 0 < M)
    (hu : HarmonicOnNhd u (ball 0 (2*r))) (hb : ∀ z ∈ ball 0 (2*r), u z - u 0 ≤ M) :
    ∃ b c : ℝ, ∀ x : ℝ, |x| < r →
      |u x - u 0 - b*x - c*x^2| ≤ |x|^3 * (16 * M / r^3) := by
  obtain ⟨F, hF, he⟩ := hu.exists_analyticOnNhd_ball_re_eq
  let f z := F z - F 0
  have hd : DifferentiableOn ℂ f (ball 0 (2*r)) := hF.differentiableOn.sub_const _
  have h0 : f 0 = 0 := sub_self _
  have hz0 : (0 : ℂ) ∈ ball 0 (2*r) := mem_ball_self (by positivity)
  have hsub : ball (0 : ℂ) r ⊆ ball 0 (2*r) := ball_subset_ball (by linarith)
  have hre z (hz : z ∈ ball (0 : ℂ) (2*r)) : (f z).re = u z - u 0 := by
    unfold f
    rw [sub_re, ← he hz, ← he hz0]
  have hs : Soft f r (2*M) := by
    refine ⟨hd.mono hsub, fun z hz ↦
      (borelCaratheodory_zero hM hd
        (fun w hw ↦ (hre w hw).trans_le (hb w hw))
        (by positivity) (hsub hz) h0).trans ?_⟩
    have hz' := mem_ball_zero_iff.mp hz
    rw [div_le_iff₀ (by linarith)]
    gcongr
    linarith
  let a := dslope f 0
  let b := dslope a 0
  let c := dslope b 0
  refine ⟨(a 0).re, (b 0).re, fun x hx ↦ ?_⟩
  have hx' : (x : ℂ) ∈ ball 0 r := by simpa [mem_ball_zero_iff]
  have shift (g : ℂ → ℂ) : x * (dslope g 0 x).re = (g x).re - (g 0).re := by
    simpa using congrArg re (sub_smul_dslope g 0 x)
  have h1 : x * (a x).re = u x - u 0 := by
    unfold a
    rw [shift, h0, zero_re, sub_zero, hre x (hsub hx')]
  have eq : u x - u 0 - (a 0).re*x - (b 0).re*x^2 = x^3 * (c x).re := by
    have h2 : x * (b x).re = _ := shift a
    have h3 : x * (c x).re = _ := shift b
    linear_combination -h1 - x * h2 - x^2 * h3
  rw [eq, abs_mul, abs_pow]
  gcongr
  refine (abs_re_le_norm _).trans ((((hs.drop hr).drop hr).drop hr).2 x hx' |>.trans ?_)
  exact le_of_eq (by ring)

structure Window (B : ℝ) where
  /-- Pixel distance from observer. -/
  rad : ℂ → ℝ
  /-- Pixel-scaled theta-norm (normalization such that ≍rad²). -/
  g : ℂ → ℝ
  /-- Curvature correction. -/
  h : ℝ
  nn (z) : 0 ≤ rad z
  slip (z) : |rad z - rad 0| ≤ B * ‖z‖
  lower (z) : (rad z)^2 ≤ B * g z
  upper (z) : g z ≤ B * (rad z)^2
  curve : |h| * (rad 0)^2 ≤ B
  gauge : ∃ F : ℂ → ℂ, (∀ z, AnalyticAt ℂ F z) ∧
    ∀ z, ‖F z‖ = g z * Real.exp (h * ‖z‖^2)
  cold (j : Fin 16) : 1 ≤ B * g j.val

variable {B : ℝ}

namespace Window

variable (w : Window B)

private def range (B a : ℝ) := (1+a) / (4*B)

private theorem shape (hB : 1 ≤ B) (hfar : 16 < range B (w.rad 0)) (z : ℂ)
    (hz : ‖z‖ < 2 * range B (w.rad 0)) :
    0 < w.rad z ∧ w.rad z ≤ 2 * w.rad 0 ∧ ‖z‖ ≤ w.rad 0 := by
  have he : 4*B*range B (w.rad 0) = 1 + w.rad 0 :=
    mul_div_cancel₀ _ (by positivity)
  have h1 := abs_le.mp (w.slip z)
  have h2 := mul_lt_mul_of_pos_left hz (show 0 < B by positivity)
  have h3 := mul_lt_mul_of_pos_left hfar (show 0 < B by positivity)
  have h4 := le_mul_of_one_le_left (norm_nonneg z) hB
  exact ⟨by linarith, by linarith, by linarith⟩

theorem g_pos (hB : 1 ≤ B) (j : Fin 16) : 0 < w.g j.val :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (w.cold j)) (by positivity)

private theorem g_pos_ball (hB : 1 ≤ B) (hfar : 16 < range B (w.rad 0))
    (z : ℂ) (hz : z ∈ ball 0 (2*range B (w.rad 0))) : 0 < w.g z :=
  pos_of_mul_pos_right
    ((pow_pos (w.shape hB hfar z (mem_ball_zero_iff.mp hz)).1 2).trans_le (w.lower z))
    (by positivity)

private theorem harmonic (hB : 1 ≤ B) (hfar : 16 < range B (w.rad 0)) :
    HarmonicOnNhd (fun z ↦ Real.log (w.g z) + w.h * ‖z‖^2) (ball 0 (2*range B (w.rad 0))) := by
  obtain ⟨F, hF, he⟩ := w.gauge
  intro z hz
  have hn : F z ≠ 0 := norm_pos_iff.mp
    (by rw [he]; exact mul_pos (w.g_pos_ball hB hfar _ hz) (Real.exp_pos _))
  refine (harmonicAt_congr_nhds ?_).mpr ((hF z).harmonicAt_log_norm hn)
  filter_upwards [isOpen_ball.mem_nhds hz] with t ht
  rw [he, Real.log_mul (w.g_pos_ball hB hfar t ht).ne' (Real.exp_pos _).ne', Real.log_exp]

private theorem spread (hB : 1 ≤ B) (hfar : 16 < range B (w.rad 0))
    (z : ℂ) (hz : z ∈ ball 0 (2*range B (w.rad 0))) :
    Real.log (w.g z) + w.h * ‖z‖^2 - Real.log (w.g 0) ≤ 4*B^2 + B := by
  obtain ⟨hr, hz1, hz2⟩ := w.shape hB hfar z (mem_ball_zero_iff.mp hz)
  have hg1 := w.g_pos_ball hB hfar _ hz
  have hg2 := w.g_pos_ball hB hfar _ (mem_ball_self (by linarith))
  rw [add_sub_right_comm, ← Real.log_div hg1.ne' hg2.ne']
  apply add_le_add
  · refine (Real.log_le_self (by positivity)).trans ?_
    rw [div_le_iff₀ hg2]
    calc
      _ ≤ B * (w.rad z)^2 := w.upper z
      _ ≤ B * (2 * w.rad 0)^2 := by gcongr
      _ = (4*B) * (w.rad 0)^2 := by ring
      _ ≤ (4*B) * (B * w.g 0) := by gcongr; exact w.lower _
      _ = _ := by ring
  · refine le_trans ?_ w.curve
    gcongr
    exact le_abs_self _

private theorem warmth (hB : 1 ≤ B) (hnear : range B (w.rad 0) ≤ 16)
    (j : Fin 16) : |Real.log (w.g j.val)| ≤ B + B * (80*B)^2 := by
  have hg := w.g_pos hB j
  rw [abs_le', ← Real.log_inv]
  constructor
  · have hj : w.rad j.val ≤ 80*B := by
      have hslip := (abs_le.mp (w.slip j.val)).2
      rw [norm_natCast] at hslip
      have hj : (j.val : ℝ) ≤ 16 := by exact_mod_cast j.isLt.le
      have := mul_le_mul_of_nonneg_left hj (show 0 ≤ B by positivity)
      rw [range, div_le_iff₀ (by positivity)] at hnear
      linarith
    refine (Real.log_le_self hg.le).trans ((w.upper _).trans
      (le_trans ?_ (le_add_of_nonneg_left (by positivity))))
    have := w.nn j.val
    gcongr
  · refine (Real.log_le_self (by positivity)).trans
      (le_trans ?_ (le_add_of_nonneg_right (by positivity)))
    rw [← one_div, div_le_iff₀ hg]
    exact w.cold _

private theorem approx (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ v : Window B, ∃ a b c : ℝ, ∀ j : Fin 16,
      |Real.log (v.g j.val) - a - b * j.val - c * j.val^2| ≤ C / (1 + v.rad 0)^3 := by
  let K := 16 * (4*B^2+B) + (B + B * (80*B)^2)
  refine ⟨(64*B)^3 * K, by unfold K; positivity, fun v ↦ ?_⟩
  have hr := v.nn 0
  by_cases hf : 16 < range B (v.rad 0)
  · obtain ⟨b, c, he⟩ := harm_cubic (M := 4*B^2+B)
      (by linarith) (by positivity) (v.harmonic hB hf)
      (fun z hz ↦ by simpa using v.spread hB hf z hz)
    refine ⟨Real.log (v.g 0), b, c - v.h, fun j ↦ ?_⟩
    have hj : |(j.val : ℝ)| ≤ 16 := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast j.isLt.le
    have e := he j.val (hj.trans_lt hf)
    push_cast at e
    rw [norm_natCast, norm_zero, zero_pow (by decide), mul_zero, add_zero] at e
    rw [show Real.log (v.g j.val) - Real.log (v.g 0) - b*j.val - (c-v.h)*j.val^2 =
        Real.log (v.g j.val) + v.h*j.val^2 - Real.log (v.g 0) - b*j.val - c*j.val^2 by ring]
    apply e.trans
    calc
      _ ≤ 16^3 * (K / range B (v.rad 0)^3) := by
        have : 0 < range B (v.rad 0) := by linarith
        gcongr
        exact le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [range, div_pow, div_div_eq_mul_div]; ring
  · refine ⟨0, 0, 0, fun j ↦ ?_⟩
    simp only [zero_mul, sub_zero]
    have hn := le_of_not_gt hf
    rw [le_div_iff₀ (by positivity), mul_comm]
    have hr1 : 1+v.rad 0 ≤ 64*B := by
      rw [range, div_le_iff₀ (by positivity)] at hn
      linarith
    gcongr
    exact (v.warmth hB hn j).trans (le_add_of_nonneg_left (by positivity))

end Window

/-- Balanced moments through quadratics on a block. -/
def Prouhet (D : Fin 16 → ℝ) : Prop :=
  (∑ j, D j) = 0 ∧ (∑ j, D j * j.val) = 0 ∧ (∑ j, D j * j.val^2) = 0

theorem transfer (hB : 1 ≤ B) :
    ∃ C > (0 : ℝ), ∀ (w : Window B) (D : Fin 16 → ℝ) (S : ℝ),
      Prouhet D → (∀ j, |D j| ≤ 4*S) →
      |∑ j, D j * Real.log (w.g j.val)| ≤ C * S / (1 + w.rad 0)^3 := by
  obtain ⟨C, hC, h⟩ := Window.approx hB
  refine ⟨64*C, by positivity, fun w D S hD hS ↦ ?_⟩
  obtain ⟨a, b, c, ha⟩ := h w
  have eq :
      (∑ j, D j * Real.log (w.g j.val)) =
      ∑ j, D j * (Real.log (w.g j.val) - a - b*j.val - c*j.val^2) := by
    simp only [mul_sub, Finset.sum_sub_distrib,
      mul_left_comm (D _) b, mul_left_comm (D _) c,
      ← Finset.mul_sum, ← Finset.sum_mul, hD.1, hD.2.1, hD.2.2]
    ring
  rw [eq]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ _j : Fin 16, 4*S * (C / (1 + w.rad 0)^3) := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul]
      exact mul_le_mul (hS _) (ha j) (abs_nonneg _) ((abs_nonneg _).trans (hS j))
    _ = _ := by simp; ring


private abbrev Cube := Fin 4 → Fin 2

private def row : Cube ≃ Fin 16 := finFunctionFinEquiv

private def cut (s : Finset (Fin 4)) (x : Cube) : Fin 2 := ∑ k ∈ s, x k

private def mark (i : Fin 4) (x : Cube) : ℝ := (x i).val * 2^i.val

private theorem index (x : Cube) : ((row x).val : ℝ) = ∑ i, mark i x := by
  refine (congrArg (fun n : ℕ ↦ (n : ℝ)) (finFunctionFinEquiv_apply x)).trans ?_
  simp [mark]

/-- On each block, digit equation with at least three nontrivial coefficients. -/
def Digit {I J : Type*} (e : J × Fin 16 ≃ I) (S : Set I) : Prop :=
  ∀ p : J, ∃ (s : Finset (Fin 4)) (b : Fin 2), 3 ≤ s.card ∧
    ∀ x : Fin 4 → Fin 2, e (p, finFunctionFinEquiv x) ∈ S ↔ (∑ k ∈ s, x k) = b

variable {I J : Type*} {e : J × Fin 16 ≃ I} {S : Set I}

private theorem beat {s : Finset (Fin 4)} (hs : 3 ≤ s.card) (b : Fin 2) (g : Cube → ℝ)
    (hb : ∃ a, ∀ x, g x = if cut s x = b then a else -a) (i j : Fin 4)
    (f : Fin 2 → Fin 2 → ℝ) :
    ∑ x : Cube, g x * f (x i) (x j) = 0 := by
  have hc : ({i, j} : Finset _).card < s.card := by
    exact lt_of_lt_of_le (by grind) hs
  obtain ⟨k, hk, hk'⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
  let d : Cube := fun i ↦ if i = k then 1 else 0
  obtain ⟨a, ha⟩ := hb
  have hsign (x : Cube) : g (x+d) = -g x := by
    have he : cut s (x+d) = cut s x + 1 := by simp [cut, d, hk, Finset.sum_add_distrib]
    rw [ha (x+d), ha x, he]
    have fact : ∀ x y : Fin 2, x+1 = y ↔ x ≠ y := by decide
    rw [if_congr (fact _ _) rfl rfl]
    split <;> simp [*]
  have hz (x : Cube) :
      g (x+d) * f ((x+d) i) ((x+d) j) = -(g x * f (x i) (x j)) := by
    rw [hsign]
    simp [d, Ne.symm hk'.1, Ne.symm hk'.2]
  have eq := Equiv.sum_comp (Equiv.addRight d) (fun x ↦ g x * f (x i) (x j))
  simp only [Equiv.coe_addRight, hz, Finset.sum_neg_distrib] at eq
  linarith

theorem Digit.moments (H : Digit e S) (p : J) (D : Fin 16 → ℝ) (a : ℝ)
    (ht : ∀ j, e (p, j) ∈ S → D j = a)
    (hf : ∀ j, e (p, j) ∉ S → D j = -a) :
    Prouhet D := by
  obtain ⟨s, b, hs, h⟩ := H p
  change ∀ x : Cube, e (p, row x) ∈ S ↔ cut s x = b at h
  have hg (x : Cube) : D (row x) = if cut s x = b then a else -a := by
    split
    · apply ht; rwa [h]
    · apply hf; rwa [h]
  have move := beat hs b (fun x ↦ D (row x)) ⟨_, hg⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Equiv.sum_comp row]
  · simpa using move 0 0 (fun _ _ ↦ 1)
  · simp only [index, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ move i i (fun x _ ↦ x.val * 2^i.val)
  · simp only [index, sq, Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ ↦
      move i j (fun x y ↦ (x.val * 2^i.val)*(y.val * 2^j.val))

private def mask : Fin 5 → Finset (Fin 4) :=
  Fin.cases Finset.univ (fun i ↦ Finset.univ.erase i)

private theorem separate {x y : Cube} (h : ∀ k, cut (mask k) x = cut (mask k) y) : x = y := by
  funext i
  have split (z : Cube) : cut (mask i.succ) z + z i = cut (mask 0) z := by
    simp [mask, cut]
  apply add_left_cancel (a := cut (mask i.succ) x)
  rw [split, h, h, split]

/-- Each position slice of an arbitrary subset is an intersection of just
six selectors: five for the position, one to encode the subset at that position. -/
theorem spray (e : J × Fin 16 ≃ I) (j : Fin 16) (U : Set I) :
    ∃ σ : Fin 6 → Set I, (∀ k, Digit e (σ k)) ∧
      {i ∈ U | (e.symm i).2 = j} = ⋂ k, σ k := by
  classical
  let y := row.symm j
  let A (s : Finset (Fin 4)) (b : J → Fin 2) : Set I :=
    {i | cut s (row.symm (e.symm i).2) = b (e.symm i).1}
  let label (p : J) := if e (p, j) ∈ U then cut (mask 0) y else cut (mask 0) y + 1
  have valid k b : Digit e (A (mask k) b) := by
    intro p
    refine ⟨mask k, b p, ?_, fun x ↦ ?_⟩
    · exact (show ∀ k, 3 ≤ (mask k).card by decide) k
    · change cut _ (row.symm (e.symm (e (p, row x))).2) = b (e.symm (e (p, row x))).1 ↔ _
      rw [e.symm_apply_apply, row.symm_apply_apply]; rfl
  refine ⟨Fin.cases (A (mask 0) label)
    (fun k ↦ A (mask k) (fun _ ↦ cut (mask k) y)),
    Fin.cases (by simp; exact valid _ _) (by intro k; simp; exact valid k (fun _ ↦ cut (mask k) y)), ?_⟩
  ext i
  obtain ⟨⟨p, j'⟩, rfl⟩ := e.surjective i
  rw [Set.mem_iInter, Fin.forall_fin_succ]
  simp only [_root_.Set.mem_ofPred_eq, e.symm_apply_apply,
    Fin.cases_zero, Fin.cases_succ, A]
  constructor
  · rintro ⟨h, eq⟩
    subst j'
    simp [label, h, y]
  · rintro ⟨he, h⟩
    have eq : j' = j := row.symm.injective (separate h)
    subst j'
    refine ⟨?_, rfl⟩
    by_contra h'
    unfold label at he
    rw [_root_.ite_eq_right h'] at he
    exact (show ∀ x : Fin 2, x ≠ x + 1 by decide) _ he

theorem dart (e : J × Fin 16 ≃ I) (i : I) :
    ∃ σ : Fin 6 → Set I, (∀ k, Digit e (σ k)) ∧ {i} = ⋂ k, σ k := by
  obtain ⟨σ, hσ, he⟩ := spray e (e.symm i).2 {i}
  exact ⟨σ, hσ, by rw [←he]; ext; simp; rintro rfl; rfl⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Heat
