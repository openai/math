module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Flat.Bessel.Impedance
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.CalculusInCylindricalCoordinates
public import OAI.Analysis.AsymptoticField.FourierTransform.Multiplier
import OAI.Analysis.AsymptoticField.Derivative

/-!
# Cutoff estimates and interior continuation
-/

open OAI.Analysis.AsymptoticField.FourierTransform
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Flat
open Analysis.AsymptoticField Filter Set
open scoped Topology

variable [Scale]

/-! ## Geometry -/

/-- Width for conormal differentiation of frequency. Exterior
has a singularity at zero frequency, rounded off by truncation
at radius R. -/
def width (s : Side) (R k : 𝓡) : ℝ := match s with
  | .inner => max 1 ‖k‖
  | .outer => max ‖R‖⁻¹ ‖k‖

theorem norm_le_width (s : Side) (R k : 𝓡) : ‖k‖ ≤ width s R k := by
  cases s <;> apply le_max_right

/-- Wall operator has order +1 in mean and -1 otherwise. -/
def wallSize (m : ℤ) (k : 𝓡) : ℝ :=
  if m = 0 then max 1 ‖k‖ else (max 1 ‖k‖)⁻¹

/-- Lower bound on scale for Y-derivatives of amplitude.
On the collar this is 1 / (1 + |k|), capped in derivative rate
by Λ. Far away it grows at least as |Y| / Λ. -/
def reach (Λ Y k : 𝓡) : ℝ :=
  max 1 ‖Y‖ / min ‖Λ‖ (max 1 ‖k‖)

/-- Radial index for the interior amplitude (1 in the stream case). -/
def index (m : ℤ) : ℕ :=
  if m = 0 then 1 else m.natAbs

section

variable {R Λ : 𝓡}

theorem wall_eq (h : Good R Λ) (s : Side) (m : ℤ) {k : 𝓡} (hk : ‖k‖ < ‖Λ‖) :
    wall s R Λ m k = wallSym s R m k := by
  unfold wall
  rw [ccut_eq_one_of_lt h.posΛ hk, one_mul]

@[simp] theorem star_wall (s : Side) (R Λ : 𝓡) (m : ℤ) (k : 𝓡) :
    star (wall s R Λ m k) = wall s R Λ m k :=
  star_ofReal _

@[simp] theorem star_amp (s : Side) (R Λ : 𝓡) (m : ℤ) (Y k : 𝓡) :
    star (amp s R Λ m Y k) = amp s R Λ m Y k :=
  star_ofReal _

theorem short_wall (h : Good R Λ) (s : Side) (m : ℤ) :
    Short (wall s R Λ m) ‖Λ‖ := by
  intro k hk
  unfold wall
  rw [short_ccut h.posΛ hk, zero_mul]
  exact map_zero _

theorem isOpen_tube (s : Side) (R Λ : 𝓡) : IsOpen (tube s R Λ) := by
  cases s <;> exact isOpen_Ioo

theorem Good.one_lt_R (h : Good R Λ) : 1 < R :=
  col_lt h.posR.le (norm_one.trans_lt h.largeR)

theorem Good.wall (h : Good R Λ) (s : Side) :
    1 / 2 ∈ tube s R Λ := by
  have hΛ := inv_pos.mpr h.posΛ
  cases s
  · exact ⟨by norm_num, lt_add_of_pos_right _ hΛ⟩
  · exact ⟨sub_lt_self _ hΛ,
      div_lt_div_of_pos_right (one_lt_pow₀ h.one_lt_R (by decide)) zero_lt_two⟩

theorem Good.axis (h : Good R Λ) :
    0 ∈ tube .inner R Λ :=
  ⟨by norm_num, lt_trans (by norm_num) (h.wall .inner).2⟩

end

namespace Bessel

section

variable {side : Side} {R Λ : 𝓡}

theorem inv_small (h : Good R Λ) : Λ⁻¹ < 1 / 4 :=
  col_lt (by positivity) (by trop [h.largeΛ])

theorem width_le (h : Good R Λ) (k : 𝓡) : width side R k ≤ K[k] := by
  cases side
  · exact le_rfl
  · unfold width
    trop [h.largeR]

theorem width_ge (h : Good R Λ) (k : 𝓡) : ‖R‖⁻¹ ≤ width side R k := by
  cases side
  · unfold width
    trop [h.largeR]
  · exact le_max_left _ _

def dirs (side : Side) (R Y k : 𝓡) : Set (𝓡 × 𝓡) :=
  {v | ‖v‖ ≤ K[Y] / K[k]} ×ˢ {v | ‖v‖ ≤ width side R k}

/-- Restriction so analytic continuation through wall is safe. -/
def cap (Λ : 𝓡) : Set 𝓡 := {k | |k| < 4 * Λ}

variable {Y k : 𝓡}

theorem norm_cap (hk : k ∈ cap Λ) : ‖k‖ ≤ ‖Λ‖ := by
  simpa using norm_le_of_abs_le (le_of_lt hk)

theorem reach_cap (h : Good R Λ) (hk : k ∈ cap Λ) :
    reach Λ Y k = K[Y] / K[k] := by
  rw [reach, min_eq_right (max_le h.largeΛ.le (norm_cap hk))]

theorem gap_cap (h : Good R Λ) (hk : k ∈ cap Λ)
    {a b : 𝓡} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : a - b ≤ 2 * Λ⁻¹) :
    gap k a b ≤ fixed 9 := by
  apply (gap_le k ha hb).trans
  calc
    _ ≤ 1 + (4 * Λ) * (2 * Λ⁻¹) := add_le_add_right
      ((mul_le_mul_of_nonneg_left hd (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (le_of_lt hk)
          (mul_nonneg zero_le_two (inv_pos.mpr h.posΛ).le))) _
    _ = fixed 9 := by
      have hn : fixed (9 : ℝ) = 9 := fixed_natCast 9
      rw [hn, mul_mul_mul_comm, mul_inv_cancel₀ h.posΛ.ne']
      norm_num

theorem ok_size {x : 𝓡} {y : ℝ} (h : x ≤ fixed y) :
    ‖cexp x‖ ≤ 1 :=
  (norm_cexp_mono (ExpOK.fixed y) h).trans_eq (norm_exp_fixed _)

open ContinuousLinearMap

theorem cjet_Y (side : Side) (R Y k : 𝓡) :
    JetBound (dirs side R Y k) Prod.fst (Y, k) K[Y] :=
  (cjet_id Y).comp_fst (f := fun x => x) fun _ hv =>
    (show ‖_‖ ≤ K[Y] / K[k] from hv.1).trans (show _ ≤ K[Y] by trop [])

theorem cjet_k (side : Side) (R Y k : 𝓡) :
    JetBound (dirs side R Y k) Prod.snd (Y, k) (width side R k) :=
  (JetBound.id (P := {v | ‖v‖ ≤ width side R k}) (norm_le_width side R k)
    (fun _ hv => hv)).comp_snd (f := fun x => x) fun _ hv => hv.2

export Polar (rad cont_rad rad_nonneg rad_pos rad_wall sq_rad norm_rad der_rad)

theorem rad_sub (h : 0 ≤ Y) : rad Y - 1 = (-1 + 2 * Y) / (rad Y + 1) := by
  rw [eq_div_iff (add_pos_of_nonneg_of_pos (rad_nonneg _) zero_lt_one).ne', mul_comm,
    ← sq_sub_sq, sq_rad h, one_pow]
  exact sub_eq_neg_add _ _

theorem cjet_rad (h : 0 < Y) (hn : 1 ≤ ‖Y‖) :
    JetBound (dirs side R Y k) (fun p => rad p.1) (Y, k) ‖rad Y‖ :=
  (Asymptotic.CJet.rad ((cjet_Y side R Y k).mono (max_le hn le_rfl)) h : _)

theorem cjet_rad_sub (h : 0 < Y) (hn : 1 ≤ ‖Y‖)
    (hd : ‖(rad Y - 1)‖ ≤ ‖rad Y‖ / K[k]) :
    JetBound (dirs side R Y k) (fun p => rad p.1 - 1) (Y, k) (‖rad Y‖ / K[k]) := by
  have ns : ‖(rad Y + 1)‖ = ‖rad Y‖ := by
    rw [norm_add_of_nonneg (rad_nonneg _) zero_le_one, norm_rad h.le]
    trop [hn]
  rw [rad_sub h.le, norm_div, ns, norm_rad h.le] at hd
  have hh : ‖(-1 + 2 * Y)‖ ≤ K[Y] / K[k] := by trop [hn, hd]
  let L := (2 : 𝓡) • fst 𝓡 𝓡 𝓡
  have hc : JetBound (dirs side R Y k) (fun p => -1 + 2 * p.1) (Y, k) (K[Y] / K[k]) :=
    JetBound.comp_affine (-1) L (g := fun x => x) (Q := {v | ‖v‖ ≤ K[Y] / K[k]})
      (JetBound.id hh fun _ hv => hv) (fun v hv => by
        change ‖(2 * v.1)‖ ≤ _
        simpa using (show ‖v.1‖ ≤ K[Y] / K[k] from hv.1))
  have hs := (cjet_rad (side := side) (R := R) (k := k) h hn).rel_add (JetBound.const 1)
    (rad_nonneg _) zero_le_one
  refine ((hc.div hs (add_pos (rad_pos h) zero_lt_one).ne' le_rfl).mono ?_).congr ?_
  · rw [ns, norm_rad h.le]
    trop [hn]
  · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with p hp
    exact rad_sub (le_of_lt hp)

end

/-!
## Applying the frequency cutoff

Pointwise smoothness is local, but regularity also includes a uniform representation.
To get the latter for the amplitude we work uncut on `tube × cap` and precompose
by an auxiliary, smooth frequency clipping map.
-/

section

def ampSize (m : ℤ) (k : 𝓡) : ℝ :=
  if m = 0 then 1 else K[k]⁻¹

structure AmpReady (s : Side) (R Λ : 𝓡) (m : ℤ) : Prop where
  reg : RegularOn (Function.uncurry (ampSym s R m)) (tube s R Λ ×ˢ cap Λ)
  jet : ∀ Y ∈ tube s R Λ, ∀ k ∈ cap Λ, JetBound (dirs s R Y k)
    (Function.uncurry (ampSym s R m)) (Y, k) (ampSize m k)

structure WallReady (s : Side) (R : 𝓡) (m : ℤ) : Prop where
  reg : Regular (wallSym s R m)
  jet : ∀ k, JetBound {v | ‖v‖ ≤ width s R k} (wallSym s R m) k (wallSize m k)

variable {s : Side} {R Λ Y k : 𝓡} {m : ℤ}

theorem cjet_cut (h : Good R Λ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ width s R k} (ccut Λ) k 1 :=
  (cjet_ccut h.posΛ k).mono_set fun _ hv =>
    le_trans (le_trans hv (width_le h k)) (by trop [h.largeΛ])

theorem band_le (h : Good R Λ) {v : 𝓡} (hv : ‖v‖ * ‖R‖ ≤ 1) :
    ‖v‖ ≤ width s R k := by
  trop [width_ge (side := s) h k, h.largeR, hv]

theorem WallReady.cut_jet (hw : WallReady s R m) (h : Good R Λ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ width s R k} (wall s R Λ m) k (wallSize m k) :=
  (((cjet_cut h k).mul (hw.jet k)).mono (one_mul _).le).ofReal

theorem WallReady.cut_crude (hw : WallReady s R m) (h : Good R Λ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ width s R k} (wall s R Λ m) k (if m = 0 then ‖Λ‖ else 1) := by
  by_cases hk : ‖Λ‖ < ‖k‖
  · refine ((JetBound.const 0).mono ?_).congr ((short_wall h s m).eventually_zero hk)
    rw [norm_zero]
    split <;> positivity
  refine (hw.cut_jet h k).mono ?_
  unfold wallSize
  split <;> trop [not_lt.mp hk, h.largeΛ]

theorem WallReady.test (hw : WallReady s R m) (h : Good R Λ) :
    Test (wall s R Λ m) :=
  ⟨((regular_ccut Λ).mul hw.reg).ofReal, ⟨_, short_wall h s m⟩, ‖R‖, _,
   fun k => (hw.cut_crude h k).mono_set (fun _ hv => band_le h hv)⟩

theorem cut_zero (h : Good R Λ) (hk : k ∉ cap Λ) :
    ∀ᶠ x in 𝓝 k, ccut Λ x = 0 := by
  have hk' : Λ < |k| := lt_of_lt_of_le (show Λ < 4 * Λ by tiny_linarith only [h.posΛ])
    (not_lt.mp hk)
  exact (continuous_abs.continuousAt.eventually (lt_mem_nhds hk')).mono fun _ hx =>
    ccut_eq_zero h.posΛ (le_of_lt hx)

def clip (Λ k : 𝓡) : 𝓡 := ccut (2 * Λ) k * k

private theorem clip_mem (h : Good R Λ) (k : 𝓡) : clip Λ k ∈ cap Λ := by
  have hp := mul_pos zero_lt_two h.posΛ
  change |ccut (2 * Λ) k * k| < 4 * Λ
  rcases le_total (2 * Λ) |k| with hk | hk
  · rw [ccut_eq_zero hp hk, zero_mul, abs_zero]
    tiny_linarith only [h.posΛ]
  rw [abs_mul, abs_of_nonneg (ccut_nonneg ..)]
  apply lt_of_le_of_lt (mul_le_mul (ccut_le_one ..) hk (abs_nonneg k) zero_le_one)
  tiny_linarith only [h.posΛ]

private theorem clip_cut (h : Good R Λ) (f : 𝓡 → 𝓡) (k : 𝓡) :
    ccut Λ k * f k = ccut Λ k * f (clip Λ k) := by
  rcases le_total Λ |k| with hk | hk
  · rw [ccut_eq_zero h.posΛ hk, zero_mul, zero_mul]
  · have he : |k| ≤ 2 * Λ / 2 := by tiny_linarith only [hk]
    rw [clip, ccut_eq_one (mul_pos zero_lt_two h.posΛ) he, one_mul]

namespace AmpReady

theorem cut_reg (ha : AmpReady s R Λ m) (h : Good R Λ) :
    RegularOn (Function.uncurry (amp s R Λ m)) (tube s R Λ ×ˢ univ) := by
  have hc : Regular (clip Λ) := (regular_ccut _).mul (by fun_prop)
  have h₂ : RegularOn Prod.snd (tube s R Λ ×ˢ (univ : Set 𝓡)) := by fun_prop
  have hf := ha.reg.comp ((show RegularOn Prod.fst _ by fun_prop).prod
    (hc.comp h₂ (mapsTo_univ _ _))) (fun _ hp => ⟨hp.1, clip_mem h _⟩)
  refine ((((regular_ccut Λ).comp h₂ (mapsTo_univ _ _)).mul hf).ofReal).congr fun p _ => ?_
  exact congrArg cOfReal (clip_cut h (ampSym s R m p.1) p.2)

theorem cut_jet (ha : AmpReady s R Λ m) (h : Good R Λ)
    (hY : Y ∈ tube s R Λ) (k : 𝓡) :
    JetBound ({v | ‖v‖ ≤ reach Λ Y k} ×ˢ {v | ‖v‖ ≤ width s R k})
      (Function.uncurry (amp s R Λ m)) (Y, k) (ampSize m k) := by
  by_cases hk : k ∈ cap Λ
  · rw [reach_cap h hk]
    have hc := via (cjet_k s R Y k) (cjet_cut h k)
    exact (((hc.mul (ha.jet Y hY k hk)).mono (one_mul _).le).ofReal : _)
  · refine ((JetBound.const 0).mono ?_).congr ?_
    · rw [norm_zero, ampSize]
      split <;> positivity
    · filter_upwards [continuous_snd.continuousAt.eventually (cut_zero h hk)] with p hp
      rw [Function.uncurry_apply_pair, amp, hp, zero_mul, map_zero]

theorem cut_unit (ha : AmpReady s R Λ m) (h : Good R Λ)
    (hY : Y ∈ tube s R Λ) (k : 𝓡) :
    JetBound ({v | ‖v‖ ≤ reach Λ Y k} ×ˢ {v | ‖v‖ ≤ width s R k})
      (Function.uncurry (amp s R Λ m)) (Y, k) 1 := by
  refine (ha.cut_jet h hY k).mono ?_
  unfold ampSize; split <;> trop []

theorem testOn (ha : AmpReady s R Λ m) (h : Good R Λ) :
    TestOn (amp s R Λ m) (tube s R Λ) := by
  refine ⟨ha.cut_reg h, ⟨‖Λ‖, ?_⟩, ‖R‖, fun Y hY => ⟨1, fun k => ?_⟩⟩
  · intro Y _ k hk
    rw [amp, short_ccut h.posΛ hk, zero_mul, map_zero]
  · have h₁ : ‖(0 : 𝓡)‖ ≤ reach Λ Y k := by rw [norm_zero, reach]; positivity
    exact (ha.cut_unit h hY k).right fun _ hv => ⟨h₁, band_le h hv⟩

end AmpReady
end

/-!
## Second-order equation bridge
-/

section

variable {f : 𝓡 → 𝓡} {x d : 𝓡}

private theorem dirDerivWithin_eq {f : 𝓡 → 𝓒} {d : 𝓒} (hf : HasDerivAt f d x) :
    dirDerivWithin univ 1 f x = d := by rw [dirDerivWithin_univ]; exact hf.deriv

theorem dirDerivWithin_cast (hf : HasDerivAt f d x) (a : 𝓡) :
    dirDerivWithin univ 1 (fun y => cOfReal (a * f y)) x = cOfReal (a * d) :=
  dirDerivWithin_eq (cOfReal_hasDerivAt (hf.const_mul a))

theorem ode_cast (a A B C : 𝓡)
    (h : a ≠ 0 → ∃ (g : 𝓡 → 𝓡) (e : 𝓡), (∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y) ∧
      HasDerivAt g e x ∧ A * e + B * g x = C * f x) :
    let p := fun y => cOfReal (a * f y)
    (A : 𝓒) * cds univ [1, 1] p x + (B : 𝓒) * dirDerivWithin univ 1 p x = (C : 𝓒) * p x := by
  intro p
  change _ * dirDerivWithin univ 1 (dirDerivWithin univ 1 p) x + _ = _
  by_cases h₀ : a = 0
  · have ep : p = fun _ => 0 := by simp [p, h₀]
    have ed : dirDerivWithin univ (1 : 𝓡) (fun _ => (0 : 𝓒)) = fun _ => 0 :=
      funext fun y => dirDerivWithin_eq (hasDerivAt_const y 0)
    rw [ep, ed, ed, mul_zero, mul_zero, mul_zero, add_zero]
  obtain ⟨g, e, hg, he, ho⟩ := h h₀
  have h₁ : dirDerivWithin univ 1 p =ᶠ[𝓝 x] fun y => cOfReal (a * g y) :=
    hg.mono fun _ hy => dirDerivWithin_cast hy a
  have h₂ := (cOfReal_hasDerivAt (he.const_mul a)).congr_of_eventuallyEq h₁
  rw [dirDerivWithin_eq h₂, h₁.eq_of_nhds]
  change _ + _ = _ * cOfReal _
  rw [← map_mul, ← map_mul, ← map_mul, ← map_add]
  rw [mul_left_comm A a, mul_left_comm B a, ← mul_add, ho, mul_left_comm]

end

/-!
## Interior continuation

RegOn by direct construction, jets by two regimes:

* Low frequency: `J` arguments in the unit ball; use smooth-scale bounds.
* High: near wall use relative estimates, far from wall use exponential death.

For smoothness around the axis we do this even for Y slightly or
substantially negative; hence the oscillatory side of `J`.
-/

local notation "S" => Side.inner

section

variable {R Λ Y k : 𝓡}

theorem q_pos_eq (k : 𝓡) (hY : 0 ≤ Y) : q k Y = (k * rad Y)^2 := by
  rw [q, mul_pow, sq_rad hY]

theorem sqrt_q (k Y : 𝓡) : csqrt (q k Y) = |k| * rad Y := by
  rcases le_total 0 Y with h | h
  · rw [q_pos_eq k h, csqrt_sq_eq_abs, abs_mul, abs_of_nonneg (rad_nonneg _)]
  · have hh := mul_nonpos_of_nonneg_of_nonpos (zero_le_two (α := 𝓡)) h
    rw [q, sqrt_eq_zero (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg k) hh),
      rad, sqrt_eq_zero hh, mul_zero]

theorem inner_bound (h : Good R Λ) (hY : Y ∈ tube S R Λ) : ‖Y‖ ≤ 1 := by
  have hh : |Y| ≤ 1 :=
    abs_le.mpr ⟨hY.1.le, hY.2.le.trans (by tiny_linarith only [inv_small h])⟩
  simpa using norm_le_of_abs_le hh

theorem sqrt_q_le (k Y : 𝓡) : csqrt (q k Y) ≤ w (k * rad Y) := by
  rw [sqrt_q, ← abs_of_nonneg (rad_nonneg Y), ← abs_mul, abs_of_nonneg (rad_nonneg Y)]
  exact abs_le_w _

theorem inner_gap (h : Good R Λ) (hY : Y ∈ tube S R Λ) (hk : k ∈ cap Λ) :
    gap k (rad Y) 1 ≤ fixed 9 := by
  have hh : 0 < 2 * Λ⁻¹ := mul_pos zero_lt_two (inv_pos.mpr h.posΛ)
  apply gap_cap h hk (rad_nonneg Y) zero_le_one
  rw [rad, sub_le_iff_le_add, csqrt_le_left (add_nonneg hh.le zero_le_one), add_sq,
    mul_one, one_pow]
  tiny_linarith only [hY.2, sq_nonneg (2 * Λ⁻¹), hh]

theorem q_cap (h : Good R Λ) (hY : Y ∈ tube S R Λ) (hk : k ∈ cap Λ) :
    csqrt (q k Y) - w k ≤ fixed 9 := by
  have hg := inner_gap h hY hk
  rw [gap, mul_one] at hg
  exact le_trans (sub_le_sub (sqrt_q_le ..) le_rfl) hg

theorem iFun_shift (l : ℕ) (ho : ExpOK (gap k (rad Y) 1)) :
    iFun l Y k =
      cexp (gap k (rad Y) 1) * (J l (q k Y) (w (k * rad Y)) / j l k) := by
  have hd : (q k Y, w (k * rad Y)) ∈ domain :=
    ExpOK.of_nonpos (sub_nonpos.mpr (sqrt_q_le k Y))
  change J l (q k Y) (w k) / _ = _
  rw [gap, mul_one] at ho ⊢
  rw [shift l hd ho, mul_div_assoc]

theorem iFun_zero (l : ℕ) (ho : ExpOK (gap k (rad Y) 1))
    (hf : ¬ ‖gap k (rad Y) 1‖ ≤ 1) :
    iFun l Y k = 0 := by
  rw [iFun_shift l ho, gap_exp_zero ho hf, zero_mul]

theorem iFun_branch (l : ℕ) (hY : 0 ≤ Y) (ho : ExpOK (gap k (rad Y) 1)) :
    iFun l Y k = branch l k (rad Y) 1 := by
  rw [iFun_shift l ho, q_pos_eq k hY, branch, mul_one, j, j]

theorem norm_iFun (l : ℕ) (hY : 0 ≤ Y) (ho : ExpOK (gap k (rad Y) 1)) :
    ‖iFun l Y k‖ = ‖cexp (gap k (rad Y) 1)‖ := by
  rw [iFun_branch l hY ho, branch]
  by_cases h : ‖gap k (rad Y) 1‖ ≤ 1
  · rw [norm_mul, norm_div, norm_j, norm_j, A_congr _ (K_eq_of_near h),
      div_self (A_pos ..).ne', mul_one]
  · rw [gap_exp_zero ho h, zero_mul]

theorem reg_iFun (l : ℕ) (h : Good R Λ) :
    RegularOn (Function.uncurry (iFun l)) (tube S R Λ ×ˢ cap Λ) := by
  have hk : RegularOn Prod.snd (tube S R Λ ×ˢ cap Λ) := by fun_prop
  have hq : RegularOn (fun p => q p.2 p.1) (tube S R Λ ×ˢ cap Λ) := by unfold q; fun_prop
  have hf := (reg_J l).comp (hq.prod (regular_w.comp hk (mapsTo_univ _ _)))
    (fun _ hp => dom_of_small (q_cap h hp.1 hp.2))
  exact (hf.div ((regular_j l).comp hk (mapsTo_univ _ _)) (fun _ _ => j_ne _ _) : _)

/-- High frequency, near the wall in penetration thickness. -/
private theorem inner_near (hk : 1 < ‖k‖) (hn : ‖gap k (rad Y) 1‖ ≤ 1) :
    ‖rad Y‖ = 1 ∧ 0 < Y ∧ ‖Y‖ = 1 ∧ ‖(rad Y - 1)‖ ≤ ‖rad Y‖ / K[k] := by
  have hr : ‖rad Y‖ = 1 := by trop [K_eq_of_near hn, hk]
  have hy : 0 < Y := by
    by_contra! he
    rw [rad, sqrt_eq_zero (mul_nonpos_of_nonneg_of_nonpos zero_le_two he), norm_zero] at hr
    exact zero_ne_one hr
  refine ⟨hr, hy, by trop [norm_rad hy.le, hr], ?_⟩
  simpa only [hr, norm_one, mul_one] using thickness (rad_nonneg Y) zero_lt_one
    (by rw [hr, norm_one]) hn

theorem inner_screen (hY : Y ≤ 1 / 4) (hk : 1 < ‖k‖) :
    ¬ ‖gap k (rad Y) 1‖ ≤ 1 := by
  intro hn
  obtain ⟨hr, hy, _, hd⟩ := inner_near hk hn
  have hh : 1 / 2 ≤ 1 - rad Y ^ 2 := by rw [sq_rad hy.le]; tiny_linarith only [hY]
  have hl := norm_mono (by positivity) hh
  rw [← neg_sub, norm_neg] at hl
  have he : rad Y ^ 2 - 1 = (rad Y + 1) * (rad Y - 1) := by rw [← sq_sub_sq, one_pow]
  rw [he] at hl
  trop [hl, hd, hr, hk]

private theorem inner_nearJet (h : Good R Λ) (hY : Y ∈ tube S R Λ) (hk : k ∈ cap Λ)
    (hh : 1 < ‖k‖) (hn : ‖gap k (rad Y) 1‖ ≤ 1) :
    NearJet (dirs S R Y k) (Y, k) Prod.snd (fun p => rad p.1) (fun _ => 1) := by
  obtain ⟨hr, hy, hy', hd⟩ := inner_near hh hn
  have hg := inner_gap h hY hk
  exact ⟨zero_lt_one, (ExpOK.fixed _).mono hg, ok_size hg, hn,
    (cjet_k S R Y k).mono (by rw [mul_one, norm_one, div_one]; exact le_rfl),
    (cjet_rad hy hy'.ge).mono (by rw [hr, norm_one]),
    (cjet_rad_sub hy hy'.ge hd).mono (by rw [hr, norm_one, mul_one])⟩

private theorem cjet_iFun_low (l : ℕ) (h : Good R Λ) (hY : Y ∈ tube S R Λ)
    (hk : k ∈ cap Λ) (hh : ‖k‖ ≤ 1) :
    JetBound (dirs S R Y k) (Function.uncurry (iFun l)) (Y, k) 1 := by
  have hc : JetBound _ _ _ K[k] := cjet_k S R Y k
  have hq := (hc.pow 2).mul ((JetBound.const 2).mul (cjet_Y S R Y k))
  have hp := (hq.prod (via hc (cjet_w k))).mono (show _ ≤ 1 by trop [inner_bound h hY, hh])
  have hf := via hp (cjet_J l (q_cap h hY hk))
  exact (hf.div (via hc (cjet_j l k)) (j_ne _ _) (norm_j _ _).ge).mono
    (by rw [A_low l hh, div_one])

theorem cjet_iFun_high (l : ℕ) (h : Good R Λ) (hY : Y ∈ tube S R Λ)
    (hk : k ∈ cap Λ) (hh : 1 < ‖k‖) :
    JetBound (dirs S R Y k) (Function.uncurry (iFun l)) (Y, k)
      ‖cexp (gap k (rad Y) 1)‖ := by
  have hc : ContinuousAt (fun p => gap p.2 (rad p.1) 1) (Y, k) :=
    cont_gap continuousAt_snd (cont_rad.continuousAt.comp continuousAt_fst) continuousAt_const
  have ho := (ExpOK.fixed _).mono (inner_gap h hY hk)
  by_cases hn : ‖gap k (rad Y) 1‖ ≤ 1
  · refine ((inner_nearJet h hY hk hh hn).cjet_branch_exp l).congr ?_
    filter_upwards [hc.eventually (isOpen_expOK.mem_nhds ho),
      continuousAt_fst.eventually (lt_mem_nhds (inner_near hh hn).2.1)] with p hp hy
    exact iFun_branch l (le_of_lt hy) hp
  · refine ((JetBound.const 0).mono (by simp)).congr ?_
    filter_upwards [near_far hc ho hn] with p hp
    exact iFun_zero l hp.1 hp.2

theorem cjet_iFun (l : ℕ) (h : Good R Λ) (hY : Y ∈ tube S R Λ) (hk : k ∈ cap Λ) :
    JetBound (dirs S R Y k) (Function.uncurry (iFun l)) (Y, k) 1 := by
  rcases le_or_gt ‖k‖ 1 with hh | hh
  · exact cjet_iFun_low l h hY hk hh
  · exact (cjet_iFun_high l h hY hk hh).mono (ok_size (inner_gap h hY hk))

end

/-!
## Normalization

For nonzero angular mode both the rotational index and the Neumann
normalization are nonsingular. In stream mode we have rotational
index 1; the amplitude includes a factor `-2`. Its value at
the wall imposes normal velocity. Its derivative there determines
the reduced wall potential by identifying axial velocity.
-/

section

variable {R Λ Y : 𝓡} {m : ℤ}

def inside (m : ℤ) (k : 𝓡) : 𝓡 :=
  if m = 0 then -2 else (imp m k)⁻¹

theorem ampSym_inner (m : ℤ) (Y k : 𝓡) :
    ampSym S R m Y k = inside m k * iFun (index m) Y k := by
  simp only [ampSym, inside, index]
  split
  · rfl
  · rw [div_eq_mul_inv, mul_comm]

theorem imp_ne (hm : m ≠ 0) (k : 𝓡) : imp m k ≠ 0 :=
  P_ne (by simpa) k

theorem norm_imp_eq (hm : m ≠ 0) (k : 𝓡) : ‖imp m k‖ = K[k] :=
  norm_P' (by simpa) k

theorem regular_inside (m : ℤ) : Regular (inside m) := by
  unfold inside
  by_cases hm : m = 0
  · simp only [ite_eq_left hm]
    fun_prop
  · simp only [ite_eq_right hm]
    exact (regular_P _).inv (fun k _ => imp_ne hm k)

theorem cjet_inside (m : ℤ) (k : 𝓡) :
    JetBound {v | ‖v‖ ≤ K[k]} (inside m) k (ampSize m k) := by
  unfold inside ampSize
  by_cases hm : m = 0
  · simp only [ite_eq_left hm]
    exact (JetBound.const _).mono (by simp)
  · simp only [ite_eq_right hm]
    exact (cjet_P _ _).inv (imp_ne hm k) (norm_imp_eq hm k).ge

theorem norm_inside (m : ℤ) (k : 𝓡) : ‖inside m k‖ = ampSize m k := by
  unfold inside ampSize
  split
  · simp
  · next hm => rw [norm_inv, norm_imp_eq hm]

theorem amp_ready_inner (h : Good R Λ) (m : ℤ) : AmpReady S R Λ m := by
  constructor
  · unfold Function.uncurry
    simp only [ampSym_inner]
    have hk : RegularOn Prod.snd (tube S R Λ ×ˢ cap Λ) := by fun_prop
    exact (((regular_inside m).comp hk (mapsTo_univ _ _)).mul (reg_iFun (index m) h) : _)
  · intro Y hY k hk
    unfold Function.uncurry
    simp only [ampSym_inner]
    have hc := via (cjet_k S R Y k) (cjet_inside m k)
    exact ((hc.mul (cjet_iFun (index m) h hY hk)).mono (mul_one _).le : _)

theorem wall_zero_mode (k : 𝓡) :
    wallSym S R 0 k = -(D 0 k)⁻¹ := by
  simp [wallSym, D]

theorem wall_zero_mode_eq (k : 𝓡) :
    wallSym S R 0 k = -(2 + k^2 * D 1 k) := by
  rw [wall_zero_mode]
  congr 1
  apply mul_right_cancel₀ (D_pos 0 k).ne'
  rw [inv_mul_cancel₀ (D_pos 0 k).ne', add_mul]
  simpa using (recurrence_D 0 k).symm

theorem wall_ready_inner (R : 𝓡) (m : ℤ) : WallReady S R m := by
  by_cases hm : m = 0
  · subst m
    constructor
    · rw [funext wall_zero_mode]
      exact ((regular_D 0).inv (fun k _ => (D_pos _ k).ne')).neg
    · intro k
      rw [funext wall_zero_mode, wallSize, ite_eq_left rfl]
      have hc := (cjet_D 0 k).inv (D_pos 0 k).ne' (norm_D 0 k).ge
      rw [inv_inv] at hc
      exact hc.neg
  · have he : wallSym S R m = inside m := by
      ext k; simp only [wallSym, inside, ite_eq_right hm]
    constructor
    · rw [he]
      exact regular_inside m
    · intro k
      rw [he, show wallSize m k = ampSize m k by simp only [wallSize, ampSize, ite_eq_right hm]]
      exact cjet_inside m k

theorem amp_gap_screen (h : Good R Λ) (m : ℤ) (hY : Y ∈ tube S R Λ)
    {k : 𝓡} (hgap : ¬ ‖gap k (rad Y) 1‖ ≤ 1) :
    amp S R Λ m Y k = 0 := by
  rw [amp, ampSym_inner]
  by_cases he : k ∈ cap Λ
  · have ho := (ExpOK.fixed _).mono (inner_gap h hY he)
    rw [iFun_zero _ ho hgap, mul_zero, mul_zero, map_zero]
  · rw [(cut_zero h he).self_of_nhds, zero_mul, map_zero]

theorem amp_depth_screen (h : Good R Λ) (m : ℤ) (hY : Y ∈ tube S R Λ)
    {k : 𝓡} (hk : 1 < ‖k‖) (hd : ‖k‖⁻¹ < ‖Y - 1 / 2‖) :
    amp S R Λ m Y k = 0 := by
  apply amp_gap_screen h m hY
  intro hn
  obtain ⟨hr, hy, _, hw⟩ := inner_near hk hn
  rw [show Y - 1 / 2 = (rad Y - 1) * (rad Y + 1) / 2 by
    linear_combination -(sq_rad hy.le) / 2] at hd
  trop [hr, hw, hk, hd]

theorem norm_iFun_axis (l : ℕ) (x : ℝ) :
    ‖iFun l 0 (fixed x)‖ = 1 := by
  have hr : rad 0 = 0 := by simp [rad]
  have hw (x : ℝ) : w (fixed x) = fixed (Real.sqrt (1 + x^2)) := by
    rw [← csqrt_fixed, fixed_add, fixed_one, pow_two, fixed_mul, w, pow_two]

  have hg : gap (fixed x) (rad 0) 1 = fixed (1 - Real.sqrt (1 + x^2)) := by
    rw [gap, hr, mul_zero, mul_one, hw, fixed_sub, fixed_one, w]
    simp
  have ho : ExpOK (gap (fixed x) (rad 0) 1) := by rw [hg]; exact ExpOK.fixed _
  rw [norm_iFun l le_rfl ho, hg, norm_exp_fixed]

theorem iFun_k_zero (l : ℕ) (Y : 𝓡) : iFun l Y 0 = 1 := by
  simpa [iFun] using iFun_wall l 0

theorem iFun_neg (l : ℕ) (Y k : 𝓡) : iFun l Y (-k) = iFun l Y k := by
  simp only [iFun, neg_sq, w_neg, j_neg]

end

/-!
## Radial equation

For the stream case this equation on the divided radial factor
is the one ensuring curl-free velocity.
-/

section

variable {Y k : 𝓡}

theorem der_iFun (l : ℕ) (hd : (q k Y, w k) ∈ domain) :
    HasDerivAt (fun y => iFun l y k) (k^2 * D l k * iFun (l + 1) Y k) Y := by
  have hq : HasDerivAt (q k) (k^2 * (2 * 1)) Y :=
    ((hasDerivAt_id' Y).const_mul 2).const_mul (k^2)
  refine (((der_J l hd).comp Y hq).div_const (j l k)).congr_deriv ?_
  rw [div_eq_iff (j_ne _ _), mul_right_comm _ _ (j _ _), mul_assoc _ (D l k), D_mul_j,
    coef, mul_inv_rev, ← iFun_mul_j]
  ring

theorem ode_iFun (l : ℕ) (hd : (q k Y, w k) ∈ domain) :
    ∃ (g : 𝓡 → 𝓡) (e : 𝓡), (∀ᶠ y in nhds Y, HasDerivAt (fun a => iFun l a k) (g y) y) ∧
      HasDerivAt g e Y ∧
      2 * Y * e + 2 * (l + 1 : 𝓡) * g Y = k^2 * iFun l Y k := by
  refine ⟨_, _, ?_, (der_iFun (l + 1) hd).const_mul (k^2 * D l k), ?_⟩
  · have hc : ContinuousAt (fun y => (q k y, w k)) Y := by unfold q; fun_prop
    exact (hc.eventually (open_dom.mem_nhds hd)).mono fun _ hy => der_iFun l hy
  · rw [recurrence_iFun l hd, q]
    ring

theorem der_iFun_wall (l : ℕ) (k : 𝓡) :
    HasDerivAt (fun y => iFun l y k) (k^2 * D l k) (1 / 2) := by
  simpa only [iFun_wall, mul_one] using der_iFun l (dom_wall k)

theorem amp_inner_wall (R Λ : 𝓡) (m : ℤ) (k : 𝓡) :
    amp S R Λ m (1 / 2) k = cOfReal (ccut Λ k * inside m k) := by
  rw [amp, ampSym_inner, iFun_wall, mul_one]

theorem dirDerivWithin_inner_wall (R Λ : 𝓡) (m : ℤ) (k : 𝓡) :
    dirDerivWithin univ 1 (fun y => amp S R Λ m y k) (1 / 2) =
      cOfReal (ccut Λ k * inside m k * (k^2 * D (index m) k)) := by
  simp only [amp, ampSym_inner]
  rw [mul_assoc (ccut Λ k) (inside m k)]
  exact dirDerivWithin_cast ((der_iFun_wall (index m) k).const_mul (inside m k)) _

end
end Bessel

end HarmonicTransfer.Flat

end

end OAI.MathematicalPhysics.NavierStokes
