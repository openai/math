module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.API
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots.Concert
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.IVMixedGround
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetInterpolation
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ultra.GBound
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots

open scoped Names

open_stabilization_methods

open Stabilization

/-!
# The quartet family

The full actor responds at leading order like a sinusoid in the scaled
shift. We recover its first and second derivatives at zero by interpolation,
using the common coarse bound on derivatives from our track estimate.

Each diagonal response has a scalar nuisance gain and two further
normalizations for the respective ray readings. They may differ from
one quartet to the next, but can be undone with one multiplier indexed
by the last leg, independently of the shift axis.

Finally, we collect the overlapping tracks into a rectangular trial, an actual
polynomial in the incident amplitudes with a smooth real shift axis.
Its squarefree residual is calibrated as required by `Trial.Shot`.
This completes the passage from the wave-optics calculation.
-/

set_option autoImplicit false

noncomputable section
section
open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix
open Stabilization.Branching

open Set SmoothBranching.Ultra Stabilization.Branching.Ultra SmoothBranching.Ground Stabilization.Branching.Ground SmoothBranching.Rig Stabilization.Branching.Rig SmoothBranching.Rig.Zoom SmoothBranching.Ha Stabilization.Branching.Ha Stabilization.Branching.Ha.Reactor SmoothBranching.Ha.Reactor SmoothBranching.EAlg Stabilization.Branching.EAlg Stabilization.Beam Stabilization.Cross
open scoped Stabilization.Fixed
open scoped Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

section
open scoped SmoothBranching.Ultra.Grow

/-! ## Interpolation -/

section

variable [Zoom] [Early]

theorem exponent {A : Hy ℝ} (h : A ≲[poly] 1) :
    ∃ a : ℝ, A ≲[subp] b⁻¹ ^ a := by
  obtain ⟨a, sa, h⟩ := b_huge.bound_poly_iff.mp h
  obtain ⟨t, e⟩ := std_zero_iff.mp sa
  refine ⟨t, .of_abs_le ?_⟩
  filter_upwards [e, h] with _ e h
  rw [e, abs_one, mul_one] at h
  exact h.trans (le_abs_self _)

theorem weight (a : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
      |r ^ (0.2 : ℝ)| ^ (1 - θ) * |b⁻¹ ^ a| ^ θ ≺[subp] 1 := by
  have neg : ∀ᶠ θ in 𝓝[>] (0 : ℝ), -0.2 * (1 - θ) + a * θ < 0 := by
    have h : Continuous (fun θ : ℝ => -0.2 * (1 - θ) + a * θ) := by fun_prop
    exact h.continuousAt.continuousWithinAt.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨θ, h, g⟩ := (neg.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  refine ⟨θ, g.1, g.2, ?_⟩
  have v := (b_huge.rpow_lt_rpow (.const _) (.const _)).mpr (.of_forall h)
  simp only [Real.rpow_zero] at v
  have e : Ev (|r ^ (0.2 : ℝ)| ^ (1 - θ) * |b⁻¹ ^ a| ^ θ =
      b⁻¹ ^ (-0.2 * (1 - θ) + a * θ)) := by
    filter_upwards [Fixed.r_eq, b_pos] with _ e p
    have p' : 0 < b⁻¹ := by positivity
    rw [e, abs_of_pos (by positivity), abs_of_pos (by positivity), Real.rpow_add p',
      Real.rpow_mul p'.le, Real.rpow_mul p'.le, Real.rpow_neg p'.le,
      Real.inv_rpow p.le 0.2, inv_inv]
  ugrow [v, e]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [Zoom.Early] in
theorem dj {f : Hy (ℝ → E)} {A : Hy ℝ} (h : AllJetAt subp A f 0) :
    AllJetAt subp A (deriv f) 0 := by
  simpa only [ContinuousLinearMap.apply_apply, fderiv_apply_one_eq_deriv] using
    h.fderiv.map (ContinuousLinearMap.apply ℝ E 1)

theorem near_halo {x : Hy ℝ} (h : x ≺[subp] 1) : Near (𝓝 0) x := by
  have n : NearAt 2 (𝓝 0) x := (nearAt_nhds_iff (.const _)).mpr (by
    simp only [dist_zero_right, Real.norm_eq_abs]; ugrow [h, mac_subp])
  exact fun _ hs => n _ (.const _) (.of_forall hs)

variable [CompleteSpace E] {f : Hy (ℝ → E)}

omit [Zoom.Early] in
theorem Tempo.cd (hf : Tempo f) (k : ℕ) :
    Ev (ContDiffAt ℝ k f 0) := by
  obtain ⟨_, _, h⟩ := hf
  exact ((h (k + 1)).cube_jet (.of_forall isOpen_Ioo) (.of_forall bar_zero)).cd

omit [Zoom.Early] [CompleteSpace E] in
theorem dj_diff {A C : Hy ℝ} {g : Hy (ℝ → E)}
    (hf : AllJetAt subp A f 0) (hg : AllJetAt subp A g 0)
    (h : AllJetAt subp C (f - g) 0) :
    AllJetAt subp C (deriv f - deriv g) 0 := by
  apply (dj h).congr
  filter_upwards [(hf 1).cd, (hg 1).cd] with _ F G
  filter_upwards [F.eventually (by simp), G.eventually (by simp)] with x p q
  exact (deriv_sub (p.differentiableAt (by simp)) (q.differentiableAt (by simp))).symm

/-- Interpolate the response after multiplication by a slowly bounded
constant. We only need the comparison on a halo in the shift. -/
theorem listen (hf : Tempo f)
    {c : Hy ℝ} (hc : c ≲[subp] 1)
    {g : Hy (ℝ → E)}
    (hg : ∀ x : Hy ℝ, x ≺[subp] 1 → AllJetAt subp 1 g x)
    (close : ∀ x : Hy ℝ, Ev (x ∈ bar) → ‖c • f x - g x‖ ≲[subp] r ^ (0.2 : ℝ)) :
    ‖c • deriv f 0 - deriv g 0‖ ≺[subp] 1 ∧
      ‖c • deriv (deriv f) 0 - deriv (deriv g) 0‖ ≺[subp] 1 ∧
      ‖c • deriv f 0‖ ≲[subp] 1 ∧
      ‖c • f 0‖ ≲[subp] 1 := by
  obtain ⟨C, p, h⟩ := hf
  obtain ⟨a, q⟩ := exponent (show |C| + 1 ≲[poly] 1 by ugrow [p])
  have inside (x : Hy ℝ) (hx : x ≺[subp] 1) : Ev (x ∈ bar) :=
    (near_halo hx) (isOpen_Ioo.mem_nhds bar_zero)
  have fjet (x : Hy ℝ) (hx : x ≺[subp] 1) : AllJetAt subp (b⁻¹ ^ a) (c • f) x := by
    have m : AllJetAt subp C f x :=
      fun k => (h (k + 1)).cube_jet (.of_forall isOpen_Ioo) (inside _ hx)
    exact (m.const_smul hc).mono (by ugrow [q])
  have gjet := fun x hx => (hg x hx).mono (show 1 ≲[subp] b⁻¹ ^ a by ugrow [q])
  obtain ⟨θ, l, r, w⟩ := weight a
  have use := AllJetAt.interp (x := 0) (f := c • f - g)
    (by intro x hx; simp only [sub_zero, Real.norm_eq_abs] at hx
        exact close x (inside x (by ugrow [hx])))
    (by intro x hx; simp only [sub_zero, Real.norm_eq_abs] at hx
        exact (fjet x (by ugrow [hx])).sub (gjet x (by ugrow [hx]))) l r
  have hz : 0 ≺[subp] 1 := by ugrow []
  have u := dj_diff (fjet 0 hz) (gjet 0 hz) use
  have v := dj_diff (dj (fjet 0 hz)) (dj (gjet 0 hz)) u
  have boost {f g : Hy (ℝ → E)} {A : Hy ℝ}
      (h : AllJetAt subp A (f - g) 0) (p : A ≺[subp] 1) (i : AllJetAt subp 1 g 0) :
      ‖f 0‖ ≲[subp] 1 := by
    simpa using ((h.mono p.bound).add i).val
  have e (s : ℝ) (l : ℝ → E) : deriv (s • l) = s • deriv l :=
    funext fun _ => deriv_const_smul_field ..
  simp only [e] at u v
  refine ⟨?_, ?_, boost u w (dj (hg 0 hz)), boost use w (hg 0 hz)⟩
  · ugrow [u.val, w]
  · ugrow [v.val, w]

end

/-! ## Model response -/

variable {d : ℕ}

def vowel (q : Bool) : ℝ → ℝ :=
  if q then fun y => -Real.cos y else fun y => -Real.sin y

def accent (q : Bool) (s : ℝ) : ℝ :=
  if q then 2 / s ^ 2 else -s⁻¹

def lyric (q : Bool) (D s y : ℝ) (z : V d) (x : ℝ) : V d :=
  (D * accent q s * vowel q (x * y)) • z

theorem vowel_pitch (q : Bool) (t : ℝ) :
    (Complex.I * (if q then Complex.I else 1) *
      Complex.exp (Complex.I * (t : ℂ))).re = vowel q t := by
  rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  cases q <;> simp [vowel, -Complex.ofReal_cos, -Complex.ofReal_sin]

theorem lyric_first (D s y : ℝ) (z : V d) :
    deriv (lyric false D s y z) 0 = (D * (y / s)) • z := by
  have h := (((((hasDerivAt_id' (0 : ℝ)).mul_const y).sin.neg).const_mul
    (D * -s⁻¹)).smul_const z).deriv
  simp only [zero_mul, Real.cos_zero, one_mul] at h
  exact h.trans (congrArg (· • z) (by ring))

theorem lyric_second (D s y : ℝ) (z : V d) :
    deriv (deriv (lyric true D s y z)) 0 = (2 * (D * (y / s) ^ 2)) • z := by
  have h : deriv (lyric true D s y z) =
      fun x => (D * (2 / s ^ 2) * (Real.sin (x * y) * y)) • z := by
    funext x
    exact (((((hasDerivAt_id' x).mul_const y).cos.neg).const_mul
      (D * (2 / s ^ 2))).smul_const z).deriv.trans (congrArg (· • z) (by ring))
  rw [h]
  have g := ((((((hasDerivAt_id' (0 : ℝ)).mul_const y).sin).mul_const y).const_mul
    (D * (2 / s ^ 2))).smul_const z).deriv
  simp only [zero_mul, Real.cos_zero, one_mul] at g
  exact g.trans (congrArg (· • z) (by ring))

section
variable [Zoom] [Early] {y s : Hy ℝ}

omit [Zoom.Early] in
theorem accent_size (q : Bool) (hs : s ≐[subp] 1) :
    accent q s ≐[subp] 1 := by
  cases q <;> simp only [accent, Bool.false_eq_true, ↓reduceIte] <;> ugrow [hs]

open scoped ContDiff in
theorem lyric_jet (q : Bool) (D : ℝ) (hs : s ≐[subp] 1)
    (hy : y ≲[subp] 1) {z : Hy (V d)} (hz : ‖z‖ ≲[subp] 1)
    (x : Hy ℝ) (hx : x ≺[subp] 1) :
    AllJetAt subp 1 (lyric q D s y z) x := by
  have v : ContDiffAt ℝ ∞ (vowel q) 0 := by
    cases q <;> simp [vowel] <;> fun_prop
  have w : AllJetAt subp 1 (fun x => x * y) x :=
    ((AllJetAt.id (by ugrow [hx])).mul (.const (show ‖y‖ ≲[subp] 1 by ugrow [hy]))).mono (by ugrow [])
  have g := w.comp_left (.of_near v (near_halo (by ugrow [hx, hy])))
  have b : ‖D * accent q s‖ ≲[subp] 1 := by ugrow [accent_size q hs]
  exact (((AllJetAt.const b).mul g).smul (.const hz)).mono (by ugrow [])

end

/-! ## Calibration at the macroscopic scale -/

structure Match (x y : Hy ℝ) : Prop where
  size : x ≲[mac] 1
  diff : x - y ≺[mac] 1

namespace Match

variable {x y u v : Hy ℝ}

theorem refl (h : Std 2 x) : Match x x :=
  ⟨h.level_bound, by simp only [sub_self]; ugrow []⟩

theorem add (h : Match x y) (g : Match u v) : Match (x + u) (y + v) :=
  ⟨h.size.add g.size, by simp only [add_sub_add_comm]; ugrow [h.diff, g.diff]⟩

theorem mul (h : Match x y) (g : Match u v) : Match (x * u) (y * v) := by
  have ev : Ev (x * u - y * v = (x - y) * v + x * (u - v)) := .of_forall (by intro; ring)
  have e : Ev (v = u - (u - v)) := .of_forall (sub_sub_cancel _ _).symm
  have w : v ≲[mac] 1 := by ugrow [g.size, g.diff, e]
  exact ⟨h.size.mul_right g.size, by ugrow [ev, h.diff, g.diff, w, h.size]⟩

theorem sq (h : Match x y) : Match (x ^ 2) (y ^ 2) := by
  simp only [pow_two]
  exact h.mul h

theorem div {s : Hy ℝ} (sy : Std 2 y) (hs : s ≐[mac] 1)
    (h : x - s * y ≺₀[mac] 1) : Match (x / s) y := by
  have e : Ev (x / s - y = (x - s * y) / s) := by
    filter_upwards [show Ev (s ≠ 0) by ugrow [hs]] with _ p
    field_simp
  exact ⟨by ugrow [h, hs, sy.level_bound, e], by ugrow [e, h, hs]⟩

theorem sum (s : Finset (Fin d)) {x y : Hy (V d)}
    (h : ∀ i : Fin d, Match (x i) (y i)) :
    Match (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact refl (.const _)
  | @insert i s e ih =>
    simp only [Finset.sum_insert e]
    exact (h i).add ih

open scoped Matrix in
theorem note_div {x y v : Hy (V d)} {s : Hy ℝ} (sy : Std 2 y) (sv : Std 2 v)
    (hs : s ≐[mac] 1)
    (h : ∀ i : Fin d, x i - s * y i ≺₀[mac] 1) :
    Match ((x ⬝ᵥ v) / s) (y ⬝ᵥ v) := by
  have e (x y s : ℝ) : x * y / s = x / s * y := by ring
  simp only [dotProduct, Finset.sum_div, e]
  exact sum _ fun i =>
    (div (sy.map (fun y => y i)) hs (h i)).mul (refl (sv.map (fun v => v i)))

theorem smul {z Z : Hy (V d)} (h : Match x y) (g : ∀ i : Fin d, Match (z i) (Z i)) :
    ‖x • z - y • Z‖ ≺[mac] 1 :=
  coords_small (fun i => .inr (h.mul (g i)).diff)

end Match

/-! ## From lyrics to tests -/

structure Hit [Zoom] (q : Bool) (D : ℝ) (a Yv : Hy ℝ) (Z : Hy (V d))
    (f : Hy (ℝ → V d)) : Prop where
  base : ‖f 0‖ ≲[subp] b⁻¹
  slope : ‖deriv f 0‖ ≲[subp] b⁻¹
  first : q = false →
    ‖(b * a) • deriv f 0 - (D * Yv) • Z‖ ≺₀[mac] 1
  second : q = true →
    ‖(b * a / 2) • deriv (deriv f) 0 - (D * Yv ^ 2) • Z‖ ≺₀[mac] 1

section
variable [Zoom] [Early]

theorem relay {u v w : Hy (V d)}
    (h : ‖u - v‖ ≺[subp] 1) (g : ‖v - w‖ ≺[mac] 1) :
    ‖u - w‖ ≺₀[mac] 1 := by
  have e : Ev (‖u - w‖ ≤ ‖u - v‖ + ‖v - w‖) := .of_forall (norm_sub_le_norm_sub_add_norm_sub ..)
  ugrow [h, g, e, mac_subp]

theorem hit {f : Hy (ℝ → V d)} (hf : Tempo f) (q : Bool) (D : ℝ)
    {a s y Yv : Hy ℝ} {z Z : Hy (V d)}
    (ha : a ≐[subp] 1) (hs : s ≐[subp] 1)
    (hy : Match (y / s) Yv) (hz : ∀ i : Fin d, Match (z i) (Z i))
    (close : ∀ x : Hy ℝ, Ev (x ∈ bar) →
      ‖(b * a) • f x - lyric q D s y z x‖ ≲[subp] r ^ (0.2 : ℝ)) :
    Hit q D a Yv Z f := by
  have yy : y ≲[subp] 1 := by ugrow [hs, hy.size, mac_subp]
  have zz := (coords_bound (v := z) fun i => (hz i).size).mono mac_subp
  have dd := Match.refl (.const D)
  obtain ⟨p, w, u, v⟩ := listen hf (by ugrow [b_small, ha]) (lyric_jet q D hs yy zz) close
  simp only [norm_smul] at u v
  refine ⟨by ugrow [ha, b_pos, v], by ugrow [ha, b_pos, u], ?_, ?_⟩
  · rintro rfl
    simp only [lyric_first] at p
    exact relay p ((dd.mul hy).smul hz)
  · rintro rfl
    simp only [lyric_second] at w
    refine relay ?_ ((dd.mul hy.sq).smul hz)
    have e (x u : V d) (c t : ℝ) :
        (c / 2) • x - t • u = (2⁻¹ : ℝ) • (c • x - (2 * t) • u) := by
      rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0),
        div_eq_inv_mul]
    simp only [e, norm_smul]
    ugrow [w]

end

/-! ## Calibrating all quartets -/

variable {m : ℕ}

open scoped Matrix

def Deck.dual (c : Deck d) (i : Fin d) :=
  c.t.Z c.γ c.P c.h c.o (Pi.single i 1)

theorem Deck.base_chime (c : Deck d) : c.chime 0 = c.dual := by
  funext i
  rw [chime, Deck.Z, cell_zero]
  rfl

/-- Shift response; `b₀` is the wavelength scale. -/
def Deck.recording (c : Deck d) (q : Choir m) (b₀ : ℝ) :
    Trial.Readout m d :=
  fun j S x => c.voice (b₀ * x) (q.waves j) S

structure Tuned [Zoom] (c : Hy (Deck d)) (q : Hy (Choir m)) (Y Z : Hy (V d))
    (quad : Bool) (scale : Hy (Fin m → ℝ)) : Prop where
  test (j : Fin 4 → Fin m) :
    Hit quad (Trial.diag j) (scale (j 3)) (Y ⬝ᵥ c.v) Z (c.recording q b j Finset.univ)

theorem Tuned.aim [Zoom] {c : Hy (Deck d)} {q : Hy (Choir m)} {Y Z : Hy (V d)}
    {quad : Bool} {scale : Hy (Fin m → ℝ)} (g : Tuned c q Y Z quad scale) :
    Trial.Aim quad Z (Y ⬝ᵥ c.v) scale (c.recording q b) :=
  ⟨fun j => (g.test j).first, fun j _ => (g.test j).slope, fun j => (g.test j).second⟩

section
variable [Zoom] [Early]

omit [Zoom.Early] in
theorem on_chord {G a s t : Hy ℝ} (q : Bool) {D : ℝ}
    (hg : G ≐[subp] 1) (ha : a ≐[subp] 1)
    (tune : Ev (a = accent q s / G / t))
    {x y : Hy ℝ} {v z : Hy (V d)}
    (h : ∀ i : Fin d, r * v i - G * D * vowel q (x * y) * z i ≲[subp] r ^ (0.2 : ℝ)) :
    ‖(b * a) • v - lyric q D s y (fun i => z i / t) x‖ ≲[subp] r ^ (0.2 : ℝ) := by
  refine coords_bound fun i => ?_
  let rhs : Hy ℝ := a * (r * v i - G * D * vowel q (x * y) * z i)
  refine (Budget.Bound.of_ev_eq (y := rhs) ?_).trans
    (ha.1.mul_left (h i))
  filter_upwards [tune, Fixed.r_eq, show Ev (G ≠ 0) by ugrow [hg]] with _ p e ng
  change b * a * v i - D * accent q s * vowel q (x * y) * (z i / t) =
    a * (r * v i - G * D * vowel q (x * y) * z i)
  rw [p, e]
  field_simp

theorem off_chord {v : Hy (V d)} (h : ‖v‖ ≺₀[poly] 1) (i : Fin d) :
    r * v i ≲[subp] r ^ (0.2 : ℝ) := by
  have e : Ev (|v i| ≤ ‖v‖) := .of_forall (norm_le_pi_norm v i)
  ugrow [h, e, subp_poly, Fixed.small, r_pos, Fixed.polynomial]

end

def back (B : BackgroundE) (q : Choir m) (c : Deck d) (endTime : ℝ)
    (k : Fin m) : V d :=
  fun i => q.Z B (c.dual i) endTime k

namespace Concert

variable [Zoom] [Early] [Trim.API] [ClipAPI]
  [Taylor.API] [RegAPI] [Micro.TorBoxAPI] [Cross.API]
  {B : Hy BackgroundE} {q : Hy (Choir m)} {quad : Bool}
  {c : Hy (Deck d)} (g : Concert c B q)
include g

theorem response (j : Fin 4 → Fin m)
    (pitch : Ev (q.pitch B (j 3) = if quad then Complex.I else 1))
    (x : Hy ℝ) (hx : Ev (x ∈ bar)) (i : Fin d) :
    r * c.recording q b j Finset.univ x i -
      q.gain r B (j 3) * Trial.diag j *
      vowel quad (x * (note B q c.lin (j 3) ⬝ᵥ c.v)) *
      back B q c (2 * T) (j 3) i ≲[subp] r ^ (0.2 : ℝ) := by
  have m := g.reading hx j
  by_cases e : ∀ i, j i = j 3
  · have u := m.diag _ e i
    simp only [Deck.base_chime] at u
    refine (Budget.Bound.of_ev_eq ?_).trans u
    filter_upwards [pitch, g.phase (j 3)] with _ p f
    rw [Trial.diag, ite_eq_left e, mul_one, p, f x, vowel_pitch]
    rfl
  · simp only [Trial.diag, ite_eq_right e, mul_zero, zero_mul, sub_zero]
    exact off_chord (m.off e) i

theorem calibrate {Y Z : Hy (V d)} (sy : Std 2 Y) (sz : Std 2 Z)
    (echo : Echo B q c.lin c.dual Y Z quad) :
    ∃ scale : Hy (Fin m → ℝ), (∀ k : Fin m, scale k ≲[subp] 1) ∧
      ∀ v : Hy (V d), Std 2 v → Tuned (c.play v) q Y Z quad scale := by
  choose s t hs ht ny nz using echo.reads
  let scale : Hy (Fin m → ℝ) :=
    fun k => accent quad (s k) / q.gain r B k / t k
  have ss (k) : s k ≐[subp] 1 := by ugrow [hs k, mac_subp]
  have gain := Cross.API.gain g.sounding
  have size (k) : scale k ≐[subp] 1 := by
    dsimp only [scale]
    ugrow [accent_size quad (ss k), gain k, ht k, mac_subp]
  refine ⟨scale, fun k => (size k).1, fun v sv => ⟨fun j => ?_⟩⟩
  let k := j 3
  let z : Hy (V d) := back B q c (2 * T) k
  have w := g.play sv
  have lead := w.lead j
  have tempo := (perform w.toStation lead Finset.univ).voice
  have My := Match.note_div (x := note B q c.lin k) sy sv (hs k) (ny k)
  refine hit tempo quad _ (size k) (ss k) My (z := fun i => z i / t k)
    (fun i => Match.div (sz.map fun w => w i) (ht k) (nz k i)) fun x hx =>
    on_chord quad (gain k) (size k) (.of_forall rfl) (w.response j (echo.pitch k) x hx)

end Concert
end

/-! ## Bundling -/

local notation "U" => Ground (Ten ℝ)

open Stabilization.Trial

variable {d m : ℕ}
local notation "σ" => Finset (Fin 4)
local notation "J" => Fin 4 → Fin m

section

theorem near_bar : bar ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds bar_zero

variable {E : Type} [AddCommGroup E] [Module ℝ E] {p : Gauge E} {n : ℕ}

theorem cd_cube (hp : p.Strong) {f : ℝ → E} (h : (p.cube (n + 1) bar).mem f) :
    ∀ x ∈ bar, p.CdAt n f x := by
  let := hp.normed
  let := hp.completeSpace
  obtain ⟨u, e, b⟩ := hp.valid.exists_cube_space h.choose_spec
  intro x hx
  have nh := isOpen_Ioo.mem_nhds hx
  exact hp.of_lift ((b.contDiffOn zero_lt_one zero_lt_one (.inl isOpen_Ioo)
    (Nat.lt_succ_self n)).contDiffAt nh) (Filter.eventually_of_mem nh fun _ hy => (e hy).symm)

theorem cd_trial (hp : p.Strong) (j₀ : J) {c : ℝ → J → σ → E} {x : ℝ}
    (h : ∀ j S, p.CdAt n (fun y => c y j S) x) :
    p.CdAt n (fun y : Trial.Space m × ℝ => bundle j₀ (c y.2) y.1) (0, x) := by
  unfold bundle
  refine hp.cdAt_sum (fun S _ => hp.cdAt_sum fun j _ => ?_)
  exact ((h j S).pre (i := Prod.snd) (y := ((0 : Trial.Space m), x)) (by fun_prop)).smul (by fun_prop)

end

open Src
namespace Deck

variable (c : Deck d) (q : Choir m) (s : ℝ) (j₀ : Fin 4 → Fin m)

def chords (x : ℝ) (j : J) (S : σ) : U :=
  if S = ∅ then c.field (s * x) else c.track (s * x) (q.waves j) S

def band (y : Trial.Space m × ℝ) : U :=
  bundle j₀ (c.chords q s y.2) y.1

theorem sync (x : ℝ) : SameSlots (c.chords q s x) := by
  intro j k S e
  unfold chords
  split
  · rfl
  · exact coherent _ _ fun i hi => congrArg _ (e i hi)

theorem band_axis (x : ℝ) : c.band q s j₀ (0, x) = c.field (s * x) := by
  rw [band, bundle_zero, chords, ite_eq_left rfl]

theorem band_zero : c.band q s j₀ (0, 0) = c.h.u := by rw [band_axis, mul_zero, field_zero]

theorem band_play (v : V d) (a : Trial.Space m) :
    (c.play v).band q s j₀ (a, 0) = c.band q s j₀ (a, 0) := by
  have e : (c.play v).chords q s 0 = c.chords q s 0 := by
    funext j S; simp only [chords, mul_zero, field_zero, play, track_base]
  rw [band, band, e]

def atPt (t : ℝ) (x : V 3) : U →ₗ[ℝ] Ten ℝ where
  toFun f := f t x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem band_mix (j : J) (x : ℝ) :
    mixMap₂ (dirs j) (fun a => c.band q s j₀ (a, x)) 0 = c.chords q s x j := by
  funext S t z
  let L := atPt t z
  change mixD (dirs j) (fun a => L (bundle j₀ (c.chords q s x) a)) 0 S =
    L (c.chords q s x j S)
  simp only [bundle_map]
  exact mixD_bundle _ _ (fun j k S h => congrArg L (c.sync q s x j k S h)) _

/-- Against linear maps that cannot hear any slot correction, the whole
trial only moves by the background and incident fields. -/
theorem muffled {F : Type} [AddCommGroup F] [Module ℝ F]
    (L : U →ₗ[ℝ] F) (a : Trial.Space m) (x : ℝ)
    (h : ∀ j S, L (c.track (s * x) (q.waves j) S - one (q.waves j) S) = 0) :
    L (c.band q s j₀ (a, x)) = L (c.field (s * x)) + L (incident q.w a) := by
  have u (j S) (e : S ≠ ∅) : L (c.chords q s x j S) = L (one (q.waves j) S) := by
    rw [chords, ite_eq_right e, ← sub_eq_zero, ← map_sub, h]
  rw [band, bundle_map, bundle_parts, Finset.sum_eq_zero (s := Finset.filter _ _) ?_, add_zero]
  · simp [u, one_singleton, Choir.waves, incident]
    rw [chords, ite_eq_left rfl]
  · intro S hs
    have a := (Finset.mem_filter.mp hs).2
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [u _ _ (Finset.card_pos.mp (by omega)).ne_empty, one_zero (by omega), map_zero, smul_zero]

end Deck

/-! ## Exact residuals -/

/-- Conditions for a performance at one regularity. -/
structure Setlist (c : Deck d) (q : Choir m) (s : ℝ) (k : ℕ) : Prop where
  shape : Shape 2 c.scene
  periodic : c.scene.Periodic c.P
  cd (j S) : ∀ x ∈ bar,
    (Cyclic c.P (max k 3)).CdAt 7 (fun y => c.chords q s y j S) x
  tracks (j : J) (S : σ) : ∀ x ∈ bar, Exact c (s * x) (q.waves j) S
  smooth (j S) : ContDiffAt ℝ 2 (c.recording q s j S) 0
  change : ∀ x : ℝ, c.h.shop.Tube c.P 1 (c.field x - c.h.u) ∧
    c.t.read c.P (c.field x - c.h.u) = x • c.v

namespace Setlist

open Deck
variable {c : Deck d} {q : Choir m} {s : ℝ} {k : ℕ} (g : Setlist c q s k) (j₀ : Fin 4 → Fin m)
include g

theorem exterior (a : Trial.Space m) :
    Clears c.h.shop (c.band q s j₀ (a, 0) - c.h.u - incident q.w a) := by
  intro t x hx
  change atPt t x (c.band q s j₀ (a, 0) - c.h.u - incident q.w a) = 0
  rw [map_sub, map_sub, muffled, mul_zero, field_zero, add_sub_cancel_left, sub_self]
  exact fun j S => (g.tracks j S _ bar_zero).safe t _ hx

theorem support (a : Trial.Space m) (x : ℝ) (hx : x ∈ bar) :
    Clears c.h.shop (c.band q s j₀ (a, x) - c.band q s j₀ (a, 0)) ∧
    c.t.read c.P (c.band q s j₀ (a, x) - c.band q s j₀ (a, 0)) = x • s • c.v := by
  obtain ⟨u, v⟩ := g.change (s * x)
  constructor
  · intro t z hz
    change atPt t z (c.band q s j₀ (a, x) - c.band q s j₀ (a, 0)) = 0
    rw [map_sub, muffled, muffled, add_sub_add_right_eq_sub, mul_zero, field_zero, ← map_sub]
    · exact u.safe t _ hz
    · exact fun j S => (g.tracks j S _ bar_zero).safe t _ hz
    · exact fun j S => (g.tracks j S _ hx).safe t _ hz
  · rw [map_sub, muffled, muffled, add_sub_add_right_eq_sub, mul_zero, field_zero,
      ← map_sub, v, smul_smul, mul_comm s]
    · exact fun j S => (g.tracks j S _ bar_zero).read
    · exact fun j S => (g.tracks j S _ hx).read

theorem band_cd {x} (hx : x ∈ bar) :
    (Cyclic c.P (max k 3)).CdAt 7 (c.band q s j₀) (0, x) :=
  cd_trial cyclic_strong j₀ (fun j S => g.cd j S x hx)

theorem slice {x} (hx : x ∈ bar) :
    (Cyclic c.P (max k 3)).CdAt 4 (fun a => c.band q s j₀ (a, x)) 0 :=
  ((g.band_cd j₀ hx).of_le (by decide)).pre (i := fun a => (a, x)) (by fun_prop)

variable [Taylor.API]

theorem residual (j : J) {x} (hx : x ∈ bar) {S : σ} (ne : S.Nonempty) :
    mixMap₂ (dirs j) (fun a => (clip c.γ).eval c.scene (c.band q s j₀ (a, x))) 0 S =
      c.t.emit (c.recording q s j S x) + incoming c.γ c.h (q.waves j) S := by
  have cd := (g.slice j₀ hx).cyclic_Iso (le_max_right ..)
  rw [Taylor.API.mix _ g.shape g.periodic _ ne (cd.of_le (by
    simpa using Finset.card_le_univ S)), band_mix, band_axis]
  have e (A : σ) (h : A.Nonempty) :
      c.chords q s x j A = c.track (s * x) (q.waves j) A := ite_eq_right h.ne_empty
  rw [src_congr (fun A h _ => e A h), e S ne]
  exact (g.tracks j S x hx).eqn.trans (add_comm ..)

theorem turn :
    Turn c.γ c.P c.h (c.t.read c.P) c.t.emit (s • c.v)
      (s • c.first) (s ^ 2 • c.second) k (c.band q s j₀) (c.recording q s) where
  cd := (g.band_cd j₀ bar_zero).cyclic_weaken (le_max_left ..)
  base := .of_forall fun x => by
    rw [band_axis, field, Trial.axis, smul_smul, smul_smul, ← mul_pow, mul_comm s]
  supported := (continuous_snd.continuousAt.eventually (Filter.eventually_mem_set.mpr near_bar)).mono
    (fun ⟨a, x⟩ hx => g.support j₀ a x hx)
  readout j S _ := g.smooth j S
  residual j _ ne := ⟨_, Filter.eventually_of_mem near_bar fun _ hx => g.residual j₀ j hx ne⟩

end Setlist

/-! ## Obtaining the performances -/

theorem Rhythm.cd [Zoom] {P : Hy ℝ} {u : Hy (ℝ → U)} (h : Rhythm P u) (n k : ℕ) :
    Ev (∀ x ∈ bar, (Cyclic P k).CdAt n u x) := by
  obtain ⟨_, _, h⟩ := h
  exact (h k (n + 1)).mem.mono fun m => cd_cube cyclic_strong m

namespace Concert

variable [Zoom] [Early] [Trim.API] [ClipAPI]
  [Taylor.API] [RegAPI] [Micro.TorBoxAPI]
  {c : Hy (Deck d)} {B : Hy BackgroundE} {q : Hy (Choir m)}
  (g : Concert c B q)
include g

theorem segment (j : J) (S : σ) : Segment c (q.waves j) S :=
  perform g.toStation (g.lead j) S

theorem bars (j : J) (S : σ) :
    Rhythm c.P (fun x => c.chords q b x j S) := by
  by_cases e : S = ∅
  · simp only [Deck.chords, ite_eq_left e]; exact g.field.rhythm
  · simp only [Deck.chords, ite_eq_right e]; exact (g.segment j S).track

theorem setlist (k : ℕ) : Ev (Setlist c q b k) := by
  have played (j : J) (S : σ) :
      Ev (∀ x ∈ bar, Exact c (b * x) (q.waves j) S) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hx => (g.segment j S).played hx
  have smooth (j : J) (S : σ) : Ev (ContDiffAt ℝ 2 (c.recording q b j S) 0) := by
    have h := (g.segment j S).voice.cd 2
    simp only [Nat.cast_ofNat] at h
    exact h
  have shape : Ev (Shape 2 c.scene) := by simpa using g.shape 2
  filter_upwards [shape, g.synchronized, g.field_change 1,
    ev_each (fun j => ev_each fun S => (g.bars j S).cd 7 (max k 3)),
    ev_each (fun j => ev_each (played j)), ev_each (fun j => ev_each (smooth j))]
    with _ s p e d u v using ⟨s, p, d, u, v, e⟩

theorem grows (j₀ j : J) (k : ℕ) :
    Grows (dirs j) (Cyclic c.P k) (fun a => c.band q b j₀ (a, 0)) := by
  have cd := (g.setlist k).mono (fun h =>
    (h.slice j₀ bar_zero).cyclic_weaken (le_max_left ..))
  refine ⟨cd, g.sP.map (fun p => Cyclic p k),
    (g.std.map (fun c => c.h.u)).congr (.of_forall (c.band_zero ..).symm), fun S => ?_⟩
  refine ((g.bars j S).bound k (.of_forall bar_zero)).congr ?_
  filter_upwards [cd] with _ h
  rw [h.cyclic_mixG (by simpa using Finset.card_le_univ S), Deck.band_mix]

variable [Cross.API] {Y Z : Hy (V d)} {quad : Bool} {scale : Hy (Fin m → ℝ)}

theorem error (t : Tuned c q Y Z quad scale)
    (j : J) {S : σ} (ne : S.Nonempty) :
    Error Gauge.ofNorm S (c.recording q b j S 0) := by
  by_cases e : S = Finset.univ
  · subst S
    exact ⟨fun h => absurd rfl h, gbound_ofNorm_iff.mpr (t.test j).base⟩
  exact Error.of_tiny (gbound_ofNorm_iff.mpr ((g.reading (.of_forall bar_zero) j).lower ne e))

theorem shotBase (t : Tuned c q Y Z quad scale) (j₀ : J) :
    ShotBase c.γ c.P c.h q.w (fun a => c.band q b j₀ (a, 0)) where
  center := .of_forall (c.band_zero ..)
  grows := g.grows j₀
  exterior := (g.setlist 0).mono fun h => .of_forall (h.exterior j₀)
  single j i := .of_forall (by
    intro
    rw [Deck.band_mix, Deck.chords, ite_eq_right (by simp), mul_zero, Deck.base_singleton]; rfl)
  higher j S hs k := by
    have ne := Finset.card_pos.mp (show 0 < S.card by omega)
    refine ((g.error t j ne).op (g.emit k)).congr ?_
    filter_upwards [g.setlist k] with _ h
    rw [h.residual j₀ j bar_zero ne, incoming, one_zero (by omega), add_zero]

theorem shot {tests : Hy (Fin d × Fin d → V d)} (tests_std : Std 2 tests)
    (sy : Std 2 Y) (sz : Std 2 Z) (echo : Echo B q c.lin c.dual Y Z quad)
    (j₀ : J) :
    Shot c.γ c.P c.h q.w (fun a => c.band q b j₀ (a, 0)) (c.t.read c.P) c.t.emit
      (c.t.Y c.γ c.P c.h) (fun v => c.t.Y₂ c.γ c.P c.h v v)
      (dotProduct Y) Z tests quad := by
  obtain ⟨scale, hs, test⟩ := g.calibrate sy sz echo
  refine ⟨g.shotBase (test c.v (g.std.map Deck.v)) j₀, scale, hs, fun i => ?_⟩
  let v : Hy (V d) := tests i
  have sv : Std 2 v := tests_std.app (.const i)
  exact ⟨(c.play v).band q b j₀, (c.play v).recording q b,
    .of_forall (.of_forall (c.band_play q b j₀ v)),
    fun k => ((g.play sv).setlist k).mono (fun h => h.turn j₀),
    (test v sv).aim⟩

end Concert

public theorem api [Trim.API] [ClipAPI]
  [Taylor.API] [RegAPI] [Micro.TorBoxAPI] [Cross.API] :
    Slots.API where
  play := by
    intro _ _ m d γ P h t o B q Y Z tests quad hm sγ sP sh st so
      shop station bu bp sy sz tests_std sound echo
    let c : Hy (Deck d) := ⟨γ, P, h, t, o, 0⟩
    have sc : Std 2 c := (((((sγ.map Deck.mk).app sP).app sh).app st).app so).app (.const 0)
    have g : Concert c B q := ⟨⟨⟨sc, station⟩, shop, bu, bp⟩, sound⟩
    exact ⟨g.quiet, _, g.shot tests_std sy sz echo (fun _ => ⟨0, hm⟩)⟩

end

public section

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Slots.api

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Slots
