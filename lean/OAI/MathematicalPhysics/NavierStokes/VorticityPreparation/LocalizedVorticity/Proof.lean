module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Tiny
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Cycle.Definition
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Osc.Word
import OAI.Analysis.Calculus.JetBounds.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import OAI.Analysis.VectorCalculus.Complex
import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Sort

/-! # Synthesizing localized waves

A shortcut to the general localized-motion construction in Paper I (§
“Localized volume motions in cell coordinates”). Our cell moves are
elementary shears of restricted form

    move coordinate += mask × wave(key coordinate) × g(auxiliary coordinate).

A wave without factors is one plane shear command. We realize a product
with a new factor using a commutator: conjugate by positive and negative
translations of the wave's phase and take the difference.
The required phase shifts:

* For the mask, use compact commands. The phase is chosen with arcsin;
  to achieve incompressibility we pay a second disjoint copy;
  exclude it using an extra guard mask with return copy on the other side.
* For g, use a plane shear as phase shift, in a suitable rotated frame.

This algebra is exact on the frozen models. Error estimates (including
first derivatives) for real commands were built into the calculus of
words in `Word`.
-/

open OAI.Analysis.AsymptoticField.Symbol OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace VorticityPreparation.LocalizedVorticity

open scoped FastVector

/-- The synthesized physical map agrees approximately in cell coordinates
with the frozen elementary shear. `r` is the macroscopic taper scale; `D` is a
larger budget (the word and its approximation errors cost more than the input B).
The error estimate `proxy` compares Jacobians on an input evaluated at
the **same** point on both sides, the preimage under the frozen model. -/
public structure Cycle.Sine.Made (s : Cycle.Sine) (D B r h : ℝ) (f : R3 ≃ R3) : Prop where
  word : Tiny h (h * s.period) (100 * r) D 1000 f 0
  supp : ∀ x, 20 * r < ‖x‖ → f x = x
  jac (x : R3) : ‖fderiv ℝ f x‖ ≤ B ^ 5
  disp (x : R3) : ‖f x - x‖ ≤ h * B ^ 5
  proxy (x₀ y : R3) :
    let p := (r / h)⁻¹ • x₀
    let z := h⁻¹ • f.symm (h • y)
    let z' := s.pre p y
    let e := h * D * (1 + ‖y - x₀‖)
    ‖z - z'‖ ≤ e ∧
    ∀ Z : R3 → C3, ‖ofRealMat ℂ (fderiv ℝ f (h • z)) (Z z') - s.push p Z y‖ ≤ e * ‖Z z'‖

namespace Osc

open Real Set Analysis.AsymptoticField

variable [Scale] {E : Regime} {O : Frame} {k l : ℕ} {a b : RepresentativeSequence Profile}

/-- Make both signs of a displacement, with opposite yaw. -/
structure Pair (E : Regime) (O : Frame) (k : ℕ) (a : RepresentativeSequence Profile)
    (d : RepresentativeSequence Model) : Prop where
  pos : Make E O k a (fun i p x => x + d i p x)
  neg : Make E O k (-a) (fun i p x => x + -d i p x)

variable {j m : Fin 3} {d : RepresentativeSequence Model}

lemma pair_plane (face : Faces m j O) {t : RepresentativeSequence Profile} (ht : Soft t)
    (per : Ev i, Function.Periodic (t i) (E.period i)) :
    ∃ a, Pair E O 1 a (fun i _ x => t i (x j) • unitVec m) := by
  refine ⟨_, make_plane face ht per, ?_⟩
  have hn : Soft (fun i x => -t i x) := fun x => (ht x).neg
  apply (make_plane face hn
    (per.mono fun _ hi x => congrArg Neg.neg (hi x))).congr
  exact holds_of_all fun _ => funext fun _ => funext fun _ => by rw [neg_smul]

lemma pair_compact {v : RepresentativeSequence Map} (h : CompactField E v) (O : Frame) :
    Pair E O 3 0 (fun i p _ => v i p) where
  pos := h.make O
  neg := by rw [neg_zero]; exact h.neg.make O

lemma Pair.rotate (h : Pair E O k 0 d) (O' : Frame) : Pair E O' (k + 2) 0 d where
  pos := h.pos.rotate O'
  neg := by
    have hn := h.neg
    rw [neg_zero] at hn ⊢
    exact hn.rotate O'

section
omit [Scale]

def wave (m j : Fin 3) (ν θ A : ℝ) (x : R3) : R3 :=
  (A * sin (ν * x j + θ)) • unitVec m

/-- Displacement untouched by its own translations or motion in the target direction. -/
def Stable (m : Fin 3) (d : Map) : Prop :=
  ∀ (x : R3) (s r : ℝ), d (x + s • d x + r • unitVec m) = d x

def pos (d : Map) (x : R3) := x + d x
def neg (d : Map) (x : R3) := x + -d x

def comm (u d : Map) := pos d ∘ neg u ∘ neg d ∘ neg d ∘ pos u ∘ pos d

lemma comm_amp (A x y : ℝ) :
    A * sin (x + 1 * y) - A * sin (x + -1 * y) =
      A * (2 * sin y) * sin (x + π / 2) := by
  rw [sin_add_pi_div_two, one_mul, neg_one_mul, ← sub_eq_add_neg, sin_add, sin_sub]
  ring

/-- Exact commutator identity; track the orbit in the two directions d(x), e_m. -/
lemma comm_wave (jm : j ≠ m) (ν θ A : ℝ) {d : Map} (hd : Stable m d) (x : R3) :
    comm (wave m j ν θ A) d x =
      x + wave m j ν (θ + π / 2) (A * (2 * sin (ν * (d x) j))) x := by
  let y (s r : ℝ) := x + s • d x + r • unitVec m
  let f (s : ℝ) := A * sin ((ν * x j + θ) + s * (ν * (d x) j))
  let u := wave m j ν θ A
  have D (s r) : d (y s r) = d x := hd ..
  have U (s r) : u (y s r) = f s • unitVec m := by
    have key : ν * y s r j + θ = ν * x j + θ + s * (ν * d x j) := by simp [y, jm]; ring
    simp only [u, wave, key, f]
  have P (s r) : pos d (y s r) = y (s + 1) r := by
    rw [pos, D]; simp only [y, add_smul, one_smul]; abel
  have N (s r) : neg d (y s r) = y (s - 1) r := by
    rw [neg, D]; simp only [y, sub_smul, one_smul]; abel
  have P' (s r) : pos u (y s r) = y s (r + f s) := by
    rw [pos, U]; simp only [y, add_smul, add_assoc]
  have N' (s r) : neg u (y s r) = y s (r - f s) := by
    rw [neg, U]; simp only [y, add_smul, neg_smul, sub_eq_add_neg, add_assoc]
  have amp : f 1 - f (-1) =
      A * (2 * sin (ν * d x j)) * sin (ν * x j + (θ + π / 2)) := by
    rw [← add_assoc]
    exact comm_amp ..
  change comm u d x = _
  conv_lhs => arg 3; rw [← show y 0 0 = x from by simp [y]]
  simp only [comm, Function.comp_apply, P, N, P', N']
  simp only [y, wave, zero_smul, add_zero, zero_add, sub_self, zero_sub, neg_add_cancel, amp]

end

lemma make_comm {u : RepresentativeSequence Model} (hu : Pair E O k a u) (hd : Pair E O l b d) :
    Make E O (2 * k + 4 * l) 0 (fun i p => comm (u i p) (d i p)) := by
  have h := hd.pos.comp (hu.neg.comp (hd.neg.comp (hd.neg.comp (hu.pos.comp hd.pos))))
  rw [show b + (-a + (-b + (-b + (a + b)))) = 0 from by abel,
    show l + (k + (l + (l + (k + l)))) = 2 * k + 4 * l from by omega] at h
  exact h

lemma Pair.swap (h : Pair E O l b d) : Pair E O l (-b) (fun i p x => -d i p x) where
  pos := h.neg
  neg := by simpa only [neg_neg] using h.pos

/-- Multiply a wave by one factor. Yaw is automatically reset. -/
lemma combine (jm : j ≠ m) {ν θ : RepresentativeSequence ℝ} {A : RepresentativeSequence (R3 → ℝ)}
    (hu : Pair E O k a (fun i p => wave m j (ν i) (θ i) (A i p)))
    (hd : Pair E O l b d) (hs : Ev i, ∀ p, Stable m (d i p)) :
    Pair E O (2 * k + 4 * l) 0 (fun i p x =>
      wave m j (ν i) (θ i + π / 2) (A i p * (2 * sin (ν i * d i p x j))) x) where
  pos := (make_comm hu hd).congr (hs.mono fun _ hi =>
    funext fun p => funext fun x => comm_wave jm _ _ _ (hi p) x)
  neg := by
    rw [neg_zero]
    apply (make_comm hu hd.swap).congr
    internal i
    funext p x
    have st : Stable m (fun x => -d i p x) := by
      intro y s r
      simpa using congrArg Neg.neg (hs p y (-s) r)
    rw [comm_wave jm _ _ _ st]
    simp [wave]

/-! ## Realizing the factors -/

section
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : RepresentativeSequence (V → ℝ)} {c : RepresentativeSequence ℝ}

lemma Soft.mul (hf : Soft f) (hc : c ≼ 1) : Soft (fun i x => c i * f i x) :=
  fun x => ((GJetAt.const hc).mul (hf x)).weaken (by growth)

lemma Soft.div (hf : Soft f) (hc : (1 : RepresentativeSequence ℝ) ≼ c) :
    Soft (fun i x => f i x / c i) := by
  simp only [div_eq_inv_mul]
  exact hf.mul (by growth [hc])

/-- Phase tilt for a multiplier of size at most one. Halving avoids singular endpoints. -/
def tilt (z : ℝ) := Real.arcsin (z / 2)

omit [Scale] in
@[simp] lemma tilt_zero : tilt 0 = 0 := by simp [tilt]

omit [Scale] in
lemma recover {z : ℝ} (h : |z| ≤ 1) : 2 * sin (tilt z) = z := by
  obtain ⟨lo, hi⟩ := abs_le.mp h
  rw [tilt, sin_arcsin (by linarith) (by linarith)]
  ring

open Filter in
lemma Soft.tilt (hf : Soft f) (h : Ev i, ∀ x, |f i x| ≤ 1) :
    Soft (fun i x => Osc.tilt (f i x)) := by
  intro x
  refine GJetAt.comp (g := fun _ => Osc.tilt) ?_ (hf.high x)
  let y := fun i => f i (x i)
  have hy : Ev i, y i ∈ Icc (-1) 1 := h.mono fun _ hi => abs_le.mp (hi _)
  obtain ⟨z, ⟨lo, hi⟩, ht⟩ := isCompact_Icc.ultrafilter_le_nhds (ultra.map y)
    (le_principal_iff.mpr hy)
  obtain ⟨r, hr, A, e⟩ := jetNorm_of_omega
    ((contDiffAt_arcsin (x := z / 2) (by linarith) (by linarith)).comp z
      (contDiffAt_id.div_const 2))
  have hjet : Ev i, ∀ k, JetBoundAt k 1 r Osc.tilt (y i) A := ht e
  apply GJetAt.of_jetNorm
  intro k _
  refine ⟨fun _ => r, fun _ => A, by growth [holds_of_all (fun _ => hr)], by growth, ?_⟩
  internal i [hjet]
  rw [abs_of_pos hr]
  exact (hjet _).mono le_rfl (by norm_num) le_rfl

end

def cut : R3 → ℝ := cutBall 0 2 4

omit [Scale] in
lemma cut_zero {x : R3} (hx : 4 < ‖x‖) : cut x = 0 :=
  cutBall_zero (by norm_num) (by norm_num) (by simpa using hx.le)

omit [Scale] in
lemma cut_one {x : R3} (hx : ‖x‖ ≤ 2) : cut x = 1 :=
  cutBall_one (by norm_num) (by simpa)

lemma soft_cut : Soft (fun _ => cut) := by
  intro x
  refine GJetAt.of_jetNorm fun k _ => ⟨fun _ => (4 - 2) / 8192, fun _ => 36,
    by norm_num; growth, by growth, ?_⟩
  refine holds_of_all fun _ => ?_
  rw [abs_of_pos (by norm_num)]
  exact jetAt_cutBall (by norm_num) (by norm_num)

section
omit [Scale]

lemma separate {x y : R3} (h : 8 ≤ ‖y - x‖) (hx : ‖x‖ ≤ 2) : 4 < ‖y‖ := by
  linarith [norm_sub_le y x]

/-- Two copies at ±e. The only interaction is at the original location. -/
lemma mask_product {M : R3 → ℝ} (hM : ∀ x, ‖M x‖ ≤ 1) (hz : ∀ x, 2 < ‖x‖ → M x = 0)
    (x : R3) {e : R3} (he : ‖e‖ = 8) :
    2 * sin (tilt (M x) - tilt (M (x + e))) *
      (2 * sin (tilt (cut x) - tilt (cut (x + -e)))) = M x := by
  by_cases hx : ‖x‖ ≤ 2
  · have h : 4 < ‖x + e‖ := separate (by simp [he]) hx
    rw [cut_one hx, hz (x + e) (by linarith), cut_zero (separate (by simp [he]) hx),
      tilt_zero, sub_zero, sub_zero, recover (hM x), recover (by norm_num), mul_one]
  rw [hz x (not_le.mp hx)]
  by_cases hy : ‖x + e‖ ≤ 2
  · have h : 8 ≤ ‖x + -e - (x + e)‖ := by
      rw [show x + -e - (x + e) = -(2 : ℝ) • e from by rw [neg_smul, two_smul]; abel]
      norm_num [norm_smul, he]
    rw [cut_zero (separate h hy), cut_zero (separate (by simp [he]) hy)]
    simp
  simp [hz _ (not_le.mp hy)]

end

variable {ν : RepresentativeSequence ℝ}

/-- Make translations implementing the desired tilt (plus its shifted return). -/
lemma mask_pair (jm : j ≠ m) (hν : (1 : RepresentativeSequence ℝ) ≼ ν) {L : ℝ} (hL : |L| = 8)
    {c : RepresentativeSequence (R3 → ℝ)} (hc : Soft c) (hb : Ev i, ∀ x, |c i x| ≤ 1)
    (hz : Ev i, ∀ x, 4 < ‖x‖ → c i x = 0)
    (E : Regime) (O : Frame) :
    ∃ v : RepresentativeSequence Map, Pair E O 3 0 (fun i p _ => v i p) ∧ Ev i, ∀ p,
      ν i * v i p j =
        tilt (c i ((E.r i)⁻¹ • p)) - tilt (c i ((E.r i)⁻¹ • p + L • unitVec m)) := by
  have hm := hc.tilt hb
  have hp : Ev i, 0 < E.r i := E.one_r.mono fun _ h => one_pos.trans_le h
  let u := fun i p => tilt (c i ((E.r i)⁻¹ • p)) / ν i
  have hs : High (fun i (x : R3) => (E.r i)⁻¹ • x) := high_scale (by growth [E.one_r])
  have soft : Soft u := Soft.div (fun x => (hm _).comp (hs x)) hν
  have sm : Ev i, |E.r i * L| ≤ 8 * E.r i := by
    internal i
    rw [abs_mul, abs_of_pos hp, hL, mul_comm]
  have supp : Ev i, ∀ p, 4 * E.r i < ‖p‖ → u i p = 0 := by
    internal i [hp, hz]
    intro p h
    have : 4 < ‖(E.r i)⁻¹ • p‖ := by
      rwa [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_eq_div, lt_div_iff₀ hp]
    simp [u, hz _ this]
  obtain ⟨v, hv, eq⟩ := prescribe (E := E) jm.symm sm soft supp
  refine ⟨v, pair_compact hv O, ?_⟩
  have hn : Ev i, ν i ≠ 0 := by growth [hν]
  internal i [hn, hp, eq]
  intro p
  rw [eq]
  simp [u, mul_sub, mul_div_cancel₀ _ hn, smul_add, mul_smul, hp.ne']

omit [Scale] in
lemma orient {a b : Fin 3} (h : a ≠ b) : ∃ O, Faces a b O := by
  obtain ⟨O, d, v, u⟩ := Moving.align h
  have D : O.symm.toLinearMap.det = 1 :=
    O.toLinearEquiv.det_coe_symm.trans ((congrArg Inv.inv d).trans inv_one)
  exact ⟨⟨O.symm, D⟩, show O.symm _ = _ from v ▸ O.symm_apply_apply _, u⟩

/-- Assemble the product at word length 90:
`1` (wave), `14` (first mask), `40` (second mask), `42` (rotate),
`88` (modulate), `90` (rotate back). -/
theorem synthesize (E : Regime) {m j k : Fin 3} (jm : j ≠ m) (jk : j ≠ k) (mk : m ≠ k)
    {ν B : RepresentativeSequence ℝ} (φ : RepresentativeSequence ℝ)
    (ν_top : ν ≼ 1) (ν_bot : (1 : RepresentativeSequence ℝ) ≼ ν)
    (freq : Ev i, ∃ z : ℤ, ν i * E.period i = z * (2 * π))
    (B_top : B ≼ 1) (B_one : Ev i, 1 ≤ B i)
    {M : RepresentativeSequence (R3 → ℝ)} (mask : Soft M) (mask_norm : Ev i, ∀ x, ‖M i x‖ ≤ 1)
    (mask_zero : Ev i, ∀ x, 2 < ‖x‖ → M i x = 0)
    {g : RepresentativeSequence Profile} (aux : Soft g) (aux_norm : Ev i, ∀ x, ‖g i x‖ ≤ B i)
    (aux_per : Ev i, Function.Periodic (g i) (E.period i)) :
    Make E ident 90 0 (fun i p x =>
      x + (M i ((E.r i)⁻¹ • p) * sin (ν i * x j + φ i) * g i (x k)) • unitVec m) := by
  obtain ⟨O, hO⟩ := orient jm.symm
  let θ := fun i => φ i - π / 2 - π / 2 - π / 2
  obtain ⟨a, base⟩ : ∃ a, Pair E O 1 a (fun i _ => wave m j (ν i) (θ i) (B i)) := by
    apply pair_plane hO (t := fun i z => B i * sin (ν i * z + θ i))
    · refine Soft.mul ?_ B_top
      exact fun x => ((high_scale ν_top x).add_const θ).sin
    · internal i [freq]
      obtain ⟨z, hz⟩ := freq
      intro x
      beta_reduce
      rw [mul_add, hz, add_right_comm, sin_add_int_mul_two_pi]
  have cb : ∀ x, |cut x| ≤ 1 := fun _ =>
    (abs_of_nonneg cutBall_nonneg).trans_le cutBall_le_one
  obtain ⟨v, masked, v_eq⟩ := mask_pair jm ν_bot (L := 8) (by norm_num) mask mask_norm
    (mask_zero.mono fun _ hi x hx => hi x (by linarith)) E O
  obtain ⟨w, guardPair, w_eq⟩ := mask_pair jm ν_bot (L := -8) (by norm_num) soft_cut
    (holds_of_all fun _ => cb) (holds_of_all fun _ _ => cut_zero) E O
  -- Wave times two macroscopic factors.
  have one := combine jm base masked (holds_of_all fun _ _ _ _ _ => rfl)
  have two := combine jm one guardPair (holds_of_all fun _ _ _ _ _ => rfl)
  -- Rotate to the frame of the next phase command.
  obtain ⟨O', hO'⟩ := orient jk
  let h := fun i x => tilt (g i x / B i) / ν i
  have bp : Ev i, 0 < B i := B_one.mono fun _ hi => one_pos.trans_le hi
  have small : Ev i, ∀ x, |g i x / B i| ≤ 1 := by
    internal i [bp, aux_norm]
    intro x
    rw [abs_div, abs_of_pos bp, div_le_one bp]
    exact aux_norm x
  have ht := aux.div (by growth [B_one] : (1 : RepresentativeSequence ℝ) ≼ B)
  have hh : Soft h := (ht.tilt small).div ν_bot
  obtain ⟨_, finalPair⟩ := pair_plane hO' hh (aux_per.mono fun _ hi x => by unfold h; rw [hi])
  have three := combine jm (two.rotate O') finalPair
    (holds_of_all fun i _ x s r => by simp [jk.symm, mk.symm])
  -- Rotate home and identify the product.
  apply ((three.rotate ident).pos).congr
  have hn : Ev i, ν i ≠ 0 := by growth [ν_bot]
  internal i [hn, bp, small, mask_norm, mask_zero, v_eq, w_eq]
  funext p x
  have xe : (h i (x k) • unitVec j : R3) j = h i (x k) := by simp
  have gr : 2 * sin (ν i * h i (x k)) = g i (x k) / B i := by
    rw [show ν i * h i (x k) = _ from mul_div_cancel₀ _ hn, recover (small _)]
  rw [xe, gr, mul_assoc (B i) (2 * _), v_eq, w_eq, neg_smul,
    mask_product mask_norm mask_zero _ (by norm_num [norm_smul])]
  simp only [wave, θ, sub_add_cancel]
  congr 2
  rw [mul_comm (B i), mul_assoc _ (B i), mul_div_cancel₀ _ bp.ne', mul_right_comm]

end Osc

/-! # Finishing the estimate for localized wave motion

We transfer the map-level approximation to the inverse map
and pushforward. Then extract an absolute polynomial budget.
-/

namespace Cycle.Sine.Good

open Set

variable {B : ℝ} {s : Sine} (h : s.Good B)

include h

lemma pre_map (p x : R3) : s.pre p (s.map p x) = x := by
  have e : s.disp p (s.map p x) = s.disp p x := by
    simp [Sine.disp, Sine.map, h.move_key.symm, h.move_aux.symm]
  rw [Sine.pre, e, Sine.map, add_sub_cancel_right]

lemma diff (hB : 0 < B) (p x : R3) : DifferentiableAt ℝ (s.disp p) x :=
  (h.disp_jet hB 1 p x).smooth.differentiableAt (by simp)

lemma lip (hB : 0 < B) (p : R3) : LipschitzWith ⟨3 * B ^ 2, by positivity⟩
    (fun x => s.disp p x • (unitVec s.move : R3)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, norm_unitVec, mul_one]
  refine Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => h.diff hB p z) ?_
    convex_univ (mem_univ _) (mem_univ _)
  intro z _
  change _ ≤ 3 * B ^ 2
  simpa only [div_inv_eq_mul, mul_assoc, ← sq] using
    (h.disp_jet hB 1 p z).fderiv_le (inv_pos_of_pos hB) le_rfl

lemma lip_pre (hB : 0 < B) (p x y : R3) :
    ‖s.pre p x - s.pre p y‖ ≤ (1 + 3 * B ^ 2) * ‖x - y‖ :=
  (LipschitzWith.id.sub (h.lip hB p)).norm_sub_le ..

lemma jac (hB : 0 < B) (p x : R3) : ‖fderiv ℝ (s.map p) x‖ ≤ 1 + 3 * B ^ 2 :=
  norm_fderiv_le_of_lipschitz ℝ (LipschitzWith.id.add (h.lip hB p))

lemma push_map (hB : 0 < B) (p : R3) (Z : R3 → C3) (x : R3) :
    s.push p Z x = ofRealMat ℂ (fderiv ℝ (s.map p) (s.pre p x)) (Z (s.pre p x)) := by
  rw [Sine.push]
  set y := s.pre p x
  let d := h.diff hB p y
  have e (i : Fin 3) : fderiv ℝ (s.map p) y (unitVec i) =
      unitVec i + partialDeriv i (s.disp p) y • unitVec s.move := by
    change partialDeriv i _ _ = _
    unfold Sine.map
    simp [partialDeriv_add _ (show DifferentiableAt ℝ (fun x => x) y from differentiableAt_id)
      (d.fun_smul (differentiableAt_const _)),
      partialDeriv_smul _ d (differentiableAt_const _), partialDeriv_id]
  beta_reduce
  conv_rhs => arg 2; rw [← sum_unitVec (Z y)]
  simp_rw [map_sum, map_smul, ofRealMat_unitVec, e, map_add, map_smul, ofRealVec_unitVec,
    smul_add, Finset.sum_add_distrib, sum_unitVec, Finset.sum_smul]
  simp_rw [smul_comm (Z y _), ← smul_assoc]

lemma map_disp (hB : 0 < B) (p x : R3) : ‖s.map p x - x‖ ≤ 3 * B := by
  simpa [Sine.map, norm_smul] using (h.disp_jet hB 1 p x).norm_le

end Cycle.Sine.Good

namespace Osc

open LocalizedVorticity.Cycle Analysis.AsymptoticField Set

variable [Scale] {E : Regime}

structure Input (E : Regime) where
  s : RepresentativeSequence Sine
  B : RepresentativeSequence ℝ
  good : Ev i, (s i).Good (B i)
  period : Ev i, (s i).period = E.period i
  ten : Ev i, 10 ≤ B i
  B_top : B ≼ 1

namespace Input

attribute [-simp] Pi.smul_apply -- prefer pointwise Ns action (speed)

variable (I : Input E)

lemma one : Ev i, 1 ≤ I.B i := I.ten.mono fun _ h => le_trans (by norm_num) h
lemma pos : Ev i, 0 < I.B i := I.one.mono fun _ h => one_pos.trans_le h

def target : RepresentativeSequence Model := fun i p => (I.s i).map ((E.r i)⁻¹ • p)

lemma made_target : Make E ident 90 0 I.target := by
  obtain ⟨m, hm⟩ := holds_eq_fin (fun i => (I.s i).move)
  obtain ⟨j, hj⟩ := holds_eq_fin (fun i => (I.s i).key)
  obtain ⟨k, hk⟩ := holds_eq_fin (fun i => (I.s i).aux)
  have g := I.good
  have p := I.period
  have hν : Ev i, (I.B i)⁻¹ ≤ (I.s i).freq ∧ (I.s i).freq ≤ I.B i :=
    g.mono fun _ h => h.freq
  have lo : Ev i, 0 ≤ (I.B i)⁻¹ := I.pos.mono fun _ h => inv_nonneg_of_nonneg h.le
  have sep : j ≠ m ∧ j ≠ k ∧ m ≠ k := by
    internal i [g, hm, hj, hk]
    rw [← hm, ← hj, ← hk]
    exact ⟨g.move_key.symm, g.key_aux, g.move_aux⟩
  refine (synthesize E sep.1 sep.2.1 sep.2.2 (fun i => (I.s i).phase)
    (ν := fun i => (I.s i).freq) ?_ ?_ ?_ I.B_top I.one
    (Soft.of_cost I.B_top I.pos (g.mono fun _ h => h.mask_cost)) ?_ ?_
    (Soft.of_cost I.B_top I.pos (g.mono fun _ h => h.cost))
    (g.mono fun _ h x => (h.cost 0 x).norm_le) ?_).congr ?_
  · have nn : Ev i, 0 ≤ (I.s i).freq := by internal i [lo, hν]; exact lo.trans hν.1
    growth [nn, I.B_top, hν]
  · growth [I.pos, I.B_top, lo, hν]
  · internal i [g, p]; rw [← p]; exact g.commensurate
  · internal i [g]
    intro x
    rw [Real.norm_of_nonneg (g.mask x).1]
    exact (g.mask x).2
  · exact g.mono fun _ h x hx => h.support x hx.le
  · internal i [g, p]; rw [← p]; exact g.per
  · internal i [hm, hj, hk]
    rw [← hm, ← hj, ← hk]
    rfl

variable {f : RepresentativeSequence Map}

def pre (p y : RepresentativeSequence R3) :
    RepresentativeSequence R3 := fun i => (I.s i).pre ((E.r i)⁻¹ • p i) (y i)

/-- Compare inverse maps at output y. First run both forward from z,
then use Lipschitz of model inverse to perturb its starting point. -/
lemma inverse (hf : Approx E f I.target) (p z y : RepresentativeSequence R3)
    (eq : Ev i, f i (E.h i • z i) = E.h i • y i)
    {η : RepresentativeSequence ℝ} (he : E.h ≼ η) (hy : E.h • y - p ≼ η) :
    z - I.pre p y ≼ η ∧
    (fun i => fderiv ℝ (f i) (E.h i • z i) -
      fderiv ℝ (I.target i (p i)) (I.pre p y i)) ≼ η := by
  have hz : E.h • z - p ≼ η := by
    apply via _ hy
    apply ((hf.disp (E.h • z)).neg.trans he).congr
    internal i
    simp [eq]
  let t := fun i => I.target i (p i) (z i)
  have h : E.h • (t - y) ≼ E.h * η := by
    apply (hf.shift (y := z) he hz (by rw [sub_self]; exact Growth.zero)).1.neg.congr
    internal i
    simp [t, eq, smul_sub]
  have ht : t - y ≼ η := by growth [E.pos, h]
  have back : z - I.pre p y ≼ η := by
    have hle : Ev i, ‖z i - I.pre p y i‖ ≤ (1 + 3 * I.B i ^ 2) * ‖t i - y i‖ := by
      filter_upwards [I.good, I.pos] with i g bp
      have e : I.pre p t i = z i := g.pre_map _ _
      rw [← e]
      exact g.lip_pre bp ..
    growth [hle, I.B_top, ht]
  refine ⟨back, (hf.shift he hz ?_).2⟩
  rw [← smul_sub]
  exact (Growth.refl _).smul back

def Proxy (s : Sine) (f : Map) (r h Q : ℝ) (x₀ y z : R3) : Prop :=
  let p := (r / h)⁻¹ • x₀
  let z' := s.pre p y
  let e := h * Q * (1 + ‖y - x₀‖)
  ‖z - z'‖ ≤ e ∧
  ‖fderiv ℝ f (h • z) - fderiv ℝ (s.map p) z'‖ ≤ e

lemma proxy (hf : Approx E f I.target) :
    Ev i, ∀ x₀ y z, f i (E.h i • z) = E.h i • y →
      Proxy (I.s i) (f i) (E.r i) (E.h i) (E.Q i) x₀ y z := by
  nonstandard
  intro x₀ y z eq
  let η := fun i => E.h i * (1 + ‖y i - x₀ i‖)
  let p := E.h • x₀
  obtain ⟨h₁, h₂⟩ := I.inverse hf p z y eq (η := η) (by growth)
    (by unfold p; rw [← smul_sub]; growth)
  have pay {V : Type} [SeminormedAddCommGroup V] (t : RepresentativeSequence V) (ht : t ≼ η) :
      Ev i, ‖t i‖ ≤ E.h i * E.Q i * (1 + ‖y i - x₀ i‖) := by
    growth [E.Q_large, E.Q_one, E.pos, ht]
  filter_upwards [pay _ h₁, pay _ h₂] with i hi hi'
  have e : (E.r i / E.h i)⁻¹ • x₀ i = (E.r i)⁻¹ • p i := by
    simp [p, div_eq_mul_inv, smul_smul, mul_comm]
  unfold Proxy
  rw [e]
  exact ⟨hi, hi'⟩

-- Sharper bounds come for free from the model: freeze right at the evaluation point.
lemma bounds (hf : Approx E f I.target) :
    Ev i, ∀ x, ‖fderiv ℝ (f i) x‖ ≤ I.B i ^ 5 ∧
      ‖f i x - x‖ ≤ E.h i * I.B i ^ 5 := by
  apply holds_all.mpr
  intro x
  let z := E.h⁻¹ • x
  let w := fun i => I.target i (x i) (z i)
  let J := fun i => fderiv ℝ (I.target i (x i)) (z i)
  have eq : Ev i, E.h i • z i = x i := E.pos.mono fun _ h => smul_inv_smul₀ h.ne' _
  obtain ⟨a, b⟩ := hf.shift (x := x) (p := x) (y := z)
    (Growth.refl E.h) (by rw [sub_self]; exact Growth.zero)
    ((Growth.zero (E := fun _ => R3)).congr (by internal i; simp [eq]))
  have ea : Ev i, ‖f i (x i) - E.h i • w i‖ ≤ E.h i := by growth [a, E.tiny, E.pos]
  have eb : Ev i, ‖fderiv ℝ (f i) (x i) - J i‖ ≤ 1 := by growth [b, E.tiny]
  filter_upwards [I.good, I.pos, I.ten, E.pos, eq, ea, eb] with i g bp ten hp eq ea eb
  constructor
  · have hj : ‖J i‖ ≤ 1 + 3 * I.B i ^ 2 := g.jac bp ..
    exact (norm_le_norm_sub_add _ (J i)).trans ((add_le_add eb hj).trans (by pay [ten]))
  · have hw : ‖E.h i • w i - x i‖ ≤ E.h i * (3 * I.B i) := by
      rw [← eq, ← smul_sub, norm_smul, Real.norm_of_nonneg hp.le]
      exact mul_le_mul_of_nonneg_left (g.map_disp bp _ _) hp.le
    apply (norm_sub_le_norm_sub_add_norm_sub _ (E.h i • w i) _).trans
    exact (add_le_add ea hw).trans (by pay [ten, hp])

lemma made :
    Ev i, ∃ f, (I.s i).Made (E.Q i) (I.B i) (E.r i) (E.h i) f := by
  obtain ⟨f, ap, word, supp⟩ := make_zero_iff.mp I.made_target
  filter_upwards [word, supported supp, I.bounds ap, I.proxy ap, I.good,
    I.pos, I.period, E.pos] with i word supp bounds proxy g bp pe hp
  let F := Equiv.ofBijective (f i) word.bijective
  refine ⟨F, ?_, supp, fun x => (bounds x).1, fun x => (bounds x).2, ?_⟩
  · rw [pe]
    exact word.weaken (by decide)
  intro x₀ y p z z' e
  obtain ⟨h₁, h₂⟩ := proxy x₀ y z (by
    rw [show E.h i • z = _ from smul_inv_smul₀ hp.ne' _]
    exact F.apply_symm_apply _)
  refine ⟨h₁, fun Z => ?_⟩
  rw [g.push_map bp p Z y, ← sub_apply, ← ofRealMat_sub]
  apply (ContinuousLinearMap.le_opNorm ..).trans
  rw [norm_ofRealMat]
  exact mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)

end Input

/-! ## Polynomial extraction -/

structure Request where
  D : ℝ
  B : ℝ
  r : ℝ
  h : ℝ
  Q : ℝ
  s : Sine
  B_mem : B ∈ Icc 10 D
  r_mem : r ∈ Icc 1 D
  h_pos : 0 < h
  small : h * Q ≤ 1
  good : s.Good B

def Request.ok (x : Request) : Prop := ∃ f, x.s.Made x.Q x.B x.r x.h f

lemma works (x : RepresentativeSequence Request) (cheap : (fun i => (x i).D) ≼ 1)
    (ceil : ∀ i, 2 ≤ (x i).Q ∧ Scale.n i = ⌈(x i).Q⌉₊) :
    Ev i, (x i).ok := by
  have ten := holds_of_all fun i => (x i).B_mem.1
  have cheap' : (fun i => (x i).B) ≼ 1 := by
    growth [cheap, ten, holds_of_all fun i => (x i).B_mem.2]
  have big : (1 : RepresentativeSequence ℝ) ≺ (fun i => (x i).Q) := by growth [(ceil_growth ceil).2]
  have qp := holds_of_all fun i => one_le_two.trans (ceil i).1
  have hp := holds_of_all fun i => (x i).h_pos
  have rp := holds_of_all fun i => (x i).r_mem.1
  have pp : Ev i, 0 < (x i).s.period := holds_of_all fun i =>
    (inv_pos_of_pos (lt_of_lt_of_le (by norm_num) (x i).B_mem.1)).trans_le (x i).good.period.1
  let E : Regime := {
    h i := (x i).h
    r i := (x i).r
    period i := (x i).s.period
    Q i := (x i).Q
    pos := hp
    tiny := by growth [hp, qp, big, holds_of_all fun i => (x i).small]
    one_r := rp
    r_small := by growth [rp, cheap, holds_of_all fun i => (x i).r_mem.2]
    period_pos := pp
    period_up := by growth [pp, cheap', holds_of_all fun i => (x i).good.period.2]
    Q_one := qp
    Q_large := big }
  let I : Input E := ⟨_, _, holds_of_all (fun i => (x i).good), holds_of_all (fun _ => rfl),
    ten, cheap'⟩
  exact I.made

end Osc

namespace Cycle

open Analysis.AsymptoticField Osc

/-- Synthesize any elementary shear. The budget loss is a fixed power. -/
public theorem make_sine : ∃ C : ℕ, 1 ≤ C ∧
    ∀ {D B r h : ℝ} {s : Sine}, B ∈ Set.Icc 10 D → r ∈ Set.Icc 1 D →
      0 < h → h * D ^ C ≤ 1 → s.Good B →
      ∃ f, s.Made (D ^ C) B r h f := by
  obtain ⟨C, hC⟩ := polynomial Request.D Request.Q (P := fun _ => True) (Q := Request.ok)
    (fun x _ => le_trans (by norm_num) (x.B_mem.1.trans x.B_mem.2))
    (fun x _ => works x)
  refine ⟨C + 1, Nat.succ_pos _, ?_⟩
  intro D B r h s b r' hp small good
  exact hC ⟨D, B, r, h, _, s, b, r', hp, small, good⟩
    (pow_le_pow_right₀ (le_trans (by norm_num) (b.1.trans b.2)) (Nat.le_succ C)) trivial

end Cycle

end VorticityPreparation.LocalizedVorticity

end

end OAI.MathematicalPhysics.NavierStokes
