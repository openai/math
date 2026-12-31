module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
public import OAI.MathematicalPhysics.NewtonianGravity.Symp.Basic
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Compact.Batch
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Estimate lemmas for multiple shooting

* At reference the linearized system is block diagonal. Bound its inverse using
  a block inversion formula derived here.
* The fixed point map will vanish at coupling zero and iterate zero,
  with zero iterate derivative there. We give a scaling argument for
  bootstrap to power gain, including estimates for the iterates.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Compact

open Filter
open scoped Topology OAI.MathematicalPhysics.NewtonianGravity.FastNormed

variable {ι : Type} {b : Batch ι}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Block

open ContinuousLinearMap Symp

open scoped FastBox FastBoxCLM
set_option maxSynthPendingDepth 3

variable {W Z X Y : Type} [FastBox W] [FastBox Z] [FastBox X] [FastBox Y]

/-!
## A block inversion lemma for multiple shooting

Between returns in the isolated construction we will shoot by moving the
initial section coordinates slightly and varying a flight time. There are
natural coordinates on the tangent block:

* energy and time,
* spinor and reduced section,
* sticking data.

One Newton column block goes from these coordinates to state vectors:
a variation in triple phase space and a variation in sticking data.

Here is the linear algebra for inverting such a block. The last diagonal
block is identity. Away from that component the symplectic transpose nearly
inverts. It is convenient to use only standard symplectic forms with the
appropriate scale on the section. There is a nilpotent correction: spin
and section variables are coupled through a decomposable mixed term,
and the time-energy pair couples triangularly with them.

This constructs the inverse polynomially, from just the block and the
reciprocal of the scale. This last feature is useful for analytic estimates
on wide tests (directions in which analyticity radii should *not* shrink
just because of large real norms).
-/

section Algebra

abbrev Inner (W Z : Type) := ((ℝ × ℝ) × W) × Z
abbrev Step (W Z Y : Type) := Inner W Z × Y

/-- Pure time. -/
def vertical (r : ℝ) : Inner W Z := (((0, r), 0), 0)

variable (A : Bil W) (B : Bil Z) (C : Bil X)

/-- Structure needed to invert a shooting block. -/
structure Sound (c : ℝ) (J : Step W Z Y →L[ℝ] X × Y) : Prop where
  scale : c ≠ 0
  exterior u : (J u).2 = u.2
  time u r :
    C (J (u, 0)).1 (J (vertical r, 0)).1 = u.1.1.1 * r
  shell : ∃ α : W →L[ℝ] ℝ, ∃ β : Z →L[ℝ] ℝ,
    ∀ u v : Inner W Z, u.1.1.1 = 0 → v.1.1.1 = 0 →
      C (J (u, 0)).1 (J (v, 0)).1 =
        A u.1.2 v.1.2 + c * B u.2 v.2 -
          (α u.1.2 * β v.2 - α v.1.2 * β u.2)

def form : Bil (Inner W Z) := prodForm (prodForm (canon ℝ) A) B

private theorem form_eq (c : ℝ) (u v : Inner W Z) :
    form A (c • B) u v =
      u.1.1.1 * v.1.1.2 - v.1.1.1 * u.1.1.2 + A u.1.2 v.1.2 + c * B u.2 v.2 := by
  rw [form, prodForm_apply, prodForm_apply, canon_real_apply]
  rfl

/-! ### Nilpotence -/

section Nil

/-- Skewness annihilates the second correction: if a linear form is
represented by a vector, it vanishes on that vector. -/
private theorem annihilate {A : Bil W} (h : IsSymp A)
    {x : W} {α : W →L[ℝ] ℝ} {c : ℝ}
    (ha : ∀ y, A x y = α y * c) : α x = 0 := by
  rcases mul_eq_zero.mp ((ha x).symm.trans (h.self x)) with h | hc
  · exact h
  · rw [h.eq_zero (x := x) (by intro y; rw [ha, hc, mul_zero]), map_zero]

private theorem mixed {A : Bil W} {B : Bil Z}
    (hA : IsSymp A) (hB : IsSymp B)
    (α : W →L[ℝ] ℝ) (β : Z →L[ℝ] ℝ)
    {u v : Inner W Z}
    (h : ∀ w z, A v.1.2 w + B v.2 z = α u.1.2 * β z - α w * β u.2) :
    α v.1.2 = 0 ∧ β v.2 = 0 ∧
    (α u.1.2 = 0 → β u.2 = 0 → v.1.2 = 0 ∧ v.2 = 0) := by
  have h1 w : A v.1.2 w = α w * (-β u.2) := by
    have := h w 0
    rw [map_zero, add_zero, map_zero, mul_zero, zero_sub] at this
    rw [this, mul_neg]
  have h2 z : B v.2 z = β z * α u.1.2 := by
    have := h 0 z
    rw [map_zero, zero_add, map_zero, zero_mul, sub_zero] at this
    rw [this, mul_comm]
  exact ⟨annihilate hA h1, annihilate hB h2, fun hw hz =>
    ⟨hA.eq_zero (by intro w; rw [h1, hz, neg_zero, mul_zero]),
     hB.eq_zero (by intro z; rw [h2, hw, mul_zero])⟩⟩

variable {A B C} {c : ℝ} {J : Step W Z Y →L[ℝ] X × Y}

private theorem nil_inner (hA : IsSymp A) (hB : IsSymp B) (hC : IsSkew C)
    (h : Sound A B C c J)
    (q : Inner W Z → Inner W Z)
    (hq : ∀ u v, form A (c • B) (q u) v =
      form A (c • B) u v - C (J (u, 0)).1 (J (v, 0)).1)
    (u : Inner W Z) : q (q (q (q u))) = 0 := by
  have hB' := hB.smul h.scale
  have hs : IsSymp (form A (c • B)) :=
    ((isSymp_canon ℝ).prodForm hA).prodForm hB'
  have vertical_pair x r : form A (c • B) x (vertical r) = x.1.1.1 * r := by
    simp only [form_eq, vertical, zero_mul, sub_zero, map_zero, add_zero, mul_zero]
  have energy x : (q x).1.1.1 = 0 := by
    have := hq x (vertical 1)
    rw [vertical_pair, vertical_pair, h.time, sub_self, mul_one] at this
    exact this
  obtain ⟨α, β, hab⟩ := h.shell
  have hor x (hx : x.1.1.1 = 0) := mixed hA hB' α β (u := x) (v := q x) (by
    intro w z
    have hm := hq x (((0, 0), w), z)
    rw [form_eq, form_eq, hab _ _ hx rfl] at hm
    simp only [mul_zero, zero_mul, sub_zero, zero_add, sub_sub_cancel] at hm
    exact hm)
  obtain ⟨hw, hz, -⟩ := hor _ (energy u)
  obtain ⟨hw', hz'⟩ := (hor _ (energy (q u))).2.2 hw hz
  let r := (q (q (q u))).1.1.2
  have he : q (q (q u)) = vertical r :=
    Prod.ext (Prod.ext (Prod.ext (energy _) rfl) hw') hz'
  rw [he]
  apply hs.eq_zero
  intro v
  rw [hq, hs.skew (vertical r), vertical_pair, hC, h.time, sub_self]

private def ErrNil (J : W →L[ℝ] X) (L : X →L[ℝ] W) : Prop :=
  let Q := 1 - L.comp J
  ∀ x, Q (Q (Q (Q (Q x)))) = 0

private theorem nil_full (hA : IsSymp A) (hB : IsSymp B) (hC : IsSkew C)
    (h : Sound A B C c J)
    (L : X × Y →L[ℝ] Step W Z Y)
    (hl : ∀ b, (L b).2 = b.2)
    (hp : ∀ b v, form A (c • B) (L b).1 v = C b.1 (J (v, 0)).1) :
    ErrNil J L := by
  unfold ErrNil
  intro Q x
  let q u := (Q (u, 0)).1
  have hy y : (Q y).2 = 0 := sub_eq_zero.mpr ((hl _).trans (h.exterior y)).symm
  have hq u : Q (u, 0) = (q u, 0) := Prod.ext rfl (hy _)
  rw [show Q x = ((Q x).1, 0) from Prod.ext rfl (hy _), hq, hq, hq, hq]
  refine Prod.ext (nil_inner hA hB hC h q ?_ _) rfl
  intro u v
  rw [show q u = u - (L (J (u, 0))).1 from rfl, map_sub, sub_apply, hp]

end Nil

/-! ### Approximate left inverse and finite correction -/

/-- Symplectic transpose of the internal part (before including scale). -/
def back (J : Step W Z Y →L[ℝ] X × Y) : X × Y →L[ℝ] Inner W Z :=
  spAdj (form A B) (pull C (fst ℝ X Y)) (J.comp (inl ..))

private theorem back_pair {A : Bil W} {B : Bil Z}
    (hA : IsSymp A) (hB : IsSymp B)
    (J : Step W Z Y →L[ℝ] X × Y) (b : X × Y) (v : Inner W Z) :
    form A B (back A B C J b) v = C b.1 (J (v, 0)).1 := by
  have hs : IsSymp (form A B) := ((isSymp_canon ℝ).prodForm hA).prodForm hB
  have := hs.spAdj_left (pull C (fst ℝ X Y)) (J.comp (inl ..)) b v
  rw [pull_apply] at this
  exact this

/-- Include reciprocal scale on second part. -/
def unscale (s : ℝ) : W × Z →L[ℝ] W × Z :=
  ((inl ℝ W Z).comp (fst ..)) + s • ((inr ℝ W Z).comp (snd ..))

private theorem unscale_pair {c : ℝ} (hc : c ≠ 0) (u v : W × Z) :
    prodForm A (c • B) (unscale c⁻¹ u) v = prodForm A B u v := by
  have : unscale c⁻¹ u = (u.1, c⁻¹ • u.2) :=
    Prod.ext (by change u.1 + c⁻¹ • 0 = u.1; rw [smul_zero, add_zero]) (zero_add _)
  rw [this, prodForm_apply, prodForm_apply]
  change _ + c * B (c⁻¹ • u.2) v.2 = _
  rw [map_smul, smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hc]

/-- Approximate left inverse. -/
def approx (s : ℝ) (J : Step W Z Y →L[ℝ] X × Y) :
    X × Y →L[ℝ] Step W Z Y :=
  ((unscale (W := (ℝ × ℝ) × W) (Z := Z) s).comp (back A B C J)).prod (snd ℝ X Y)

/-- Finite correction of an approximate left inverse. -/
def exactify (J : W →L[ℝ] X) (L : X →L[ℝ] W) : X →L[ℝ] W :=
  let Q := 1 - L.comp J
  L + Q.comp (L + Q.comp (L + Q.comp (L + Q.comp L)))

private theorem exactify_left (J : W →L[ℝ] X) (L : X →L[ℝ] W) (h : ErrNil J L) :
    Function.LeftInverse (exactify J L) J := by
  intro x
  let Q := 1 - L.comp J
  let y := L (J x)
  change y + Q (y + Q (y + Q (y + Q y))) = x
  have : y = x - Q x := (sub_sub_cancel ..).symm
  simp only [this, map_sub, sub_add_sub_cancel]
  exact (congrArg (x - ·) (h x)).trans (sub_zero _)

private theorem read_inverse
    (hd : Module.finrank ℝ W = Module.finrank ℝ X)
    {J : W →L[ℝ] X} {M : X →L[ℝ] W} (h : Function.LeftInverse M J) :
    J.IsInvertible ∧ J.inverse = M := by
  have hi := isInvertible_of_injective h.injective hd
  exact ⟨hi, ContinuousLinearMap.ext fun y =>
    ((h _).symm.trans (congrArg M (hi.self_apply_inverse y)))⟩

/-- Invert the shooting block. -/
theorem Sound.invert
    {A : Bil W} {B : Bil Z} {C : Bil X} {c : ℝ}
    {J : Step W Z Y →L[ℝ] X × Y}
    (h : Sound A B C c J)
    (hA : IsSymp A) (hB : IsSymp B) (hC : IsSkew C)
    (hd : Module.finrank ℝ (Inner W Z) = Module.finrank ℝ X) :
    J.IsInvertible ∧ J.inverse = exactify J (approx A B C c⁻¹ J) := by
  apply read_inverse
  · rw [Module.finrank_prod, hd, Module.finrank_prod]
  apply exactify_left
  refine nil_full hA hB hC h (approx A B C c⁻¹ J) (fun _ => rfl) ?_
  exact fun b v =>
    (unscale_pair (prodForm (canon ℝ) A) B h.scale (back A B C J b) v).trans
      (back_pair C hA hB J b v)

end Algebra

/-! ### Estimate by the block formula -/

private theorem spAdj_est (A : Bil W) (C : Bil X) {J : ι → E → W →L[ℝ] X}
    (h : b.Est 18 J) :
    b.Est 18 (fun i y => spAdj A C (J i y)) :=
  ((b.e_fixed A.inverse).clm_comp (((b.e_fixed C.flip).clm_comp h).clm_flip) :)

private theorem unscale_est {s : ι → E → ℝ} (h : b.Est 2 s) :
    b.Est 2 (fun i y => unscale (W := W) (Z := Z) (s i y)) :=
  ((b.e_fixed ((inl ℝ W Z).comp (fst ℝ W Z))).add_max
    (h.smul (b.e_fixed ((inr ℝ W Z).comp (snd ℝ W Z)))) :)

private theorem exactify_est {J : ι → E → W →L[ℝ] X}
    {L : ι → E → X →L[ℝ] W} (hJ : b.Est 18 J) (hL : b.Est 20 L) :
    b.Est 172 (fun i y => exactify (J i y) (L i y)) := by
  have hQ : b.Est 38 (fun i y => 1 - (L i y).comp (J i y)) :=
    ((b.e_fixed (1 : W →L[ℝ] W)).sub_max (hL.clm_comp hJ) :)
  have h1 := hL.add_max (hQ.clm_comp hL)
  have h2 := hL.add_max (hQ.clm_comp h1)
  have h3 := hL.add_max (hQ.clm_comp h2)
  exact (hL.add_max (hQ.clm_comp h3) :)

variable {J : ι → E → Step W Z Y →L[ℝ] X × Y}

private theorem back_est (A : Bil W) (B : Bil Z) (C : Bil X) (hJ : b.Est 18 J) :
    b.Est 18 (fun i y => back A B C (J i y)) :=
  (spAdj_est (form A B) (pull C (fst ℝ X Y))
    (hJ.clm_comp (b.e_fixed (inl ℝ (Inner W Z) Y))) :)

private theorem approx_est (A : Bil W) (B : Bil Z) (C : Bil X) {s : ι → E → ℝ}
    (hJ : b.Est 18 J) (hs : b.Est 2 s) :
    b.Est 20 (fun i y => approx A B C (s i y) (J i y)) := by
  have h1 := (unscale_est (W := (ℝ × ℝ) × W) (Z := Z) hs).clm_comp (back_est A B C hJ)
  exact (h1.clm_prod ((b.e_fixed (snd ℝ X Y)).raise (by decide)) :)

/-- Power bound for the inverse block. -/
theorem inverse_est
    {A : Bil W} {B : Bil Z} {C : Bil X} {c : ι → E → ℝ}
    (hA : IsSymp A) (hB : IsSymp B) (hC : IsSkew C)
    (hd : Module.finrank ℝ (Inner W Z) = Module.finrank ℝ X)
    (hJ : b.Est 18 J) (hs : b.Est 2 (fun i y => (c i y)⁻¹))
    (hj : ∀ᶠ z in b.l ×ˢ 𝓝 0, Sound A B C (c z.1 z.2) (J z.1 z.2)) :
    b.Est 172 (fun i y => (J i y).inverse) :=
  (exactify_est hJ (approx_est A B C hJ hs)).congr
    (hj.mono fun _ hz => (hz.invert hA hB hC hd).2)

end Block

/-! ## Picard after scaling -/

namespace Newton

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Canonical choice by iteration limit, when this exists. -/
def solution (f : V → V) : V := limUnder atTop (fun n => f^[n] 0)

/-- Conclusions about the iteration. -/
structure Solved (f : V → V) (a q : ℝ) : Prop where
  fixed : f (solution f) = solution f
  tendsto : Tendsto (fun n => f^[n] 0) atTop (𝓝 (solution f))
  iter n : ‖f^[n] 0‖ ≤ a
  error n : dist (f^[n] 0) (solution f) ≤ q ^ n
  bound : ‖solution f‖ ≤ a

private theorem scaled {f g : V → V} {q M a : ℝ} {y : V}
    (ha : 0 < a) (ha1 : a ≤ 1)
    (he : ∀ w, a • g w = f (a • w))
    (hq : 0 ≤ q) (hq1 : q < 1) (hM : M ≤ 1)
    (hy : ‖y‖ ≤ M) (hfix : g y = y)
    (hg : ∀ w, ‖w‖ ≤ M → ‖g w‖ ≤ M ∧ dist (g w) (g y) ≤ q * dist w y) :
    solution f = a • y ∧ Solved f a q := by
  have norm_scale (z : V) : ‖a • z‖ = a * ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg ha.le]
  have size (z : V) (hz : ‖z‖ ≤ M) : ‖a • z‖ ≤ a := by
    rw [norm_scale]
    exact mul_le_of_le_one_right ha.le (hz.trans hM)
  have iter (n : ℕ) : ‖g^[n] 0‖ ≤ M ∧ dist (g^[n] 0) y ≤ q ^ n := by
    induction n with
    | zero =>
      simpa only [Function.iterate_zero_apply, norm_zero, dist_zero_left, pow_zero] using
        And.intro ((norm_nonneg y).trans hy) (hy.trans hM)
    | succ n ih =>
      obtain ⟨hw, hw'⟩ := hg _ ih.1
      rw [Function.iterate_succ_apply', pow_succ']
      rw [hfix] at hw'
      exact ⟨hw, hw'.trans (mul_le_mul_of_nonneg_left ih.2 hq)⟩
  have fi (n : ℕ) : f^[n] 0 = a • g^[n] 0 := by
    induction n with
    | zero => exact (smul_zero _).symm
    | succ n ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', he]
  have err (n : ℕ) : dist (f^[n] 0) (a • y) ≤ q ^ n := by
    rw [fi, dist_eq_norm, ← smul_sub, norm_scale, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg ha1).trans (iter n).2
  have ht : Tendsto (fun n => f^[n] 0) atTop (𝓝 (a • y)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) err (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1))
  have sol := show solution f = _ from ht.limUnder_eq
  refine ⟨sol, ?_, sol.symm ▸ ht, fun n => ?_, sol.symm ▸ err, sol.symm ▸ size y hy⟩
  · rw [sol, ← he, hfix]
  · rw [fi]; exact size _ (iter n).1

open Metric
variable [CompleteSpace V]

private theorem solve_map {f g : E × V → V} {a q M r : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1)
    (he : ∀ z v, a • g (z, v) = f (z, a • v))
    (hg : ABound r g (0, 0) M)
    (hr : 0 < r) (hm : M < r / 2) (hm' : M ≤ 1)
    (hq : 0 ≤ q) (hq1 : q < 1) (hle : M ≤ q * (r / 2)) :
    ABound (r / 2) (fun z => solution (fun v => f (z, v))) 0 a ∧
      Solved (fun v => f (0, v)) a q := by
  let y z := rootNear (fun v => v - g (z, v)) 0
  obtain ⟨hy, hy'⟩ := hg.fixed hr hm
  have hhalf := half_lt_self hr
  have h (z : E) (hz : z ∈ ball 0 (r / 2)) :
      solution (fun v => f (z, v)) = a • y z ∧ Solved (fun v => f (z, v)) a q := by
    have hz' := ball_subset_ball hhalf.le hz
    have hy0 := hy.bound z hz'
    refine scaled ha ha1 (he z) hq hq1 hm' hy0 (hy' z hz').1.symm ?_
    have mem {v : V} (hv : ‖v‖ ≤ M) : (z, v) ∈ closedBall (0, 0) (r / 2) := by
      rw [mem_closedBall, Prod.dist_eq]
      exact max_le (mem_ball.mp hz).le (by simpa only [dist_zero_right] using hv.trans hm.le)
    intro v hv
    refine ⟨hg.bound _ (lt_of_le_of_lt (mem hv) hhalf), ?_⟩
    have hh := hg.lip hhalf (mem hv) (mem hy0)
    rw [sub_half, Prod.dist_eq, dist_self, max_eq_right dist_nonneg] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hr)).mpr hle) dist_nonneg)
  refine ⟨?_, (h 0 (mem_ball_self (half_pos hr))).2⟩
  have hw : ABound (r / 2) (fun z => a • y z) 0 a := by
    refine (((ABound.const a).smul hy).shrink hhalf.le).mono ?_
    rw [Real.norm_of_nonneg ha.le]
    exact mul_le_of_le_one_right ha.le hm'
  exact hw.congr (fun _ hz => (h _ hz).1)

/-- Small return on the rescaled iteration ball ⇒ convergence with power
gain, including analyticity of the limit. -/
theorem solve {a k : ℤ} {f : ι → E → V → V} (ha : a ≤ 0) (hk : k < -1)
    (h : b.Est (a + k) (fun i (w : E × V) => f i w.1 (b.p a i • w.2))) :
    b.Est a (fun i z => solution (f i z)) ∧
      ∀ᶠ i in b.l, Solved (f i 0) (b.p a i) (b.p (k + 1) i) := by
  let g i (w : E × V) := b.p (-a) i • f i w.1 (b.p a i • w.2)
  have hg : b.Est k g := (h.scale (-a)).raise (by omega)
  obtain ⟨r, hr, C, hC, hb⟩ := hg.raw.bound
  have main : ∀ᶠ i in b.l,
      ABound (r / 2) (fun z => solution (f i z)) 0 (b.p a i) ∧
      Solved (f i 0) (b.p a i) (b.p (k + 1) i) := by
    filter_upwards [hb, b.absorb_const C (show k < 0 by omega),
      (b.vanish (show k + 1 < 0 by omega)).eventually (gt_mem_nhds one_pos),
      b.absorb_const (C / (r / 2)) (show k < k + 1 by omega)] with i hb h1 h2 h3
    rw [mul_one, abs_of_pos (b.pos _ _)] at hb
    have hle : C * b.p k i ≤ b.p (k + 1) i * (r / 2) := by
      rw [← div_le_iff₀ (half_pos hr), mul_div_right_comm]
      exact h3.le
    refine solve_map (f := fun w => f i w.1 w.2)
      (b.pos _ _) ((b.le ha i).trans_eq (b.p_zero i)) ?_ hb hr
      (hle.trans_lt (mul_lt_of_lt_one_left (half_pos hr) h2))
      (h1.le.trans_eq (b.p_zero i)) (b.pos _ _).le h2 hle
    intro z v
    dsimp only [g]
    rw [b.p_neg, smul_inv_smul₀ (b.pos _ _).ne']
  refine ⟨?_, main.mono fun _ => And.right⟩
  refine AEst.of_bound (.of_forall fun _ => one_pos) (half_pos hr)
    (Asymptotics.isBigO_refl _ _) (main.mono fun i hi => ?_)
  rw [mul_one]
  exact hi.1

end Newton

/-! ## Vectors of shooting increments -/

namespace Newton

open ContinuousLinearMap

variable {S : Type} [NormedAddCommGroup S]

/-- One variable per step. A fixed Banach space, to allow uniform estimates. -/
abbrev Tape (S : Type) [NormedAddCommGroup S] := lp (fun _ : ℕ => S) ⊤

theorem tape_bound (v : Tape S) (j : ℕ) : ‖v j‖ ≤ ‖v‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero v j

variable [NormedSpace ℝ S]

def read (j : ℕ) : Tape S →L[ℝ] S := lp.evalCLM (𝕜 := ℝ) _ ⊤ j
def put (j : ℕ) : S →L[ℝ] Tape S :=
  lp.singleContinuousLinearMap ℝ (fun _ : ℕ => S) ⊤ j

/-- Total increment over a prefix. -/
def prefixMap (j : ℕ) : Tape S →L[ℝ] S :=
  ∑ i ∈ Finset.range j, read i

theorem prefixMap_apply (j : ℕ) (v : Tape S) :
    prefixMap j v = ∑ i ∈ Finset.range j, v i :=
  sum_apply ..

theorem prefix_zero (v : Tape S) : prefixMap 0 v = 0 := by
  rw [prefixMap_apply, Finset.range_zero, Finset.sum_empty]

theorem prefix_succ (j) (v : Tape S) :
    prefixMap (j + 1) v = prefixMap j v + v j := by
  rw [prefixMap_apply, Finset.sum_range_succ, prefixMap_apply]

private theorem norm_read (j) : ‖read (S := S) j‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one (fun v => (tape_bound v j).trans_eq (one_mul _).symm)

private theorem norm_put (j) : ‖put (S := S) j‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact (lp.norm_single (E := fun _ : ℕ => S) ENNReal.coe_lt_top j x).le

theorem norm_prefix (j) : ‖prefixMap (S := S) j‖ ≤ j := by
  have h : ‖prefixMap (S := S) j‖ ≤ ∑ _i ∈ Finset.range j, (1 : ℝ) :=
    norm_sum_le_of_le _ (fun i _ => norm_read i)
  rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h

variable {m : ℤ} {v : ι → E → Tape S}

theorem read_est (h : b.Est m v) (j : ι → ℕ) :
    b.Est m (fun i z => (v i z) (j i)) := by
  have he : b.Est 0 (fun i (_ : E) => read (S := S) (j i)) :=
    b.e_const (b.big_of_le (.of_forall fun _ => (norm_read _).trans_eq (b.p_zero _).symm))
  rw [← zero_add m]
  exact he.apply h

private theorem put_est {f : ι → E → S} (h : b.Est m f) (j : ι → ℕ) :
    b.Est m (fun i z => put (j i) (f i z)) := by
  have he : b.Est 0 (fun i (_ : E) => put (S := S) (j i)) :=
    b.e_const (b.big_of_le (.of_forall fun _ => (norm_put _).trans_eq (b.p_zero _).symm))
  rw [← zero_add m]
  exact he.apply h

theorem prefix_est (h : b.Est m v) {j : ι → ℕ} (hj : ∀ᶠ i in b.l, j i ≤ b.T i) :
    b.Est (1 + m) (fun i z => prefixMap (j i) (v i z)) := by
  have he : b.Est 1 (fun i (_ : E) => prefixMap (S := S) (j i)) :=
    b.e_const (b.big_of_le (hj.mono fun _ hi =>
      (norm_prefix _).trans (hi.trans_eq (b.p_one _).symm)))
  exact he.apply h

/-! ## The multiple shooting solver -/

/-- Problem in which an argument can be incremented with `step`. At
stage j the argument a incorporates all previous increments; we need
the stage residual to vanish for the chosen increment. -/
structure Problem (A S W : Type)
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup S] [NormedSpace ℝ S] where
  count : ℕ
  step : S →L[ℝ] A
  residual : ℕ → A → S → W

namespace Problem

variable {A W : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (p : Problem A S W)

def jac (j : ℕ) (a : A) : S →L[ℝ] W := fderiv ℝ (p.residual j a) 0

def update (j : ℕ) (ref a : A) (v : Tape S) : S :=
  v j - (p.jac j ref).inverse (p.residual j (a + p.step (prefixMap j v)) (v j))

/-- One iteration. Uses linearization on reference. -/
def sweep (ref a : A) (v : Tape S) : Tape S :=
  ∑ j ∈ Finset.range p.count, put j (p.update j ref a v)

/-- The solution. -/
def solve (ref a : A) : Tape S := solution (p.sweep ref a)

theorem sweep_apply (r a : A) (v : Tape S) (j : ℕ) (hj : j < p.count) :
    p.sweep r a v j = p.update j r a v := by
  change read j (∑ _ ∈ _, _) = _
  rw [map_sum, Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hj)]
  · exact lp.single_apply_self (E := fun _ : ℕ => S) ⊤ j (p.update j r a v)
  · intro i _ h
    exact lp.single_apply_ne (E := fun _ : ℕ => S) ⊤ i (p.update i r a v) h.symm

/-- Regularity at a reference argument. Here all residuals would continue
to vanish with zero increments, even if we shifted slightly. -/
structure Nominal (r : A) : Prop where
  diff j (hj : j < p.count) : DifferentiableAt ℝ (Function.uncurry (p.residual j)) (r, 0)
  shifted j (hj : j < p.count) : ∀ᶠ x in 𝓝 0, p.residual j (r + p.step x) 0 = 0
  invertible j (hj : j < p.count) : (p.jac j r).IsInvertible

variable {p} {r : A}

theorem residual_zero (h : p.Nominal r) {a : A} {v : Tape S} (hf : p.sweep r a v = v)
    (j) (hj : j < p.count) :
    p.residual j (a + p.step (prefixMap j v)) (v j) = 0 := by
  have hm := p.sweep_apply r a v j hj
  rw [hf, update] at hm
  have he := congrArg (p.jac j r) (sub_eq_self.mp hm.symm)
  rwa [(h.invertible j hj).self_apply_inverse, map_zero] at he

theorem sweep_zero (a : A) (h : ∀ j < p.count, p.residual j a 0 = 0) :
    p.sweep r a 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hu : p.update j r a 0 = 0 := by
    rw [update, map_zero, map_zero, add_zero]
    change 0 - (p.jac j r).inverse (p.residual j a 0) = 0
    rw [h _ (Finset.mem_range.mp hj), map_zero, sub_zero]
  rw [hu, map_zero]

theorem solve_zero (a : A) (h : ∀ j < p.count, p.residual j a 0 = 0) :
    p.solve r a = 0 :=
  (show Tendsto (fun n => (p.sweep r a)^[n] 0) atTop (𝓝 0) from
    tendsto_const_nhds.congr fun n => (Function.iterate_fixed (sweep_zero a h) n).symm).limUnder_eq

/-! ### Vanishing derivative -/

private theorem line (x : A) : HasDerivAt (fun t : ℝ => t • x) x 0 := by
  have := (hasDerivAt_id (0 : ℝ)).smul_const x
  rw [one_smul] at this
  exact this

private theorem residual_deriv (h : p.Nominal r) (j) (hj : j < p.count)
    (x : A) (y w : S) :
    HasDerivAt (fun t : ℝ => p.residual j
      (r + t • t • x + p.step (t • y)) (t • w)) (p.jac j r w) 0 := by
  let R := Function.uncurry (p.residual j)
  let D := fderiv ℝ R (r, 0)
  have hD : HasFDerivAt R D (r, 0) := (h.diff j hj).hasFDerivAt
  -- Pure current increment: diagonal Jacobian.
  have hjac : p.jac j r = D.comp (inr ℝ A S) :=
    (hD.comp _ ((hasFDerivAt_const r (0 : S)).prodMk (hasFDerivAt_id _))).fderiv
  -- Increment of previous sum: zero by shifted matching.
  have hd : HasDerivAt (fun t : ℝ => p.step (t • y)) (p.step y) 0 :=
    p.step.hasFDerivAt.comp_hasDerivAt 0 (line y)
  have hz : D (p.step y, 0) = 0 := by
    have he := hD.comp_hasDerivAt_of_eq 0
      ((hd.const_add r).prodMk (hasDerivAt_const 0 (0 : S)))
      (by simp only [zero_smul, map_zero, add_zero])
    apply he.unique
    apply (hasDerivAt_const 0 (0 : W)).congr_of_eventuallyEq
    have ht : Tendsto (fun t : ℝ => t • y) (𝓝 0) (𝓝 0) := by
      simpa only [zero_smul] using (line y).continuousAt.tendsto
    exact ht.eventually (h.shifted j hj)
  have a : HasDerivAt (fun t : ℝ => r + t • t • x + p.step (t • y)) (p.step y) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).smul (line x)).const_add r).add hd
    rw [id_eq, zero_smul, one_smul, zero_add, zero_add] at this
    exact this
  have he : D (p.step y, w) = p.jac j r w := by
    rw [show (p.step y, w) = (p.step y, (0 : S)) + (0, w) from
      Prod.ext (add_zero _).symm (zero_add _).symm, map_add, hz, zero_add, hjac]
    rfl
  rw [← he]
  exact (hD.comp_hasDerivAt_of_eq 0 (a.prodMk (line w))
    (by simp only [zero_smul, map_zero, add_zero]) :)

/-- The iteration matrix is zero because of the diagonal preconditioner.
Stated along any direction, with a second-order argument perturbation. -/
private theorem sweep_deriv (h : p.Nominal r) (x : A) (v : Tape S) :
    HasDerivAt (fun t : ℝ => p.sweep r (r + t • t • x) (t • v)) 0 0 := by
  have one (j) (hj : j ∈ Finset.range p.count) :
      HasDerivAt (fun t : ℝ => put j (p.update j r (r + t • t • x) (t • v))) 0 0 := by
    rw [Finset.mem_range] at hj
    have he := (line (v j)).sub <|
      (p.jac j r).inverse.hasFDerivAt.comp_hasDerivAt 0
        (residual_deriv h j hj x (prefixMap j v) (v j))
    rw [(h.invertible j hj).inverse_apply_self, sub_self] at he
    have hp := (put j).hasFDerivAt.comp_hasDerivAt 0 he
    rw [map_zero] at hp
    apply hp.congr_of_eventuallyEq
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [update, map_smul (prefixMap j)]
    rfl
  have := HasDerivAt.fun_sum one
  rw [Finset.sum_const_zero] at this
  exact this

private theorem radial_zero (h : p.Nominal r) (x : A) (v : Tape S) :
    ∀ j : ℕ, j < 2 →
      deriv^[j] (fun t : ℝ => p.sweep r (r + t • t • x) (t • v)) 0 = 0 := by
  intro j hj
  rcases show j = 0 ∨ j = 1 by omega with rfl | rfl
  · have hr (j) (hj : j < p.count) : p.residual j r 0 = 0 := by
      simpa only [map_zero, add_zero] using (h.shifted j hj).self_of_nhds
    simp only [Function.iterate_zero_apply, zero_smul, add_zero]
    exact sweep_zero r hr
  · exact (sweep_deriv h x v).deriv

/-! ### Solver estimate -/

section Estimates

variable {P : ι → Problem A S W}

/-- Widen a batch across all step indices. -/
def rows (b : Batch ι) (P : ι → Problem A S W) : Batch (ι × ℕ) :=
  b.wide fun i => ↑(Finset.range (P i).count)

/-- A coarse sweep estimate. -/
theorem sweep_est {v : ι → E → Tape S} {r a : ι → E → A}
    (hc : ∀ᶠ i in b.l, (P i).count ≤ b.T i)
    (hv : b.Est (-18) v)
    (hk : (rows b P).Est 172 (fun z w => ((P z.1).jac z.2 (r z.1 w)).inverse))
    (hr : (rows b P).Est 2 (fun z w => (P z.1).residual z.2
      (a z.1 w + (P z.1).step (prefixMap z.2 (v z.1 w))) ((v z.1 w) z.2))) :
    b.Est 175 (fun i w => (P i).sweep (r i w) (a i w) (v i w)) := by
  have hv' : (rows b P).Est (-18) (fun z => v z.1) :=
    hv.reindex wide_fst
  refine Batch.Est.range_sum
    (s := fun i => (P i).count)
    (f := fun i j w => put j ((P i).update j (r i w) (a i w) (v i w)))
    (k := 174) (m := 1) ?_ (hc.mono fun i hi => hi.trans_eq (b.p_one i).symm)
  exact (put_est ((read_est hv' Prod.snd).sub_max (hk.apply hr)) Prod.snd :)

variable [CompleteSpace S]

/-- Use a broad analytic bound (on the sweep with small perturbations)
to solve the problem including power gain in the iteration.

* T → ∞, q ≥ 1000, h = T^(-q).
* Test `r` around nominal problems.
* Perturb by `x`, namely shoot at arguments r + s*x, iterate scaled by T^(-18).
  For s=t², iteration scaled further by t, we use a coarse bound T^175.
  (Apply `sweep_est` to certify this.)
* At s=(T^18 h²)² we solve analytically. The increments are bounded by h²,
  and iteration has error bound (h*T)^n after n iterations. -/
theorem solve_est {r a x : ι → E → A} {q : ℤ} (hq : 1000 ≤ q)
    (hn : ∀ᶠ z in b.l ×ˢ 𝓝 0, (P z.1).Nominal (r z.1 z.2))
    (hb : b.Est 175 (fun i (z : (E × Tape S) × ℝ) => (P i).sweep (r i z.1.1)
      (r i z.1.1 + z.2 • z.2 • x i z.1.1) (z.2 • b.p (-18) i • z.1.2)))
    (ha : ∀ i w, r i w + b.p (36 - 4 * q) i • x i w = a i w) :
    b.Est (-(2 * q)) (fun i w => (P i).solve (r i w) (a i w)) ∧
    ∀ᶠ i in b.l, Solved ((P i).sweep (r i 0) (a i 0)) (b.p (-(2 * q)) i) (b.p (-q + 1) i) := by
  unfold solve
  refine Newton.solve (a := -(2 * q)) (k := -q)
    (f := fun i w => (P i).sweep (r i w) (a i w)) (by omega) (by omega) ?_
  have hm := (show Tendsto (fun z : ι × (E × Tape S) => (z.1, z.2.1))
    (b.l ×ˢ 𝓝 0) (b.l ×ˢ 𝓝 0) from
      tendsto_fst.prodMk ((continuous_fst.tendsto (0 : E × Tape S)).comp tendsto_snd)).eventually hn
  have hg := hb.radial (n := 2) (hm.mono fun z hi =>
    radial_zero hi (x z.1 z.2.1) (b.p (-18) z.1 • z.2.2))
    (show 18 - 2 * q < 0 by omega)
  refine (hg.raise (m := -(2 * q) + -q) (by omega)).congr' (.of_forall fun i z => ?_)
  rw [smul_smul, smul_smul, ← b.p_add, ← b.p_add, ← ha,
    show (18 - 2 * q) + (18 - 2 * q) = 36 - 4 * q by omega,
    show (18 - 2 * q) + -18 = -(2 * q) by omega]

end Estimates

/-! ### Symmetry -/

private theorem inverse_cov {J J' : S →L[ℝ] W}
    (h : J.IsInvertible) (h' : J'.IsInvertible)
    (g : S →L[ℝ] S) (k : W →L[ℝ] W) (he : J'.comp g = k.comp J) (y : W) :
    J'.inverse (k y) = g (J.inverse y) := by
  apply h'.injective
  rw [h'.self_apply_inverse]
  change k y = (J'.comp g) (J.inverse y)
  rw [he]
  exact (congrArg k (h.self_apply_inverse y)).symm

private theorem partial_derivative (h : p.Nominal r) {j} (hj : j < p.count) :
    HasFDerivAt (p.residual j r) (p.jac j r) 0 := by
  apply DifferentiableAt.hasFDerivAt
  exact (h.diff j hj).comp (0 : S) (differentiableAt_const r |>.prodMk differentiableAt_id)

private theorem jac_cov {r' : A} (h : p.Nominal r) (h' : p.Nominal r')
    {j} (hj : j < p.count) (g : S →L[ℝ] S) (k : W →L[ℝ] W)
    (he : ∀ᶠ x in 𝓝 0, p.residual j r' (g x) = k (p.residual j r x)) :
    (p.jac j r').comp g = k.comp (p.jac j r) := by
  have h1 : HasFDerivAt (p.residual j r') (p.jac j r') (g 0) :=
    map_zero g |>.symm ▸ partial_derivative h' hj
  exact (h1.comp 0 g.hasFDerivAt).unique
    ((k.hasFDerivAt.comp 0 (partial_derivative h hj)).congr_of_eventuallyEq he)

/-- Agreement through all steps, up to a linear action on shooting vectors. -/
def Match (p : Problem A S W) (g : S →L[ℝ] S) (v v' : Tape S) :=
  ∀ j < p.count, v' j = g (v j)

omit [NormedAddCommGroup W] [NormedSpace ℝ W] in
lemma Match.sum {v v' : Tape S} {g : S →L[ℝ] S} (h : p.Match g v v')
    {j} (hj : j ≤ p.count) :
    prefixMap j v' = g (prefixMap j v) := by
  rw [prefixMap_apply, prefixMap_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i ((Finset.mem_range.mp hi).trans_le hj)

/-- Symmetry of solved increments. We require covariance of the residuals:
* at the nominal argument and near zero increment;
* for matching approximate tapes in the solution balls (we use this for the iterates).

There is no requirement that the transformation preserve those balls. -/
theorem match_solve {a r' a' : A} {rad q : ℝ}
    (h : p.Nominal r) (h' : p.Nominal r')
    (hs : Solved (p.sweep r a) rad q) (hs' : Solved (p.sweep r' a') rad q)
    (g : S →L[ℝ] S) (k : W →L[ℝ] W)
    (h0 : ∀ j < p.count, ∀ᶠ x in 𝓝 0, p.residual j r' (g x) = k (p.residual j r x))
    (he : ∀ v v' : Tape S, ‖v‖ ≤ rad → ‖v'‖ ≤ rad → p.Match g v v' →
      ∀ j < p.count,
        p.residual j (a' + p.step (prefixMap j v')) (v' j) =
          k (p.residual j (a + p.step (prefixMap j v)) (v j))) :
    p.Match g (p.solve r a) (p.solve r' a') := by
  have hi (n : ℕ) : p.Match g ((p.sweep r a)^[n] 0) ((p.sweep r' a')^[n] 0) := by
    induction n with
    | zero => exact fun _ _ => (map_zero g).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      intro j hj
      rw [p.sweep_apply _ _ _ j hj, p.sweep_apply _ _ _ j hj, update, update,
        he _ _ (hs.iter n) (hs'.iter n) ih j hj,
        inverse_cov (h.invertible j hj) (h'.invertible j hj) g k
          (jac_cov h h' hj _ _ (h0 j hj)), map_sub, ih j hj]
  intro j hj
  have hx := (read j).continuous.tendsto _ |>.comp hs'.tendsto
  have hy := ((g.comp (read j)).continuous.tendsto _).comp hs.tendsto
  exact (tendsto_nhds_unique (hx.congr (fun n => hi n j hj)) hy :)

end Problem
end Newton
end OAI.MathematicalPhysics.NewtonianGravity.Three.Compact
