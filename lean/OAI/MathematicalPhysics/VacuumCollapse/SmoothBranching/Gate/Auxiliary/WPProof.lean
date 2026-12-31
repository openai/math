module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary.WP
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveSmall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Comm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.CBall
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsIterated
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevFourierModes
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Slice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsOps

/-!
# Proof of the auxiliary solution theorem

Cf. Ai2.1. See `WP` for `WPAPI` and context.

* `Tame`: estimate prolongation errors. Show how to pay for lower
  jets by combining currents.
* `WPProof`: triangular induction (`combined`) gives a single current
  for the full jet, for abstract coefficients close enough to the
  target. Choose actual coefficients via a secant; by compactness
  this works on a smallness bootstrap (three below top forcing order).
  We now have the current (`exists_current`).
* Uniform estimates by integrating, improving and thus closing the
  bootstrap (`a_priori`).
* Continuation to a global smooth solution.
* Continuous dependence in the uniformly small class, via uniqueness
  (including ancient solutions) by the same damping at order zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section
open SmoothBranching.Extensions
open scoped _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

/-!
## Prolongation errors for the auxiliary equation

Here we commute the equation for a correction to a profile, with a
small residual. We need the estimates to scale homogeneously in the
(correction, residual) pair.

Use a smooth secant to write the equation as
`g ∂∂u = A(u, ∂u) + r`, where `A` denotes a linear map depending on
`(p, u, ∂u)`. Prolong the system, using **the same** `A` on every
level. We don't use the exact linearization
at the solution, so derivatives hitting `A` yield errors involving
the prolonged gradient. But those terms are small: they have a low
derivative of `u` as a factor.

Indeed at each order the error is bounded linearly by:
* the previous jet (absent in order zero),
* derivatives of `r`,
* the size of the prolonged state times the smallness parameter.

This is convenient to see using the same weight.
The `p` profile (prescribed parameters) is of bounded size and
doesn't have to be small.
-/

section
namespace Tame

open Comm _root_.Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {m : ℕ} {x : V 4} {u : V 4 → E}

local notation "D" => prolong

@[expose] public def jet (u : V 4 → E) (x : V 4) : Jet1 E := (u x, grad u x)

lemma jet_reg (hu : ContDiffAt ℝ ∞ u x) : ContDiffAt ℝ ∞ (jet u) x :=
  hu.prodMk (grad_reg hu)

lemma D_jet (hu : ContDiffAt ℝ ∞ u x) (I : Word m) :
    D I (jet u) x = jet (D I u) x := by
  unfold jet
  rw [D_prod hu (grad_reg hu), D_grad hu]

def levelSize (m : ℕ) (u : V 4 → E) (x : V 4) : ℝ :=
  ‖fun I : Word m => jet (D I u) x‖

lemma level_nonneg : 0 ≤ levelSize m u x := norm_nonneg _

lemma jet_le (I : Word m) : ‖jet (D I u) x‖ ≤ levelSize m u x :=
  norm_le_pi_norm (fun J => jet (D J u) x) I

lemma level_le (hu : ContDiffAt ℝ ∞ u x) : levelSize m u x ≤ jnorm (m + 1) u x :=
  state_le hu

def previous (m : ℕ) (u : V 4 → E) (x : V 4) : ℝ :=
  if m = 0 then 0 else jnorm m u x

lemma previous_nonneg : 0 ≤ previous m u x := by
  unfold previous
  split
  · exact le_rfl
  · exact jnorm_nonneg _ _ _

lemma recover (hu : ContDiffAt ℝ ∞ u x) :
    jnorm (m + 1) u x ≤ (4 ^ (m + 1) * 2) * (previous m u x + levelSize m u x) := by
  have h : jnorm m u x ≤ previous m u x + levelSize m u x := by
    unfold previous
    split
    next hm =>
      subst m
      rw [jnorm_zero, zero_add]
      have hh := jet_le (u := u) (x := x) (m := 0) Fin.elim0
      rw [D_empty] at hh
      exact (norm_fst_le (jet u x)).trans hh
    · exact le_add_of_nonneg_right level_nonneg
  rw [mul_assoc, two_mul]
  exact (le_state hu le_rfl).trans (mul_le_mul_of_nonneg_left
    (add_le_add h (le_add_of_nonneg_left previous_nonneg)) (by positivity))

lemma linear {g : V 4 → Mat 4 4} {A : V 4 → Jet1 E →L[ℝ] E}
    {r : V 4 → E} {H : ℝ}
    (hu : ContDiffAt ℝ ∞ u x)
    (hg : ContDiffAt ℝ ∞ g x)
    (hA : ContDiffAt ℝ ∞ A x)
    (hr : ContDiffAt ℝ ∞ r x)
    (he : ∀ᶠ y in 𝓝 x, wavePrincipal (g y) u y = A y (jet u y) + r y)
    (hH : 0 ≤ H)
    (bg : ∀ {i j : ℕ}, i + j = m → 2 ≤ i → ∀ (J : Word i) (K : Word (j + 2)),
      ‖D J g x‖ * ‖D K u x‖ ≤ H)
    (bA : ∀ {i j : ℕ}, i + j = m → 1 ≤ i → ∀ (J : Word i) (K : Word j),
      ‖D J A x‖ * ‖jet (D K u) x‖ ≤ H) :
    ‖towerErr (m := m) g (A x) (fun I => D I u) x‖ ≤ (17 * 2 ^ m) * H + jnorm m r x := by
  have hj := jet_reg hu
  have mix : Mixed x m 1 (ContinuousLinearMap.id ℝ _) A (jet u) H := by
    refine ⟨hA, hj, hH, ?_⟩
    intro i j hij hi J K
    rw [ContinuousLinearMap.id_apply, D_jet hu]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (bA hij hi J K)
  rw [pi_norm_le_iff_of_nonneg (add_nonneg (by positivity) (jnorm_nonneg _ _ _))]
  intro I
  rw [mul_assoc, show (17 : ℝ) = 16 + 1 by norm_num, add_mul, one_mul, add_assoc]
  rw [towerErr]
  change ‖_ - A x (jet (D I u) x) + _‖ ≤ _
  rw [sub_add_eq_add_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (D I (fun y => wavePrincipal (g y) u y) x) _).trans (add_le_add ?_ ?_)
  · rw [norm_sub_rev, ← sub_sub]
    exact principal_mixed hu hg hH bg I
  · rw [D_congr (f' := fun y => A y (jet u y) + r y) he, D_add (hA.clm_apply hj) hr,
      add_sub_right_comm, ← D_jet hu]
    exact (norm_add_le _ _).trans (add_le_add (mix.rest I) (D_le_jnorm hr le_rfl I))

variable {P F : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def graph (p : V 4 → P) (u : V 4 → E) (x : V 4) : P × Jet1 E := (p x, jet u x)

/-- Multiplying a low factor against the high weight costs either another
copy of `y` or a small multiple of `s`, depending on the term. -/
lemma weighted {b y s ε : ℝ} (hy : 0 ≤ y) (hs : 0 ≤ s)
    (he : ε ≤ 1) (hby : b ≤ y) (hb : b ≤ ε) :
    (1 + y + s) * b ≤ 2 * y + ε * s := by
  rw [add_mul, add_mul, one_mul, two_mul, mul_comm ε s]
  exact add_le_add (add_le_add hby (mul_le_of_le_one_right hy (hb.trans he)))
    (mul_le_mul_of_nonneg_left hb hs)

/-- Apply `Weight.comp_bound` to a coefficient factor; multiply against the
remaining factor. -/
lemma mixed {M : ℕ} {p : V 4 → P} {R ε : ℝ}
    (hM : 12 ≤ M) (hm : m ≤ M) (hR : 2 ≤ R)
    (he0 : 0 ≤ ε) (he : ε ≤ 1)
    (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x)
    (bp : jnorm M p x ≤ R)
    (bu : jnorm (M - 3) u x ≤ ε)
    {f : P × Jet1 E → F} (hf : ContDiffAt ℝ ∞ f (graph p u x))
    (bf : jnorm M f (graph p u x) ≤ R)
    {i n : ℕ} (hi : 1 ≤ i) (him : i ≤ m) (hn : n ≤ m) (hsum : i + n ≤ m + 2)
    (J : Word i) {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ jnorm n u x) :
    ‖D J (f ∘ graph p u) x‖ * b ≤
      R ^ Weight.cost m * (2 * previous m u x + ε * levelSize m u x) := by
  rw [previous, ite_eq_right (by omega)]
  let y := jnorm m u x
  let s := levelSize m u x
  have hy : 0 ≤ y := jnorm_nonneg _ _ _
  have hs : 0 ≤ s := level_nonneg
  have hw : 1 ≤ 1 + y + s :=
    (le_add_of_nonneg_right hy).trans (le_add_of_nonneg_right hs)
  let W := topWeight hM R (1 + y + s) hR hw
  have inner j (_ : 1 ≤ j) (hj : j + 0 ≤ i) (K : Word j) :
      ‖D K (graph p u) x‖ ≤ W.R * W.w j := by
    unfold graph
    rw [D_prod hp (jet_reg hu), D_jet hu, Prod.norm_def]
    apply max_le
    · exact ((D_le_jnorm hp (by omega) K).trans bp).trans
        (le_mul_of_one_le_right W.nonneg (W.hw j))
    · refine (jet_le K).trans (le_trans ?_
        (le_mul_of_one_le_left (W.w_nonneg j) W.one_le))
      change _ ≤ if j + 5 ≤ M then 1 else 1 + y + s
      split
      · exact (((level_le hu).trans (jnorm_mono (by omega))).trans bu).trans he
      · rcases lt_or_eq_of_le (show j ≤ m by omega) with h | rfl
        · exact ((level_le hu).trans (jnorm_mono h)).trans
            ((le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right hs))
        · exact le_add_of_nonneg_left (add_nonneg zero_le_one hy)
  have hg : ContDiffAt ℝ ∞ (graph p u) x := hp.prodMk (jet_reg hu)
  have hc := W.comp_bound (him.trans hm) 0 (by decide) (Nat.zero_le _) hf hg
    (fun _ hj => (iteratedFDeriv_le_jnorm (hj.trans (him.trans hm))).trans bf) inner J
  rw [ite_eq_left rfl, sub_zero] at hc
  refine (mul_le_mul_of_nonneg_right hc hb0).trans ?_
  rw [mul_assoc]
  refine mul_le_mul (pow_le_pow_right₀ W.one_le (Weight.cost_mono him)) ?_
    (mul_nonneg (W.w_nonneg i) hb0) (pow_nonneg W.nonneg _)
  have hby := hb.trans (jnorm_mono hn)
  change (if i + 5 ≤ M then 1 else 1 + y + s) * b ≤ 2 * y + ε * s
  split
  · rw [one_mul, two_mul]
    exact (hby.trans (le_add_of_nonneg_right hy)).trans
      (le_add_of_nonneg_right (mul_nonneg he0 hs))
  · exact weighted hy hs he hby ((hb.trans (jnorm_mono (by omega))).trans bu)

def loss (m : ℕ) (R : ℝ) : ℝ := 17 * 2 ^ m * R ^ Weight.cost m

/-- Tame homogeneous estimate for the prolongation error. The coefficients are
`g = q(p,u,∂u)` and `A = a(p,u,∂u)`. -/
theorem bound {M : ℕ} {p : V 4 → P} {r : V 4 → E}
    {q : P × Jet1 E → Mat 4 4} {a : P × Jet1 E → Jet1 E →L[ℝ] E}
    {R ε : ℝ}
    (hM : 12 ≤ M) (hm : m ≤ M) (hR : 2 ≤ R)
    (he0 : 0 ≤ ε) (he : ε ≤ 1)
    (hp : ContDiffAt ℝ ∞ p x)
    (hu : ContDiffAt ℝ ∞ u x)
    (hr : ContDiffAt ℝ ∞ r x)
    (bp : jnorm M p x ≤ R)
    (bu : jnorm (M - 3) u x ≤ ε)
    (hq : ContDiffAt ℝ ∞ q (graph p u x))
    (ha : ContDiffAt ℝ ∞ a (graph p u x))
    (bq : jnorm M q (graph p u x) ≤ R)
    (ba : jnorm M a (graph p u x) ≤ R)
    (hw : ∀ᶠ y in 𝓝 x, wavePrincipal (q (graph p u y)) u y = a (graph p u y) (jet u y) + r y) :
    ‖towerErr (m := m) (q ∘ graph p u) (a (graph p u x)) (fun I => D I u) x‖ ≤
      loss m R * (2 * previous m u x + ε * levelSize m u x) + jnorm m r x := by
  rw [loss, mul_assoc (17 * _)]
  have hg : ContDiffAt ℝ ∞ (graph p u) x := hp.prodMk (jet_reg hu)
  refine linear (m := m) (A := a ∘ graph p u) (g := q ∘ graph p u) (u := u)
    hu (hq.comp x hg) (ha.comp x hg) hr hw
    (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by norm_num) previous_nonneg)
      (mul_nonneg he0 level_nonneg))) ?_ ?_
  · intro i j hij hi J K
    exact mixed hM hm hR he0 he hp hu bp bu hq bq (n := j + 2)
      (by omega) (by omega) (by omega) (by omega) J (norm_nonneg _) (D_le_jnorm hu le_rfl K)
  · intro i j hij hi J K
    exact mixed hM hm hR he0 he hp hu bp bu ha ba (n := j + 1)
      hi (by omega) (by omega) (by omega) J (norm_nonneg _) ((jet_le K).trans (level_le hu))

end Tame
end

/-!
## Triangular combinations of damping estimates

To add a prolongation level we use the previous current to pay for
lower jets in the error bound above. All claims remain pointwise.
-/

section
namespace Tame

/-- Constants of a damping estimate. -/
structure Rates where
  C : ℝ
  D : ℝ
  δ : ℝ
  hC : 0 < C
  hD : 0 < D
  hδ : 0 < δ

/-- A current for the quantity `y` forced at scale `r`. -/
structure Damped (R : Rates) (y r : ℝ) (J : V 4 → V 4) (x : V 4) : Prop where
  smooth : ContDiffAt ℝ 1 J x
  lower : y ^ 2 ≤ R.C * J x 0
  zero : y = 0 → J x 0 = 0
  div : currentDiv J x ≤ -R.δ * J x 0 + R.D * r ^ 2

lemma Damped.nonneg {R : Rates} {y r : ℝ} {J : V 4 → V 4} {x : V 4}
    (h : Damped R y r J x) : 0 ≤ J x 0 :=
  nonneg_of_mul_nonneg_right ((sq_nonneg y).trans h.lower) R.hC

lemma damped_zero (R : Rates) (r : ℝ) (x : V 4) : Damped R 0 r (fun _ => 0) x := by
  refine ⟨contDiffAt_const, by simp, fun _ => rfl, ?_⟩
  simpa [currentDiv] using mul_nonneg R.hD.le (sq_nonneg r)

lemma square_sum {a b c : ℝ} (hc : 0 ≤ c) (h : c ≤ a + b) :
    c ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) :=
  (pow_le_pow_left₀ hc h 2).trans (by linarith only [sq_nonneg (a - b)])

lemma pay {y s u v r K C L θ e : ℝ}
    (he0 : 0 ≤ e) (he : e ≤ L * (2 * y + θ * s) + r)
    (hy : y ^ 2 ≤ C * u) (hs : s ^ 2 ≤ K * v) (hK : 0 < K) :
    K * e ^ 2 ≤
      (16 * K * L ^ 2 * C) * u + (4 * K ^ 2 * L ^ 2 * θ ^ 2) * v + 2 * K * r ^ 2 := by
  have mix : (2 * y + θ * s) ^ 2 ≤ 2 * ((2 * y) ^ 2 + (θ * s) ^ 2) := by
    linarith only [sq_nonneg (2 * y - θ * s)]
  refine (mul_le_mul_of_nonneg_left (square_sum he0 he) hK.le).trans ?_
  rw [mul_pow]
  calc
    _ ≤ K * (2 * (L ^ 2 * (2 * ((2 * y) ^ 2 + (θ * s) ^ 2)) + r ^ 2)) := by gcongr
    _ ≤ K * (2 * (L ^ 2 * (2 * (2 ^ 2 * (C * u) + θ ^ 2 * (K * v))) + r ^ 2)) := by
      rw [mul_pow, mul_pow]
      gcongr
    _ = _ := by ring

lemma raise {w y s u v K C A b : ℝ}
    (hw0 : 0 ≤ w) (hw : w ≤ A * (y + s))
    (hy : y ^ 2 ≤ C * u) (hs : s ^ 2 ≤ K * v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hC : 0 < C) (hb : 1 ≤ b) :
    w ^ 2 ≤ (2 * A ^ 2 * max C K) * (b * u + v) := by
  have hy' : y ^ 2 ≤ max C K * (b * u) :=
    hy.trans (mul_le_mul (le_max_left _ _) (le_mul_of_one_le_left hu hb) hu
      (le_trans hC.le (le_max_left ..)))
  have hs' : s ^ 2 ≤ max C K * v :=
    hs.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)
  rw [mul_add] at hw
  refine (square_sum hw0 hw).trans ?_
  rw [mul_pow, mul_pow, ← mul_add, ← mul_assoc, mul_assoc _ (max C K), mul_add (max C K)]
  exact mul_le_mul_of_nonneg_left (add_le_add hy' hs') (by positivity)

open _root_.Filter Topology

lemma small_factor (B : ℝ) {d : ℝ} (hd : 0 < d) :
    ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ B * θ ^ 2 ≤ d := by
  have ht : Tendsto (fun t : ℝ => B * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => B * t ^ 2) from by fun_prop)
      |>.continuousWithinAt (s := Set.Ioi 0) (x := 0)
      |>.tendsto
  have hθ : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ θ ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
  have hb : ∀ᶠ θ : ℝ in 𝓝[>] 0, B * θ ^ 2 ≤ d := ht (ge_mem_nhds hd)
  obtain ⟨θ, ⟨h, h'⟩, hb⟩ := (hθ.and hb).exists
  exact ⟨θ, h, h', hb⟩

lemma absorb_error {u v K d δ b B z e r α D : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hb : 0 ≤ b)
    (hB : B ≤ (δ / 2) * b) (hz : z ≤ d / 2)
    (ha : α ≤ δ / 2) (ha' : α ≤ d / 2)
    (he : K * e ^ 2 ≤ B * u + z * v + 2 * K * r ^ 2) :
    b * (-δ * u + D * r ^ 2) + (-d * v + K * e ^ 2) ≤
      -α * (b * u + v) + (b * D + 2 * K) * r ^ 2 := by
  have hBu := mul_le_mul_of_nonneg_right hB hu
  have hzv := mul_le_mul_of_nonneg_right hz hv
  have hau := mul_le_mul_of_nonneg_right ha (mul_nonneg hb hu)
  have hav := mul_le_mul_of_nonneg_right ha' hv
  linarith only [he, hBu, hzv, hau, hav]

/-- Add one prolongation level to a cumulative current, with the weight `b`
on the latter chosen large. Here `y` is the previous controlled norm, `s` the
size of the new state, `w` the new cumulative norm, `r` the forcing scale.
Choose `θ` small so the new decay absorbs its own state error; choose `b` large
so the previous decay absorbs errors involving the previous norm. -/
lemma extension (R : Rates) (L : ℝ) {K d A : ℝ} (hK : 0 < K) (hd : 0 < d) (hA : 0 < A) :
    ∃ (R' : Rates) (b θ : ℝ), 0 < θ ∧ θ ≤ 1 ∧
      ∀ {x : V 4} {J N : V 4 → V 4} {y s w r e : ℝ},
      Damped R y r J x →
      CurrentBounds K d True s e N x →
      0 ≤ e → e ≤ L * (2 * y + θ * s) + r →
      0 ≤ w → w ≤ A * (y + s) →
      (w = 0 → y = 0 ∧ s = 0) →
      Damped R' w r (fun z => b • J z + N z) x := by
  obtain ⟨θ, ht, ht1, hsmall⟩ := small_factor (4 * K ^ 2 * L ^ 2) (half_pos hd)
  let B := 16 * K * L ^ 2 * R.C
  let b := max 1 (B / (R.δ / 2))
  have hb1 : 1 ≤ b := le_max_left ..
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one hb1
  have hB : B ≤ R.δ / 2 * b := (div_le_iff₀' (half_pos R.hδ)).mp (le_max_right ..)
  have hC := R.hC
  have hD := R.hD
  have hδ := R.hδ
  refine ⟨⟨2 * A ^ 2 * max R.C K, b * R.D + 2 * K, min (R.δ / 2) (d / 2),
      by positivity, by positivity, by positivity⟩, b, θ, ht, ht1, ?_⟩
  intro x J N y s w r e prev step he0 he hw0 hw zero
  have hu := prev.nonneg
  have hv := step.nonneg hK
  have reg : ContDiffAt ℝ 1 (fun z => b • J z) x :=
    (contDiffAt_const (c := b)).smul prev.smooth
  refine ⟨reg.add step.smooth, ?_, ?_, ?_⟩
  · exact raise hw0 hw prev.lower step.lower hu hv hC hb1
  · intro hz
    obtain ⟨hy, hs⟩ := zero hz
    have hnorm : ‖N x‖ ≤ 0 := by simpa [hs] using step.upper
    change b * J x 0 + N x 0 = 0
    rw [prev.zero hy, mul_zero, zero_add, norm_le_zero_iff.mp hnorm]
    rfl
  · rw [currentDiv_add (reg.differentiableAt (by simp)) (step.smooth.differentiableAt (by simp)),
      currentDiv_smul (differentiableAt_const _) (prev.smooth.differentiableAt (by simp)),
      fderiv_fun_const, Pi.zero_apply, zero_apply, zero_add]
    refine (add_le_add (mul_le_mul_of_nonneg_left prev.div hb.le) (step.decay trivial)).trans ?_
    exact absorb_error hu hv hb.le hB hsmall (min_le_left ..) (min_le_right ..)
      (pay he0 he prev.lower step.lower hK)

end Tame
end

/-! ## Triangular induction -/

section
namespace WPProof

open _root_.Set _root_.Filter Topology PDE Auxiliary.Tame

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Drift" => Jet1 E →L[ℝ] E

/-- Inputs at one point for combining the currents. -/
structure Regular (M : ℕ) (c : V 4 → Coeff E)
    (q : P × Jet1 E → Mat 4 4) (a : P × Jet1 E → Drift)
    (R θ : ℝ) (p : V 4 → P) (u r : V 4 → E) (x : V 4) : Prop where
  hp : ContDiffAt ℝ ∞ p x
  hu : ContDiffAt ℝ ∞ u x
  hr : ContDiffAt ℝ ∞ r x
  bp : jnorm M p x ≤ R
  bu : jnorm (M - 3) u x ≤ θ
  hq : ContDiffAt ℝ ∞ q (graph p u x)
  ha : ContDiffAt ℝ ∞ a (graph p u x)
  bq : jnorm M q (graph p u x) ≤ R
  ba : jnorm M a (graph p u x) ≤ R
  eqn : ∀ᶠ y in 𝓝 x,
    wavePrincipal (q (graph p u y)) u y = a (graph p u y) (jet u y) + r y
  good : GoodWave (q (graph p u x))
  close : dist (q (graph p u x), grad (q ∘ graph p u) x, a (graph p u x)) (c x) < θ

lemma per_grad {S : Set ℝ} (hS : IsOpen S) {u : V 4 → E} (hu : PerOn S u) :
    PerOn S (grad u) :=
  PerOn.pi (hu.pd hS)

public lemma per_towerJet {m : ℕ} {S : Set ℝ} (hS : IsOpen S)
    {U : Word m → V 4 → E} (hu : ∀ i, PerOn S (U i)) :
    PerOn S (towerJet U) :=
  PerOn.pi fun i => (hu i).prodMk (per_grad hS (hu i))

lemma split_zero {m : ℕ} {u : V 4 → E} {x} (hu : ContDiffAt ℝ ∞ u x)
    (hz : jnorm (m + 1) u x = 0) :
    previous m u x = 0 ∧ levelSize m u x = 0 := by
  refine ⟨le_antisymm ?_ previous_nonneg, le_antisymm ((level_le hu).trans hz.le) level_nonneg⟩
  unfold previous
  split
  · exact le_rfl
  · exact (jnorm_mono (Nat.le_succ m)).trans hz.le

lemma combined {M : ℕ} (hM : 12 ≤ M) {c : V 4 → Coeff E} (hc : ∀ m ≤ M, Stable c m)
    (q : P × Jet1 E → Mat 4 4) (a : P × Jet1 E → Drift) {R : ℝ} (hR : 2 ≤ R)
    {m : ℕ} (hm : m ≤ M + 1) :
    ∃ θ > 0, ∃ L : Rates, ∀ {S} (_ : IsOpen S)
      {p : V 4 → P} {u : V 4 → E} (r : V 4 → E), PerOn S p → PerOn S u →
      ∃ J, PerOn S J ∧ ∀ x, Regular M c q a R θ p u r x →
        Damped L (previous m u x) (jnorm M r x) J x := by
  induction m with
  | zero =>
    refine ⟨1, zero_lt_one, ⟨1, 1, 1, zero_lt_one, zero_lt_one, zero_lt_one⟩, ?_⟩
    intro S _ p u r _ _
    exact ⟨_, PerOn.const 0, fun x _ => damped_zero _ _ x⟩
  | succ m ih =>
    have hm' : m ≤ M := Nat.le_of_succ_le_succ hm
    obtain ⟨θ, hθ, L, hL⟩ := ih (Nat.le.step hm')
    obtain ⟨K, d, ε, j, hK, hd, he, pj, hj⟩ := hc m hm'
    obtain ⟨L', b, τ, ht, ht1, extend⟩ := extension L (loss m R) hK hd
      (show 0 < (4 : ℝ) ^ (m + 1) * 2 by positivity)
    refine ⟨min θ (min ε τ), by positivity, L', ?_⟩
    intro S hS p u r pp pu
    obtain ⟨J, pJ, hJ⟩ := hL hS r pp pu
    let g := q ∘ graph p u
    let U (i : Word m) := prolong i u
    let N x := j x (g x) (towerJet U x)
    have pg : PerOn S g := (pp.prodMk (pu.prodMk (per_grad hS pu))).comp q
    have pjet : PerOn S (towerJet U) := per_towerJet hS fun i => pu.pds hS _
    have pN : PerOn S N := (pj.mono (subset_univ S)).comp₂ (pg.prodMk pjet)
      fun j z => j z.1 z.2
    refine ⟨_, (pJ.comp (b • ·)).add pN, fun x h => ?_⟩
    have hg : ContDiffAt ℝ ∞ g x :=
      h.hq.comp x (h.hp.prodMk (jet_reg h.hu))
    have step : CurrentBounds K d True (levelSize m u x)
        ‖towerErr g (a (graph p u x)) U x‖ N x :=
      hj h.good (h.close.trans_le (min_le_of_right_le (min_le_left ..)))
        (hg.of_le (by simp)) (fun i => (Comm.D_reg h.hu i).of_le (by decide))
        (Comm.D_stencil h.hu)
    have prev := hJ x { h with
      bu := h.bu.trans (min_le_left ..)
      close := h.close.trans_le (min_le_left ..) }
    rw [previous, ite_eq_right (Nat.succ_ne_zero _)]
    refine extend prev step (norm_nonneg _) ?_
      (jnorm_nonneg ..) (recover h.hu) (split_zero h.hu)
    exact (Tame.bound hM hm' hR ht.le ht1 h.hp h.hu h.hr h.bp
        (h.bu.trans (min_le_of_right_le (min_le_right ..)))
        h.hq h.ha h.bq h.ba h.eqn).trans (add_le_add le_rfl (jnorm_mono hm'))

set_option genSizeOf false in
set_option genInjectivity false in
/-- Fixed inputs to `WPAPI.solve`. Estimates are uniform over this family. -/
structure Family (P E : Type)
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  W : Wave P E
  K : Set P
  M : ℕ
  c : V 4 → Coeff E
  B : ℝ
  hK : IsCompact K
  hK' : ∀ z ∈ K, (z, 0) ∈ W.dom ∧ W.F ((z, 0), 0) = 0
  hM : 30 ≤ M
  stable : ∀ m ≤ M, Stable c m

set_option genSizeOf false in
set_option genInjectivity false in
/-- Parameters and forcing, with nondecreasing majorant `d`. -/
structure Input (F : Family P E) where
  p : V 4 → P
  r : V 4 → E
  d : ℝ → ℝ
  T : ℝ
  ps : ContDiff ℝ ∞ p
  pp : PerOn univ p
  pk : ∀ x, p x ∈ F.K
  pb : ∀ x, jnorm F.M p x ≤ F.B
  rs : ContDiff ℝ ∞ r
  rp : PerOn univ r
  rz : ∀ x, x 0 < T → r x = 0
  dm : Monotone d
  rb : ∀ x, jnorm F.M r x ≤ d (x 0)

namespace Input

variable {F : Family P E} (I : Input F)

lemma d_nonneg (t : ℝ) : 0 ≤ I.d t :=
  (jnorm_nonneg ..).trans (I.rb (tx t 0))

structure Small (ε : ℝ) : Prop where
  close : ∀ x, dist (background F.W (I.p x) (grad I.p x)) (F.c x) ≤ ε
  bound : ∀ t, I.d t ≤ ε

structure SolOn (S : Set ℝ) (u : V 4 → E) : Prop where
  smooth : ContDiffOn ℝ ∞ u (slab S)
  per : PerOn S u
  dom : ∀ x ∈ slab S, (I.p x, u x) ∈ F.W.dom
  eqn : EqOn (F.W.resid I.p u) I.r (slab S)

lemma Small.mono {I : Input F} {ε η} (hi : I.Small ε) (h : ε ≤ η) : I.Small η :=
  ⟨fun x => (hi.close x).trans h, fun t => (hi.bound t).trans h⟩

end Input

/-!
## Actual coefficients

Linearize the difference, usable both against the zero solution and
for uniqueness. The new drift comes from a smooth secant, treating
the Hessian of the reference field as an additional parameter.
-/

open Metric

variable {W : Wave P E} {K : Set P}

abbrev Hess (E : Type) := Fin 4 → Fin 4 → E

def hess (u : V 4 → E) (x : V 4) : Hess E := fun i j => pd i (pd j u) x

def q (W : Wave P E) (z : P × Jet1 E) := principal W (z.1, z.2.1)

/-- Modified RHS, holding a reference Hessian fixed. -/
def rhs (W : Wave P E) (z : (P × Hess E) × Jet1 E) : E :=
  source W (z.1.1, z.2) - ∑ i, ∑ j, q W (z.1.1, z.2) i j • z.1.2 i j

set_option genSizeOf false in
set_option genInjectivity false in
structure Lin (W : Wave P E) (K : Set P) where
  ρ : ℝ
  a : P × Hess E × Jet1 E × Jet1 E → Drift
  pos : 0 < ρ
  smooth : ContDiff ℝ ∞ a
  dom : ∀ p ∈ K, ∀ U : Jet1 E, ‖U‖ ≤ ρ → (p, U.1) ∈ W.dom
  diag : ∀ p ∈ K, a (p, 0) = stateDrift W p
  sec : ∀ p ∈ K, ∀ H U V, ‖U‖ ≤ ρ → ‖V‖ ≤ ρ →
    rhs W ((p, H), U) - rhs W ((p, H), V) = a (p, H, U, V) (U - V)

public lemma jet_norm {u : V 4 → E} {x : V 4} {k : ℕ} (hk : 1 ≤ k) :
    ‖jet u x‖ ≤ jnorm k u x := by
  rw [jet, Prod.norm_def]
  refine max_le (norm_le_jnorm k u x) ((pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i => ?_)
  refine (norm_pd_le i u x).trans ?_
  rw [← norm_iteratedFDeriv_one]
  exact iteratedFDeriv_le_jnorm hk

lemma hess_norm {u : V 4 → E} {x} (hu : ContDiffAt ℝ 2 u x) :
    ‖hess u x‖ ≤ jnorm 2 u x :=
  (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (jnorm_nonneg ..)).mpr fun j =>
      (norm_pds_le (l := [i, j]) hu).trans (iteratedFDeriv_le_jnorm le_rfl)

lemma smooth_q {z} (hz : (z.1, z.2.1) ∈ W.dom) :
    ContDiffAt ℝ ∞ (q W) z :=
  (smooth_principal W hz).comp z (contDiffAt_id.fst.prodMk contDiffAt_id.snd.fst)

lemma jet_sub {u v : V 4 → E} {x} (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    jet (u - v) x = jet u x - jet v x :=
  Prod.ext rfl (funext fun _ =>
    pd_sub (hu.differentiableAt (by decide)) (hv.differentiableAt (by decide)))

lemma rhs_zero (p) (U) : rhs W ((p, 0), U) = source W (p, U) := by
  simp [rhs]

lemma smooth_rhs {z} (hz : (z.1.1, z.2.1) ∈ W.dom) :
    ContDiffAt ℝ ∞ (rhs W) z := by
  have hi := contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := z)
  have ha := hi.fst.fst.prodMk hi.snd
  have hq : ContDiffAt ℝ ∞ (fun y i j => q W (y.1.1, y.2) i j) z :=
    (smooth_q hz).comp z ha
  exact ((smooth_source W hz).comp z ha).sub
    (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hq i) j).smul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hi.fst.snd i) j))

lemma tube (hK : IsCompact K) (hK' : ∀ z ∈ K, (z, 0) ∈ W.dom) :
    ∃ ρ > 0, ∀ z ∈ K ×ˢ closedBall (0 : Jet1 E) ρ, (z.1, z.2.1) ∈ W.dom := by
  have hs : K ×ˢ {0} ⊆ W.dom := by
    rintro ⟨z, y⟩ ⟨hz, hy⟩
    change y = 0 at hy
    subst y
    exact hK' z hz
  obtain ⟨_, _, _, hv, hu', hv', hd⟩ :=
    generalized_tube_lemma hK isCompact_singleton W.open_dom hs
  obtain ⟨ρ, hρ, h⟩ := nhds_basis_closedBall.mem_iff.mp
    (hv.mem_nhds (hv' (mem_singleton (0 : E))))
  refine ⟨ρ, hρ, fun z hz => hd ⟨hu' hz.1, h ?_⟩⟩
  exact mem_closedBall_zero_iff.mpr ((norm_fst_le z.2).trans
    (mem_closedBall_zero_iff.mp hz.2))

lemma linearize [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (hK : IsCompact K) (hK' : ∀ z ∈ K, (z, 0) ∈ W.dom) :
    Nonempty (Lin W K) := by
  obtain ⟨ρ, hρ, ht⟩ := tube hK hK'
  let Z := (K ×ˢ (univ : Set (Hess E))) ×ˢ closedBall (0 : Jet1 E) ρ
  have hopen : IsOpen {z : (P × Hess E) × Jet1 E | (z.1.1, z.2.1) ∈ W.dom} :=
    W.open_dom.preimage (continuous_fst.fst.prodMk continuous_snd.fst)
  have hc : IsClosed Z := (hK.isClosed.prod isClosed_univ).prod isClosed_closedBall
  obtain ⟨S, hS, hs, hd⟩ := exists_secant_on (n := ⊤) (f := rhs W) hc hopen
    (fun z hz => ht (z.1.1, z.2) ⟨hz.1.1, hz.2⟩)
    (fun _ hz => (smooth_rhs hz).contDiffWithinAt)
  have hm p (hp : p ∈ K) H U (hu : ‖U‖ ≤ ρ) : ((p, H), U) ∈ Z :=
    ⟨⟨hp, trivial⟩, mem_closedBall_zero_iff.mpr hu⟩
  refine ⟨⟨ρ, fun z =>
    (S (((z.1, z.2.1), z.2.2.1), ((z.1, z.2.1), z.2.2.2))).comp
      (ContinuousLinearMap.inr ℝ _ _), hρ, (hS.comp (by fun_prop)).clm_comp contDiff_const,
    fun p hp U hu => ht (p, U) ⟨hp, mem_closedBall_zero_iff.mpr hu⟩, ?_, ?_⟩⟩
  · intro p hp
    change (S (((p, 0), 0), ((p, 0), 0))).comp _ = _
    rw [hd _ (hm p hp _ _ ((norm_zero (E := Jet1 E)).le.trans hρ.le))]
    have hB : HasFDerivAt (Prod.mk (p, 0))
        (ContinuousLinearMap.inr ℝ (P × Hess E) (Jet1 E)) 0 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hf : ContDiffAt ℝ ∞ (rhs W) ((p, 0), 0) := smooth_rhs (hK' p hp)
    rw [← ((hf.differentiableAt (by simp)).hasFDerivAt.comp 0 hB).fderiv,
      show rhs W ∘ Prod.mk (p, 0) = fun U => source W (p, U) from funext (rhs_zero p)]
    rfl
  · intro p hp H U V hu hv
    rw [hs _ (hm p hp H U hu) _ (hm p hp H V hv),
      show ((p, H), U) - ((p, H), V) = (0, U - V) from Prod.ext (sub_self _) rfl]
    rfl

namespace Lin
variable (L : Lin W K)

/-- Actual coefficients as a function of parameter jet, reference Hessian,
and actual and reference jets. -/
def actual (x : Jet1 P × Hess E × Jet1 E × Jet1 E) : Coeff E :=
  (principal W (x.1.1, x.2.2.1.1),
    principalGrad W (x.1.1, x.2.2.1.1) x.1.2 x.2.2.1.2, L.a (x.1.1, x.2))

lemma proximity [FiniteDimensional ℝ P] (hK : IsCompact K) (B : ℝ)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ (z : Jet1 P) (U : Hess E × Jet1 E × Jet1 E), z.1 ∈ K → ‖z‖ ≤ B → ‖U‖ ≤ δ →
      dist (L.actual (z, U)) (background W z.1 z.2) < η := by
  let Z : Set (Jet1 P × Hess E × Jet1 E × Jet1 E) := (K ×ˢ closedBall 0 B) ×ˢ {0}
  have hZ : IsCompact Z := (hK.prod (isCompact_closedBall ..)).prod isCompact_singleton
  have hc (x) (hx : x ∈ Z) : ContinuousAt L.actual x := by
    have hz : x.2 = 0 := hx.2
    have hd : (x.1.1, x.2.2.1.1) ∈ W.dom := hz.symm ▸ L.dom _ hx.1.1 0 (by simpa using L.pos.le)
    refine (ContDiffAt.continuousAt (𝕜 := ℝ) (n := ∞) ?_)
    unfold actual
    have hp := (contDiffAt_id (𝕜 := ℝ) (n := ∞) (x := x))
    have hi := hp.fst.fst.prodMk hp.snd.snd.fst.fst
    refine ContDiffAt.prodMk ?_ (ContDiffAt.prodMk ?_ ?_)
    · exact (smooth_principal W hd).comp (f := fun y => (y.1.1, y.2.2.1.1)) x hi
    · exact smooth_principalGrad W hd hi hp.fst.snd hp.snd.snd.fst.snd
    · exact L.smooth.contDiffAt.comp x (hp.fst.fst.prodMk hp.snd)
  obtain ⟨δ, hδ, h⟩ := uniformity_basis_dist_le.mem_iff.mp
    (hZ.uniformContinuousAt_of_continuousAt _ hc (dist_mem_uniformity hη))
  refine ⟨δ, hδ, fun z U hz hb hu => ?_⟩
  have heq : L.actual (z, 0) = background W z.1 z.2 := by
    rw [actual, background, L.diag _ hz]
    rfl
  rw [← heq, dist_comm]
  refine h (a := ((z, 0), (z, U))) ?_
    ⟨⟨hz, mem_closedBall_zero_iff.mpr ((norm_snd_le z).trans hb)⟩, rfl⟩
  change dist (z, 0) (z, U) ≤ δ
  rw [Prod.dist_eq, dist_self, dist_zero_left]
  exact max_le hδ.le hu

lemma near [FiniteDimensional ℝ P] (hK : IsCompact K) (B : ℝ)
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ ε > 0, ε < L.ρ ∧ ε ≤ θ ∧
      ∀ {p : V 4 → P} {u : V 4 → E} {x : V 4} {c : Coeff E} {H V},
        DifferentiableAt ℝ p x → DifferentiableAt ℝ u x →
        p x ∈ K → ‖jet p x‖ ≤ B → ‖jet u x‖ ≤ ε → ‖H‖ ≤ ε → ‖V‖ ≤ ε →
        dist (background W (p x) (grad p x)) c ≤ ε →
          dist (principal W (p x, u x), grad (fun y => principal W (p y, u y)) x,
            L.a (p x, H, jet u x, V)) c < θ := by
  obtain ⟨δ, hδ, h⟩ := L.proximity hK B (half_pos hθ)
  let ε := min (θ / 2) (min δ (L.ρ / 2))
  have hp := L.pos
  have hθ' : ε ≤ θ / 2 := min_le_left ..
  have hρ : ε < L.ρ :=
    (min_le_of_right_le (min_le_right ..)).trans_lt (half_lt_self hp)
  refine ⟨ε, by unfold ε; positivity, hρ, hθ'.trans (half_le_self hθ.le), ?_⟩
  intro p u x c H V dp du pk bp bu bh bv hc
  have hd : (p x, u x) ∈ W.dom := L.dom _ pk _ (bu.trans hρ.le)
  have hdist := h (jet p x) (H, jet u x, V) pk bp (by
    rw [Prod.norm_def, Prod.norm_def]
    exact (max_le bh (max_le bu bv)).trans (min_le_of_right_le (min_le_left ..)))
  rw [← principalGrad_eq W hd dp du, ← add_halves θ]
  exact (dist_triangle ..).trans_lt (add_lt_add_of_lt_of_le hdist (hc.trans hθ'))

/-- Factor for uniqueness. -/
lemma factor {p : V 4 → P} {u v : V 4 → E} {x}
    (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (pk : p x ∈ K) (bu : ‖jet u x‖ ≤ L.ρ) (bv : ‖jet v x‖ ≤ L.ρ) :
    wavePrincipal (principal W (p x, u x)) (u - v) x -
        L.a (p x, hess v x, jet u x, jet v x) (jet (u - v) x) =
      W.resid p u x - W.resid p v x := by
  have alg (a b c d e : E) :
      a - b - ((c - b) - (e - d)) = (a - c) - (d - e) := by abel
  rw [jet_sub hu hv, ← L.sec _ pk _ _ _ bu bv, show u - v = fun y => u y - v y from rfl,
    wavePrincipal_sub _ hu hv]
  exact alg _ _ _ _ _

/-- Factor against the zero reference solution. -/
lemma base {p} (pk : p ∈ K) (hz : W.F ((p, 0), 0) = 0) {U} (bu : ‖U‖ ≤ L.ρ) :
    source W (p, U) = L.a (p, 0, U, 0) U := by
  have h := L.sec _ pk 0 _ 0 bu (by simpa using L.pos.le)
  rw [rhs_zero, rhs_zero, show source W (p, 0) = 0 from hz, sub_zero, sub_zero] at h
  exact h

end Lin

/-! ## Current for the bootstrap -/

variable (F : Family P E) [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]

/-- Fix a coefficient bound `R`. For any requested smallness `θ`, we can ensure
the inputs to the combination lemma by shrinking the bootstrap regime. -/
lemma prepare :
    ∃ (a : P × Jet1 E → Drift) (R : ℝ), 2 ≤ R ∧ ∀ θ > 0, ∃ ε > 0,
      ∀ (I : Input F), I.Small ε →
      ∀ {S}, IsOpen S → ∀ {u}, I.SolOn S u →
      ∀ x ∈ slab S, jnorm (F.M - 3) u x ≤ ε →
        Regular F.M F.c (q F.W) a R θ I.p u I.r x := by
  obtain ⟨L⟩ := linearize F.hK (fun z hz => (F.hK' z hz).1)
  let a := fun z : P × Jet1 E => L.a (z.1, 0, z.2, 0)
  have ha : ContDiff ℝ ∞ a :=
    L.smooth.comp (contDiff_fst.prodMk
      (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_const)))
  have hm := F.hM
  have hk : (F.M : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (F.M : ℕ∞) ≤ ⊤ from le_top)
  have hc := F.hK.prod (isCompact_closedBall (0 : Jet1 E) L.ρ)
  obtain ⟨B, hB⟩ := exists_cBall hc (fun z hz => (smooth_q
    (L.dom _ hz.1 _ (mem_closedBall_zero_iff.mp hz.2))).of_le hk)
  obtain ⟨A, hA⟩ := exists_cBall hc (fun _ _ => ha.contDiffAt.of_le hk)
  refine ⟨a, max (max 2 F.B) (max B A), le_max_of_le_left (le_max_left ..),
    fun θ hθ => ?_⟩
  obtain ⟨ε, hε, hρ, hθ', hnear⟩ := L.near F.hK F.B hθ
  refine ⟨ε, hε, ?_⟩
  intro I hi S hS u hu x hx hlow
  have hs := (isOpen_slab hS).mem_nhds hx
  have hus := hu.smooth.contDiffAt hs
  have hps := I.ps.contDiffAt (x := x)
  have hdm := hu.dom x hx
  have hj := (jet_norm (by omega)).trans hlow
  have hjρ : ‖jet u x‖ < L.ρ := hj.trans_lt hρ
  have hmemb : graph I.p u x ∈ F.K ×ˢ closedBall 0 L.ρ :=
    ⟨I.pk x, mem_closedBall_zero_iff.mpr hjρ.le⟩
  refine
    { hp := hps
      hu := hus
      hr := I.rs.contDiffAt
      bp := (I.pb x).trans (le_max_of_le_left (le_max_right ..))
      bu := hlow.trans hθ'
      hq := smooth_q hdm
      ha := ha.contDiffAt
      bq := (hB.bound _ hmemb).trans (le_max_of_le_right (le_max_left ..))
      ba := (hA.bound _ hmemb).trans (le_max_of_le_right (le_max_right ..))
      eqn := ?_
      good := good_principal F.W hdm
      close := ?_ }
  · have he : ∀ᶠ y in 𝓝 x, ‖jet u y‖ ≤ L.ρ :=
      (jet_reg hus).continuousAt.norm (ge_mem_nhds hjρ)
    filter_upwards [hs, he] with y hy hjy
    have hsec' := L.base (I.pk y) (F.hK' _ (I.pk y)).2 hjy
    change _ = a (graph I.p u y) (jet u y) at hsec'
    rw [← hsec']
    exact sub_eq_iff_eq_add'.mp (hu.eqn hy)
  · exact hnear (H := 0) (V := 0) (hps.differentiableAt (by simp))
      (hus.differentiableAt (by simp)) (I.pk x) ((jet_norm (by omega)).trans (I.pb x)) hj
      (by simpa using hε.le) (by simpa using hε.le) (hi.close x)

/-- Bootstrap current. Below the threshold, it controls the entire jet
through order `F.M + 1`. -/
theorem exists_current :
    ∃ ε > 0, ∃ L : Rates, ∀ (I : Input F), I.Small ε →
      ∀ {S}, IsOpen S → ∀ {u}, I.SolOn S u →
        ∃ J, PerOn S J ∧ ∀ x ∈ slab S, jnorm (F.M - 3) u x ≤ ε →
          Damped L (jnorm (F.M + 1) u x) (I.d (x 0)) J x := by
  obtain ⟨a, R, hR, hp⟩ := prepare F
  obtain ⟨θ, hθ, L, hL⟩ := combined (le_trans (by decide) F.hM) F.stable (q F.W) a hR le_rfl
  obtain ⟨ε, hε, hp⟩ := hp θ hθ
  refine ⟨ε, hε, L, ?_⟩
  intro I hi S hS u hu
  obtain ⟨J, hJ, hd⟩ := hL hS I.r (I.pp.mono (subset_univ _)) hu.per
  refine ⟨J, hJ, fun x hx hlow => ?_⟩
  have h := hd x (hp I hi hS hu x hx hlow)
  rw [previous, ite_eq_right (Nat.succ_ne_zero _)] at h
  exact ⟨h.smooth, h.lower, h.zero, h.div.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (jnorm_nonneg ..) (I.rb x) 2) L.hD.le))⟩

end WPProof
end

/-!
## Uniform-in-time estimates from a damping current

On a bootstrap of low-norm smallness, integrate the current inequality
on the torus. A scalar comparison bounds the slice energy by
the squared forcing envelope. Hence a uniform jet bound by slice
Sobolev embedding, improving the bootstrap. Both the allowed forcing
and the constants in the bounds for the solution are independent
of duration.
-/

section
namespace WPProof

open MeasureTheory _root_.Set _root_.Filter Topology PDE Auxiliary.Tame

section Average

@[expose] public def avg (f : V 4 → ℝ) (t : ℝ) : ℝ := ∫ x, f (tx t x) ∂vol

variable {t : ℝ} {f : V 4 → ℝ}

lemma int_slice (h : ∀ x, ContinuousAt f (tx t x)) :
    Integrable (fun x => f (tx t x)) vol :=
  integrable_vol (continuous_iff_continuousAt.mpr fun x =>
    (h x).comp (continuousAt_const.tx continuousAt_id))

lemma deriv_avg (h : ∀ x, ContDiffAt ℝ 1 f (tx t x)) :
    HasDerivAt (avg f) (avg (pd 0 f) t) t := by
  have hd := hasDerivAt_setIntegral_compact (μ := volume)
    (f := fun s x => f (tx s x)) (x := t) isCompact_cube fun x _ =>
      (h x).comp (t, x) (contDiffAt_fst.tx contDiffAt_snd)
  have he (x) : deriv (fun s => f (tx s x)) t = pd 0 f (tx t x) :=
    (hasDerivAt_tx_left ((h x).differentiableAt one_ne_zero)).deriv
  simp_rw [he] at hd
  exact hd

lemma avg_pd (h : ∀ x, ContDiffAt ℝ 1 f (tx t x))
    (hp : IsPeriodic (slice f t)) (i : Fin 3) :
    avg (pd i.succ f) t = 0 := by
  have he (x) := pd_tx_right ((h x).differentiableAt one_ne_zero) i
  unfold avg
  simp_rw [← he]
  exact integral_fderiv hp (contDiff_iff_contDiffAt.mpr fun x =>
    (h x).comp x (contDiffAt_const.tx contDiffAt_id)) _

variable {J : V 4 → V 4}

def energy (J : V 4 → V 4) := avg (fun y => J y 0)

lemma deriv_energy (h : ∀ x, ContDiffAt ℝ 1 J (tx t x)) (hp : IsPeriodic (slice J t)) :
    Integrable (slice (currentDiv J) t) vol ∧
      HasDerivAt (energy J) (avg (currentDiv J) t) t := by
  let f i y := J y i
  have hf i x : ContDiffAt ℝ 1 (f i) (tx t x) := contDiffAt_pi.mp (h x) i
  have hi i : Integrable (fun x => pd i (f i) (tx t x)) vol :=
    int_slice fun x => ((hf i x).pd (m := 0) i (by simp)).continuousAt
  constructor
  · change Integrable (fun x => ∑ i, pd i (f i) (tx t x)) vol
    exact integrable_finsetSum _ fun i _ => hi i
  · have hz (i : Fin 3) : avg (pd i.succ (f i.succ)) t = 0 :=
      avg_pd (hf i.succ) (hp.comp (fun v => v i.succ)) i
    change HasDerivAt _ (∫ x, ∑ i, pd i (f i) (tx t x) ∂vol) t
    rw [integral_finsetSum _ (fun i _ => hi i)]
    change HasDerivAt _ (∑ i, avg (pd i (f i)) t) t
    rw [Fin.sum_univ_succ, Finset.sum_eq_zero (fun i _ => hz i), add_zero]
    exact deriv_avg (hf 0)

end Average

/-- Comparison for a damped slice current. The forcing can be replaced
by any constant upper bound `D` for its average on this interval. -/
lemma comparison {a b δ D : ℝ} (hab : a ≤ b) (hδ : 0 < δ)
    {J : V 4 → V 4}
    (h : ∀ t ∈ Icc a b, ∀ x, ContDiffAt ℝ 1 J (tx t x))
    (hp : PerOn (Icc a b) J) (e : ℝ → V 3 → ℝ)
    (hi' : ∀ t ∈ Icc a b, Integrable (e t) vol)
    (hb : ∀ t ∈ Icc a b, ∫ x, e t x ∂vol ≤ D)
    (hg : ∀ t ∈ Icc a b, ∀ x,
      currentDiv J (tx t x) ≤ -δ * J (tx t x) 0 + e t x) :
    Real.exp (δ * b) * (energy J b - D / δ) ≤
      Real.exp (δ * a) * (energy J a - D / δ) := by
  let f (t : ℝ) := Real.exp (δ * t) * (energy J t - D / δ)
  let g (t : ℝ) := Real.exp (δ * t) * (δ * (energy J t - D / δ) + avg (currentDiv J) t)
  have he t ht := deriv_energy (h t ht) (hp t ht)
  have hd t (ht : t ∈ Icc a b) : HasDerivAt f (g t) t := by
    unfold g
    rw [mul_add, ← mul_assoc]
    have hd' : HasDerivAt (δ * ·) δ t := by simpa using (hasDerivAt_id' t).const_mul δ
    exact hd'.exp.mul ((he t ht).2.sub_const _)
  have ha : AntitoneOn f (Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Icc ..)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht'
    have ht := interior_subset ht'
    have hi : Integrable (fun x => J (tx t x) 0) vol :=
      int_slice (f := fun y => J y 0)
        fun x => (contDiffAt_pi.mp (h t ht x) 0).continuousAt
    have hh : avg (currentDiv J) t ≤ -δ * energy J t + D := by
      calc
        _ ≤ ∫ x, -δ * J (tx t x) 0 + e t x ∂vol :=
          integral_mono (he t ht).1 ((hi.const_mul _).add (hi' t ht)) (hg t ht)
        _ ≤ _ := by
          rw [integral_add (hi.const_mul _) (hi' t ht), integral_const_mul]
          exact add_le_add le_rfl (hb t ht)
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    rw [mul_sub, mul_div_cancel₀ _ hδ.ne']
    linarith only [hh]
  exact ha (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

lemma integrated {a b D : ℝ} {y : V 4 → ℝ} {J : V 4 → V 4} {L : Rates}
    (hab : a ≤ b) (d : ℝ → V 3 → ℝ) (hc : ∀ t ∈ Icc a b, Continuous (d t))
    (hd : ∀ t ∈ Icc a b, ∫ x, d t x ^ 2 ∂vol ≤ D)
    (hy : Continuous (slice y b)) (hz : ∀ x, y (tx a x) = 0)
    (hp : PerOn (Icc a b) J)
    (h : ∀ t ∈ Icc a b, ∀ x, Damped L (y (tx t x)) (d t x) J (tx t x)) :
    avg (fun x => y x ^ 2) b ≤ (L.C * (L.D / L.δ)) * D := by
  have hi t (ht : t ∈ Icc a b) : Integrable (fun x => J (tx t x) 0) vol :=
    int_slice (f := fun x => J x 0)
      fun x => (contDiffAt_pi.mp (h t ht x).smooth 0).continuousAt
  have ha : energy J a = 0 := by
    have h0 x := (h a (left_mem_Icc.mpr hab) x).zero (hz x)
    simp only [energy, avg, h0, integral_zero]
  have hm : energy J b ≤ L.D * D / L.δ := by
    rw [← sub_nonpos, ← mul_le_mul_iff_right₀ (Real.exp_pos (L.δ * b)), mul_zero]
    refine (comparison hab L.hδ (fun t ht x => (h t ht x).smooth) hp
      (fun t x => L.D * d t x ^ 2)
      (fun t ht => (integrable_vol ((hc t ht).pow 2)).const_mul _)
      (fun t ht => by
        rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hd t ht) L.hD.le)
      (fun t ht x => (h t ht x).div)).trans ?_
    rw [ha]
    have hd0 : 0 ≤ D := (integral_nonneg fun _ => sq_nonneg _).trans
      (hd b (right_mem_Icc.mpr hab))
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr
      (div_nonneg (mul_nonneg L.hD.le hd0) L.hδ.le))
  have hb := right_mem_Icc.mpr hab
  calc
    _ ≤ ∫ x, L.C * J (tx b x) 0 ∂vol :=
      integral_mono (integrable_vol (hy.pow 2)) ((hi b hb).const_mul _)
        (fun x => (h b hb x).lower)
    _ ≤ _ := by
      rw [integral_const_mul, mul_assoc, div_mul_eq_mul_div]
      exact mul_le_mul_of_nonneg_left hm L.hC.le

/-- Uniform-energy version for a current with vanishing start and bounded
mean-square forcing on slices (no pointwise control needed). -/
public lemma integrated_stable {y e : V 4 → ℝ} {J : V 4 → V 4} {K δ D T : ℝ}
    (hK : 0 < K) (hd : 0 < δ)
    (hy : Continuous y) (he : Continuous e) (hz : ∀ x, x 0 < T → y x = 0)
    (hp : PerOn univ J)
    (h : ∀ x, CurrentBounds K δ True (y x) (e x) J x)
    (hb : ∀ t, avg (fun x => e x ^ 2) t ≤ D) (t : ℝ) :
    avg (fun x => y x ^ 2) t ≤ (K * (K / δ)) * D := by
  obtain ⟨a, ha⟩ := exists_lt (min T t)
  refine integrated (L := ⟨_,_,_, hK, hK, hd⟩)
    (lt_min_iff.mp ha).2.le (slice e)
    (fun _ _ => he.comp (continuous_const.tx continuous_id)) (fun s _ => hb s)
    (hy.comp (continuous_const.tx continuous_id)) (fun _ => hz _ (lt_min_iff.mp ha).1)
    (hp.mono (subset_univ _)) fun s _ x => ?_
  have j := h (tx s x)
  refine ⟨j.smooth, j.lower, fun h0 => ?_, j.decay trivial⟩
  have z : J (tx s x) = 0 := norm_le_zero_iff.mp (j.upper.trans (by rw [h0]; simp))
  rw [z]; rfl

/-- Bootstrap a periodic quantity through a time interval. -/
lemma bootstrap {a b θ : ℝ} {v : V 4 → ℝ} (hp : PerOn (Icc a b) v)
    (hc : ∀ t ∈ Icc a b, ∀ x, ContinuousAt v (tx t x))
    (ha : ∀ x, v (tx a x) ≤ θ)
    (h : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, ∀ x, v (tx s x) ≤ θ) → ∀ x, v (tx t x) < θ) :
    ∀ t ∈ Icc a b, ∀ x, v (tx t x) ≤ θ := by
  let S := {t | ∀ x, v (tx t x) ≤ θ}
  have hs : IsClosed (S ∩ Icc a b) := by
    rw [isClosed_iff_frequently]
    intro t ht
    have htm := isClosed_iff_frequently.mp isClosed_Icc t (ht.mono (fun _ hh => hh.2))
    refine ⟨fun x => ?_, htm⟩
    have hv : ContinuousAt (fun s => v (tx s x)) t :=
      (hc t htm x).comp (f := fun s => tx s x) (continuousAt_id.tx continuousAt_const)
    exact le_of_tendsto_of_frequently hv (ht.mono fun _ hh => hh.1 x)
  change Icc a b ⊆ S
  refine hs.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ha ?_
  intro t ht htS
  have htm : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have hev : ∀ᶠ s in 𝓝 t, ∀ x ∈ cube, v (tx s x) ≤ θ := by
    refine isCompact_cube.eventually_forall_of_forall_eventually fun x _ => ?_
    have hv : ContinuousAt (fun p : ℝ × V 3 => v (tx p.1 p.2)) (t, x) :=
      (hc t htm x).comp (f := fun p : ℝ × V 3 => tx p.1 p.2)
        (continuousAt_fst.tx continuousAt_snd)
    exact hv (ge_mem_nhds (h t htm (fun _ hs => htS hs) x))
  filter_upwards [hev.filter_mono nhdsWithin_le_nhds, Ioc_mem_nhdsGT ht.2] with s hs hsm
  intro x
  have hv := hp s ⟨ht.1.trans hsm.1.le, hsm.2⟩
  obtain ⟨y, hy, he⟩ := hv.exists_mem_cube x
  exact he.ge.trans (hs y hy)

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace Input

variable {F : Family P E}

/-- Solution on an open past slab with zero past (used for `t ≥ I.T`). -/
structure PastSol (I : Input F) (t : ℝ) (u : V 4 → E) : Prop
    extends I.SolOn (Iio t) u where
  zero : ∀ x, x 0 < I.T → u x = 0

variable {I : Input F} {t : ℝ} {u : V 4 → E}

lemma PastSol.jcont (hu : I.PastSol t u) {s : ℝ} (hs : s < t) (k : ℕ) (x) :
    ContinuousAt (jnorm k u) (tx s x) :=
  ((hu.smooth.contDiffAt ((isOpen_slab isOpen_Iio).mem_nhds (x := tx s x) hs)).of_le
    (WithTop.coe_le_coe.mpr (show (k : ℕ∞) ≤ ⊤ from le_top))).continuousAt_jnorm

lemma PastSol.jzero (hu : I.PastSol t u) {a} (ha : a < I.T) (k : ℕ) (x) :
    jnorm k u (tx a x) = 0 := by
  have he : u =ᶠ[𝓝 (tx a x)] 0 := by
    filter_upwards [(isOpen_slab (isOpen_Iio (a := I.T))).mem_nhds (x := tx a x) ha]
      with y hy using hu.zero _ hy
  rw [jnorm_congr he, jnorm_zero_fun]

lemma PastSol.jper (hu : I.PastSol t u) (k : ℕ) : PerOn (Iio t) (jnorm k u) := by
  refine PerOn.mk fun x hx n => ?_
  rw [← jnorm_comp_add_right]
  exact jnorm_congr (hu.per.eventuallyEq isOpen_Iio hx n)

end Input

/-- Uniform enhancement under the bootstrap. -/
lemma enhancement [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] (F : Family P E) :
    ∃ θ > 0, ∃ C > 0, ∀ (I : Input F), I.Small θ →
      ∀ {t u}, I.PastSol t u →
      ∀ {a b}, a < I.T → a ≤ b → b < t →
        (∀ s ∈ Icc a b, ∀ x, jnorm (F.M - 3) u (tx s x) ≤ θ) →
        ∀ x, jnorm (F.M - 2) u (tx b x) ≤ C * I.d b := by
  obtain ⟨θ, hθ, L, hL⟩ := exists_current F
  obtain ⟨S, hS, he⟩ := slice_sobolev E (F.M - 2)
  have hm : F.M - 2 + 3 = F.M + 1 := by have := F.hM; omega
  rw [hm] at he
  have hpos : 0 < S * (L.C * (L.D / L.δ)) :=
    mul_pos hS (mul_pos L.hC (div_pos L.hD L.hδ))
  refine ⟨θ, hθ, _, Real.sqrt_pos.mpr hpos, ?_⟩
  intro I hi t u hu a b ha hab hb hlow x
  obtain ⟨J, hp, h⟩ := hL I hi isOpen_Iio hu.toSolOn
  have hsub : Icc a b ⊆ Iio t := fun _ hs => hs.2.trans_lt hb
  have hy : Continuous (slice (jnorm (F.M + 1) u) b) :=
    continuous_iff_continuousAt.mpr fun x =>
      (hu.jcont hb _ x).comp (continuousAt_const.tx continuousAt_id)
  have hint := integrated hab (fun t' _ => I.d t') (fun _ _ => continuous_const)
    (fun s hs => by simpa using pow_le_pow_left₀ (I.d_nonneg s) (I.dm hs.2) 2)
    hy (hu.jzero ha _) (hp.mono hsub)
    (fun s hs x => h (tx s x) (hsub hs) (hlow s hs x))
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (I.d_nonneg b))
  rw [mul_pow, Real.sq_sqrt hpos.le, mul_assoc S]
  exact (he _ _ isOpen_Iio hu.smooth hu.per (tx b x) hb).trans
    (mul_le_mul_of_nonneg_left hint hS.le)

/-- Uniform solution estimate on any past slab. -/
theorem a_priori [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] (F : Family P E) :
    ∃ ε > 0, ∃ C > 0, ∀ (I : Input F), I.Small ε →
      ∀ {t u}, I.PastSol t u → ∀ x ∈ slab (Iio t), jnorm (F.M - 2) u x ≤ C * I.d (x 0) := by
  obtain ⟨θ, hθ, C, hC, he⟩ := enhancement F
  refine ⟨min θ (θ / 2 / C), by positivity, C, hC, ?_⟩
  intro I hi t u hu x hx
  obtain ⟨a, ha⟩ := exists_lt (min I.T (x 0))
  obtain ⟨haT, hab⟩ := lt_min_iff.mp ha
  have hsub : Icc a (x 0) ⊆ Iio t := fun _ hs => hs.2.trans_lt hx
  have imp := @he I (hi.mono (min_le_left ..)) t u hu
  have hlow : ∀ s ∈ Icc a (x 0), ∀ z, jnorm (F.M - 3) u (tx s z) ≤ θ := by
    refine bootstrap ((hu.jper _).mono hsub)
      (fun _ hs => hu.jcont (hsub hs) _) (fun z => (hu.jzero haT _ z).le.trans hθ.le) ?_
    intro s hs hlt z
    have hd : C * I.d s ≤ θ / 2 :=
      (le_div_iff₀' hC).mp ((hi.bound s).trans (min_le_right ..))
    exact (jnorm_mono (by omega)).trans_lt ((imp haT hs.1 (hsub hs) hlt z).trans_lt
      (hd.trans_lt (half_lt_self hθ)))
  simpa only [tx_sp] using imp haT hab.le hx hlow (sp x)

end WPProof
end

/-!
## Global auxiliary solution

Continue solutions from zero data in the past. As long as we have a
smooth solution up to some time, `a_priori` shows that we stay within
the regime of the local theorem, which applies on a fixed-size time
interval. By uniqueness the solutions paste.
-/

open _root_.Set PDE

namespace WPProof

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {F : Family P E}

namespace Input

variable {I : Input F} {S R : Set ℝ} {u v : V 4 → E} {t : ℝ}

lemma SolOn.restrict (hu : I.SolOn S u) (h : R ⊆ S) : I.SolOn R u :=
  ⟨hu.smooth.mono (slab_mono h), hu.per.mono h, fun x hx => hu.dom x (slab_mono h hx),
    hu.eqn.mono (slab_mono h)⟩

lemma SolOn.congr (hu : I.SolOn S u) (hS : IsOpen S) (h : EqOn v u (slab S)) :
    I.SolOn S v := by
  refine ⟨hu.smooth.congr h, hu.per.congr h, ?_, fun x hx => ?_⟩
  · intro x hx
    rw [h hx]
    exact hu.dom x hx
  · have he := h.eventuallyEq_of_mem ((isOpen_slab hS).mem_nhds hx)
    rw [← hu.eqn hx, Wave.resid, Wave.resid, Wave.metric, Wave.metric,
      h hx, grad_congr he, wavePrincipal_congr _ he]

lemma SolOn.union (hu : I.SolOn S u) (hv : I.SolOn R u) (hS : IsOpen S) (hR : IsOpen R) :
    I.SolOn (S ∪ R) u := by
  refine ⟨?_, fun t ht => ht.elim (hu.per t) (hv.per t),
    fun x hx => hx.elim (hu.dom x) (hv.dom x),
    fun _ hx => hx.elim (fun h => hu.eqn h) (fun h => hv.eqn h)⟩
  rintro x (hx | hx)
  · exact (hu.smooth.contDiffAt ((isOpen_slab hS).mem_nhds hx)).contDiffWithinAt
  · exact (hv.smooth.contDiffAt ((isOpen_slab hR).mem_nhds hx)).contDiffWithinAt

lemma PastSol.restrict {t'} (hu : I.PastSol t u) (ht : t' ≤ t) : I.PastSol t' u :=
  ⟨hu.toSolOn.restrict (Iio_subset_Iio ht), hu.zero⟩

lemma start (I : Input F) : I.PastSol I.T 0 := by
  refine ⟨⟨contDiffOn_const, PerOn.const 0,
      fun x _ => (F.hK' _ (I.pk x)).1, fun x hx => ?_⟩, fun _ _ => rfl⟩
  rw [F.W.zero_resid (F.hK' _ (I.pk x)).2, I.rz x hx]

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FinitePropagation]

lemma SolOn.unique (hu : I.SolOn S u) (hv : I.SolOn S v) (hS : IsOpen S)
    (hc : S.OrdConnected) (ht : t ∈ S)
    (hd : slice u t = slice v t) (he : slice (pd 0 u) t = slice (pd 0 v) t) :
    EqOn u v (slab S) := by
  have hs := isOpen_slab hS
  exact fun x hx => (F.W.slab_unique hc ht
    (fun _ _ => I.ps.contDiffAt.of_le (by simp))
    (fun _ hy => (hu.smooth.contDiffAt (hs.mem_nhds hy)).of_le (by decide))
    (fun _ hy => (hv.smooth.contDiffAt (hs.mem_nhds hy)).of_le (by decide))
    hu.dom hv.dom (I.pp.mono (subset_univ S)) hu.per
    (hu.eqn.trans hv.eqn.symm) hd he x hx).1

lemma PastSol.unique (hu : I.PastSol t u) (hv : I.PastSol t v) :
    EqOn u v (slab (Iio t)) := by
  have hp : EqOn u v (slab (Iio I.T)) := fun x hx => (hu.zero x hx).trans (hv.zero x hx).symm
  obtain ⟨s, hs⟩ := exists_lt (min t I.T)
  obtain ⟨hst, hsT⟩ := lt_min_iff.mp hs
  refine hu.toSolOn.unique hv.toSolOn isOpen_Iio ordConnected_Iio hst
    (eqOn_slab_iff.mp hp s hsT) (funext fun x => ?_)
  exact congrFun (grad_congr (hp.eventuallyEq_of_mem
    ((isOpen_slab isOpen_Iio).mem_nhds (x := tx s x) hsT))) 0

lemma PastSol.extend {t' a} (hu : I.PastSol t u) (ht : I.T ≤ t)
    (hv : I.SolOn S v) (hS : IsOpen S) (hc : S.OrdConnected)
    (ha : a ∈ Iio t ∩ S) (hsub : Iio t' ⊆ Iio t ∪ S)
    (hd : slice v a = slice u a) (he : slice (pd 0 v) a = slice (pd 0 u) a) :
    ∃ w, I.PastSol t' w := by
  have eq : EqOn u v (slab (Iio t ∩ S)) :=
    (hu.toSolOn.restrict inter_subset_left).unique
      (hv.restrict inter_subset_right) (isOpen_Iio.inter hS) (ordConnected_Iio.inter hc)
      ha hd.symm he.symm
  let w x := if x 0 < t then u x else v x
  have wu : EqOn w u (slab (Iio t)) := fun _ hx => ite_eq_left hx
  have wv : EqOn w v (slab S) := by
    intro x hx
    by_cases h : x 0 < t
    · exact (wu h).trans (eq ⟨h, hx⟩)
    · exact ite_eq_right h
  have hw := (hu.toSolOn.congr isOpen_Iio wu).union (hv.congr hS wv) isOpen_Iio hS
  exact ⟨w, hw.restrict hsub, fun x hx => (wu (hx.trans_le ht)).trans (hu.zero x hx)⟩

/-- Integer steps and pasting. -/
lemma continue_forever (I : Input F)
    (step : ∀ {t u}, I.T ≤ t → I.PastSol t u → ∃ v, I.PastSol (t + 1) v) :
    ∃ u, ∀ t, I.PastSol t u := by
  have h (n : ℕ) : ∃ u, I.PastSol (I.T + n) u := by
    induction n with
    | zero => simpa using (show ∃ u, I.PastSol I.T u from ⟨_, I.start⟩)
    | succ n ih =>
      rw [Nat.cast_succ, ← add_assoc]
      obtain ⟨u, hu⟩ := ih
      exact step (le_add_of_nonneg_right (Nat.cast_nonneg n)) hu
  have hex (t : ℝ) : ∃ u, I.PastSol t u := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t - I.T)
    obtain ⟨u, hu⟩ := h n
    exact ⟨u, hu.restrict (by linarith only [hn])⟩
  choose u hu using hex
  let w x := u (x 0 + 1) x
  refine ⟨w, fun t => ⟨(hu t).toSolOn.congr isOpen_Iio ?_, fun x hx => (hu _).zero x hx⟩⟩
  intro x hx
  exact ((hu (x 0 + 1)).restrict (min_le_left _ t)).unique
    ((hu t).restrict (min_le_right ..)) (show x 0 < min (x 0 + 1) t from lt_min (lt_add_one _) hx)

end Input

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ E] [FinitePropagation] [WaveAPI]

/-- Local restart, whenever the existing solution and forcing are sufficiently small. -/
lemma restart (F : Family P E) :
    ∃ δ > 0, ∀ (I : Input F), (∀ s, I.d s ≤ δ) →
      ∀ {t u}, I.T ≤ t → I.PastSol t u →
        (∀ x ∈ slab (Iio t), jnorm (F.M - 2) u x ≤ δ) →
        ∃ v, I.PastSol (t + 1) v := by
  obtain ⟨δ, hδ, _, _, hsolve⟩ :=
    F.W.solve_small_any F.hK F.hK' F.B (show (0 : ℝ) < 2 by norm_num)
  refine ⟨δ, hδ, ?_⟩
  intro I hd t u ht hu hb
  have hm := F.hM
  let a := t - 1
  let S := Ioo (a - 2) (a + 2)
  have ha : a < t := sub_lt_self t zero_lt_one
  have ha' : a ∈ S := ⟨sub_lt_self _ (by norm_num), lt_add_of_pos_right _ (by norm_num)⟩
  have hs : Iio (t + 1) ⊆ Iio t ∪ S := by
    intro b hb'
    rcases lt_or_ge b t with h | h
    · exact Or.inl h
    · change b < t + 1 at hb'
      exact Or.inr ⟨ha'.1.trans (ha.trans_le h), by unfold a; linarith only [hb']⟩
  have hp : SmoothSlab 24 S I.p F.B :=
    ⟨I.pp.mono (subset_univ S), I.ps.contDiffOn,
      (jnorm_nonneg ..).trans (I.pb 0), fun _ _ => I.ps.contDiffAt.of_le (by decide),
      fun x _ => (jnorm_mono (by omega)).trans (I.pb x)⟩
  have hr : SmoothSlab 24 S I.r δ :=
    ⟨I.rp.mono (subset_univ S), I.rs.contDiffOn, hδ.le,
      fun _ _ => I.rs.contDiffAt.of_le (by decide),
      fun x _ => (jnorm_mono (by omega)).trans ((I.rb x).trans (hd _))⟩
  have hdta : SmoothSlab (24 + 1) (Iio t) u δ :=
    ⟨hu.per, hu.smooth, CBall.of_contDiffOn (isOpen_slab isOpen_Iio) hδ.le
      (hu.smooth.of_le (by decide)) fun x hx => (jnorm_mono (by omega)).trans (hb x hx)⟩
  obtain ⟨v, hv, hdom, hvd, hve, heq⟩ := hsolve a le_rfl (fun x _ => I.pk x) hp hr
    ((hdta.lower (Nat.le_succ _)).slice ha) ((hdta.pd isOpen_Iio 0).slice ha)
  exact hu.extend ht ⟨hv.smooth, hv.per, hdom, heq⟩ isOpen_Ioo ordConnected_Ioo
    ⟨ha, ha'⟩ hs hvd hve

lemma main (F : Family P E) :
    ∃ ε > 0, ∃ C > 0, ∀ (I : Input F), I.Small ε →
      ∃ u, ContDiff ℝ ∞ u ∧ PerOn univ u ∧ (∀ x, x 0 < I.T → u x = 0) ∧
        (∀ x, (I.p x, u x) ∈ F.W.dom) ∧ F.W.resid I.p u = I.r ∧
        ∀ x, jnorm (F.M - 2) u x ≤ C * I.d (x 0) := by
  obtain ⟨θ, hθ, C, hC, hb⟩ := a_priori F
  obtain ⟨δ, hδ, hstep⟩ := restart F
  refine ⟨min θ (min δ (δ / C)), by positivity, C, hC, fun I hi => ?_⟩
  have hs := hi.mono (min_le_left ..)
  have hd s := le_min_iff.mp (le_min_iff.mp (hi.bound s)).2
  obtain ⟨u, hu⟩ := I.continue_forever (fun ht sol =>
    hstep I (fun s => (hd s).1) ht sol fun x hx =>
      (hb I hs sol x hx).trans ((le_div_iff₀' hC).mp (hd _).2))
  have hm (x : V 4) : x ∈ slab (Iio (x 0 + 1)) := lt_add_one (x 0)
  exact ⟨u,
    contDiff_iff_contDiffAt.mpr (fun x =>
      (hu _).smooth.contDiffAt ((isOpen_slab isOpen_Iio).mem_nhds (hm x))),
    fun t _ => (hu (t + 1)).per t (lt_add_one t),
    (hu 0).zero, fun x => (hu _).dom x (hm x), funext (fun x => (hu _).eqn (hm x)),
    fun x => hb I hs (hu _) x (hm x)⟩

end WPProof

/-! ## Uniqueness for uniformly small ancient solutions -/

namespace WPProof
open MeasureTheory _root_.Filter Topology Auxiliary.Tame

/-- Low-regularity interpolation on a slice of the spatial torus.
Here we only need some finite power. -/
lemma slice_interp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 4 → E} {B : ℝ} (hB : 0 < B)
    (hf : ContDiff ℝ 2 f) (hp : PerOn univ f) (hb : ∀ x, jnorm 2 f x ≤ B) (x : V 4) :
    ‖f x‖ ^ 5 ≤ (4 * (2 * B) ^ 3) * avg (fun z => ‖f z‖ ^ 2) (x 0) := by
  let r := ‖f x‖ / 2 / B
  have hr : 0 ≤ r := div_nonneg (div_nonneg (norm_nonneg _) zero_le_two) hB.le
  have hr1 : r ≤ 1 :=
    (div_le_one hB).mpr ((half_le_self (norm_nonneg _)).trans
      ((norm_le_jnorm _ _ _).trans (hb x)))
  let S : Set (V 3) := Icc 0 (fun _ => r)
  have hm : MeasurableSet S := measurableSet_Icc
  have hv : vol.real S = r ^ 3 := by
    have hS : S ⊆ cube := Icc_subset_Icc le_rfl (fun _ => hr1)
    rw [Measure.real, vol, Measure.restrict_apply hm, inter_eq_left.mpr hS,
      Real.volume_Icc_pi_toReal (a := (0 : V 3)) (fun _ => hr)]
    simp
  let F (y : V 3) := ‖f (tx (x 0) y)‖ ^ 2
  have hF : IsPeriodic F := (hp (x 0) trivial).comp (fun z => ‖z‖ ^ 2)
  have lower (y) (hy : y ∈ S) : (‖f x‖ / 2) ^ 2 ≤ F (y + sp x) := by
    let z := tx (x 0) (y + sp x)
    have hd : ‖x - z‖ ≤ r := by
      rw [← dist_eq_norm, dist_comm]
      conv_lhs => rhs; rw [← tx_sp x]
      rw [dist_tx, dist_self, dist_eq_norm, add_sub_cancel_right]
      exact max_le hr ((pi_norm_le_iff_of_nonneg hr).mpr fun i =>
        (abs_of_nonneg (hy.1 i)).trans_le (hy.2 i))
    have df : ‖f x - f z‖ ≤ B * ‖x - z‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun _ _ => hf.differentiable (by decide) _)
        (fun w _ => (norm_le_jnorm _ _ _).trans (jnorm_fderiv_le.trans (hb w)))
        (mem_univ z) (mem_univ x)
    have e : ‖f x‖ - ‖f z‖ ≤ ‖f x‖ / 2 :=
      (norm_sub_norm_le _ _).trans (df.trans ((mul_le_mul_of_nonneg_left hd hB.le).trans_eq
        (mul_div_cancel₀ _ hB.ne')))
    exact pow_le_pow_left₀ (div_nonneg (norm_nonneg _) zero_le_two)
      (show ‖f x‖ / 2 ≤ ‖f z‖ by linarith only [e]) _
  have hi : Integrable (fun y => F (y + sp x)) vol :=
    integrable_vol ((hf.continuous.comp
      (continuous_const.tx (continuous_id.add continuous_const))).norm.pow 2)
  have h := (setIntegral_mono_on (integrable_const _) hi.integrableOn hm lower).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => sq_nonneg _))
  rw [setIntegral_const, hv, smul_eq_mul, hF.integral_translate] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (by positivity))
  unfold r
  field_simp
  ring

/-- Comparison from the infinite past and low-regularity interpolation.
The ancient solution needs no smallness at a past starting time if
it is uniformly bounded. -/
lemma ancient {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K δ B : ℝ} (hK : 0 < K) (hd : 0 < δ) (hB : 0 < B)
    {J : V 4 → V 4} {s e : V 4 → ℝ} {f : V 4 → E}
    (hp : PerOn univ J)
    (hb : ∀ x, |s x| ≤ B)
    (h : ∀ x, CurrentBounds K δ True (s x) (e x) J x)
    (hf : ContDiff ℝ 2 f) (pf : PerOn univ f) (bf : ∀ x, jnorm 2 f x ≤ B)
    (lf : ∀ x, ‖f x‖ ≤ s x)
    {x : V 4} {D : ℝ} (he : ∀ y, y 0 ≤ x 0 → |e y| ≤ D) :
    ‖f x‖ ^ 5 ≤ (4 * (2 * B) ^ 3 * K * (K / δ)) * D ^ 2 := by
  let t := x 0
  have hc (t) : Continuous (fun y => J (tx t y) 0) :=
    continuous_iff_continuousAt.mpr fun y =>
      (contDiffAt_pi.mp (h (tx t y)).smooth 0).continuousAt.comp
        (f := fun z => tx t z) (continuousAt_const.tx continuousAt_id)
  have bound t : energy J t ≤ K * B ^ 2 := by
    refine le_trans (b := ∫ _y : V 3, K * B ^ 2 ∂vol) ?_ (by simp)
    refine integral_mono (integrable_vol (hc t)) (integrable_const _) fun y => ?_
    let z := tx t y
    change J z 0 ≤ _
    exact le_trans (le_abs_self _) ((norm_le_pi_norm (J z) 0).trans ((h z).upper.trans
      (mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hb z).trans (le_abs_self _))) hK.le)))
  have estimate : energy J t - K * D ^ 2 / δ ≤ 0 := by
    have ht : Tendsto (fun a => Real.exp (δ * a) * (K * B ^ 2)) atBot (𝓝 0) :=
      zero_mul (K * B ^ 2) ▸ (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atBot hd)).mul_const _
    rw [← mul_le_mul_iff_right₀ (Real.exp_pos (δ * t)), mul_zero]
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_le_atBot t] with a ha
    refine (comparison ha hd (fun _ _ _ => (h _).smooth)
      (hp.mono (subset_univ _)) (fun _ _ => K * D ^ 2)
      (fun _ _ => integrable_const _) (fun _ _ => by simp) ?_).trans (mul_le_mul_of_nonneg_left
        ((sub_le_self _ (by positivity)).trans (bound a)) (Real.exp_pos _).le)
    intro b gb y
    exact ((h _).monoErr hK.le (he _ ((tx_zero ..).trans_le gb.2))).decay trivial
  have lower : avg (fun z => ‖f z‖ ^ 2) t ≤ K * energy J t := by
    unfold energy avg
    rw [← integral_const_mul]
    refine integral_mono ?_ ((integrable_vol (hc t)).const_mul _) fun _ =>
      (pow_le_pow_left₀ (norm_nonneg _) (lf _) 2).trans (h _).lower
    exact integrable_vol ((hf.continuous.comp (continuous_const.tx continuous_id)).norm.pow 2)
  exact (slice_interp hB hf pf bf x).trans ((mul_le_mul_of_nonneg_left (lower.trans
    (mul_le_mul_of_nonneg_left (sub_nonpos.mp estimate) hK.le)) (by positivity)).trans_eq
      (by ring))

variable {P E : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Quantitative uniqueness. For uniformly small ancient solutions,
control the difference pointwise by the difference of residuals up to that
time. Factor the difference, apply stability at level zero, and use
comparison from the infinite past. -/
public lemma uniqueness [FiniteDimensional ℝ P] [FiniteDimensional ℝ E]
    (W : Wave P E) {K : Set P} (hK : IsCompact K)
    (hK' : ∀ z ∈ K, (z, 0) ∈ W.dom)
    {c : V 4 → Coeff E} (hc : Stable c 0) (B : ℝ) :
    ∃ ε > 0, (∀ z ∈ K, ∀ U : Jet1 E, ‖U‖ ≤ ε → (z, U.1) ∈ W.dom) ∧
      ∃ C > 0, ∀ {p : V 4 → P} {u v : V 4 → E},
      ContDiff ℝ 1 p → PerOn univ p → (∀ x, p x ∈ K) → (∀ x, jnorm 1 p x ≤ B) →
      (∀ x, dist (background W (p x) (grad p x)) (c x) ≤ ε) →
      ContDiff ℝ 2 u → PerOn univ u → (∀ x, jnorm 2 u x ≤ ε) →
      ContDiff ℝ 2 v → PerOn univ v → (∀ x, jnorm 2 v x ≤ ε) →
      ∀ x D, (∀ y, y 0 ≤ x 0 → ‖W.resid p u y - W.resid p v y‖ ≤ D) →
        ‖u x - v x‖ ^ 5 ≤ C * D ^ 2 := by
  obtain ⟨L⟩ := linearize hK hK'
  obtain ⟨C, δ, θ, j, hC, hd, hθ, pj, hj⟩ := hc
  obtain ⟨ε, hε, hr, -, hn⟩ := L.near hK B hθ
  refine ⟨ε, hε, fun z hz U bu => L.dom _ hz _ (bu.trans hr.le),
    4 * (2 * (ε + ε)) ^ 3 * C * (C / δ), by positivity, ?_⟩
  intro p u v hp pp pk bp close hu pu bu hv pv bv
  let g x := principal W (p x, u x)
  let U (_ : Word 0) := u - v
  let J x := j x (g x) (towerJet U x)
  let s x := ‖towerJet U x‖
  have ju x : ‖jet u x‖ ≤ ε := (jet_norm (by decide)).trans (bu x)
  have jv x : ‖jet v x‖ ≤ ε := (jet_norm (by decide)).trans (bv x)
  have pg : PerOn univ g := (pp.prodMk pu).comp (principal W)
  have pjet : PerOn univ (towerJet U) := per_towerJet isOpen_univ fun _ => pu.sub pv
  have pJ : PerOn univ J := pj.comp₂ (pg.prodMk pjet) fun j z => j z.1 z.2
  have bs x : |s x| ≤ ε + ε := by
    rw [abs_of_nonneg (norm_nonneg _)]
    refine (pi_norm_le_iff_of_nonneg (add_nonneg hε.le hε.le)).mpr fun _ => ?_
    change ‖jet (u - v) x‖ ≤ _
    rw [jet_sub hu.contDiffAt hv.contDiffAt]
    exact (norm_sub_le _ _).trans (add_le_add (ju x) (jv x))
  have h x : CurrentBounds C δ True (s x) ‖W.resid p u x - W.resid p v x‖ J x := by
    let A := L.a (p x, hess v x, jet u x, jet v x)
    have hdm : (p x, u x) ∈ W.dom := L.dom _ (pk x) _ ((ju x).trans hr.le)
    have hg : ContDiffAt ℝ 1 g x :=
      ((smooth_principal W hdm).of_le (by decide)).comp (f := fun x => (p x, u x)) x
        (hp.contDiffAt.prodMk (hu.contDiffAt.of_le (by decide)))
    refine (hj (good_principal W hdm) ?_ hg (fun _ => (hu.sub hv).contDiffAt)
      (fun _ _ k => k.elim0) (A := A)).monoErr hC.le ?_
    · exact hn (hp.differentiable one_ne_zero x) (hu.differentiable (by decide) x)
        (pk x) ((jet_norm le_rfl).trans (bp x)) (ju x)
        ((hess_norm hv.contDiffAt).trans (bv x)) (jv x) (close x)
    · rw [abs_norm]
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
      rw [towerErr, slot, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
      exact le_of_eq (congrArg _ (L.factor hu.contDiffAt hv.contDiffAt (pk x)
        ((ju x).trans hr.le) ((jv x).trans hr.le)))
  intro x D he
  refine ancient hC hd (add_pos hε hε) pJ bs h (hu.sub hv) (pu.sub pv) ?_ ?_ ?_
  · exact fun y => (jnorm_sub hu.contDiffAt hv.contDiffAt).trans (add_le_add (bu y) (bv y))
  · exact fun y => (norm_fst_le _).trans (norm_le_pi_norm (towerJet U y) Fin.elim0)
  · exact fun y hy => (abs_norm _).trans_le (he y hy)

/-- Parameter dependence in the quantitative uniqueness estimate
can be handled by the following bound. -/
public lemma resid_param [FiniteDimensional ℝ E]
    (W : Wave P E) {K : Set P} (hK : IsCompact K) {ε : ℝ}
    (hd : ∀ z ∈ K, ∀ j : Jet1 E, ‖j‖ ≤ ε → (z, j.1) ∈ W.dom) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p q : V 4 → P} {u : V 4 → E} {x},
      ContDiffAt ℝ 2 u x → jnorm 2 u x ≤ ε → p x ∈ K → q x ∈ K →
      ‖W.resid p u x - W.resid q u x‖ ≤ C * ‖p x - q x‖ := by
  let T : Set ((P × Hess E) × Jet1 E) :=
    (K ×ˢ Metric.closedBall 0 ε) ×ˢ Metric.closedBall 0 ε
  have hT : IsCompact T :=
    (hK.prod (isCompact_closedBall ..)).prod (isCompact_closedBall ..)
  have hc : LocallyLipschitzOn T (rhs W) := by
    intro z hz
    have h : ContDiffAt ℝ 1 (rhs W) z :=
      (smooth_rhs (hd _ hz.1.1 _ (mem_closedBall_zero_iff.mp hz.2))).of_le (by decide)
    obtain ⟨L,t,ht,H⟩ := h.exists_lipschitzOnWith
    exact ⟨L,t,mem_nhdsWithin_of_mem_nhds ht,H⟩
  obtain ⟨C, lip⟩ := hc.exists_lipschitzOnWith_of_compact hT
  refine ⟨C, C.coe_nonneg, ?_⟩
  intro p q u x hu bu pk qk
  let z (p : V 4 → P) := ((p x, hess u x), jet u x)
  have hz (p) (h : p x ∈ K) : z p ∈ T :=
    ⟨⟨h, mem_closedBall_zero_iff.mpr ((hess_norm hu).trans bu)⟩,
      mem_closedBall_zero_iff.mpr ((jet_norm (by decide)).trans bu)⟩
  have e (p) : W.resid p u x = -rhs W (z p) := (neg_sub _ _).symm
  rw [e, e, ← dist_eq_norm, dist_neg_neg, ← dist_eq_norm]
  exact (lip.dist_le_mul _ (hz p pk) _ (hz q qk)).trans_eq (by simp [z, Prod.dist_eq])

/-! ## Continuous dependence -/

lemma resid_limit {ι : Type} {l : Filter ι} {p : ι → V 4 → P} {p₀ : V 4 → P}
    {u : ι → V 4 → E} {v : V 4 → E} {x} (W : Wave P E)
    (hd : (p₀ x, v x) ∈ W.dom)
    (hp : Tendsto (fun i => p i x) l (𝓝 (p₀ x))) (hu : TendsCAt 2 l u v x) :
    Tendsto (fun i => W.resid (p i) (u i) x) l (𝓝 (W.resid p₀ v x)) := by
  have hv := hu.tendsto_apply tendsto_const_nhds
  have h1 i : TendsCAt 1 l (fun k => pd i (u k)) (pd i v) x :=
    (hu.fderiv_right (by decide)).clm_apply tendsCAt_fixed
  have h2 i j : TendsCAt 0 l (fun k => pd i (pd j (u k))) (pd i (pd j v)) x :=
    ((h1 j).fderiv_right (by decide)).clm_apply tendsCAt_fixed
  have hj : Tendsto (fun i => jet (u i) x) l (𝓝 (jet v x)) :=
    hv.prodMk_nhds (tendsto_pi_nhds.mpr fun i => (h1 i).tendsto_apply tendsto_const_nhds)
  have hg := (smooth_principal W hd).continuousAt.tendsto.comp (hp.prodMk_nhds hv)
  have hs := (smooth_source W hd).continuousAt.tendsto.comp (hp.prodMk_nhds hj)
  refine Tendsto.sub ?_ hs
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hg i) j).smul
    ((h2 i j).tendsto_apply tendsto_const_nhds)

lemma extract [FiniteDimensional ℝ E] {ι : Type} (l : Ultrafilter ι)
    {u : ι → V 4 → E} {k : ℕ} (hk : 2 ≤ k) {ε : ℝ}
    (hu : ∀ᶠ i in (l : Filter ι), ContDiff ℝ (k + 1 : ℕ) (u i) ∧ PerOn univ (u i) ∧
        ∀ x, jnorm (k + 1) (u i) x ≤ ε) :
    ∃ v, (∀ x, TendsCAt k l u v x) ∧
      ContDiff ℝ 2 v ∧ PerOn univ v ∧ ∀ x, jnorm 2 v x ≤ ε := by
  let v x := limUnder (l : Filter ι) (fun i => u i x)
  have hv x : TendsCAt k l u v x := by
    refine TendsCAt.ascoli (B := ε) ?_
    filter_upwards [tendsto_fst.eventually hu] with z hz
    exact ⟨by simpa using hz.1.contDiffAt, hz.2.2 _⟩
  have h2 : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  refine ⟨v, hv, contDiff_iff_contDiffAt.mpr (fun x => (hv x).contDiffAt.of_le h2), ?_, ?_⟩
  · intro t ht y n
    exact tendsto_nhds_unique_of_eventuallyEq
      ((hv _).tendsto_apply tendsto_const_nhds)
      ((hv _).tendsto_apply tendsto_const_nhds)
      (hu.mono fun i hi => hi.2.1 t ht y n)
  · intro x
    refine le_of_tendsto ((hv x).tendsto_jnorm h2) ?_
    filter_upwards [tendsto_fst.eventually hu] with z hz
      using (jnorm_mono (by omega)).trans (hz.2.2 _)

end WPProof

open WPProof

public theorem makeWPAPI [FinitePropagation] [WaveAPI] : WPAPI where
  solve W K hK hK' M hM c hc B := by
    obtain ⟨ε, hε, C, hC, h⟩ := WPProof.main ⟨W, K, M, c, B, hK, hK', hM, hc⟩
    refine ⟨ε, hε, C, hC, ?_⟩
    intro p r d T ps pp pk pb close rs rp rz dm db rb
    exact h ⟨p, r, d, T, ps, pp, pk, pb, rs, rp, rz, dm, rb⟩ ⟨close, db⟩
  continuity W K hK hK' c hc B := by
    obtain ⟨ε, hε, dom, C, -, unique⟩ := uniqueness W hK hK' hc B
    refine ⟨ε, hε, ?_⟩
    intro k hk ι l _ p p₀ u u₀ hp pp pk bp close h₀ p₀' b₀ hu htp htr x _
    -- Take the Ascoli limit along any ultrafilter; it has the same
    -- residual as the claimed limit, so uniqueness applies.
    refine TendsCAt.of_ultrafilter fun q hq => ?_
    obtain ⟨v, htv, hv, pv, bv⟩ := extract q hk (hu.filter_mono hq)
    have he : v = u₀ := by
      funext z
      refine sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff (n := 5) (by decide)).mp
        (le_antisymm ?_ (pow_nonneg (norm_nonneg _) 5))))
      refine (unique hp pp pk bp close hv pv bv h₀ p₀' b₀ z 0 ?_).trans (by simp)
      intro y _
      refine (norm_eq_zero.mpr (sub_eq_zero.mpr ?_)).le
      have hd : (p₀ y, v y) ∈ W.dom :=
        dom _ (pk y) _ ((jet_norm (by decide)).trans (bv y))
      exact tendsto_nhds_unique
        (resid_limit W hd ((htp y).mono_left hq) ((htv y).of_le (by exact_mod_cast hk)))
        ((htr y).mono_left hq)
    exact he ▸ htv x

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Gate.Auxiliary.makeWPAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gate.Auxiliary
