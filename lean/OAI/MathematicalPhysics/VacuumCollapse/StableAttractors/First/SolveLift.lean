module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Solve.Lift
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StripMix -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveMask -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.SolveAllowed -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.CycleFrameScale -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts.SolveFrameLine -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSumInduction -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Lifts.SolveCapture -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

-- internal

/-!
# Low frequency prescriptions (V C2.3–4)

The results (`Lift.stationary`, `Lift.fixed`, `Lift.loop`) are at the end.
Here is a guide to the proofs (namespace `First.Lifts`).

## Common language

* The input is `Met`. The desired response is the low-frequency term (`D` times
  `proj` for a Choir of atoms, symmetric, very regular) in the main equation,
  zero in auxiliaries. Test realization in the **local** equations, before
  the nonlocal reduction! This lets us just compare frozen profiles.
* Scene = (Frame, metric), setting the response operator `res`. `Live` scenes
  and `Test` profiles (Frames) satisfy conditions including five derivatives.
  The `Line` namespace checks linearity on these profiles. We also have `Live.freeze`: local convergence at order five (scene and profile)
  gives local convergence of the response. In particular, continuity of its
  L² size on any one strip.
* Capture: sequences bounded on each fixed strip in a high Sobolev norm have
  an ultralimit in lower local regularity. See `capture` and, for the gas packing
  constraint, `Closed` (`Capture` file).
* Of particular interest: a weighted `Ball` of regular fields (no periodicity)
  bounded in strip `i` by a constant times `2^|i|`. Then `leakage`: as the
  scene converges, the strip-0 response discrepancy (moving vs limit scene,
  same profile) goes to zero uniformly for test profiles in such a ball at
  order ten. Proof by capture.
* Log-radius masks (`Solve.Mask` file) act on the fields, compatibly with scaling,
  local convergence and command constraints. Extended here to full Frames;
  mask launch fields using the corresponding launch-space radius.

## Lifting voice by voice

See the Atoms section. Decompose `proj` into voices (spatial shapes at pure
log-frequencies), and synthesize frames in response voice by voice. Thus it
suffices to control synthesis with the corresponding gaps (`certify`).

* `stationary`: work near a CSS seed, using mode density there. The periods
  are arbitrary but all frequencies used are uniformly bounded. At each
  frequency, approximate the response target in strip-0 L² for a pair of
  voices (cos, sin); use allowed mode profiles. Can get costs uniform in
  frequency (`strike`): as a sequence of frequencies converges, use mode
  density at the limit frequency and detune to nearby ones by a radial mask.
  The cost bound (high Sobolev norm on strip 0) extends to every strip by
  rotation (`ball_mode`). So by leakage we can keep the approximation for
  nearby scenes. Use `Atom` synthesis estimates (uniform even though the
  number of voices can grow), both on costs and on response errors, using
  scaling covariance to know the errors are still modes for CSS scenes.
  Also get equivariance of the lift.
* `fixed`: near fixed-period data, simpler, no mode restriction on profiles;
  no equivariance required. For each voice of the target use the dense solvability
  assumption to approximate to required tolerance by a smooth test. Finite number;
  continuity as scene varies; crude synthesis estimate `simple_lift`.

## Lifting on slow cycles

See namespace `Lap`, ending in `Lap.loop`. We have exact local-system
solvers at each CSS scene of a compact family (parameter `z ∈ K`),
norm ≤ 1 after normalizing by a fee `d(z) > 0`, working on the **full period**.
We glue them by a square partition in parameter space.

**Setup.** Fix small δ to be chosen from global constants only. Around each
center, take a neighborhood where leakage for that solver is sufficiently small:
on test profiles in a weighted ball of radius t, discrepancy at most `δ t / fee`.
Choose a finite menu of solvers with Lipschitz weights σᵢ on K forming a square
partition pointwise subordinate to these neighborhoods.

The actual scene can be a long-period cycle. On each strip we're given a label
in K; use it to evaluate the weights and smoothly interpolate in log-radius,
giving masks χᵢ. Apply input mask to desired main response f, feed resulting
piece to normalized solver to get profile aᵢ, use the same mask on output:

    pieceᵢ = χᵢ f
    res at center i : dᵢ aᵢ ↦ (pieceᵢ, 0)
    glue f = ∑ᵢ dᵢ χᵢ aᵢ

Costs and Lipschitz dependence of glue follow from mask bounds (`tint_bound`,
via capture), allowing constants depending on menu. But for the response error
estimate we need good constants, in particular no loss for the number of solvers!
Here we require that labels change slowly on adjacent strips, and that when
looking around any moving strip (probe), as its label approaches z, our scene
converges locally (in coordinates centered at that strip) to the corresponding
CSS scene. In such probes the masks converge to constant weights σᵢ(z).

**Square bounds.** Take f nonzero. Use nonnegative strip envelopes (`env`, exponential convolution
of local norms), positive everywhere for nonzero fields. Write e for
envelope of f, and set

    b² = e² + ∑ᵢ envelope(aᵢ)².

In each strip, sum of squared Sobolev norms of the pieces is eventually
at most `2 e²` (`Ride.split`). Proof: divide by e at the probed strip; envelope
definition allows capture, and at the limit we really have a square partition.
So we get the same bound globally (summed over period; controls sum of squares
of total norms, see `row_lo`).
Normalized solvers have norm ≤ 1 on desired data and taking envelopes costs just a global
constant in period ℓ². Hence that period norm of b is at most a constant
(`Menu.budget`) times the high norm of f.

(Regularities here: order m for solvers and pieces, `m+5` for f, glue estimated
at `m-5`.)

**Error.** Probe around an arbitrary strip, dividing instead by b there
(`Ride.every_strip`, `Ride.limit`). Now have capture for f and for all aᵢ.
Denote limits with bars. Then `āᵢ` lies in weighted ball of radius tᵢ where
tᵢ is limit of `envelope(aᵢ)/b` at that strip. Limiting response error
(with σᵢ taken at label limit z) is

    res(z)(∑ᵢ dᵢ σᵢ āᵢ) - (f̄, 0)
    = ∑ᵢ σᵢ (res(z) - res(center i))(dᵢ āᵢ).

Indeed each individual response at its center equals `(σᵢ f̄, 0)` on the input
`dᵢ āᵢ`, by passing to the limit in its equation (centers scale invariant).
So by neighborhood choice the strip-0 L² norm is at most

    ∑ᵢ σᵢ δ tᵢ ≤ δ

by Cauchy-Schwarz (`Menu.frozen`). Thus eventually response error in **each**
strip ≤ `2δ b` there. Conclusion in `Ride.bound`; final step is composition
with low-frequency projection as in `Lap.loop`.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false
open scoped FastAdditive FastGear

-- begin internal

section
namespace Lifts

open Filter Topology Set Gear First.Frame
open Solve.Lift
open Solve (Panel Seed Usable Mn)
open Red (Temp)
open DSS (periodNorm periodNorm_nonneg periodNorm_sq)
open scoped Accelerate

-- As in FastGear: local shortcuts for typeclass inference.

local instance (priority := 2000) : Gear Resp := inferInstance
local instance (priority := 2000) : Lawful Resp := inferInstance

variable {ι : Type} {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]

/-! ## Local response -/

section Background

variable {h j : Frame} {x : Scene}

lemma res_scale {t : ℝ} (ht : 0 < t) (x : Scene) (h : Frame) :
    res (scale t x) (scale t h) = scale t (res x h) := response_scale ht

lemma res_per {k : ℕ} (hx : Periodic k x) (a : Periodic k h) : Periodic k (res x h) := by
  unfold Periodic
  rw [← res_scale (by positivity), hx, a]

lemma Live.mode (hx : Live x) (a : Test h) (b : Test j) (hom : CSS x) {ω : ℝ}
    (m : Mode ω h j) : Mode ω (res x h) (res x j) := by
  intro t ht
  rw [← res_scale ht, ← res_scale ht, hom _ ht, (m _ ht).1, (m _ ht).2]
  simp only [sub_eq_add_neg, ← neg_smul, hx.lin a b, and_self]

/-! ## Smooth masks
Extend radial masks to Frames (including gas).
-/

section Gas
open Gear.Masks
variable {d : ℕ} {m : ℋ (ℝ → ℝ)} {m₀ : ℝ → ℝ} {n : ℕ∞}

lemma gas {w : ℕ} {b : X d → X 3 → ℝ} (h : Red.RepGas w b) (m : ℝ → ℝ) :
    Red.RepGas w (radial m b) := by
  change Red.RepGas w (fun x p => m (logRad x) * b x p)
  refine ⟨fun _ => by rw [h.zeroX, mul_zero], fun _ => by rw [h.zeroP, mul_zero], ?_⟩
  intro x p t ht
  rw [h.hom _ _ _ ht, mul_left_comm]

lemma thaws {b : ℋ (X d → X 3 → ℝ)} {b₀ : X d → X 3 → ℝ}
    (hm : Glint m m₀) (hb : Red.Thaws n b b₀) :
    Red.Thaws n (radial m b) (radial m₀ b₀) := by
  intro x p hx hp y q hy hq
  have a := CvJet.fixed (k := n) contDiffAt_fst (hy.prodMk_nhds hq)
  exact ((frost hm _ hx _ hy).comp a).mul (hb _ _ hx hp _ _ hy hq)

instance : Masks Br where
  mask := radial
  const _ _ := rfl
  shift hf _ ht m := funext (radial_shift (funext hf.1.zeroX) ht m)
  freeze hm hf := by
    refine Freeze.of_br (thaws hm hf.br) ?_ (hf.reg.mono fun a => gas a.1 _) (gas hf.reg₀.1 _)
    evt [hm.reg, hf.reg] with r a
    exact thaws (glint_fixed r) a.freeze.br

instance : Masks GasDir where
  mask := radial
  const _ _ := rfl
  shift hf _ ht m := funext (radial_shift (funext hf.1.zeroX) ht m)
  freeze hm hf := by
    refine Freeze.of_dir (thaws hm hf.dir) ?_ (hf.reg.mono fun a => gas a.1 _) (gas hf.reg₀.1 _)
    evt [hm.reg, hf.reg] with r a
    exact thaws (glint_fixed r) a.freeze.dir

end Gas

lemma mask_symm {f : Met} (hf : f.Symm) (m : ℝ → ℝ) : (mask m f).Symm :=
  fun x => hf.smul (m (Masks.logRad x)) x

lemma mask_allowed {e : ℝ} (a : h.Allowed false e) (m : ℝ → ℝ) :
    (mask m h).Allowed false e := by
  refine ⟨⟨mask_symm a.1.1 _, ⟨mask_symm a.1.2.sym _, ?_, by simp⟩⟩, by simp⟩
  intro x hx
  refine a.1.2.supp (fun hn => hx ?_)
  change h.S x = 0 at hn
  change (_ : ℝ) • h.S x = 0
  rw [hn, smul_zero]

end Background

-- More local shortcuts for typeclass inference.

local instance (priority := 2000) : Masks Frame := inferInstance
local instance (priority := 2000) : Closed Frame := inferInstance

/-! ## Square-summable envelopes -/

section Envelope

variable {k : ℕ} {s : ℝ} {f : F}

-- The ℓ² norm of this row and the gear norm differ only by order of sum vs max over taps.

abbrev row (s : ℝ) (f : F) (i : ℤ) := strip i s f

lemma row_periodic (hf : Has k s f) : Function.Periodic (row s f) k := by
  intro i
  unfold row
  rw [← strip_patch, zpow_natCast, hf.periodic]

lemma row_lo (k : ℕ) (s : ℝ) (f : F) : Gear.norm k s f ≤ periodNorm k (row s f) := by
  obtain ⟨i, e⟩ := exists_norm k s f
  rw [e]
  exact DSS.periodNorm_mono k (fun _ => Torus.hnorm_nonneg ..) (fun _ => strip_tap _ _ _ i)

variable (F) in
def tracks : ℝ := Nat.card (Tap F)

variable (F) in
lemma tracks_pos : 0 < tracks F := by unfold tracks; exact_mod_cast Nat.card_pos

lemma row_hi (k : ℕ) (s : ℝ) (f : F) :
    periodNorm k (row s f) ≤ tracks F * Gear.norm k s f := by
  let := Fintype.ofFinite (Tap F)
  let u (i : Tap F) (j : ℤ) := Torus.hnorm s (DSS.loc DSS.χ j (tap i f))
  calc
    _ ≤ periodNorm k (fun j => ∑ i, u i j) := by
      apply DSS.periodNorm_mono _ (fun _ => strip_nonneg ..)
      intro j
      obtain ⟨i, e⟩ := exists_strip j s f
      exact e.trans_le (Finset.single_le_sum (f := fun i => u i j)
        (fun _ _ => Torus.hnorm_nonneg ..) (Finset.mem_univ i))
    _ ≤ _ := by
      refine (DSS.periodNorm_sum_le ..).trans ?_
      simpa [tracks, Nat.card_eq_fintype_card] using
        Finset.sum_le_sum (f := fun i => periodNorm k (u i)) (s := Finset.univ)
          (g := fun _ => Gear.norm k s f) (fun i _ => norm_tap i)

def weight (i : ℤ) : ℝ := 2 ^ i.natAbs

lemma wp (i : ℤ) : 0 < weight i := by unfold weight; positivity

lemma decay : Summable fun i => (weight i)⁻¹ := by
  simp only [weight, summable_int_iff_summable_nat_and_neg,
    Int.natAbs_neg, Int.natAbs_natCast, ← inv_pow, and_self]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

/-- Strip envelope, an exponentially decaying sum around the strip. -/
def env (s : ℝ) (f : F) (j : ℤ) :=
  ∑' i, (weight i)⁻¹ * strip (j+i) s f

lemma env_nn (s : ℝ) (f : F) (j : ℤ) : 0 ≤ env s f j :=
  tsum_nonneg fun i => mul_nonneg (inv_nonneg.mpr (wp i).le) (strip_nonneg ..)

lemma env_summable (hk : 0 < k) (hf : Has k s f) (j : ℤ) :
    Summable fun i => (weight i)⁻¹ * strip (j+i) s f :=
  (decay.mul_right _).of_nonneg_of_le
    (fun i => mul_nonneg (inv_nonneg.mpr (wp i).le) (strip_nonneg ..))
    (fun i => mul_le_mul_of_nonneg_left (hf.bd.strip_le hk _) (inv_nonneg.mpr (wp i).le))

variable (F) in
def rate := (∑' i, (weight i)⁻¹) * tracks F

variable (F) in
lemma rate_pos : 0 < rate F :=
  mul_pos (decay.tsum_pos (fun i => inv_nonneg.mpr (wp i).le) 0
    (inv_pos.mpr (wp _))) (tracks_pos _)

lemma env_upper (hk : 0 < k) (hf : Has k s f) :
    periodNorm k (env s f) ≤ rate F * Gear.norm k s f := by
  rw [rate, mul_assoc]
  let a (i j : ℤ) := (weight i)⁻¹ * row s f (j+i)
  refine le_of_tendsto_of_tendsto'
    (DSS.tendsto_periodNorm k (a := fun S : Finset ℤ => fun j => ∑ i ∈ S, a i j)
      (fun j => (env_summable hk hf j).hasSum))
    (decay.hasSum.mul_const _) ?_
  intro S
  refine (DSS.periodNorm_sum_le _ _ a).trans ?_
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [DSS.periodNorm_mul, abs_of_pos (inv_pos.mpr (wp i)),
    DSS.periodNorm_shift (row_periodic hf)]
  exact mul_le_mul_of_nonneg_left (row_hi ..) (inv_nonneg.mpr (wp i).le)

lemma env_lower (hk : 0 < k) (hf : Has k s f) (j i : ℤ) :
    strip (j + i) s f ≤ weight i * env s f j := by
  rw [← inv_mul_le_iff₀ (wp i)]
  exact (env_summable hk hf j).le_tsum _ (fun l _ =>
    mul_nonneg (inv_nonneg.mpr (wp l).le) (strip_nonneg ..))

lemma env_pos (hk : 0 < k) (hf : Has k s f) (hne : f ≠ 0) (j : ℤ) :
    0 < env s f j := by
  refine (env_nn ..).lt_of_ne (fun e => hne ?_)
  have z : row s f = fun _ => 0 := by
    funext l
    apply le_antisymm _ (strip_nonneg ..)
    simpa [← e] using env_lower hk hf j (l-j)
  apply (hf.norm_eq_zero hk).mp
  apply le_antisymm _ (Gear.norm_nonneg ..)
  simpa [z, DSS.periodNorm_const] using row_lo k s f

def probe (j : ℤ) (b : ℝ) : F →ₗ[ℝ] F := b⁻¹ • scaleLinear (2^j)

lemma probe_strip (hf : Has k s f) (j : ℤ) {b : ℝ} (hb : 0 < b) (i : ℤ) :
    strip i s (probe j b f) = strip (j+i) s f / b := by
  change strip _ _ (b⁻¹ • scale _ f) = _
  apply le_antisymm
  · simpa only [abs_inv, abs_of_pos hb, strip_patch, add_comm i, div_eq_inv_mul]
      using (hf.patch j).strip_smul b⁻¹ i
  · rw [div_le_iff₀' hb]
    simpa only [smul_inv_smul₀ hb.ne', abs_of_pos hb, strip_patch, add_comm i]
      using ((hf.patch j).smul b⁻¹).strip_smul b i

lemma probe_zero (hf : Has k s f) (j : ℤ) {b : ℝ} (hb : 0 < b) :
    strip 0 s (probe j b f) = strip j s f / b := by
  simpa only [add_zero] using probe_strip hf j hb 0

structure Ball (n : ℕ) (f : F) (t : ℝ) : Prop where
  reg : C n f
  bound (i : ℤ) : strip i n f ≤ weight i * t

/-- Normalize by a reference size at a strip; capture at that scale. -/
lemma probe_capture [Closed F] [Thin F] {k : ℋ ℕ} {f : ℋ F} {n : ℕ}
    (hk : Ev (0 < k)) (hn : 4 + (n : ℝ) < s) (hf : Ev (Has k s f))
    {j : ℋ ℤ} {b : ℋ ℝ} (hb : Ev (0 < b))
    {t : ℝ} (hc : Cv (env s f j / b) t) :
    ∃ g, Freeze n (probe j b f) g ∧ Ball n g t := by
  have r : Ev (Has k s (probe j b f)) := hf.mono fun a => (a.patch _).smul _
  have l (i : ℤ) : Ev (strip i s (probe j b f) ≤ weight i * (env s f j / b)) := by
    evt [hk, hf, hb]
    rw [probe_strip hf _ hb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (env_lower hk hf _ _) hb.le
  have u (i : ℤ) : ∃ M : ℝ, Ev (strip i s (probe j b f) ≤ M) := by
    obtain ⟨M, h⟩ := exists_gt (weight i * t)
    refine ⟨M, ?_⟩
    evt [l i, (hc.const_mul _).eventually (ge_mem_nhds h)] with a d
    exact a.trans d
  obtain ⟨g, h⟩ := capture hn r u
  refine ⟨g, h, h.reg₀, fun i =>
    le_of_tendsto_of_tendsto (h.strip_cv le_rfl i) (hc.const_mul _) ?_⟩
  evt [r, l i] with a d
  exact (a.strip_lower (by linarith only [hn]) i).trans d

end Envelope

/-! ## Modal lifting -/

section Atoms

variable {h : Frame} {x : Scene} {k : ℕ} {s : ℝ} {f : F}

def want (d : ℝ) : Met →ₗ[ℝ] Resp :=
  (d • LinearMap.id).prod 0

lemma want_has (d : ℝ) {g : Met} (hg : Has k s g) : Has k s (want d g) :=
  (hg.smul d).prod has_zero

lemma want_freeze (d : ℝ) {n : ℕ∞} {u : ℋ Met} {g : Met} (hg : Freeze n u g) :
    Freeze n (want d u) (want d g) :=
  (hg.smul (tendsto_const_nhds (x := d))).prod c_zero.freeze

variable (A : Atom.Choir) (d : ℝ) {ε e : ℝ} {vac : Bool}

def gap (x : Scene) (k : ℕ) (w : A.Index k → Frame) (i : A.Index k) :=
  res x (w i) - want d (A.voice k i)

lemma allow {w : A.Index k → Frame} (hw : ∀ i, (w i).Allowed vac e) (g : Met) :
    (A.lift k w g).Allowed vac e := by
  rw [A.lift_apply]
  exact Allowed.sum (fun i _ => (hw i).smul _)

/-- It's enough to bound synthesis with the gaps (voice-by-voice errors). -/
lemma certify (hx : Live x) {w : A.Index k → Frame} (hw : ∀ i, Test (w i))
    (h : ∀ g, Has k 0 g → Bd k 0 (A.lift k (gap A d x k w) g) (ε * Mn k 0 g)) :
    Cert A d ε k x.1 x.2 (A.lift k w) := by
  intro g hg
  change Bd k 0 (res x _ - want d (A.proj k g)) _
  have q (i) := hx.smul (hw i)
  rw [A.lift_apply, hx.sum fun i _ => (hw i).smul _]
  simpa only [gap, smul_sub, Finset.sum_sub_distrib, Atom.Choir.proj, A.lift_apply,
    q, map_sum, map_smul] using h g hg

lemma res_has (hx : Live x) (a : Test h) (px : Periodic k x) (ph : Periodic k h) :
    Has k 0 (res x h) := by
  simpa using (hx.c a).has (n := 0) (res_per px ph)

lemma strip_cv {u : ℋ F} (hf : Freeze 0 u f) (j : ℤ) :
    Cv (strip j 0 u) (strip j 0 f) :=
  hf.strip_cv (m := 0) (by simp) j

/-! ### Fixed period -/

-- Convenience: measure total order-zero cost by row norm; continuous at fixed period.

def bill (k : ℕ) (f : F) := periodNorm k (row 0 f)

lemma bill_zero (k : ℕ) : bill k (0 : F) = 0 := by
  simp [bill, DSS.periodNorm, row, strip_zero]

lemma bill_cv (k : ℕ) {u : ℋ F} (hf : Freeze 0 u f) : Cv (bill k u) (bill k f) :=
  DSS.tendsto_periodNorm k (strip_cv hf)

variable (F) in
lemma simple_lift (hk : 0 < k) (t : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ {r : ℝ}, 0 ≤ r → ∀ {w : A.Index k → F}, (∀ i, Bd k t (w i) r) →
      ∀ g, Has k 0 g → Bd k t (A.lift k w g) (M * r * Mn k 0 g) := by
  obtain ⟨b, hb, h⟩ := A.obs_bound 0
  refine ⟨(Fintype.card (A.Index k) + 1 : ℝ) * √b, mul_pos
      (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) (Real.sqrt_pos.mpr hb),
    fun {r} hr {w} hw g hg => ?_⟩
  have nn : 0 ≤ Mn k 0 g := Gear.norm_nonneg ..
  have c (i) : |A.coeff k i g| ≤ √b * Mn k 0 g := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [sq_abs, mul_pow, Real.sq_sqrt hb.le]
    refine le_trans ?_ (h hk hg)
    exact (Finset.single_le_sum (f := fun i => (A.coeff k i g)^2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)).trans (le_mul_of_one_le_left
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by exact_mod_cast hk))
  rw [A.lift_apply]
  refine (bd_sum fun i _ => ((hw i).smul _).mono
    (mul_le_mul_of_nonneg_right (c i) hr)).mono ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith only [mul_nonneg (mul_nonneg (Real.sqrt_nonneg b) hr) nn]

lemma voice_c (k : ℕ) (i : A.Index k) : C 0 (A.voice k i) :=
  (A.reg ..).lower le_top

lemma fixed (hε : 0 < ε) (hk : 0 < k) (n : ℕ) (a : DensePeriodic vac e k x.1 x.2) :
    ∃ H, ∃ b > 0, Local A d ε vac e k n x.1 x.2 H b := by
  obtain ⟨r, hr, lift⟩ := simple_lift Resp A hk 0
  have hx : Live x := ⟨a.reg.2, a.temporal⟩
  have hp : 0 < ε/r := by positivity
  -- One smooth approximate response per voice.
  have ex (i : A.Index k) :
      ∃ h : Frame, h.Allowed vac e ∧ Periodic k h ∧ C ⊤ h ∧
        bill k (res x h - want d (A.voice k i)) < ε/r := by
    obtain ⟨v, eqn, u, uf, uh⟩ := a.dense (d • A.voice k i) (fun s =>
      let q := A.test_voice hk i s
      ⟨q.1.smul _, q.2.smul _⟩)
    have cv := hx.freeze hx.reg.freeze (Ev.all hx.temporal) uf (uh.mono fun q => q.1.1.1)
    change res x v = want d (A.voice k i) at eqn
    rw [eqn] at cv
    have l := bill_cv k (cv.sub cv.reg₀.freeze)
    rw [sub_self, bill_zero] at l
    apply Ev.const_iff.mp
    evt [uh, l.eventually (gt_mem_nhds hp)] with q h
    exact ⟨u, q.1, q.2.1, q.2.2, h⟩
  choose w allowed per reg err using ex
  have test (i) : Test (w i) := ⟨(reg i).lower le_top, (allowed i).1.1⟩
  obtain ⟨q, hq⟩ := Finite.exists_le fun i => Gear.norm k n (w i)
  obtain ⟨b, hb, cost⟩ := simple_lift Frame A hk n
  refine ⟨A.lift k w, b * max q 1, by positivity, ?_, ?_⟩
  · exact fun g hg => ⟨allow A allowed g,
      cost (by positivity) (fun i =>
        ⟨(reg i).has_top (per i), (hq i).trans (le_max_left ..)⟩) g hg⟩
  -- The gap bound persists when moving the scene.
  intro u g ht p f
  have small : Ev (∀ i, bill k (gap A d (u, g) k w i) ≤ ε/r) := by
    apply eventually_all.mpr
    intro i
    have c := hx.freeze f ht (test i).reg.freeze (Ev.all (test i).symm)
    exact (bill_cv k (c.sub (want_freeze d (voice_c A _ i).freeze))).eventually
      (ge_mem_nhds (err i))
  evt [ht, p, f.reg, small] with t j l m
  have hy : Live (u, g) := ⟨l, t⟩
  refine certify A d hy test (fun v hv => ?_)
  rw [← mul_div_cancel₀ ε hr.ne'] -- r * ε/r
  apply lift hp.le _ _ hv
  intro i
  exact ⟨(res_has hy (test i) j (per i)).sub (want_has d (A.test_voice hk i 0).2),
    (row_lo ..).trans (m i)⟩

/-! ### Stationary lifting

Detuning: multiply a mode by `exp(iν log r)` on each component to
reuse admissible test profiles at nearby frequencies.
-/

lemma detune_allowed {w : Bool → Frame} (hw : ∀ i, (w i).Allowed false e) (ν : ℝ) (i : Bool) :
    (Detune.turn ν w i).Allowed false e := by
  cases i
  · exact (mask_allowed (hw _) _).sub (mask_allowed (hw _) _)
  · exact (mask_allowed (hw _) _).add (mask_allowed (hw _) _)

lemma mode_smul {ω : ℝ} {g : F} (hm : Mode ω f g) (d : ℝ) :
    Mode ω (d • f) (d • g) := by
  intro t ht
  rw [scale_smul, scale_smul, (hm _ ht).1, (hm _ ht).2, smul_add, smul_sub]
  simp only [smul_comm d, and_self]

lemma want_mode {f g : Met} {ω : ℝ} (hm : Mode ω f g) :
    Mode ω (want d f) (want d g) :=
  (mode_smul hm d).prod (show Mode ω (0 : AuxError) 0 from
    fun _ _ => by simp [scale_zero])

lemma mode_sub {g h j : F} {ω : ℝ} (hm : Mode ω f g) (hr : Mode ω h j) :
    Mode ω (f - h) (g - j) := by
  intro t ht
  rw [scale_sub, scale_sub, (hm _ ht).1, (hm _ ht).2, (hr _ ht).1, (hr _ ht).2]
  simp only [smul_sub]
  constructor <;> abel

lemma note_cv (i : Fin A.size) {v : ℋ ℝ} {ω : ℝ} (hv : Cv v ω) (z : Bool) :
    Freeze 0 (A.note i v z) (A.note i ω z) := by
  have h (t : ℝ) : Has 0 5 (A.note i t z) :=
    (A.reg ..).has_top (periodic_zero_length _)
  have q : StripLim 5 (A.note i v z) (A.note i ω z) :=
    fun _ => (A.cont ..).comp hv
  exact q.freeze (m := 0) (Ev.all (h v)) (h _) (by norm_num)

variable {n : ℕ}

abbrev scene (u : Frame) : Scene := (u, u.g)

lemma scene_reg {u : Frame} (r : C 5 u) : C 5 (scene u) := r.prod r.fst.fst

structure Strike (n : ℕ) (x : Scene) (ε M : ℝ) (h : Frame) (r : Resp) : Prop where
  allowed : h.Allowed false Red.lip
  reg : C n h
  cost : strip 0 n h ≤ M
  err : strip 0 0 (res x h - r) ≤ ε

/-- Responses to bounded-frequency voices with uniform cost. -/
lemma strike (hn : 5 ≤ n) (hε : 0 < ε) {u : Frame} (hx : Live (scene u))
    (hu : u.DenseModes n) (K : ℝ) :
    ∀ᶠ M : ℝ in atTop, ∀ (i : Fin A.size) (ω : ℝ), |ω| ≤ K →
      ∃ w : Bool → Frame, Mode ω (w false) (w true) ∧
        ∀ z, Strike n (scene u) ε M (w z) (want d (A.note i ω z)) := by
  refine eventually_all.mpr (fun i => ?_)
  apply eventually_of_follows
  intro M hM
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun hv => ?_
  -- Density at limiting frequency.
  obtain ⟨ω, -, c⟩ := exists_cv_mem isCompact_Icc (hv.mono fun a => abs_le.mp a)
  obtain ⟨f, g, hm, af, ag, rf, rg, ef, eg⟩ :=
    hu ω _ _ (mode_smul (A.mode i ω) d) ((A.symm _ _ _).smul _) ((A.symm _ _ _).smul _)
      ((A.reg ..).smul _) ((A.reg ..).smul _) (ε/2) (by positivity)
  let w := Bool.rec (motive := fun _ => Frame) f g
  have r : ∀ z, C n (w z) := Bool.rec rf rg
  have a : ∀ z, (w z).Allowed false Red.lip := Bool.rec af ag
  have e : ∀ z, strip 0 0 (res (scene u) (w z) - want d (A.note i ω z)) < ε :=
    Bool.rec (ef.trans_lt (half_lt_self hε)) (eg.trans_lt (half_lt_self hε))
  -- Detune these profiles to the moving frequency.
  have ht : Cv (v - ω) 0 := by simpa using c.sub_const ω
  let w' : ℋ (Bool → Frame) := Detune.turn (v - ω) w
  have ev : Ev (∀ z, Strike n (scene u) ε M (w' z) (want d (A.note i v z))) := by
    refine eventually_all.mpr (fun z => ?_)
    have r' : Freeze n (w' z) (w z) := Detune.freeze r ht z
    have a' : Ev ((w' z).Allowed false Red.lip) := Ev.all (detune_allowed a _ z)
    have st := hx.freeze hx.reg.freeze (Ev.all hx.temporal)
      (r'.lower (by exact_mod_cast hn)) (a'.mono fun l => l.1.1)
    have cv := strip_cv (st.sub (want_freeze d (note_cv A i c z))) 0
    obtain ⟨b, hb⟩ := exists_gt (strip 0 n (w z))
    evt [r'.reg, a', cv.eventually (ge_mem_nhds (e z)), hM.eventually_ge_atTop b,
      (r'.strip_cv le_rfl 0).eventually (ge_mem_nhds hb)] with l p q high low
    exact ⟨p, l, le_trans low high, q⟩
  evt [ev]
  refine ⟨w', ?_, ev⟩
  simpa only [sub_add_cancel] using!
    Detune.mode (fun z => (r z).rep) (ω := ω) hm (v - ω)

/-- Small leakage as the background varies, uniform on a compact
profile class. -/
lemma leakage (hx : Live x) {y : ℋ Scene} (hy : Freeze 5 y x)
    (ht : Ev (Temporal y)) (hn : 10 ≤ n) (M : ℝ) (hε : 0 < ε) :
    Ev (∀ h : Frame, Ball n h M → h.g.Symm → strip 0 0 (res y h - res x h) ≤ ε) := by
  refine Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun b => Ev.imp_iff.mpr fun s => ?_
  obtain ⟨g, hg⟩ := capture (n := 5)
    (show (4 : ℝ) + _ < n from by exact_mod_cast hn)
    (b.mono fun a => a.reg.punc)
    (fun i => ⟨_, b.mono fun a => a.bound i⟩)
  have c := strip_cv ((hx.freeze hy ht hg s).sub
    (hx.freeze hx.reg.freeze (Ev.all hx.temporal) hg s)) 0
  rw [sub_self, strip_zero] at c
  exact c.eventually (ge_mem_nhds hε)

lemma ball_mode {ω M : ℝ} (hM : 0 < M) {w : Bool → F}
    (m : Mode ω (w false) (w true)) (r : ∀ z, C n (w z)) (b : ∀ z, strip 0 n (w z) ≤ M)
    (z : Bool) : Ball n (w z) (M+M) := by
  refine ⟨r z, fun i => ?_⟩
  refine le_trans ?_ (le_mul_of_one_le_left (add_nonneg hM.le hM.le)
    (show 1 ≤ weight i from one_le_pow₀ (by norm_num)))
  obtain ⟨q, l⟩ := m.strip_le (r false).punc (r true).punc i 0
  cases z
  · exact q.trans (add_le_add (b _) (b _))
  · exact l.trans (add_le_add (b _) (b _))

lemma stationary (hε : 0 < ε) {u : Frame} (hn : 20 ≤ n) (hu : Seed n u) :
    ∃ H, ∃ c > 0, Stationary A d ε n u H c := by
  -- Get synthesis constant; this sets the accuracy needed on individual voices.
  obtain ⟨r, hr, lift⟩ := A.lift_bound Resp 0 0
  have h5 : 5 ≤ n := by omega
  have hx : Live (scene u) :=
    ⟨scene_reg (hu.reg.lower (by exact_mod_cast h5)), hu.temporal, hu.temporal⟩
  have px : CSS (scene u) := hu.css.prod hu.css.fst.fst
  let δ := (ε / r) / 2
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨K, hK⟩ := A.bounded_freq
  obtain ⟨M, hM, hw⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (strike A d h5 hd hx hu.dense K)).exists
  -- Choose strikes for the finite collection of voices for each period.
  choose v mode st using fun (k : ℕ) (i : A.Row k) => hw i.1 _ (hK i)
  let w (k : ℕ) (i : A.Index k) := v k i.1 i.2
  have tune (k) : A.Tunes k (w k) := mode k
  have p (k) (hk : 0 < k) := A.periodic hk (tune k)
  have info (k) (i) : Strike n (scene u) δ M (w k i) (want d (A.voice k i)) :=
    st k i.1 i.2
  have test (k i) : Test (w k i) :=
    ⟨(info k i).reg.lower (by exact_mod_cast h5), (info k i).allowed.1.1⟩
  have ball (k i) : Ball n (w k i) (M+M) :=
    ball_mode hM (mode k i.1) (fun _ => (st k _ _).reg) (fun _ => (st k _ _).cost) i.2
  obtain ⟨b, hb, cost⟩ := A.lift_bound Frame 0 n
  refine ⟨fun k => A.lift k (w k), b * |M|, by positivity, ?_, ?_, ?_⟩
  · intro k hk g hg
    exact ⟨allow A (fun i => (info k i).allowed) _, cost hk (tune k)
      (fun i => (info k i).reg.has (p k hk i)) (fun i => (info k i).cost) hg⟩
  · exact fun k hk _ hg _ => A.lift_scale hk (tune k) hg
  -- For a moving scene, use the same strikes; worse accuracy (2δ).
  intro k x g hk ht py f
  have leak := leakage hx f ht (n := n) (by omega) (M+M) hd
  evt [hk, ht, py, f.reg, leak] with hk ht py reg leak
  have hy : Live (x, g) := ⟨reg, ht⟩
  apply certify A d hy (test k)
  intro g' hg'
  have X (i) := res_has hx (test k i) px.periodic (p k hk i)
  have Y (i) := res_has hy (test k i) py.periodic (p k hk i)
  have R (i) := want_has d (A.test_voice hk i 0).2
  rw [show ε = r * |δ+δ| by
    rw [abs_of_pos (by positivity), add_halves, mul_div_cancel₀ ε hr.ne']]
  refine lift hk ?_ (fun i => (Y i).sub (R i)) ?_ hg'
  · exact fun i => mode_sub (hy.mode (test k _) (test k _) py (tune k i))
      (want_mode d (A.tunes_voice k i))
  intro i
  rw [← sub_add_sub_cancel _ (res (scene u) (w k i))]
  exact (((Y i).sub (X i)).strip_add ((X i).sub (R i)) _).trans
    (add_le_add (leak _ (ball k i) (test k i).symm) (info k i).err)

end Atoms

/-! ## Blending strip weights -/

section Tint

variable {k : ℕ} {s : ℝ} {f : F} {n : ℕ}

namespace Blend

open StripMix

/-- Input is log-radius, output a fractional strip index. -/
def pos (x : ℝ) := x / Real.log 2

/-- Smoothly interpolate at fractional strip indices. -/
def line : (ℤ → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun a x := mix (pos x) a
  map_add' _ _ := by
    ext
    simp only [mix, smul_eq_mul, Pi.add_apply]
    ring
  map_smul' _ _ := by
    ext
    simp only [mix, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

lemma const (c : ℝ) : line (fun _ => c) = fun _ => c :=
  funext fun _ => mix_const _ _

lemma shift (a : ℤ → ℝ) (j : ℤ) :
    (fun z => line a (Real.log (2^j) + z)) = line (fun i => a (i+j)) := by
  funext z
  have e : pos (Real.log (2^j) + z) = pos z + j := by
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [Real.log_zpow, add_comm]
    unfold pos
    rw [add_div, mul_div_cancel_right₀ _ h.ne']
  change mix (pos _) a = mix (pos z) (fun i => a (i+j))
  rw [e, mix_shift]
  simp_rw [add_comm j]

variable {v : ℋ (ℤ → ℝ)} {a : ℤ → ℝ}

lemma jet (hc : ∀ i, Cv (v i) (a i)) {z : ℝ} {y : ℋ ℝ} (hy : Cv y z) :
    CvJet ⊤ (line v) y (line a) z :=
  mix_cv (u := fun i _ => v i) (u₀ := fun i _ => a i)
    (fun i => CvJet.const (hc i)) hy (p := pos) (contDiffAt_id.div_const _)

lemma reg (a : ℤ → ℝ) (z : ℝ) : CAt ⊤ (line a) z :=
  (jet (v := a) (a := a) (fun _ => cv_const) (cv_const (a := z))).reg

lemma glint (hc : ∀ i, Cv (v i) (a i)) : Glint (line v) (line a) :=
  ⟨Ev.all (reg _), jet hc⟩

end Blend

variable [Masks F]

/-- Mask by the interpolation of strip weights. -/
def tint : (ℤ → ℝ) →ₗ[ℝ] F →ₗ[ℝ] F := mask.comp Blend.line

lemma tint_per {a : ℤ → ℝ} (ha : Function.Periodic a (k : ℤ))
    (hf : Rep f) (hp : Periodic k f) : Periodic k (tint a f) := by
  change scale _ (mask (Blend.line a) _) = _
  rw [Masks.shift hf (by positivity), hp, ← zpow_natCast, Blend.shift]
  rw [show (fun i => a (i+k)) = a from funext ha]
  rfl

lemma probe_tint (hf : Rep f) (a : ℤ → ℝ) (j : ℤ) (b : ℝ) :
    probe j b (tint a f) = tint (fun i => a (i+j)) (probe j b f) := by
  change b⁻¹ • scale _ (mask (Blend.line a) f) = mask _ (b⁻¹ • scale _ f)
  rw [Masks.shift hf (by positivity), Blend.shift, map_smul]

lemma probe_tint_freeze {l : ℕ∞} {j : ℋ ℤ} {b : ℋ ℝ} {u : ℋ F}
    (hu : Ev (Rep u)) (hc : Freeze l (probe j b u) f)
    {v : ℋ (ℤ → ℝ)} {a : ℤ → ℝ} (ha : ∀ i, Cv (v (i+j)) (a i)) :
    Freeze l (probe j b (tint v u)) (tint a f) :=
  (Masks.freeze (Blend.glint (v := fun i => v (i+j)) (a := a) ha) hc).congr
    (hu.mono fun h => (probe_tint h _ _ _).symm)

lemma tint_const (c : ℝ) (f : F) : tint (fun _ => c) f = c • f := by
  change mask (Blend.line _) f = _
  rw [Blend.const, Masks.const]

lemma tint_has [Thin F] (l : 4 + (n : ℝ) < s) {a : ℤ → ℝ} (ha : Function.Periodic a (k : ℤ))
    (hf : Has k s f) : Has k n (tint a f) :=
  (mask_c (Blend.reg a) (hf.c l)).has (tint_per ha hf.rep hf.periodic)

structure Palette (k : ℕ) (a : ℤ → ℝ) (r : ℝ) : Prop where
  periodic : Function.Periodic a (k : ℤ)
  bound (i) : |a i| ≤ r

variable (F) in
/-- Uniform bound in one strip: probe normalized inputs and use interpolation stability. -/
lemma tint_strip [Thin F] [Closed F] (l : 4 + (n : ℝ) < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ (k : ℕ), 0 < k →
      ∀ a, Palette k a 1 →
      ∀ f : F, Has k s f → f ≠ 0 →
      ∀ j, strip j n (tint a f) ≤ M * env s f j := by
  apply Filter.Eventually.exists (f := atTop)
  apply eventually_of_follows
  intro M hM
  refine Ev.and (hM.eventually (eventually_gt_atTop 0)) ?_
  refine Ev.forall_iff.mpr fun k => Ev.imp_iff.mpr fun hk =>
    Ev.forall_iff.mpr fun v => Ev.imp_iff.mpr fun p =>
      Ev.forall_iff.mpr fun u => Ev.imp_iff.mpr fun hu => Ev.imp_iff.mpr fun hn =>
        Ev.forall_iff.mpr fun j => ?_
  let b : ℋ ℝ := env s u j
  have hb : Ev (0 < b) := by
    evt [hk, hu, hn]
    exact env_pos hk hu hn _
  have ratio : Cv (env s u j / b) 1 :=
    cv_const.congr_ev (hb.mono fun q => (div_self q.ne').symm)
  obtain ⟨g, c, -⟩ := probe_capture hk l hu hb ratio
  have ex (i : ℤ) := exists_cv_mem isCompact_Icc (p.mono fun e => abs_le.mp (e.bound (i+j)))
  choose a _ r using ex
  have t := probe_tint_freeze (hu.mono fun d => d.rep) c (a := a) (v := v) r
  obtain ⟨d, hd⟩ := exists_gt (strip 0 n (tint a g))
  evt [hb, p, hu, hM.eventually_ge_atTop d, (t.strip_cv le_rfl 0).eventually (ge_mem_nhds hd)]
    with hb p hu high low
  rw [← div_le_iff₀ hb, ← probe_zero (tint_has l p.periodic hu) _ hb]
  exact le_trans low high

lemma Palette.factor {r : ℝ} {a : ℤ → ℝ} (h : Palette k a r) :
    0 ≤ r ∧ ∃ b, Palette k b 1 ∧ a = r • b := by
  have hr := (abs_nonneg _).trans (h.bound 0)
  refine ⟨hr, r⁻¹ • a, ⟨fun i => congrArg (r⁻¹ * ·) (h.periodic i), fun i => ?_⟩, ?_⟩
  · change |r⁻¹ * a i| ≤ 1
    rw [abs_mul, abs_inv, abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (h.bound i) (inv_nonneg.mpr hr)).trans inv_mul_le_one
  · by_cases e : r = 0
    · rw [e, zero_smul]
      exact funext fun i => abs_nonpos_iff.mp ((h.bound i).trans e.le)
    · exact (smul_inv_smul₀ e _).symm

variable (F) in
lemma tint_bound [Thin F] [Closed F] (l : 4 + (n : ℝ) < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ {k}, 0 < k → ∀ {a r}, Palette k a r →
      ∀ {f : F} {t}, Bd k s f t → Bd k n (tint a f) (C * r * t) := by
  obtain ⟨M, hM, hm⟩ := tint_strip F l
  have pos := mul_pos hM (rate_pos F)
  refine ⟨_, pos, fun {k} hk {a r} ha {f t} hf => ?_⟩
  obtain ⟨hr, b, p, e⟩ := ha.factor
  have nn := mul_nonneg (mul_nonneg pos.le hr) hf.nonneg
  by_cases h : f = 0
  · rw [h, map_zero]
    exact bd_zero.mono nn
  have bd : Bd k n (tint b f) (M * (rate F * t)) := by
    refine ⟨tint_has l p.periodic hf.has, (row_lo ..).trans ?_⟩
    refine (DSS.periodNorm_mono k (fun _ => strip_nonneg ..)
      (hm k hk b p f hf.has h)).trans ?_
    rw [DSS.periodNorm_mul, abs_of_pos hM]
    exact mul_le_mul_of_nonneg_left ((env_upper hk hf.has).trans
      (mul_le_mul_of_nonneg_left hf.le (rate_pos _).le)) hM.le
  rw [e, map_smul, LinearMap.smul_apply]
  refine (bd.smul _).mono ?_
  rw [abs_of_nonneg hr]
  exact le_of_eq (by ring)

end Tint

/-!
## Gluing for slow cycles
See the guide above. First the menu and its construction. Then the sandwich and its
stability, before turning to accuracy estimates for slow data.
-/

open Red (lip)

namespace Lap

variable {K : Set Panel}

/-! ## The finite menu -/

lemma partition (hK : IsCompact K) (R : K → Panel → Prop)
    (hr : ∀ (z : K), ∀ᶠ w in 𝓝[K] (z : Panel), R z w) :
    ∃ (s : Finset K) (σ : s → Panel → ℝ), (∀ z ∈ K, ∑ i, σ i z ^ 2 = 1) ∧
      ∀ i, (∀ z, 0 ≤ σ i z) ∧ (∃ L, LipschitzOnWith L (σ i) K) ∧
        ∀ z ∈ K, σ i z ≠ 0 → R i z := by
  have rad (z : K) : ∃ r > 0, Metric.ball (z : Panel) r ∩ K ⊆ {w | R z w} :=
    Metric.mem_nhdsWithin_iff.mp (hr z)
  choose r pos inc using rad
  let U (z : K) := Metric.ball (z : Panel) (r z)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U (fun _ => Metric.isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (pos _)⟩)
  let b (i : s) : ContDiffBump (i.val : Panel) :=
    ⟨r i / 2, r i, half_pos (pos _), half_lt_self (pos _)⟩
  have nz (i : s) (z) : b i z ≠ 0 ↔ z ∈ U i := by
    rw [← Function.mem_support, (b i).support_eq]
  let S (z : Panel) := ∑ i, (b i z)^2
  have p {z} (hz : z ∈ K) : 0 < S z := by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp (hs hz)
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨⟨i, hi⟩, Finset.mem_univ _, sq_pos_of_ne_zero ((nz _ _).mpr h)⟩
  refine ⟨s, fun i z => b i z / √(S z), ?_, fun i => ⟨
    fun _ => div_nonneg (b i).nonneg (Real.sqrt_nonneg _), ?_, ?_⟩⟩
  · intro z hz
    simp only [div_pow, Real.sq_sqrt (p hz).le, ← Finset.sum_div]
    exact div_self (p hz).ne'
  · apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
    intro z hz
    have c (j) : ContDiffAt ℝ 1 (b j) z := (b j).contDiff.contDiffAt
    have d : ContDiffAt ℝ 1 S z := by unfold S; fun_prop
    obtain ⟨L, t, h, q⟩ := ((c i).div (d.sqrt (p hz).ne')
      (Real.sqrt_pos.mpr (p hz)).ne').exists_lipschitzOnWith
    exact ⟨L, t, mem_nhdsWithin_of_mem_nhds h, q⟩
  · intro z hz h
    have q : b i z ≠ 0 := fun e => h (by simp [e])
    exact inc i ⟨(nz _ _).mp q, hz⟩

abbrev slot (f : Met) : Resp := (f, 0)

/-- Stationary solver; `op` returns normalized profiles (divide by fee). -/
structure Solver (m : ℕ) where
  center : Scene
  live : Live center
  css : CSS center
  fee : ℝ
  pos : 0 < fee
  op : ℕ → Op
  solve {k : ℕ} {f : Met} : 0 < k → f.Symm → Has k m f →
    (op k f).Allowed false lip ∧ Bd k m (op k f) (Mn k m f) ∧
      res center (fee • op k f) = slot f

def Safe (x y : Scene) (d δ : ℝ) :=
  ∀ (h : Frame) (t : ℝ), 0 ≤ t → Ball 10 h t → h.g.Symm →
    strip 0 0 (res y (d • h) - res x (d • h)) ≤ δ * t

/-- Solvers with Lipschitz square partition safe for the leakage budget δ. -/
structure Menu (m : ℕ) (K : Set Panel) (v : Panel → Scene) (δ : ℝ) where
  high : 20 ≤ m
  pos : 0 < δ
  compact : IsCompact K
  live (z) : z ∈ K → Live (v z)
  Idx : Type
  [fin : Fintype Idx]
  s : Idx → Solver m
  σ : Idx → Panel → ℝ
  mass (z) : z ∈ K → ∑ i, σ i z ^ 2 = 1
  nn (i z) : 0 ≤ σ i z
  lipschitz (i) : ∃ L, LipschitzOnWith L (σ i) K
  safe (i z) : z ∈ K → σ i z ≠ 0 → Safe (s i).center (v z) (s i).fee δ

attribute [instance] Menu.fin

variable {m k : ℕ} {v : Panel → Scene} {δ : ℝ}

lemma punc {f : F} (r : C 0 f) : Has 0 0 f := by simpa using r.punc (n := 0)

-- Normalize (take a limit from the right to also cover t=0).

lemma safe_of {x y : Scene} (hx : Live x) (hy : Live y) {d : ℝ} (hd : 0 < d)
    (leak : ∀ h : Frame, Ball 10 h d → h.g.Symm → strip 0 0 (res y h - res x h) ≤ δ) :
    Safe x y d δ := by
  intro h t ht b sym
  refine ge_of_tendsto (tendsto_const_nhds.mul
    (show Tendsto id (𝓝[>] t) (𝓝 t) from nhdsWithin_le_nhds)) ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  change t < a at ha
  have pa := ht.trans_lt ha
  let w := (d/a) • h
  have r : Ball 10 w d := by
    refine ⟨b.reg.smul _, fun i => (b.reg.punc.strip_smul _ i).trans ?_⟩
    rw [abs_of_pos (div_pos hd pa)]
    calc
      _ ≤ d/a * (weight i * a) := by
        apply mul_le_mul_of_nonneg_left _ (div_pos hd pa).le
        exact (b.bound i).trans (mul_le_mul_of_nonneg_left ha.le (wp _).le)
      _ = weight i * d := by field_simp
  have q : Test w := ⟨r.reg.lower (by decide), sym.smul _⟩
  have e : d • h = a • w := by rw [smul_smul, mul_div_cancel₀ d pa.ne']
  rw [e, hy.smul q, hx.smul q, ← smul_sub]
  refine ((punc ((hy.c q).sub (hx.c q))).strip_smul _ _).trans ?_
  rw [abs_of_pos pa, mul_comm]
  exact mul_le_mul_of_nonneg_right (leak w r q.symm) pa.le

lemma safe_near {x : Scene} (hx : Live x) {y : ℋ Scene} (hy : Freeze 5 y x)
    (ht : Ev (Live y)) {d : ℝ} (hd : 0 < d) (hp : 0 < δ) :
    Ev (Safe x y d δ) := by
  have l := leakage hx hy (ht.mono fun a => a.temporal) le_rfl d hp
  evt [ht, l]
  exact safe_of hx ht hd l

lemma solver {u : Frame} (hx : Live (scene u)) (hc : CSS u) (h : Solve.Fuel m u) :
    ∃ S : Solver m, S.center = scene u := by
  obtain ⟨c, h⟩ := h
  choose! r solve using h
  let d := max c 1
  have hd : 0 < d := by unfold d; positivity
  refine ⟨⟨_, hx, hc.prod hc.fst.fst, d, hd, fun k => d⁻¹ • r k, ?_⟩, rfl⟩
  intro k f hk sym hf
  obtain ⟨a, e, b⟩ := solve k hk _ sym hf
  rw [LinearMap.smul_apply, smul_inv_smul₀ hd.ne']
  refine ⟨a.smul _, (b.smul _).mono ?_, e⟩
  rw [abs_inv, abs_of_pos hd, inv_mul_le_iff₀ hd]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (Gear.norm_nonneg ..)

lemma menu {p : ℕ} (hp : 10000 ≤ p) {u : Panel → Frame} (hK : IsCompact K)
    (hu : ∀ z ∈ K, Usable p (u z)) (hc : Gear.ContinuousOn 1 (10*p+50000) u K) (hd : 0 < δ) :
    Nonempty (Menu (p+4000) K (scene ∘ u) δ) := by
  have live (z) (hz : z ∈ K) : Live (scene (u z)) :=
    ⟨scene_reg ((hu z hz).reg.lower (by unfold Solve.fee; norm_cast; omega)),
      (hu z hz).temporal, (hu z hz).temporal⟩
  have has (z) (hz : z ∈ K) : Has 1 (10*p+50000) (u z) :=
    ((hu z hz).reg.has (hu z hz).css.periodic).lower (by unfold Solve.fee; norm_cast; omega)
  choose S eqn using fun z : K => solver (live _ z.property)
    (hu _ z.property).css ((hu _ z.property).fuel p hp le_rfl)
  let R (z : K) (w : Panel) := Safe (S z).center (scene (u w)) (S z).fee δ
  suffices neigh : ∀ z : K, ∀ᶠ w in 𝓝[K] (z : Panel), R z w by
    obtain ⟨s, σ, mass, info⟩ := partition hK R neigh
    exact ⟨⟨by omega, hd, hK, live, s, fun i => S i, σ, mass, fun i => (info i).1,
      fun i => (info i).2.1, fun i => (info i).2.2⟩⟩
  -- Verify safe on a neighborhood by leakage and continuity of the family.
  intro z
  apply eventually_of_follows
  intro w hw
  have mem := hw.ev self_mem_nhdsWithin
  have r := mem.mono fun h => has w h
  have c : StripLim (10*p+50000) (u w) (u z) := by
    intro i
    refine squeeze_zero' (Eventually.of_forall fun _ => strip_nonneg ..)
      (r.mono fun a => (a.sub (has _ z.property)).bd.strip_le (by decide) i)
      ((hc _ z.property).comp hw)
  have f := c.freeze (m := 5) r (has _ z.property) (by norm_cast; omega)
  unfold R
  rw [eqn z]
  exact safe_near (live _ z.property) (f.prod f.metric) (mem.mono fun h => live _ h)
    (S z).pos hd

/-! ## Sandwich construction -/

abbrev highReg (m : ℕ) : ℝ := m + 5
abbrev lowReg (m : ℕ) : ℝ := ((m - 5 : ℕ) : ℝ)

lemma high_gap : 4 + (m : ℝ) < highReg m := by unfold highReg; linarith

namespace Menu

variable (P : Menu m K v δ)

def color (i : P.Idx) (y : ℤ → Panel) := P.σ i ∘ y

def piece (y : ℤ → Panel) (f : Met) (i : P.Idx) := tint (P.color i y) f

/-- Normalized profile `aᵢ`. -/
def part (k : ℕ) (y : ℤ → Panel) (f : Met) (i : P.Idx) :=
  (P.s i).op k (P.piece y f i)

def layer (i : P.Idx) (k : ℕ) (a b : ℤ → ℝ) : Op :=
  (P.s i).fee • (tint b).comp (((P.s i).op k).comp (tint a))

def branch (k : ℕ) (y : ℤ → Panel) (i : P.Idx) :=
  P.layer i k (P.color i y) (P.color i y)

/-- Glue exact solvers with matching masks before and after. -/
def glue (k : ℕ) (y : ℤ → Panel) : Op := ∑ i, P.branch k y i

lemma glue_eq (k : ℕ) (y : ℤ → Panel) (f : Met) :
    P.glue k y f = ∑ i, (P.s i).fee • tint (P.color i y) (P.part k y f i) := by
  rw [glue, LinearMap.sum_apply]
  rfl

variable {y : ℤ → Panel} {f : Met}

lemma pal (hy : Labels K k y) (i : P.Idx) : Palette k (P.color i y) 1 := by
  refine ⟨fun j => congrArg (P.σ i) (hy j).2, fun j => le_of_sq_le_sq ?_ (by norm_num)⟩
  rw [sq_abs, one_pow, ← P.mass _ (hy j).1]
  exact Finset.single_le_sum (f := fun i => P.σ i (y j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)

structure Input (P : Menu m K v δ) (k : ℕ) (y : ℤ → Panel) (f : Met) : Prop where
  pos : 0 < k
  labels : Labels K k y
  sym : f.Symm
  has : Has k (highReg m) f

variable {P}

lemma Input.piece (h : P.Input k y f) (i : P.Idx) :
    Has k m (P.piece y f i) :=
  tint_has high_gap (P.pal h.labels i).periodic h.has

lemma Input.part (h : P.Input k y f) (i : P.Idx) :
    (P.part k y f i).Allowed false lip ∧
    Bd k m (P.part k y f i) (Mn k m (P.piece y f i)) ∧
    res (P.s i).center ((P.s i).fee • P.part k y f i) = slot (P.piece y f i) :=
  (P.s i).solve h.pos (mask_symm h.sym _) (h.piece i)

lemma Input.allowed (h : P.Input k y f) : (P.glue k y f).Allowed false lip := by
  rw [glue_eq]
  exact Allowed.sum (fun i _ => (mask_allowed (h.part i).1 _).smul _)

variable (P)

lemma layer_bound (i : P.Idx) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k y f}, P.Input k y f →
      ∀ {a b s t}, Palette k a s → Palette k b t →
        Bd k (lowReg m) (P.layer i k a b f) (c * s * t * Mn k (highReg m) f) := by
  have high := P.high
  have gap : 4 + lowReg m < (m : ℝ) := by unfold lowReg; norm_cast; omega
  obtain ⟨r, hr, before⟩ := tint_bound Met (high_gap (m := m))
  obtain ⟨v, hv, after⟩ := tint_bound Frame gap
  refine ⟨(P.s i).fee * r * v, mul_pos (mul_pos (P.s i).pos hr) hv, ?_⟩
  intro k y f h a b s t x z
  have entry := before h.pos x h.has.bd
  have sol := ((P.s i).solve h.pos (mask_symm h.sym _) entry.has).2.1.mono entry.le
  refine ((after h.pos z sol).smul _).mono ?_
  rw [abs_of_pos (P.s i).pos]
  exact le_of_eq (by ring)

def Stable (g : ℕ → (ℤ → Panel) → Op) (c : ℝ) :=
  ∀ {k y f}, P.Input k y f →
    Bd k (lowReg m) (g k y f) (c * Mn k (highReg m) f) ∧
    ∀ {w}, Labels K k w → ∀ {d}, (∀ i, dist (y i) (w i) ≤ d) →
      Bd k (lowReg m) (g k y f - g k w f) (c * d * Mn k (highReg m) f)

lemma stable_branch (i : P.Idx) :
    ∃ c : ℝ, 0 < c ∧ P.Stable (fun k y => P.branch k y i) c := by
  obtain ⟨b, hb, bd⟩ := P.layer_bound i
  obtain ⟨L, hL⟩ := P.lipschitz i
  refine ⟨max b (2*b*L), lt_of_lt_of_le hb (le_max_left ..), ?_⟩
  intro k y f h
  have nn : 0 ≤ Mn k (highReg m) f := Gear.norm_nonneg ..
  have py := P.pal h.labels i
  constructor
  · refine (bd h py py).mono (mul_le_mul_of_nonneg_right ?_ nn)
    rw [mul_one, mul_one]
    exact le_max_left ..
  intro w hw d hd
  have pw := P.pal hw i
  -- Lipschitz dependence: difference both masks in turn.
  have p : Palette k (P.color i y - P.color i w) (L*d) :=
    ⟨fun j => congrArg₂ (· - ·) (py.periodic j) (pw.periodic j), fun j =>
      (Real.dist_eq _ _).symm.trans_le
        ((hL.dist_le_mul _ (h.labels j).1 _ (hw j).1).trans
          (mul_le_mul_of_nonneg_left (hd j) L.coe_nonneg))⟩
  have e : P.branch k y i f - P.branch k w i f =
      P.layer i k (P.color i y - P.color i w) (P.color i y) f +
        P.layer i k (P.color i w) (P.color i y - P.color i w) f := by
    simp only [branch, layer, LinearMap.smul_apply, LinearMap.comp_apply,
      map_sub, LinearMap.sub_apply, smul_sub]
    abel
  rw [e]
  refine ((bd h p py).add (bd h pw p)).mono (le_trans ?_
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
      (dist_nonneg.trans (hd 0))) nn))
  exact le_of_eq (by ring)

lemma stable : ∃ c : ℝ, 0 < c ∧ P.Stable P.glue c := by
  choose b _ h using P.stable_branch
  refine ⟨max 1 (∑ i, b i), by positivity, ?_⟩
  intro k y f q
  have nn : 0 ≤ Mn k (highReg m) f := Gear.norm_nonneg ..
  constructor
  · rw [glue, LinearMap.sum_apply]
    refine (bd_sum fun i _ => (h i q).1).mono ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) nn
  intro w hw d hd
  simp only [glue, LinearMap.sum_apply, ← Finset.sum_sub_distrib]
  refine (bd_sum fun i _ => (h i q).2 hw hd).mono ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..)
    (dist_nonneg.trans (hd 0))) nn

variable {P}

lemma Input.glue (h : P.Input k y f) : Has k (lowReg m) (P.glue k y f) :=
  let ⟨_, _, q⟩ := P.stable
  (q h).1.has

lemma Input.test_part (h : P.Input k y f) (i : P.Idx) : Test (P.part k y f i) := by
  have high := P.high
  exact ⟨(h.part i).2.1.has.c (n := 5) (by norm_cast; omega), (h.part i).1.1.1⟩

lemma Input.test (h : P.Input k y f) : Test (P.glue k y f) := by
  have high := P.high
  exact ⟨h.glue.c (n := 5) (by unfold lowReg; norm_cast; omega), h.allowed.1.1⟩

variable (P)

def error (x : Scene) (k : ℕ) (y : ℤ → Panel) (f : Met) :=
  res x (P.glue k y f) - slot f

variable {P} {x : Scene}

lemma Input.error (h : P.Input k y f) (hx : Live x) (px : Periodic k x) :
    Has k 0 (P.error x k y f) :=
  (res_has hx h.test px h.glue.periodic).sub
    ((h.has.lower (by unfold highReg; positivity)).prod has_zero)

lemma probe_res (hx : Live x) {g : Frame} (hg : Test g) (j : ℤ) (b : ℝ) :
    probe j b (res x g) = res (scale (2^j) x) (probe j b g) := by
  change b⁻¹ • scale _ _ = res _ (b⁻¹ • scale _ _)
  rw [← scale_smul _ _ g, res_scale (by positivity), hx.smul hg, scale_smul]

lemma probe_slot (f : Met) (j : ℤ) (b : ℝ) :
    probe j b (slot f) = slot (probe j b f) := by
  apply Prod.ext
  · rfl
  · exact map_zero (probe j b)

lemma freeze_slot {u : ℋ Met} {l : ℕ∞} (h : Freeze l u f) :
    Freeze l (slot u) (slot f) :=
  h.prod c_zero.freeze

lemma probe_symm {g : Frame} (h : Test g) (j : ℤ) (b : ℝ) :
    (probe j b g).g.Symm :=
  (h.symm.scale _).smul _

lemma Input.equation (h : P.Input k y f) (j : ℤ) (b : ℝ) (i : P.Idx) :
    res (P.s i).center ((P.s i).fee • probe j b (P.part k y f i)) =
      slot (probe j b (P.piece y f i)) := by
  rw [← probe_slot, ← (h.part i).2.2, probe_res (P.s i).live ((h.test_part i).smul _),
    map_smul, (P.s i).css _ (by positivity)]

end Menu

/-! ## The error of a frozen combination -/

lemma freeze_sum {l : ℕ∞} {s : Finset ι} {u : ℋ (ι → F)} {g : ι → F}
    (h : ∀ i, Freeze l (u i) (g i)) :
    Freeze l (∑ i ∈ s, u i) (∑ i ∈ s, g i) := by
  rw [← Finset.sum_fn]
  exact sum_induction₂ _ Freeze.add c_zero.freeze fun i _ => h i

lemma strip_sum (s : Finset ι) (u : ι → F) (h : ∀ i, Has 0 0 (u i)) :
    strip 0 0 (∑ i ∈ s, u i) ≤ ∑ i ∈ s, strip 0 0 (u i) := by
  exact (sum_induction₂ (fun f b => Has 0 0 f ∧ strip 0 0 f ≤ b)
    (fun a b => ⟨a.1.add b.1, (a.1.strip_add b.1 _).trans (add_le_add a.2 b.2)⟩)
    ⟨has_zero, by simp⟩ (fun i _ => ⟨h i, le_rfl⟩)).2

lemma smul_slot (c : ℝ) (f : Met) : c • slot f = slot (c • f) :=
  Prod.ext rfl (smul_zero _)

namespace Menu

variable (P : Menu m K v δ)

def combo (z : Panel) (g : P.Idx → Frame) :=
  ∑ i, (P.s i).fee • (P.σ i z • g i)

/-- Error estimate in limiting variables. -/
lemma frozen {z : Panel} (hz : z ∈ K)
    {f : Met} {g : P.Idx → Frame} {t : P.Idx → ℝ} (ht : ∀ i, 0 ≤ t i)
    (sum_sq : ∑ i, t i ^ 2 ≤ 1)
    (ball : ∀ i, Ball 10 (g i) (t i)) (sym : ∀ i, (g i).g.Symm)
    (eqn : ∀ i, res (P.s i).center ((P.s i).fee • g i) = slot (P.σ i z • f)) :
    strip 0 0 (res (v z) (P.combo z g) - slot f) ≤ δ := by
  have hx := P.live _ hz
  let a i := (P.s i).fee • g i
  have test (i) : Test (a i) :=
    Test.smul ⟨(ball i).reg.lower (by decide), sym i⟩ _
  let diff i := res (v z) (a i) - res (P.s i).center (a i)
  have expansion : res (v z) (P.combo z g) - slot f = ∑ i, P.σ i z • diff i := by
    have e : P.combo z g = ∑ i, P.σ i z • a i :=
      Finset.sum_congr rfl (fun i _ => smul_comm _ _ _)
    have e' (i) : res (P.s i).center (a i) = P.σ i z • slot f :=
      (eqn i).trans (smul_slot _ _).symm
    rw [e, hx.sum (fun i _ => (test i).smul _)]
    simp only [hx.smul (test _), diff, smul_sub, Finset.sum_sub_distrib, e', smul_smul,
      ← Finset.sum_smul, ← pow_two, P.mass _ hz, one_smul]
  have reg (i) : Has 0 0 (diff i) :=
    punc ((hx.c (test i)).sub ((P.s i).live.c (test i)))
  rw [expansion]
  refine (strip_sum _ _ (fun i => (reg i).smul _)).trans ?_
  calc
    _ ≤ ∑ i, δ * (P.σ i z * t i) := by
      refine Finset.sum_le_sum fun i _ => ((reg i).strip_smul _ _).trans ?_
      rw [abs_of_nonneg (P.nn _ _), mul_left_comm δ]
      by_cases h : P.σ i z = 0
      · simp [h]
      exact mul_le_mul_of_nonneg_left (P.safe _ _ hz h _ _ (ht i) (ball i) (sym i)) (P.nn _ _)
    _ ≤ δ := by
      rw [← Finset.mul_sum]
      apply mul_le_of_le_one_right P.pos.le
      refine le_of_sq_le_sq ((Finset.sum_mul_sq_le_sq_mul_sq ..).trans ?_) zero_le_one
      rwa [P.mass z hz, one_mul, one_pow]

/-! ## Envelope budget -/

def front (_ : Menu m K v δ) (f : Met) := env (highReg m) f

def back (k : ℕ) (y : ℤ → Panel) (f : Met) (i : P.Idx) :=
  env m (P.part k y f i)

/-- Joint envelope `b`. -/
def size (k : ℕ) (y : ℤ → Panel) (f : Met) (j : ℤ) :=
  √(P.front f j ^ 2 + ∑ i, P.back k y f i j ^ 2)

lemma size_nn (k : ℕ) (y : ℤ → Panel) (f : Met) (j : ℤ) :
    0 ≤ P.size k y f j :=
  Real.sqrt_nonneg _

lemma size_sq (k : ℕ) (y : ℤ → Panel) (f : Met) (j : ℤ) :
    P.size k y f j ^ 2 = P.front f j ^ 2 + ∑ i, P.back k y f i j ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma front_le (k : ℕ) (y : ℤ → Panel) (f : Met) (j : ℤ) :
    P.front f j ≤ P.size k y f j := by
  refine le_of_sq_le_sq ?_ (size_nn ..)
  rw [size_sq]
  exact le_add_of_nonneg_right (by positivity)

lemma back_sum (k : ℕ) (y : ℤ → Panel) (f : Met) (j : ℤ) :
    ∑ i, P.back k y f i j ^ 2 ≤ P.size k y f j ^ 2 := by
  rw [size_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

lemma back_le (k : ℕ) (y : ℤ → Panel) (f : Met) (i : P.Idx) (j : ℤ) :
    P.back k y f i j ≤ P.size k y f j := by
  refine le_of_sq_le_sq (le_trans ?_ (back_sum ..)) (size_nn ..)
  exact Finset.single_le_sum (f := fun i => P.back k y f i j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

def Split (y : ℤ → Panel) (f : Met) :=
  ∀ j, ∑ i, strip j m (P.piece y f i) ^ 2 ≤ 2 * P.front f j ^ 2

/-- Crucially, independent of menu. -/
def budget := √(1 + rate Frame ^ 2 * 2) * rate Met

lemma budget_pos : 0 < budget :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (rate_pos _)

variable {P} {y : ℤ → Panel} {f : Met}

lemma pay (h : P.Input k y f) (hs : P.Split y f) :
    periodNorm k (P.size k y f) ≤ budget * Mn k (highReg m) f := by
  let F := P.front f
  let B := P.back k y f
  have u : ∑ i, Mn k m (P.piece y f i) ^ 2 ≤ 2 * periodNorm k F ^ 2 := by
    calc
      _ ≤ ∑ i, periodNorm k (row m (P.piece y f i)) ^ 2 :=
        Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (Gear.norm_nonneg ..) (row_lo ..) _
      _ ≤ _ := by
        simp only [periodNorm_sq]
        rw [Finset.sum_comm, Finset.mul_sum]
        exact Finset.sum_le_sum fun _ _ => hs _
  apply le_of_sq_le_sq _ (mul_nonneg budget_pos.le (Gear.norm_nonneg ..))
  calc
    _ = periodNorm k F ^ 2 + ∑ i, periodNorm k (B i) ^ 2 := by
      simp only [periodNorm_sq, size_sq, Finset.sum_add_distrib]
      rw [Finset.sum_comm]
    _ ≤ periodNorm k F ^ 2 + rate Frame ^ 2 * ∑ i, Mn k m (P.piece y f i) ^ 2 := by
      apply add_le_add_right
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [← mul_pow]
      have b := (h.part i).2.1
      exact pow_le_pow_left₀ (periodNorm_nonneg ..)
        ((env_upper h.pos b.has).trans (mul_le_mul_of_nonneg_left b.le (rate_pos _).le)) _
    _ ≤ periodNorm k F ^ 2 + rate Frame ^ 2 * (2 * periodNorm k F ^ 2) := by gcongr
    _ ≤ _ := by
      unfold budget
      rw [mul_assoc (√_), mul_pow (√_), Real.sq_sqrt (by positivity),
        ← mul_assoc, ← one_add_mul]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (periodNorm_nonneg ..) (env_upper h.pos h.has) _) (by positivity)

end Menu

/-! ## Stationary limits on one strip -/

/-- Looking around any strip, we freeze to stationary data. -/
structure Ride (P : Menu m K v δ) (k : ℋ ℕ) (y : ℋ (ℤ → Panel)) (x : ℋ Scene) : Prop where
  labels : Ev (Labels K k y)
  temporal : Ev (Temporal x)
  periodic : Ev (Periodic k x)
  slow (j : ℋ ℤ) : Cv (y (j + 1) - y j) 0
  freeze (j : ℋ ℤ) (z) : z ∈ K → Cv (y j) z → Freeze 5 (scale (2^j) x) (v z)

namespace Ride

variable {P : Menu m K v δ} {k : ℋ ℕ} {y : ℋ (ℤ → Panel)} {x : ℋ Scene}
  {j : ℋ ℤ} {z : Panel}

lemma mem (r : Ride P k y x) (j : ℋ ℤ) : Ev (y j ∈ K) :=
  r.labels.mono fun h => (h j).1

lemma pick (r : Ride P k y x) (j : ℋ ℤ) : ∃ z ∈ K, Cv (y j) z :=
  exists_cv_mem P.compact (r.mem j)

lemma live (r : Ride P k y x) : Ev (Live x) := by
  obtain ⟨z, hz, c⟩ := r.pick 0
  have q := (r.freeze 0 z hz c).reg
  simp only [zpow_zero, scale_one] at q
  evt [q, r.temporal] with a b
  exact ⟨a, b⟩

lemma tinted [Masks F] (r : Ride P k y x) (hz : z ∈ K) (c : Cv (y j) z)
    {b : ℋ ℝ} {l : ℕ∞} {u : ℋ F} {g : F} (hu : Ev (Rep u))
    (hc : Freeze l (probe j b u) g) (i : P.Idx) :
    Freeze l (probe j b (tint (P.color i y) u)) (P.σ i z • g) := by
  rw [← tint_const]
  apply probe_tint_freeze hu hc
  obtain ⟨_, lip⟩ := P.lipschitz i
  exact fun d => (lip.continuousOn z hz).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨StripMix.cv_shift r.slow c d, r.mem (d+j)⟩)

/-- First use of probing: square bound for localized inputs in terms of
the envelope of the full desired response. No cost from the number of pieces. -/
lemma split (r : Ride P k y x) {f : ℋ Met} (h : Ev (P.Input k y f)) (hne : Ev (f ≠ 0)) :
    Ev (P.Split y f) := by
  apply Ev.forall_iff.mpr
  intro j
  obtain ⟨z, hz, c⟩ := r.pick j
  let b : ℋ ℝ := P.front f j
  have pos : Ev (0 < b) := by
    evt [h, hne]
    exact env_pos h.pos h.has hne _
  have hk := h.mono fun a => a.pos
  have hf := h.mono fun a => a.has
  have cv : Cv (env (highReg m) f j / b) 1 :=
    cv_const.congr_ev (pos.mono fun p => (div_self p.ne').symm)
  obtain ⟨g, q, ball⟩ := probe_capture hk high_gap hf pos cv
  have lim (i) : Freeze m (probe j b (P.piece y f i)) (P.σ i z • g) :=
    r.tinted hz c (hf.mono fun a => a.rep) q i
  have cv_sum := tendsto_finsetSum Finset.univ
    (fun i _ => ((lim i).strip_cv le_rfl 0).pow 2)
  have bound : ∑ i, strip 0 m (P.σ i z • g) ^ 2 < 2 := by
    apply lt_of_le_of_lt _ (show (1 : ℝ) < 2 by norm_num)
    rw [← P.mass z hz]
    refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (strip_nonneg ..)
      ((ball.reg.punc.strip_smul _ 0).trans ?_) _
    rw [abs_of_nonneg (P.nn i z)]
    exact mul_le_of_le_one_right (P.nn i z) (by simpa [weight] using ball.bound 0)
  evt [h, pos, cv_sum.eventually (ge_mem_nhds bound)] with h pos s
  have t : ∀ i, strip 0 m (probe j b (P.piece y f i)) = _ :=
    fun i => probe_zero (h.piece i) _ pos
  rw [← div_le_iff₀ (sq_pos_of_pos pos)]
  simpa only [t, div_pow, ← Finset.sum_div] using s

lemma temporal_scale {x : Scene} (h : Temporal x) (j : ℤ) : Temporal (scale (2^j) x) :=
  ⟨fun _ ne => h.1 _ (smul_ne_zero (by positivity) ne),
    fun _ ne => h.2 _ (smul_ne_zero (by positivity) ne)⟩

open Menu

variable {f : ℋ Met}

/-- The limiting error after normalizing by a common envelope. -/
lemma limit (r : Ride P k y x) (h : Ev (P.Input k y f))
    {b : ℋ ℝ} {f₀ : Met} {g : P.Idx → Frame} {t : P.Idx → ℝ}
    (hf : Freeze 5 (probe j b f) f₀)
    (hg : ∀ i, Freeze 5 (probe j b (P.part k y f i)) (g i))
    (ball : ∀ i, Ball 10 (g i) (t i)) (nn : ∀ i, 0 ≤ t i)
    (mass : ∑ i, t i ^ 2 ≤ 1) :
    ∃ d ≤ δ, Cv (strip 0 0 (probe j b (P.error x k y f))) d := by
  obtain ⟨z, hz, c⟩ := r.pick j
  have sym (i) := h.mono fun a => probe_symm (a.test_part i) j b
  -- Identify each solver's limiting response.
  have eqn (i) :
      res (P.s i).center ((P.s i).fee • g i) = slot (P.σ i z • f₀) := by
    have src : Freeze 5 (probe j b (P.piece y f i)) (P.σ i z • f₀) :=
      r.tinted hz c (h.mono fun a => a.has.rep) hf i
    have l := (P.s i).live
    have resp := l.freeze l.reg.freeze (Ev.all l.temporal)
      ((hg i).smul (cv_const (a := (P.s i).fee)))
      ((sym i).mono fun a => a.smul _)
    exact (resp.congr (h.mono fun a => a.equation j b i)).uniq
      ((freeze_slot src).lower (by decide))
  -- Reconstitute the glue.
  have fg : Freeze 5 (probe j b (P.glue k y f)) (P.combo z g) := by
    simp only [glue_eq, map_sum, map_smul]
    unfold combo
    refine freeze_sum (fun i => Freeze.smul ?_ cv_const)
    exact r.tinted hz c (h.mono fun a => (a.part i).2.1.has.rep) (hg i) i
  have resp := (P.live z hz).freeze (r.freeze j z hz c)
    (r.temporal.mono fun a => temporal_scale a j) fg (h.mono fun a => probe_symm a.test j b)
  have le := P.frozen hz nn mass ball (fun i => close_symm (hg i).metric (sym i)) eqn
  refine ⟨_, le, strip_cv ((resp.sub ((freeze_slot hf).lower (by decide))).congr ?_) 0⟩
  evt [h, r.live] with h live
  rw [error, map_sub, probe_res live h.test, probe_slot]

/-- Second use of probing: joint envelope to control off-center leakage. -/
lemma every_strip (r : Ride P k y x) (h : Ev (P.Input k y f)) (hne : Ev (f ≠ 0)) :
    Ev (∀ j, strip j 0 (P.error x k y f) ≤ 2 * δ * P.size k y f j) := by
  apply Ev.forall_iff.mpr
  intro j
  let b : ℋ ℝ := P.size k y f j
  have pos : Ev (0 < b) := by
    evt [h, hne]
    exact (env_pos h.pos h.has hne j).trans_le (P.front_le ..)
  have ratio (a : ℋ ℝ) (hs : Ev (0 ≤ a ∧ a ≤ b)) : ∃ t ∈ Icc (0 : ℝ) 1, Cv (a / b) t := by
    apply exists_cv_mem isCompact_Icc
    evt [pos, hs]
    exact ⟨div_nonneg hs.1 pos.le, (div_le_one pos).mpr hs.2⟩
  obtain ⟨_, _, cv⟩ := ratio (P.front f j)
    (Ev.all ⟨env_nn .., P.front_le ..⟩)
  have hk := h.mono fun a => a.pos
  obtain ⟨f₀, hf, -⟩ := probe_capture hk high_gap (h.mono fun a => a.has) pos cv
  choose t range c using fun i => ratio (P.back k y f i j)
    (Ev.all ⟨env_nn .., P.back_le ..⟩)
  have hm := P.high
  have gap : 4 + ((10 : ℕ) : ℝ) < (m : ℝ) := by norm_cast; omega
  choose g hg ball using fun i => probe_capture hk gap
    (h.mono fun a => (a.part i).2.1.has) pos (c i)
  -- Ratios of back envelopes to joint envelope limit to `t`, still in unit ball.
  have mass : ∑ i, t i ^ 2 ≤ 1 := by
    apply le_of_tendsto (tendsto_finsetSum Finset.univ (fun i _ => (c i).pow 2))
    evt [pos]
    simp only [div_pow, ← Finset.sum_div]
    exact (div_le_one (sq_pos_of_pos pos)).mpr (P.back_sum ..)
  obtain ⟨d, le, q⟩ := r.limit h (hf.lower (by norm_cast; omega))
    (fun i => (hg i).lower (by decide)) ball (fun i => (range i).1) mass
  have lt : d < 2 * δ := by linarith only [le, P.pos]
  evt [r.live, r.periodic, h, pos, q.eventually (ge_mem_nhds lt)] with l p h pos bound
  rw [← div_le_iff₀ pos, ← probe_zero (h.error l p) _ pos]
  exact bound

lemma bound (r : Ride P k y x) (h : Ev (P.Input k y f)) :
    Ev (Bd k 0 (P.error x k y f) (2 * δ * (budget * Mn k (highReg m) f))) := by
  have nn : 0 ≤ 2 * δ := mul_nonneg (by norm_num) P.pos.le
  by_cases z : Ev (f = 0)
  · evt [z, r.live] with z l
    rw [z, error, map_zero, l.zero, show slot 0 = 0 from rfl, sub_zero]
    exact bd_zero.mono (mul_nonneg nn (mul_nonneg budget_pos.le (Gear.norm_nonneg ..)))
  have ne := Ev.not_iff.mpr z
  evt [h, r.live, r.periodic, r.split h ne, r.every_strip h ne] with h l p s e
  refine ⟨h.error l p, (row_lo ..).trans ?_⟩
  refine (DSS.periodNorm_mono k (fun _ => strip_nonneg ..) e).trans ?_
  rw [DSS.periodNorm_mul, abs_of_nonneg nn]
  exact mul_le_mul_of_nonneg_left (pay h s) nn

end Ride

/-! ## Compose with low-frequency projection -/

open Menu

variable (A : Atom.Choir) (d : ℝ)

def src (k : ℕ) : Met →ₗ[ℝ] Met := d • A.proj k

lemma source (m : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {k}, 0 < k → ∀ f, Has k 0 f →
      (src A d k f).Symm ∧ Bd k (highReg m) (src A d k f) (c * Mn k 0 f) := by
  obtain ⟨b, _, h⟩ := A.proj_bound 0 (highReg m)
  refine ⟨max 1 (|d| * b), by positivity, fun hk f hf =>
    ⟨(A.test_proj hk f 0).1.smul _, ((h hk hf).smul d).mono ?_⟩⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Gear.norm_nonneg ..)

theorem loop {ε : ℝ} (hε : 0 < ε) {p n : ℕ} (hp : 10000 ≤ p) (hn : n ≤ p+3500)
    {u : Panel → Frame} (hK : IsCompact K)
    (hu : ∀ z ∈ K, Usable p (u z)) (hc : Gear.ContinuousOn 1 (10*p+50000) u K) :
    ∃ H, ∃ C > 0, Loop A d ε n K u H C := by
  let m := p+4000
  have low : (n : ℝ) ≤ lowReg m := by unfold lowReg m; norm_cast; omega
  obtain ⟨c, pos, hs⟩ := source A d m
  have bp := budget_pos
  let δ := ε / (2 * budget * c)
  have dp : 0 < δ := by unfold δ; positivity
  obtain ⟨P⟩ := menu hp hK hu hc dp
  -- Now allowed to pay menu-dependent costs for the lift itself.
  obtain ⟨b, pb, h⟩ := P.stable
  have entry {k : ℕ} (hk : 0 < k) {y} (hy : Labels K k y) {f} (hf : Has k 0 f) :
      P.Input k y (src A d k f) :=
    ⟨hk, hy, (hs hk f hf).1, (hs hk f hf).2.has⟩
  refine ⟨fun k y => (P.glue k y).comp (src A d k), b*c, mul_pos pb pos, ?_, ?_, ?_⟩
  · intro k hk y hy f hf
    have q := entry hk hy hf
    refine ⟨q.allowed, ((h q).1.lower low).mono ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs hk f hf).2.le pb.le
  · intro k hk y hy w hw r hr f hf
    refine (((h (entry hk hy hf)).2 hw hr).lower low).mono ?_
    rw [mul_right_comm b c, mul_assoc (b*r)]
    exact mul_le_mul_of_nonneg_left (hs hk f hf).2.le
      (mul_nonneg pb.le (dist_nonneg.trans (hr 0)))
  · intro k x g y hk ht per labels slow freeze
    have ride : Ride P k y (x, g) := ⟨labels, ht, per, slow, freeze⟩
    unfold Cert
    refine Ev.forall_iff.mpr (fun f => Ev.imp_iff.mpr (fun hf => ?_))
    have q : Ev (P.Input k y (src A d k f)) := by
      evt [hk, labels, hf]
      exact entry hk labels hf
    evt [hk, hf, ride.bound q] with hk hf bd
    refine bd.mono (le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hs hk f hf).2.le bp.le) (by positivity)) ?_)
    unfold δ
    exact le_of_eq (by field_simp)

end Lap

end Lifts
end

-- end internal

public section

namespace Solve.Lift

variable (A : Atom.Choir) (D : ℝ) {ε : ℝ} {n : ℕ}

/-- Near a stationary seed, period-uniform. -/
theorem stationary (hε : 0 < ε) {u : Frame} (hn : 20 ≤ n) (hu : Seed n u) :
    ∃ H, ∃ C > 0, Stationary A D ε n u H C := /-impl-/
  Lifts.stationary A D hε hn hu

/-- Near a fixed-period background. -/
theorem fixed (hε : 0 < ε) {vac : Bool} {e : ℝ} {k : ℕ} {u : Frame} {bg : Met}
    (hk : 0 < k) (n : ℕ) (h : DensePeriodic vac e k u bg) :
    ∃ H, ∃ C > 0, Local A D ε vac e k n u bg H C := /-impl-/
  Lifts.fixed (x := (u, bg)) A D hε hk n h

/-- Slow cycles through usable profiles. -/
theorem loop (hε : 0 < ε) {p : ℕ} (hp : 10000 ≤ p) (hn : n ≤ p+3500)
    {K : Set Panel} {u : Panel → Frame} (hK : IsCompact K)
    (hu : ∀ z ∈ K, Usable p (u z)) (hc : Gear.ContinuousOn 1 (10*p+50000) u K) :
    ∃ H, ∃ C > 0, Loop A D ε n K u H C := /-impl-/
  Lifts.Lap.loop A D hε hp hn hK hu hc

end Solve.Lift

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
