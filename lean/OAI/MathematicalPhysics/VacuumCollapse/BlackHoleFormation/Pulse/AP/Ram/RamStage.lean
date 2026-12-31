module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Pt
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Margin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Clearance
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Problem
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveResidual
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveNormal
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveLawCalc
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep.PrepAxis
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSubsidiary

/-!
# Setup for AP ramification

A compact stability principle for AP. We work on the original AP
coordinate box, assumed to have scri at the bottom, and spacelike top.
The angular scale is fixed to 1 and the prescribed lapse `l` is fixed as well.

Perturbations are indexed by `ℕ`. We only require convergence near the
corner after pulling back by a power in the depth. Thus the
inputs accommodate vertex-chopping of old data. The convergence
order required is *independent* of that power.

The problems may depend on an auxiliary finite-dimensional parameter
running through a neighborhood of a fixed compact set, with high-order
joint convergence in the parameter and spacetime. For the application
only the scri datum (away from the corner) varies with the parameter.

The stability theorem is `stability`. Here we give its
setting, and prepare:

* the extra ramification and associated weight;
* a uniqueness lemma `Ingress.unique`;
* reduction to stage data (including a choice of margins and power);
* a cutoff tool.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram

set_option autoImplicit false
noncomputable section

open SmoothBranching SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped _root_.ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

/-! ## Statement data -/

@[expose] public section

/-- Joint regularity through `U`. -/
abbrev Joint {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (n : ℕ)
    (s : Y → Pt → State) (U : Set Y) (D : Set Pt) : Prop :=
  ∀ p ∈ U ×ˢ D, ContDiffAt ℝ n (Function.uncurry s) p

/-- A little corner rectangle. -/
def stub (B : Box) (δ : ℝ) : Box :=
  ⟨B.lo, B.lo + δ, 0, fun _ => δ⟩

/-- Input data. -/
structure Deck (Y : Type) where
  left : Pt → ℂ
  bot : Y → Pt → State
  corner : Pt → State

def Deck.problem {Y : Type} (D : Deck Y) (l : Pt → ℝ) (y : Y) : Problem :=
  ⟨1, l, D.left, D.bot y⟩

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Regularity on the input faces, constraints on scri, and common germ of solution
at the corner. For simplicity we always ask for margins. -/
structure Sound (n : ℕ) (U : Set Y) (B : Box) (δ : ℝ) (l : Pt → ℝ) (D : Deck Y) : Prop where
  left_spin : ∀ v w, Spin 2 (fun u => D.left ((v, w), u))
  left_cd : ∀ p ∈ (B.grow δ).axis, ContDiffAt ℝ n D.left p
  equiv : ∀ y ∈ U, IsEquiv (D.bot y)
  cd : Joint n D.bot U (B.grow δ).base
  scri : ∀ y ∈ U, ∀ p ∈ (B.grow δ).base, ScriAt 1 l (D.bot y) p
  corner : ∀ y ∈ U, (D.problem l y).Solves n (stub B δ) D.corner

/-- Reference solution (with margin) and perturbations. -/
structure Scene (n : ℕ) (K U : Set Y) (B : Box) (δ : ℝ) (l : Pt → ℝ)
    (R : Deck Y) (D : ℕ → Deck Y) (s : Y → Pt → State) : Prop where
  compact : IsCompact K
  opened : IsOpen U
  subset : K ⊆ U
  good : B.Good
  null : B.bot = 0
  pos : 0 < δ
  inv : IsInv l
  lapse : ∀ p ∈ (B.grow δ).set, ContDiffAt ℝ n l p ∧ fderiv ℝ l p dw = 0
  ref : Sound n U B δ l R
  cd : Joint n s U (B.grow δ).set
  sol : ∀ y ∈ U, (R.problem l y).Solves n (B.grow δ) (s y)
  clear : ∀ y ∈ K, Clear l (s y) B
  perturb : ∀ᶠ i in atTop, Sound n U B δ l (D i)
  left : StrongNear n atTop (fun i => (D i).left) R.left {p ∈ B.axis | 0 < p.w}
  bottom : StrongNear n atTop (fun i => Function.uncurry (D i).bot)
    (Function.uncurry R.bot) (K ×ˢ B.base)
  corner : ∃ m : ℕ, 0 < m ∧
    StrongNear n atTop (fun i => (D i).corner ∘ Pt.power m)
      (R.corner ∘ Pt.power m) B.corner

/-- Solutions on the box with margins and convergence.
Convergence at scri is stated away from the corner. -/
structure Progress (k : ℕ) (K : Set Y) (B : Box) (l : Pt → ℝ) (D : ℕ → Deck Y)
    (s : Y → Pt → State) (u : ℕ → Y → Pt → State) : Prop where
  solves : ∃ δ > 0, ∀ᶠ z in atTop ×ˢ 𝓝ˢ K,
    (∀ p ∈ (B.grow δ).set, ContDiffAt ℝ k (Function.uncurry (u z.1)) (z.2, p)) ∧
    ((D z.1).problem l z.2).Solves k (B.grow δ) (u z.1 z.2) ∧
    ∀ ε ∈ Icc 0 δ, Clear l (u z.1 z.2) (B.grow ε)
  tends : StrongNear k atTop (fun i => Function.uncurry (u i)) (Function.uncurry s)
    (K ×ˢ {p ∈ B.set | 0 < p.w})
  power : ∃ m : ℕ, 0 < m ∧ Even m ∧
    ∀ p ∈ K ×ˢ {p : Pt | p.power m ∈ B.set ∧ B.lo < p.v},
    TendsCAt k atTop (fun i q => u i q.1 (q.2.power m))
      (fun q => s q.1 (q.2.power m)) p

end

/-!
## The depth change and its weight

We use the odd power x ↦ w = x^(2N+1), so its derivative is a square.
The even extension obtained by taking absolute value first is also
very regular, though the differentiability index is now finite.
-/

@[expose] public section

def degree (N : ℕ) := 2 * N + 1
def denom (N : ℕ) : ℝ := degree N

variable (N : ℕ) {x : ℝ} {n : ℕ∞ω}

lemma degree_pos : 0 < degree N := Nat.succ_pos _
private lemma denom_pos : 0 < denom N := Nat.cast_pos.mpr (degree_pos N)
lemma odd_degree : Odd (degree N) := ⟨N, rfl⟩

/-- Signed square root of the derivative. -/
def weight (x : ℝ) : ℝ := Real.sqrt (denom N) * x ^ N

lemma weight_ne (h : x ≠ 0) : weight N x ≠ 0 :=
  mul_ne_zero (Real.sqrt_pos_of_pos (denom_pos N)).ne' (pow_ne_zero _ h)

private lemma weight_sq (x) : weight N x ^ 2 = denom N * x ^ (2 * N) := by
  rw [weight, mul_pow, Real.sq_sqrt (denom_pos N).le, mul_comm 2 N, pow_mul]

lemma cd_weight : ContDiff ℝ n (weight N) := contDiff_const.mul (contDiff_id.pow _)

lemma hasDerivAt_weight (x : ℝ) :
    HasDerivAt (weight N) (deriv (weight N) x) x :=
  ((cd_weight N (n := 1)).differentiable one_ne_zero x).hasDerivAt

lemma euler_weight (x : ℝ) :
    x * deriv (weight N) x = N * weight N x := by
  unfold weight
  rw [((hasDerivAt_pow N x).const_mul _).deriv]
  cases N with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    ring

/-- Ramified depth x ↦ w. -/
def depth : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective _ (odd_degree N).strictMono_pow (by
    have h (x : ℝ) (hx : 0 ≤ x) : ∃ y, y ^ degree N = x :=
      ⟨_, Real.rpow_inv_natCast_pow hx (degree_pos N).ne'⟩
    intro x
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · obtain ⟨y, hy⟩ := h (-x) (neg_nonneg.mpr hx)
      exact ⟨-y, ((odd_degree N).neg_pow _).trans (by rw [hy, neg_neg])⟩)

lemma depth_eq (x) : depth N x = x ^ degree N := rfl

@[simp] lemma depth_zero : depth N 0 = 0 :=
  zero_pow (degree_pos N).ne'

@[simp] lemma root_zero : (depth N).symm 0 = 0 := by
  simpa only [depth_zero] using (depth N).symm_apply_apply 0

lemma root_ne (hx : x ≠ 0) : (depth N).symm x ≠ 0 :=
  fun h => hx ((depth N).symm.injective (h.trans (root_zero N).symm))

lemma depth_factor (x) : depth N x = (x / denom N) * weight N x ^ 2 := by
  rw [depth_eq, degree, pow_succ, weight_sq, ← mul_assoc, div_mul_cancel₀ _ (denom_pos N).ne',
    mul_comm]

lemma cd_depth : ContDiff ℝ n (depth N) := contDiff_id.pow _

lemma hasDerivAt_depth (x) : HasDerivAt (depth N) (weight N x ^ 2) x := by
  rw [weight_sq]; exact hasDerivAt_pow (degree N) x

private lemma cd_root (hx : x ≠ 0) : ContDiffAt ℝ n (depth N).symm x :=
  (depth N).toHomeomorph.toOpenPartialHomeomorph.contDiffAt_symm_deriv
    (pow_ne_zero 2 (weight_ne N (root_ne N hx))) (mem_univ _)
    (hasDerivAt_depth _ _) (cd_depth N).contDiffAt

def ram (p : Pt) : Pt := ((p.v, depth N p.w), p.u)
def back (p : Pt) : Pt := ((p.v, (depth N).symm p.w), p.u)
def fold (p : Pt) : Pt := ((p.v, depth N |p.w|), p.u)

variable {p : Pt}

@[simp] lemma ram_w : (ram N p).w = depth N p.w := rfl

@[simp] lemma back_w : (back N p).w = (depth N).symm p.w := rfl

@[simp] lemma ram_back : ram N (back N p) = p :=
  Prod.ext (Prod.ext rfl ((depth N).apply_symm_apply _)) rfl

@[simp] lemma back_ram : back N (ram N p) = p :=
  Prod.ext (Prod.ext rfl ((depth N).symm_apply_apply _)) rfl

lemma ram_fixed (h : p.w = 0) : ram N p = p :=
  Prod.ext (Prod.ext rfl (show depth N p.w = p.w by simp [h])) rfl

lemma fold_eq_ram (h : 0 ≤ p.w) : fold N p = ram N p := by
  rw [fold, ram, abs_of_nonneg h]

lemma fold_fixed (h : p.w = 0) : fold N p = p :=
  (fold_eq_ram _ h.ge).trans (ram_fixed _ h)

lemma cd_ram : ContDiff ℝ n (ram N) :=
  (contDiff_fst.fst.prodMk ((cd_depth N).comp contDiff_fst.snd)).prodMk contDiff_snd

lemma cd_back (hx : p.w ≠ 0) : ContDiffAt ℝ n (back N) p :=
  (contDiffAt_fst.fst.prodMk ((cd_root N hx).comp _ contDiffAt_fst.snd)).prodMk contDiffAt_snd

/-- The folded map factors through a power m at any finite order k
when N is large enough. -/
private lemma bridge {k m : ℕ} (hm : 0 < m) (hN : k * m ≤ N) :
    ∃ b : Pt → Pt, ContDiff ℝ k b ∧ (∀ p : Pt, p.w = 0 → b p = p) ∧
      ∀ p, (b p).power m = fold N p := by
  let r := denom N / (2 * m)
  have hd : 0 < (2 : ℝ) * m := mul_pos zero_lt_two (Nat.cast_pos.mpr hm)
  have hr : (k : ℝ) ≤ r := by
    apply (le_div_iff₀ hd).mpr
    rw [mul_left_comm]
    have h : 2 * (k * m) ≤ degree N := by unfold degree; omega
    unfold denom; exact_mod_cast h
  refine ⟨fun p => ((p.v, (p.w ^ 2) ^ r), p.u),
    (contDiff_fst.fst.prodMk ((Real.contDiff_rpow_const_of_le hr).comp
      (contDiff_fst.snd.pow 2))).prodMk contDiff_snd, ?_, ?_⟩
  · intro p hp
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change (p.w ^ 2) ^ r = p.w
    rw [hp, sq, zero_mul, Real.zero_rpow (div_pos (denom_pos N) hd).ne']
  · intro p
    refine Prod.ext (Prod.ext rfl ?_) rfl
    have he : (2 * r) * m = (degree N : ℝ) := by
      rw [mul_comm 2, mul_assoc]; exact div_mul_cancel₀ _ hd.ne'
    change ((p.w ^ 2) ^ r) ^ m = |p.w| ^ degree N
    rw [← Real.rpow_natCast _ (degree N), ← he, Real.rpow_mul (abs_nonneg _),
      Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs, Real.rpow_natCast]

lemma cd_fold {k : ℕ} (hk : k ≤ N) : ContDiff ℝ k (fold N) := by
  obtain ⟨b, cd, _, eq⟩ := bridge N (k := k) (m := 1) Nat.one_pos (by rwa [mul_one])
  have h : fold N = b := by funext p; rw [← eq, Pt.power, pow_one]
  exact h.symm ▸ cd

end

/-!
## Agreement near a compact incoming face

This uniqueness result is logically independent of
ramification. It is useful for sewing together spacetime
slabs (including a corner solution and a larger solution).
The inward depth to which we request agreement may depend
on the angle.

Near each spinor put a one-fence pyramid on the incoming faces.
There's no need to have the pyramid respect the spinor action:
all we want from it is the agreement on a neighborhood of that
part of the face, relative to the quadrant. Then use equivariance
to conclude.
-/

/-- Fixed-width slab at the axis. -/
@[expose] public def inlet (a : ℝ) (h : Q → ℝ) (δ : ℝ) : Set Pt :=
  {p | p.v ∈ Icc a (a + δ) ∧ p.w ∈ Icc 0 (h p.u + δ) ∧ p.u ≠ 0}

namespace Ingress
open scoped AP.Reg
variable {e : ℝ} {l : Pt → ℝ} {s t : Pt → State} {a r : ℝ} {h g : Q → ℝ}

def barrier (a : ℝ) (g : Q → ℝ) (m : ℝ) (p : Pt) : ℝ :=
  p.w - g p.u + m * (p.v - a)

lemma cd (hg : ContDiff ℝ 1 g) (m : ℝ) : ContDiff ℝ 1 (barrier a g m) :=
  (contDiff_fst.snd.sub (hg.comp contDiff_snd)).add
    (contDiff_const.mul (contDiff_fst.fst.sub contDiff_const))

abbrev Base (e : ℝ) (l : Pt → ℝ) (s : Pt → State) (p : Pt) : Prop :=
  ContDiffAt ℝ 2 l p ∧ ContDiffAt ℝ 2 s p ∧ FullAt e l s p

abbrev Data (e : ℝ) (l : Pt → ℝ) (s : Pt → State)
    (a : ℝ) (h : Q → ℝ) (r : ℝ) (t : Pt → State) : Prop :=
  ∀ p ∈ inlet a h r,
    ContDiffAt ℝ 2 t p ∧ FullAt e l t p ∧
    (p.v = a → (t p).ψ 4 = (s p).ψ 4) ∧
    (p.w = 0 → t p = s p)

lemma reduce {p} (b : Base e l s p) : ReducedAt e l s p :=
  b.2.2.reduced (b.2.1.differentiableAt (by decide))

lemma fd (hg : ContDiff ℝ 1 g) (m : ℝ) (p x : Pt) :
    fderiv ℝ (barrier a g m) p x = x.w - fderiv ℝ g p.u x.u + m * x.v := by
  have h := hasFDerivAt_id (𝕜 := ℝ) p
  exact DFunLike.congr_fun (h.fst.snd.sub
    (((hg.differentiable one_ne_zero p.u).hasFDerivAt).comp p h.snd)
    |>.add ((h.fst.fst.sub_const a).const_mul m)).fderiv x

lemma fd_dw (hg : ContDiff ℝ 1 g) (m : ℝ) (p : Pt) :
    fderiv ℝ (barrier a g m) p dw = 1 := by
  rw [fd hg]; change 1 - fderiv ℝ g p.u 0 + m * 0 = 1
  rw [map_zero, sub_zero, mul_zero, add_zero]

lemma shift (e m : ℝ) (f g : Fin 4 → ℝ) (p : Pt)
    (h : ∀ i, f i = g i + m * (leg p i).v) :
    covector e f = covector e g + (m : ℂ) • basis 0 := by
  unfold covector
  simp only [h, leg, quad_0, quad_1, quad_2, quad_3, dv, dw, Pt.v, Prod.fst_zero,
    mul_zero, mul_one, add_zero, Complex.ofReal_add]
  funext i; cases i using quadCases <;> simp [basis]

lemma causal {s : State} {w l m : ℝ} {ξ : Row} (hl : 0 < l)
    (hx : ξ 3 = 1)
    (bnd : (Complex.normSq (pair ξ (s.Z w)) - (pair ξ (s.Y w l)).re) * l ≤ m) :
    s.Causal w l 1 (ξ + (m : ℂ) • basis 0) := by
  have hw : (ξ + (m : ℂ) • basis 0) 3 = 1 := by simp [basis, hx]
  simp only [State.Causal, hw, Complex.one_re, one_mul, pair_add_left, pair_smul_left,
    pair_basis_left, State.Z_0, mul_zero, add_zero, State.Y_0, Complex.add_re]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re,
    ← div_eq_mul_inv]
  have h := sub_le_iff_le_add'.mp ((le_div_iff₀ hl).mpr bnd)
  exact ⟨zero_le_one, (Complex.normSq_nonneg _).trans h, h⟩

/-- The sloped boundary is outgoing for large m. Its covector
has constant depth coefficient 1; making its v coefficient large
thus puts it on the right side of the causal inequality. -/
lemma normal (a : ℝ) {C : Set Pt} (hC : IsCompact C)
    (b : ∀ p ∈ C, Base e l s p)
    (hg : ContDiff ℝ 1 g) :
    ∀ᶠ m in atTop, ∀ p ∈ C, fderiv ℝ (barrier a g m) p (-dw) < 0 ∧
      OutNormal e l s 1 p (barrier a g m) := by
  let ξ p := covector e (legD (barrier a g 0) p)
  let bound p :=
    (Complex.normSq (pair (ξ p) ((s p).Z p.w)) - (pair (ξ p) ((s p).Y p.w (l p))).re) * l p
  have cont : ContinuousOn bound C := by
    intro p hp
    obtain ⟨cl, cs, h⟩ := b p hp
    have cξ : ContDiffAt ℝ 0 ξ p := by
      apply ContDiffAt.comp (g := covector e)
      · unfold covector; ap_reg
      · exact cd_legD (cd hg 0).contDiffAt (by decide)
    apply ContinuousAt.continuousWithinAt
    unfold bound
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    ap_reg
    · decide
    · exact h.good.2.ne'
    · exact h.good
  obtain ⟨M, hM⟩ := (hC.image_of_continuousOn cont).bddAbove
  filter_upwards [eventually_ge_atTop M] with m hm p hp
  refine ⟨by rw [map_neg, fd_dw hg]; exact neg_one_lt_zero, ?_⟩
  rw [OutNormal, D_real_covector e ((cd hg m).differentiable one_ne_zero p)]
  have step : covector e (fun i => fderiv ℝ (barrier a g m) p (leg p i)) =
      ξ p + (m : ℂ) • basis 0 := by
    refine shift e m _ (legD (barrier a g 0) p) p fun i => ?_
    rw [legD, fd hg, fd hg, zero_mul, add_zero]
  rw [step]
  refine causal (b p hp).2.2.good.1 ?_ ((hM (mem_image_of_mem bound hp)).trans hm)
  change (fderiv ℝ (barrier a g 0) p dw : ℂ) = 1; rw [fd_dw hg, Complex.ofReal_one]

def pyramid (a : ℝ) (g : Q → ℝ) (m : ℝ) : Set Pt :=
  {p | a ≤ p.v ∧ 0 ≤ p.w ∧ barrier a g m p ≤ 0}

lemma region (hg : ContDiff ℝ 1 g) {m : ℝ}
    {C : Set Pt} (hC : IsCompact C) (nz : ∀ p ∈ C, p.u ≠ 0)
    (inside : pyramid a g m ⊆ C) :
    RingCompact (pyramid a g m) where
  nonzero p hp := nz _ (inside hp)
  compact _ _ _ := by
    have q : Continuous (fun p : Pt => qsq p.u) :=
      (Complex.continuous_normSq.comp continuous_snd.fst).add
        (Complex.continuous_normSq.comp continuous_snd.snd)
    have cl : IsClosed (pyramid a g m) :=
      (isClosed_le continuous_const continuous_fst.fst).inter
        ((isClosed_le continuous_const continuous_fst.snd).inter
          (isClosed_le (cd hg m).continuous continuous_const))
    exact (hC.of_isClosed_subset cl inside).inter_right (isClosed_Icc.preimage q)

lemma cone {C : Set Pt} (hC : IsCompact C)
    (sub : C ⊆ inlet a h r) (base : ∀ p ∈ inlet a h r, Base e l s p)
    (axis : ∀ t, Data e l s a h r t → ∀ p ∈ C, p.v = a → t p = s p)
    (hg : ContDiff ℝ 1 g) :
    ∀ᶠ m in atTop, pyramid a g m ⊆ C → ∀ t, Data e l s a h r t →
      EqOn t s (pyramid a g m) := by
  filter_upwards [normal a hC (fun p hp => base p (sub hp)) hg] with m hm inside t data
  have sb p hp := base p (sub (inside hp))
  have tb p hp := data p (sub (inside hp))
  refine EqOn.symm (Uniqueness.unique (e := e) (l := l)
    (region hg hC (fun _ hp => (sub hp).2.2) inside) one_ne_zero
    (fun p hp => (sb p hp).1.of_le (by decide))
    (fun p hp => (sb p hp).2.1.of_le (by decide))
    (fun p hp => (tb p hp).1.of_le (by decide))
    (fun p hp => reduce (sb p hp))
    (fun p hp => reduce ⟨(sb p hp).1, (tb p hp).1, (tb p hp).2.1⟩)
    ?_)
  intro p hp
  rcases hp.1.eq_or_lt with ha | ha
  · exact .inl (axis t data p (inside hp) ha.symm).symm
  rcases hp.2.1.eq_or_lt with hw | hw
  · exact .inl ((tb p hp).2.2.2 hw.symm).symm
  right
  refine ⟨[barrier a g m], -dw, ?_, ?_⟩
  · filter_upwards [continuousAt_fst.fst.eventually (lt_mem_nhds ha),
      continuousAt_fst.snd.eventually (lt_mem_nhds hw)] with p hv hw hb
        using ⟨hv.le, hw.le, hb _ (List.mem_singleton_self _)⟩
  · intro φ hf
    obtain rfl := List.mem_singleton.mp hf
    exact ⟨(cd hg m).differentiable one_ne_zero p, hp.2.2, fun _ => hm p (inside hp)⟩

lemma axis {Ω : Set Q} {d : ℝ}
    (sub : axisPart a 0 d Ω ⊆ inlet a h r)
    (base : ∀ p ∈ inlet a h r, Base e l s p)
    (o : IsOpen Ω) (hd : 0 < d) (data : Data e l s a h r t) :
    EqOn t s (axisPart a 0 d Ω) := by
  have sb p hp := base p (sub hp)
  have tb p hp := data p (sub hp)
  exact AP.Prep.Axis.unique_part (e := e) hd o (fun p hp => (sb p hp).1)
    (fun p hp => ⟨(tb p hp).1, (tb p hp).2.1.axisAt⟩)
    (fun p hp => ⟨(sb p hp).2.1, (sb p hp).2.2.axisAt⟩)
    (fun p hp => (tb p hp).2.2.1 hp.1)
    (fun u hu => (tb _ ⟨rfl, left_mem_Icc.mpr hd.le, hu⟩).2.2.2 rfl)

/-- Fit a pyramid under the depth bound, with slack above h
at the chosen spinor. Then for some positive margin the
slab stays in the pyramid locally. -/
lemma localize {u : Q} (hu : u ≠ 0) (cont : ContinuousAt h u)
    (pos : 0 ≤ h u) (hr : 0 < r)
    (base : ∀ p ∈ inlet a h r, Base e l s p) :
    ∀ᶠ z in 𝓝 (0 : ℝ) ×ˢ 𝓝 u,
      ∀ p ∈ inlet a h z.1, p.u = z.2 → ∀ t, Data e l s a h r t → t p = s p := by
  obtain ⟨d, hd, hdr⟩ := exists_between (lt_add_of_pos_right (h u) hr)
  obtain ⟨Ω, hΩ, o, mem⟩ := mem_nhds_iff.mp
    (((cont.add_const r).eventually (lt_mem_nhds hdr)).and (eventually_ne_nhds hu))
  have emb : (Icc a (a + r) ×ˢ Icc 0 d) ×ˢ Ω ⊆ inlet a h r := by
    intro p hp
    have hh : d < h p.2 + r ∧ p.2 ≠ 0 := hΩ hp.2
    exact ⟨hp.1.1, Icc_subset_Icc le_rfl hh.1.le hp.1.2, hh.2⟩
  have asub : axisPart a 0 d Ω ⊆ inlet a h r := fun p hp =>
    emb ⟨⟨⟨hp.1.ge, hp.1.le.trans (le_add_of_nonneg_right hr.le)⟩, hp.2.1⟩, hp.2.2⟩
  obtain ⟨f, supp, cp, cf, rg, here⟩ := exists_contDiff_tsupport_subset (n := 1) (o.mem_nhds mem)
  let C := (Icc a (a + r) ×ˢ Icc 0 d) ×ˢ tsupport f
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).prod cp
  let g := fun q => (d + 1) * f q - 1
  have cg : ContDiff ℝ 1 g := (contDiff_const.mul cf).sub contDiff_const
  obtain ⟨m, hm, hc⟩ :=
    ((eventually_gt_atTop (d / r)).and
      (cone hC (fun _ hp => emb ⟨hp.1, supp hp.2⟩) base
        (fun _ data p hp he => axis asub base o (pos.trans_lt hd) data
          ⟨he, hp.1.2, supp hp.2⟩) cg)).exists
  have mpos := (div_pos (pos.trans_lt hd) hr).trans hm
  have inside : pyramid a g m ⊆ C := by
    rintro p ⟨hv, hw, hb⟩
    have hm' := (div_lt_iff₀ hr).mp hm
    have gd : g p.u ≤ d :=
      sub_le_iff_le_add.mpr (mul_le_of_le_one_right
        (add_nonneg (pos.trans hd.le) zero_le_one) (rg ⟨p.u, rfl⟩).2)
    have mv := mul_nonneg mpos.le (sub_nonneg.mpr hv)
    have gw : p.w ≤ g p.u :=
      sub_nonpos.mp ((le_add_of_nonneg_right mv).trans hb)
    have depth : m * (p.v - a) ≤ g p.u := by
      unfold barrier at hb; linarith only [hb, hw]
    have vr : p.v - a ≤ r :=
      le_of_mul_le_mul_left ((depth.trans gd).trans hm'.le) mpos
    refine ⟨⟨⟨hv, sub_le_iff_le_add'.mp vr⟩, hw, gw.trans gd⟩, subset_closure ?_⟩
    intro fp
    have : 0 ≤ g p.u := hw.trans gw
    norm_num [g, fp] at this
  -- The barrier has slack at δ=0.
  have slack : (h u + 0) + m * 0 < g u := by simpa [g, here]
  filter_upwards [((cont.tendsto.comp tendsto_snd).add tendsto_fst |>.add
    (tendsto_fst.const_mul m)).eventually_lt
      ((cg.continuous.tendsto u).comp tendsto_snd) slack]
        with z hz p hp hu t data
  apply hc inside t data
  refine ⟨hp.1.1, hp.2.1.1, ?_⟩
  have cmp : p.w + m * (p.v - a) ≤ g p.u :=
    (add_le_add hp.2.1.2 (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add'.mpr hp.1.2) mpos.le)).trans (by rw [hu]; exact hz.le)
  rwa [barrier, sub_add_eq_add_sub, sub_nonpos]

/-- Agreement with a reference solution on a slab of some uniform width. -/
public theorem unique (e : ℝ) (l : Pt → ℝ) (s : Pt → State)
    (a : ℝ) (h : Q → ℝ) (r : ℝ)
    (regular : ∀ u, u ≠ 0 → ContinuousAt h u ∧ 0 ≤ h u)
    (hr : 0 < r)
    (ih : SpinZero h)
    (es : IsEquiv s)
    (base : ∀ p ∈ inlet a h r,
      ContDiffAt ℝ 2 l p ∧ ContDiffAt ℝ 2 s p ∧ FullAt e l s p) :
    ∃ δ > 0, ∀ t : Pt → State, IsEquiv t →
      (∀ p ∈ inlet a h r,
        ContDiffAt ℝ 2 t p ∧ FullAt e l t p ∧
        (p.v = a → (t p).ψ 4 = (s p).ψ 4) ∧
        (p.w = 0 → t p = s p)) →
      EqOn t s (inlet a h δ) := by
  let S := Metric.sphere (0 : Q) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have good : ∀ᶠ z in 𝓝 (0 : ℝ) ×ˢ 𝓝ˢ S,
      ∀ p ∈ inlet a h z.1, p.u = z.2 → ∀ t, Data e l s a h r t → t p = s p := by
    refine hs.mem_prod_nhdsSet_of_forall fun u hu => ?_
    have h0 : u ≠ 0 := by rintro rfl; simp [S] at hu
    exact localize h0 (regular u h0).1 (regular u h0).2 hr base
  obtain ⟨δ, hδ, g⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
    (good.curry.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨δ, hδ, ?_⟩
  intro t et data p hp
  let d := (‖p.u‖ : ℂ)
  let q := p.turn d⁻¹
  have u0 := hp.2.2
  have d0 : d ≠ 0 := by unfold d; exact_mod_cast norm_ne_zero_iff.mpr u0
  have q0 : q.u ≠ 0 := smul_ne_zero (inv_ne_zero d0) u0
  have um : q.u ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right]
    exact norm_smul_inv_norm u0
  have qm : q ∈ inlet a h δ :=
    ⟨hp.1, by rw [show h q.u = h p.u from ih _ _ (inv_ne_zero d0) u0]; exact hp.2.1, q0⟩
  have eqp : q.turn d = p := Prod.ext rfl (smul_inv_smul₀ d0 _)
  rw [← eqp, et _ q0 _ d0, es _ q0 _ d0,
    g.self_of_nhdsSet _ um _ qm rfl t data]

end Ingress

/-!
## A normalized scene

After shrinking the margin we can arrange

* uniform simple geometry through depth δ;
* agreement with the reference corner on the corner square;
* strong convergence of the folded corners around all of its base.

The ramification degree may be arbitrarily large compared with
the differentiability index.
-/

@[expose] public section

open Function (uncurry)

abbrev foldedStrong {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n N : ℕ) (K : Set Y) (R : Deck Y) (D : ℕ → Deck Y) (S : Set Pt) : Prop :=
  StrongNear n atTop (fun i (z : Y × Pt) => (D i).corner (fold N z.2))
    (fun z => R.corner (fold N z.2)) (K ×ˢ S)

lemma small_lt {a : ℝ} (ha : 0 < a) : ∀ᶠ x in 𝓝[>] (0 : ℝ), x < a :=
  mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)

/-- Reduced setting with a common margin and ramification degree. -/
structure Stage (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  a : ℝ
  b : ℝ
  top : ℝ → ℝ
  K : Set Y
  U : Set Y
  n : ℕ
  δ : ℝ
  l : Pt → ℝ
  R : Deck Y
  D : ℕ → Deck Y
  s : Y → Pt → State
  N : ℕ
  base : Scene n K U ⟨a, b, 0, top⟩ δ l R D s
  two : 2 ≤ n
  large : n ≤ N
  slack : a + δ < b
  room : ∀ v ∈ Icc a (b + δ), δ < top v
  agree : ∀ y ∈ U, EqOn (s y) R.corner (stub ⟨a, b, 0, top⟩ δ).set
  folded : foldedStrong n N K R D (stub ⟨a, b, 0, top⟩ δ).base

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
namespace Stage
variable (T : Stage Y)

abbrev B : Box := ⟨T.a, T.b, 0, T.top⟩
abbrev bulk := T.B.grow T.δ
abbrev line := T.B.baseBox
abbrev square := stub T.B T.δ

lemma pos : 0 < T.δ := T.base.pos

lemma good : T.B.Good := T.base.good
lemma tidy : T.line.Tidy := T.good.tidy.baseBox

lemma cd_fold : ContDiff ℝ T.n (fold T.N) :=
  Ram.cd_fold _ T.large

lemma nearU : T.U ∈ 𝓝ˢ T.K := T.base.opened.mem_nhdsSet.mpr T.base.subset
lemma near_U {y} (hy : y ∈ T.K) : T.U ∈ 𝓝 y := T.base.opened.mem_nhds (T.base.subset hy)

lemma line_base {p} (hp : p ∈ T.line.set) : p ∈ T.B.base := by
  rwa [← T.good.baseBox_set]
lemma zero {p} (hp : p ∈ T.line.set) : p.w = 0 := (T.line_base hp).2

lemma line_bulk : T.line.set ⊆ T.bulk.set :=
  fun _ hp => T.B.subset_grow T.pos.le (T.line_base hp).1

end Stage

/-! ### Reduction to normalized scenes -/

variable {K U : Set Y} {B : Box} {n : ℕ} {δ : ℝ} {l : Pt → ℝ}
    {R : Deck Y} {D : ℕ → Deck Y} {s : Y → Pt → State}

private lemma stub_mono {ε : ℝ} (h : ε ≤ δ) : (stub B ε).set ⊆ (stub B δ).set :=
  fun _ hp => ⟨Icc_subset_Icc le_rfl (add_le_add (le_refl B.lo) h) hp.1,
    Icc_subset_Icc le_rfl h hp.2.1, hp.2.2⟩

private lemma Sound.shrink (h : Sound n U B δ l R) {ε : ℝ} (he : ε ≤ δ) :
    Sound n U B ε l R where
  left_spin := h.left_spin
  left_cd p hp := h.left_cd p ⟨B.grow_mono he hp.1, hp.2⟩
  equiv := h.equiv
  cd p hp := h.cd p ⟨hp.1, B.grow_mono he hp.2.1, hp.2.2⟩
  scri y hy p hp := h.scri y hy p ⟨B.grow_mono he hp.1, hp.2⟩
  corner y hy := (h.corner y hy).mono rfl rfl (stub_mono he)

namespace Scene

variable (h : Scene n K U B δ l R D s)
include h

private lemma shrink {ε : ℝ} (pos : 0 < ε) (he : ε ≤ δ) :
    Scene n K U B ε l R D s :=
  { h with
    pos := pos
    lapse := fun p hp => h.lapse p (B.grow_mono he hp)
    ref := h.ref.shrink he
    cd := fun p hp => h.cd p ⟨hp.1, B.grow_mono he hp.2⟩
    sol := fun y hy => (h.sol y hy).shrink he
    perturb := h.perturb.mono fun _ hi => hi.shrink he }

private lemma small :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), B.lo + ε < B.hi ∧
      ∀ v ∈ Icc B.lo (B.hi + ε), ε < B.top v := by
  have add (a : ℝ) : Tendsto (fun ε => a + ε) (𝓝[>] 0) (𝓝 a) := by
    simpa only [add_zero] using! (tendsto_id.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).const_add a
  refine ((add _).eventually (gt_mem_nhds h.good.time)).and ?_
  refine eventually_ball_Icc tendsto_const_nhds (add _) fun v hv => ?_
  exact (tendsto_fst.mono_right nhdsWithin_le_nhds).eventually_lt
    ((h.good.tidy.cont_top hv).tendsto.comp tendsto_snd)
    ((congrFun h.null.symm v).trans_lt (h.good.depth _ hv))

private lemma fold_corner :
    ∃ N, n ≤ N ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      foldedStrong n N K R D (stub B ε).base := by
  obtain ⟨m, hm, hc⟩ := h.corner
  let N := n * m
  refine ⟨N, Nat.le_mul_of_pos_right _ hm, ?_⟩
  let A : Box := ⟨B.lo, B.lo, 0, 0⟩
  have t : A.Tidy := ⟨le_rfl, fun _ _ => .of_forall fun _ => contDiffAt_const,
    fun _ _ => .of_forall fun _ => contDiffAt_const⟩
  have sub : A.set ⊆ B.corner := by
    intro p hp
    have b : p ∈ B.base := by
      rw [← h.good.baseBox_set]
      unfold Box.baseBox; rw [h.null]
      exact ⟨Icc_subset_Icc le_rfl h.good.time.le hp.1, hp.2⟩
    exact ⟨⟨b.1, hp.1.2.antisymm hp.1.1⟩, b⟩
  let f (D : Deck Y) (_ : Y) (p : Pt) := D.corner (fold N p)
  have spin {D} (hd : Sound n U B δ l D) {y} (hy : y ∈ U) : RadialSpin (f D y) :=
    fun p hp r hr => (hd.corner y hy).equiv.radialSpin (fold N p) hp r hr
  have near : U ∈ 𝓝ˢ K := h.opened.mem_nhdsSet.mpr h.subset
  have t₀ : StrongNear n atTop (fun i => uncurry (f (D i))) (uncurry (f R)) (K ×ˢ A.set) := by
    obtain ⟨b, c, fix, e⟩ := bridge N hm (show n * m ≤ N from le_rfl)
    intro z hz
    have m : b z.2 ∈ B.corner := by
      rw [fix z.2 (hz.2.2.1.2.antisymm hz.2.2.1.1)]
      exact sub hz.2
    filter_upwards [((c.comp contDiff_snd).continuous.tendsto z).eventually (hc _ m)]
      with x tx
    simpa only [Function.comp_apply, e] using!
      ((c.comp contDiff_snd).contDiffAt (x := x)).tendsCAt.andThen tx
  have rf : ∀ᶠ z in atTop ×ˢ 𝓝ˢ K, RadialSpin (f (D z.1) z.2) := by
    filter_upwards [tendsto_fst.eventually h.perturb, tendsto_snd.eventually near]
      with z hi hy using spin hi hy
  filter_upwards [self_mem_nhdsWithin,
    t₀.fatten_margin h.compact t rf (Eventually.mono near fun _ => spin h.ref)]
    with ε he strong x hx
  change 0 < ε at he
  refine strong x ⟨hx.1, A.grow_subset_fatten he.le ?_⟩
  exact ⟨hx.2.1.1, Icc_subset_Icc le_rfl (zero_add ε).ge hx.2.1.2.1, hx.2.1.2.2⟩

private lemma match_corner (two : 2 ≤ n) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y ∈ U, EqOn (s y) R.corner (stub B ε).set := by
  classical
  rcases U.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
  · exact .of_forall fun _ _ he => he.elim
  obtain ⟨r, pos, lt, slack, room⟩ :=
    (eventually_mem_nhdsWithin.and
      ((small_lt h.pos).and h.small)).exists
  change 0 < r at pos
  have sq : (stub B r).set ⊆ (B.grow δ).set := by
    apply subset_trans _ (B.subset_grow h.pos.le)
    intro p hp
    have hv : p.v ≤ B.hi := hp.1.2.trans slack.le
    exact ⟨⟨hp.1.1, hv⟩, Icc_subset_Icc (congrFun h.null _).le
      (room _ ⟨hp.1.1, hv.trans (le_add_of_nonneg_right pos.le)⟩).le hp.2.1, hp.2.2⟩
  have inl (w) : inlet B.lo 0 w = (stub B w).set := by
    simp only [inlet, Pi.zero_apply, zero_add]; rfl
  have co {y} (hy : y ∈ U) := (h.ref.shrink lt.le).corner y hy
  have nt : (2 : ℕ∞ω) ≤ n := by exact_mod_cast two
  obtain ⟨d, posd, agree⟩ := Ingress.unique 1 l R.corner B.lo 0 r
    (fun _ _ => ⟨continuousAt_const, le_rfl⟩) pos (fun _ _ _ _ => rfl) (co hy0).equiv (by
      rw [inl]
      exact fun p hp => ⟨(h.lapse p (sq hp)).1.of_le nt,
        ((co hy0).cd p hp).of_le nt, ((co hy0).onSet p hp).full⟩)
  simp only [inl] at agree
  filter_upwards [small_lt posd] with ε he y hy
  refine (agree _ (h.sol y hy).equiv ?_).mono (stub_mono he.le)
  intro p hp
  have b := (h.sol y hy).onSet p (sq hp)
  have c := (co hy).onSet p hp
  exact ⟨((h.sol y hy).cd p (sq hp)).of_le nt, b.full,
    fun hv => (b.left hv).trans (c.left hv).symm,
    fun hw => (b.bot (hw.trans (congrFun h.null _).symm)).trans (c.bot hw).symm⟩

lemma reduce_to_stage {k} (two : 2 ≤ n)
    (step : ∀ T : Stage Y, n ≤ T.n → ∃ u, Progress k T.K T.B T.l T.D T.s u) :
    ∃ u, Progress k K B l D s u := by
  rcases B with ⟨a, b, bot, top⟩
  obtain rfl : bot = 0 := h.null
  obtain ⟨N, large, fold⟩ := h.fold_corner
  obtain ⟨r, pos, lt, ⟨slack, room⟩, agree, strong⟩ :=
    (eventually_mem_nhdsWithin.and ((small_lt h.pos).and
      (h.small.and ((h.match_corner two).and fold)))).exists
  exact step ⟨a, b, top, K, U, n, r, l, R, D, s, N, h.shrink pos lt.le, two,
    large, slack, room, agree, strong⟩ le_rfl

end Scene

end

/-!
## Cutoff interpolation and strong convergence
-/

public section

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

private def theta (x : ℝ) := Real.smoothTransition (2 * x - 1)

def mix (x : ℝ) (a b : F) : F := a + theta x • (b - a)

namespace mix

lemma low {x : ℝ} (h : x ≤ 1 / 2) (a b : F) : mix x a b = a := by
  rw [mix, theta, Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul, add_zero]

lemma high {x : ℝ} (h : 1 ≤ x) (a b : F) : mix x a b = b := by
  rw [mix, theta, Real.smoothTransition.one_of_one_le (by linarith), one_smul, add_sub_cancel]

lemma same (x : ℝ) (a : F) : mix x a a = a := by simp [mix]

lemma eq {x : ℝ} {a b c : F} (ha : x ≤ 1 → a = c) (hb : 1 / 2 ≤ x → b = c) :
    mix x a b = c := by
  have h : (1 : ℝ) / 2 ≤ 1 := by norm_num
  rcases le_total x (1 / 2) with l | l
  · rw [low l, ha (l.trans h)]
  rcases le_total 1 x with r | r
  · rw [high r, hb l]
  rw [ha r, hb l, same]

lemma map {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (L : F →L[ℝ] G) (x : ℝ) (a b : F) :
    L (mix x a b) = mix x (L a) (L b) := by rw [mix, map_add, map_smul, map_sub, mix]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞} {z : E} {x : E → ℝ} {ι : Type} {l : Filter ι} {f g : ι → E → F} {a b : E → F}

private lemma tends (cx : ContDiffAt ℝ n x z)
    (hf : x z ≤ 1 → TendsCAt n l f a z) (hg : 1 / 2 ≤ x z → TendsCAt n l g b z) :
    TendsCAt n l (fun i y => mix (x y) (f i y) (g i y)) (fun y => mix (x y) (a y) (b y)) z := by
  rcases lt_or_ge 1 (x z) with hi | hi
  · have e := cx.continuousAt.eventually (lt_mem_nhds hi)
    exact (hg ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans hi.le)).congr
      ((tendsto_snd.eventually e).mono fun _ h => (high h.le _ _).symm)
      (e.mono fun _ h => (high h.le _ _).symm)
  rcases lt_or_ge (x z) (1 / 2) with lo | lo
  · have e := cx.continuousAt.eventually (gt_mem_nhds lo)
    exact (hf hi).congr ((tendsto_snd.eventually e).mono fun _ h => (low h.le _ _).symm)
      (e.mono fun _ h => (low h.le _ _).symm)
  have c : ContDiff ℝ n theta := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact (hf hi).add ((c.contDiffAt.fun_comp z cx).tendsCAt.smul ((hg lo).sub (hf hi)))

lemma cd (cx : ContDiffAt ℝ n x z)
    (ha : x z ≤ 1 → ContDiffAt ℝ n a z) (hb : 1 / 2 ≤ x z → ContDiffAt ℝ n b z) :
    ContDiffAt ℝ n (fun y => mix (x y) (a y) (b y)) z :=
  (tends (l := pure ()) cx (fun h => (ha h).tendsCAt) (fun h => (hb h).tendsCAt)).contDiffAt

lemma strong (cx : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ n x y)
    (hf : x z ≤ 1 → ∀ᶠ y in 𝓝 z, TendsCAt n l f a y)
    (hg : 1 / 2 ≤ x z → ∀ᶠ y in 𝓝 z, TendsCAt n l g b y) :
    ∀ᶠ y in 𝓝 z, TendsCAt n l (fun i y => mix (x y) (f i y) (g i y))
      (fun y => mix (x y) (a y) (b y)) y := by
  have c := cx.self_of_nhds.continuousAt
  have F : ∀ᶠ y in 𝓝 z, x y ≤ 1 → TendsCAt n l f a y := by
    rcases le_or_gt (x z) 1 with h | h
    · exact (hf h).mono fun _ hy _ => hy
    · exact (c.eventually (lt_mem_nhds h)).mono fun _ hy h => (hy.not_ge h).elim
  have G : ∀ᶠ y in 𝓝 z, 1 / 2 ≤ x y → TendsCAt n l g b y := by
    rcases le_or_gt (1 / 2) (x z) with h | h
    · exact (hg h).mono fun _ hy _ => hy
    · exact (c.eventually (gt_mem_nhds h)).mono fun _ hy h => (hy.not_ge h).elim
  filter_upwards [cx, F, G] with y cy fy gy using tends cy fy gy

lemma strong_same (cx : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ n x y)
    (hf : x z ≤ 1 → ∀ᶠ y in 𝓝 z, TendsCAt n l f a y)
    (hg : 1 / 2 ≤ x z → ∀ᶠ y in 𝓝 z, TendsCAt n l g a y) :
    ∀ᶠ y in 𝓝 z, TendsCAt n l (fun i y => mix (x y) (f i y) (g i y)) a y := by
  simpa only [same] using strong cx hf hg

lemma spin {x : Pt → ℝ} {a b : Pt → State}
    (h : IsInv x) (ha : IsEquiv a) (hb : IsEquiv b) :
    IsEquiv (fun p => mix (x p) (a p) (b p)) := by
  intro p hp d hd
  dsimp only
  rw [h _ hp _ hd, ha _ hp _ hd, hb _ hp _ hd]
  exact (mix.map (State.turnL d) _ _ _).symm

end mix

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Ram
