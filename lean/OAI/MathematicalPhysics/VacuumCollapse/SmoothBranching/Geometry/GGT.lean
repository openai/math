module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNorm
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormBounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Faa
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Graph transform: steps and solution

`GGT` is the finite-dimensional graph transform used for both strict horizons
and tangent pins.

For a compact base K we work on an ambient linear space, and extend graphs canonically
by a retraction onto K. Steps send the graph of u to the graph of v; we work within
prescribed height (weighted) and slope tolerance of some guide. This file gives pointwise
certificates for successful propagation, including higher-order bounds. Then we solve
for an ancient system of graphs compatible with these steps.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GGT

set_option autoImplicit false
noncomputable section

open Filter Set ContinuousLinearMap
open scoped ContDiff Topology FastInstances FastInstances.Normed

structure Retract (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] where
  K : Set X
  compact : IsCompact K
  r : X → X
  mem (x) : r x ∈ K
  fix {x} : x ∈ K → r x = x
  smooth {x} : x ∈ K → ContDiffAt ℝ ∞ r x

@[ext] structure Gauge (X Y : Type*) where
  f : X → Y
  w : X → ℝ

@[ext] structure Arrow (X Y : Type*) where
  p : X × Y → X
  q : X × Y → Y

def graph {X Y : Type*} (u : X → Y) (x : X) := (x, u x)

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable (R : Retract X)

def Canon (u : X → Y) : Prop := ∀ x, u (R.r x) = u x

def Reg (k : ℕ∞ω) (u : X → Y) : Prop :=
  ∀ x ∈ R.K, ContDiffAt ℝ k u x

variable (g g' : Gauge X Y)

def Gauge.tube (h : ℝ) (x : X) (z : Y) : Prop :=
  dist z (g.f x) ≤ h * g.w x

def Gauge.slope (d : ℝ) (x : X) (S : X →L[ℝ] Y) : Prop :=
  dist S (fderiv ℝ g.f x) ≤ d

variable (h d : ℝ)

structure Good (u : X → Y) : Prop where
  canon : Canon R u
  reg : Reg R 1 u
  tube {x} : x ∈ R.K → g.tube h x (u x)
  slope {x} : x ∈ R.K → g.slope d x (fderiv ℝ u x)

namespace Arrow
variable (F : Arrow X Y)

def base (u : X → Y) := F.p ∘ graph u

def total (xz : X × Y) : X × Y := (F.p xz, F.q xz)

def dp (x : X) (z : Y) (S : X →L[ℝ] Y) :=
  (fderiv ℝ F.p (x,z)).comp ((.id ℝ X : X →L[ℝ] X).prod S)

def dq (x : X) (z : Y) (S : X →L[ℝ] Y) :=
  (fderiv ℝ F.q (x,z)).comp ((.id ℝ X : X →L[ℝ] X).prod S)

/-- Linear inverse after retracting at the output point.
Important when there is contraction only in base directions. -/
def back (x : X) (z : Y) (S : X →L[ℝ] Y) : X →L[ℝ] X :=
  (F.dp x z S).inverse.comp (fderiv ℝ R.r (F.p (x,z)))

def push (x : X) (z : Y) (S : X →L[ℝ] Y) :=
  (F.dq x z S).comp (F.back R x z S)

def normal (x : X) (z : Y) (S' : X →L[ℝ] Y) : Y →L[ℝ] Y :=
  (fderiv ℝ F.q (x,z) - S'.comp (fderiv ℝ F.p (x,z))).comp (inr ℝ X Y)

/-- Commutes with the retraction (global extension convention). -/
structure Shell : Prop where
  p (x z) : R.r (F.p (x,z)) = F.p (R.r x,z)
  q (x z) : F.q (R.r x,z) = F.q (x,z)

end Arrow

def Sends (F : Arrow X Y) (u v : X → Y) : Prop :=
  ∀ x ∈ R.K, v (F.p (x,u x)) = F.q (x,u x)

structure Contract (F : Arrow X Y) : Prop where
  shell : F.Shell R
  w {x} : x ∈ R.K → 0 ≤ g.w x
  w' {x} : x ∈ R.K → 0 ≤ g'.w x
  cd {x z} : x ∈ R.K → g.tube h x z → ContDiffAt ℝ 1 F.total (x,z)
  /-- Vertical test, with two points in the tube over x: fix the first as target,
  and the second is for points along a vertical segment from it. -/
  vertical {x z y S'} : x ∈ R.K → g.tube h x y → g.tube h x z →
    g'.slope d (F.p (x,z)) S' →
    ‖F.normal x z S'‖ * g.w x ≤ g'.w (F.p (x,y)) / 2

structure Step (F : Arrow X Y) : Prop extends Contract R g g' h d F where
  height {x z} : x ∈ R.K → g.tube h x z → g'.tube h (F.p (x,z)) (F.q (x,z))
  invert {x z S} : x ∈ R.K → g.tube h x z → g.slope d x S →
    (F.dp x z S).IsInvertible
  slope {x z S} : x ∈ R.K → g.tube h x z → g.slope d x S →
    g'.slope d (F.p (x,z)) (F.push R x z S)
  bij {u} : Good R g h d u → BijOn (F.base u) R.K R.K

/-- Additional high-order test, with crude bounds. -/
structure High (n : ℕ) (B : ℝ) (F : Arrow X Y) : Prop where
  cd {x z} : x ∈ R.K → g.tube h x z → ContDiffAt ℝ n F.total (x,z)
  jets {x z} : x ∈ R.K → g.tube h x z → jnorm n F.total (x,z) ≤ B
  back {x z S} : x ∈ R.K → g.tube h x z → g.slope d x S →
    ‖F.back R x z S‖ ≤ B
  bunch {x z S S'} : x ∈ R.K → g.tube h x z → g.slope d x S →
    g'.slope d (F.p (x,z)) S' → ∀ i, 2 ≤ i → i ≤ n →
    ‖F.normal x z S'‖ * ‖F.back R x z S‖ ^ i ≤ 1/2

/-! ## Propagation -/

namespace Retract

lemma cd {x : X} (hx : x ∈ R.K) (n : ℕ) : ContDiffAt ℝ n R.r x :=
  (R.smooth hx).of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)

lemma cd1 {x : X} (hx : x ∈ R.K) : ContDiffAt ℝ 1 R.r x :=
  (R.smooth hx).of_le (by simp)
end Retract

variable {R g g' h d} {F : Arrow X Y} {u v : X → Y} {x : X} {k : ℕ∞ω}

section
omit [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma Canon.ext (hu : Canon R u) (hv : Canon R v) (he : EqOn u v R.K) : u = v := by
  funext x
  rw [← hu, ← hv]
  exact he (R.mem x)

lemma Arrow.Shell.mem (hs : F.Shell R) (hx : x ∈ R.K) (z : Y) :
    F.p (x,z) ∈ R.K := by
  have h := R.mem (F.p (x,z))
  rwa [hs.p, R.fix hx] at h

lemma Sends.global (hf : Sends R F u v) (hs : F.Shell R)
    (hu : Canon R u) (hv : Canon R v) :
    v ∘ F.base u = F.q ∘ graph u := by
  ext x
  have hx := hf _ (R.mem x)
  rw [hu, hs.q, ← hs.p, hv] at hx
  exact hx
end

lemma cd_of_comp [CompleteSpace X] {p : X → X} (hp : ContDiffAt ℝ k p x)
    (hk : k ≠ 0) (hi : (fderiv ℝ p x).IsInvertible)
    (hc : ContDiffAt ℝ k (v ∘ p) x) : ContDiffAt ℝ k v (p x) := by
  obtain ⟨e, he⟩ := hi
  have hd : HasFDerivAt p (e : X →L[ℝ] X) x :=
    he.symm ▸ (hp.differentiableAt hk).hasFDerivAt
  have hb := hp.to_localInverse hd hk
  rw [← hp.localInverse_apply_image hd hk] at hc
  apply (hc.comp _ hb).congr_of_eventuallyEq
  let H := hp.toOpenPartialHomeomorph p hd hk
  filter_upwards [H.open_target.mem_nhds (hp.image_mem_toOpenPartialHomeomorph_target hd hk)]
    with y hy using congrArg v (H.right_inv hy).symm

lemma cd_graph (hu : ContDiffAt ℝ k u x) : ContDiffAt ℝ k (graph u) x :=
  contDiffAt_id.prodMk hu

lemma deriv_graph (hu : DifferentiableAt ℝ u x) :
    HasFDerivAt (graph u) ((.id ℝ X : X →L[ℝ] X).prod (fderiv ℝ u x)) x :=
  (hasFDerivAt_id _).prodMk hu.hasFDerivAt

lemma Arrow.deriv (F : Arrow X Y)
    (hu : ContDiffAt ℝ 1 u x) (hc : ContDiffAt ℝ 1 F.total (x,u x)) :
    HasFDerivAt (F.base u) (F.dp x (u x) (fderiv ℝ u x)) x ∧
      HasFDerivAt (F.q ∘ graph u) (F.dq x (u x) (fderiv ℝ u x)) x := by
  have hp : DifferentiableAt ℝ F.p (graph u x) := hc.fst.differentiableAt one_ne_zero
  have hq : DifferentiableAt ℝ F.q (graph u x) := hc.snd.differentiableAt one_ne_zero
  have hd := deriv_graph (hu.differentiableAt one_ne_zero)
  exact ⟨hp.hasFDerivAt.comp x hd, hq.hasFDerivAt.comp x hd⟩

namespace Step
variable (hs : Step R g g' h d F) (hu : Good R g h d u)
include hs hu

lemma invert_base (hx : x ∈ R.K) : (fderiv ℝ (F.base u) x).IsInvertible := by
  rw [(F.deriv (hu.reg _ hx) (hs.cd hx (hu.tube hx))).1.fderiv]
  exact hs.invert hx (hu.tube hx) (hu.slope hx)

lemma dp_back (hx : x ∈ R.K) (w : X) :
    fderiv ℝ (F.base u) x (F.back R x (u x) (fderiv ℝ u x) w) =
      fderiv ℝ R.r (F.base u x) w := by
  rw [(F.deriv (hu.reg _ hx) (hs.cd hx (hu.tube hx))).1.fderiv]
  exact (hs.invert hx (hu.tube hx) (hu.slope hx)).self_apply_inverse _

lemma fderiv_eq (hv : Canon R v) (hf : Sends R F u v) (hx : x ∈ R.K)
    (hd : DifferentiableAt ℝ v (F.base u x)) :
    fderiv ℝ v (F.base u x) = F.push R x (u x) (fderiv ℝ u x) := by
  obtain ⟨hp, hq⟩ := F.deriv (hu.reg _ hx) (hs.cd hx (hu.tube hx))
  have hy := (hs.bij hu).mapsTo hx
  have hc : v ∘ R.r = v := funext hv
  have hdy : (fderiv ℝ v (F.base u x)).comp (fderiv ℝ R.r (F.base u x)) =
      fderiv ℝ v (F.base u x) := by
    simpa only [R.fix hy, hc] using (fderiv_comp (F.base u x)
      (show DifferentiableAt ℝ v (R.r (F.base u x)) from (R.fix hy).symm ▸ hd)
      ((R.cd1 hy).differentiableAt one_ne_zero)).symm
  rw [← hf.global hs.shell hu.canon hv] at hq
  rw [Arrow.push, hq.unique (hd.hasFDerivAt.comp x hp.differentiableAt.hasFDerivAt)]
  conv_lhs => rw [← hdy]
  ext w
  simp only [comp_apply, hs.dp_back hu hx]

variable [CompleteSpace X]

lemma reg (hv : Canon R v) (hf : Sends R F u v)
    (hr : Reg R k u) (hc : ∀ x ∈ R.K, ContDiffAt ℝ k F.total (x,u x))
    (hk : k ≠ 0) : Reg R k v := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (hs.bij hu).surjOn hy
  have h := (hc x hx).comp x (f := graph u) (cd_graph (hr x hx))
  apply cd_of_comp (p := F.base u) h.fst hk (hs.invert_base hu hx)
  rw [hf.global hs.shell hu.canon hv]
  exact h.snd

lemma good (hv : Canon R v) (hf : Sends R F u v) : Good R g' h d v := by
  have hr := hs.reg hu hv hf hu.reg (fun _ hx => hs.cd hx (hu.tube hx)) one_ne_zero
  refine ⟨hv, hr, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (hs.bij hu).surjOn hy
    change g'.tube h _ (v (F.p (x,u x)))
    rw [hf _ hx]
    exact hs.height hx (hu.tube hx)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := (hs.bij hu).surjOn hy
    rw [hs.fderiv_eq hu hv hf hx ((hr _ hy).differentiableAt one_ne_zero)]
    exact hs.slope hx (hu.tube hx) (hu.slope hx)

end Step

def Arrow.transform (R : Retract X) (F : Arrow X Y) (u : X → Y) (y : X) : Y :=
  F.q (graph u (Function.invFunOn (F.base u) R.K (R.r y)))

lemma Step.transform [CompleteSpace X] (hs : Step R g g' h d F)
    (hu : Good R g h d u) :
    Good R g' h d (F.transform R u) ∧ Sends R F u (F.transform R u) := by
  have hc : Canon R (F.transform R u) := by
    intro y
    rw [Arrow.transform, R.fix (R.mem y)]
    rfl
  have hf : Sends R F u (F.transform R u) := by
    intro x hx
    change F.transform R u (F.base u x) = _
    rw [Arrow.transform, R.fix ((hs.bij hu).mapsTo hx),
      (hs.bij hu).injOn.leftInvOn_invFunOn hx]
    rfl
  exact ⟨hs.good hu hc hf, hf⟩

/-! ## Contraction

Also used before proving `height`, taking v = next guide. -/

def Arrow.dev (F : Arrow X Y) (v : X → Y) (x : X) (z : Y) :=
  F.q (x,z) - v (F.p (x,z))

lemma Arrow.dev_deriv (F : Arrow X Y) {z : Y}
    (hc : ContDiffAt ℝ 1 F.total (x,z)) (hv : DifferentiableAt ℝ v (F.p (x,z))) :
    HasFDerivAt (F.dev v x) (F.normal x z (fderiv ℝ v (F.p (x,z)))) z := by
  have hp : DifferentiableAt ℝ F.p (x,z) := hc.fst.differentiableAt one_ne_zero
  have hq : DifferentiableAt ℝ F.q (x,z) := hc.snd.differentiableAt one_ne_zero
  exact (hq.hasFDerivAt.sub (hv.hasFDerivAt.comp (x,z) hp.hasFDerivAt)).comp z
    (f := fun z => (x,z)) ((hasFDerivAt_const x z).prodMk (hasFDerivAt_id z))

lemma Contract.bound (hc : Contract R g g' h d F)
    (hv : Reg R 1 v) (hs : ∀ y ∈ R.K, g'.slope d y (fderiv ℝ v y))
    (hx : x ∈ R.K)
    {y z : Y} (hy : g.tube h x y) (hz : g.tube h x z)
    {a : ℝ} (ha : 0 ≤ a) (hd : dist y z ≤ a * g.w x) :
    dist (F.dev v x y) (F.dev v x z) ≤ (a / 2) * g'.w (F.p (x,y)) := by
  let w := g'.w (F.p (x,y))
  have hw : 0 ≤ w := hc.w' (hc.shell.mem hx y)
  rcases (hc.w hx).eq_or_lt with he | hl
  · rw [← he, mul_zero, dist_le_zero] at hd
    subst z
    rw [dist_self]
    exact mul_nonneg (by positivity) hw
  let B := w / 2 / g.w x
  let L (u : Y) := F.normal x u (fderiv ℝ v (F.p (x,u)))
  let K := Metric.closedBall (g.f x) (h * g.w x)
  have hf (u) (hu : u ∈ K) : HasFDerivWithinAt (F.dev v x) (L u) K u :=
    (F.dev_deriv (hc.cd hx hu)
      ((hv _ (hc.shell.mem hx u)).differentiableAt one_ne_zero)).hasFDerivWithinAt
  have hb (u) (hu : u ∈ K) : ‖L u‖ ≤ B :=
    (le_div_iff₀ hl).mpr (hc.vertical hx hy hu (hs _ (hc.shell.mem hx u)))
  rw [dist_eq_norm] at hd ⊢
  refine ((convex_closedBall _ _).norm_image_sub_le_of_norm_hasFDerivWithin_le hf hb hz hy).trans
    ((mul_le_mul_of_nonneg_left hd (show 0 ≤ B by unfold B; positivity)).trans ?_)
  unfold B
  change _ ≤ _ * w
  exact le_of_eq (by field_simp)

lemma Contract.half (hc : Contract R g g' h d F)
    (hu : Good R g h d u) (hv : Good R g' h d v) (hf : Sends R F u v)
    (hx : x ∈ R.K) {z : Y} (hz : g.tube h x z)
    {a : ℝ} (ha : 0 ≤ a) (hd : dist z (u x) ≤ a * g.w x) :
    dist (F.q (x,z)) (v (F.p (x,z))) ≤ (a / 2) * g'.w (F.p (x,z)) := by
  have H := hc.bound hv.reg (fun _ => hv.slope) hx hz (hu.tube hx) ha hd
  unfold Arrow.dev at H
  rwa [hf _ hx, sub_self, dist_zero_right, ← dist_eq_norm] at H

lemma Step.contract (hs : Step R g g' h d F) {u' v' : X → Y}
    (hu : Good R g h d u) (hv : Good R g' h d v) (hf : Sends R F u v)
    (hu' : Good R g h d u') (hf' : Sends R F u' v')
    {a : ℝ} (ha : 0 ≤ a) (hd : ∀ x ∈ R.K, dist (u' x) (u x) ≤ a * g.w x) :
    ∀ y ∈ R.K, dist (v' y) (v y) ≤ (a / 2) * g'.w y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (hs.bij hu').surjOn hy
  change dist (v' (F.p (x,u' x))) _ ≤ _
  rw [hf' _ hx]
  exact hs.toContract.half hu hv hf hx (hu'.tube hx) ha (hd x hx)

/-! ## High jet estimate

Differentiate the propagation identity. In order n, top terms are

    Dⁿv ∘ DP + Dv · DⁿP  ≡  Dq · Dⁿ(graph u)

where P = base (and ∘ DP denotes tensor input). Also DⁿP ≡ Dp · Dⁿ(graph u).
Thus Dⁿv ∘ DP ≡ normal · Dⁿu. Applying this on back recovers Dⁿv
modulo lower terms, using v's canonicity.

For clarity we'll budget the Faà di Bruno remainders evaluated on a tuple of vectors.
-/

namespace Jets

variable {n : ℕ}

lemma norm_le_ball {B : ℝ} (hB : 0 ≤ B) (L : X [×n]→L[ℝ] Y)
    (h : ∀ a, ‖a‖ ≤ 1 → ‖L a‖ ≤ B) : ‖L‖ ≤ B := by
  refine ContinuousMultilinearMap.opNorm_le_bound hB fun m => ?_
  let c i := ‖m i‖
  let a i := (c i)⁻¹ • m i
  have he : (fun i => c i • a i) = m := by
    funext i
    by_cases hz : m i = 0
    · simp [c, a, hz]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) _
  have ha : ‖a‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases hz : m i = 0
    · simp [c, a, hz]
    simp [c, a, norm_smul, hz]
  have hc : 0 ≤ ∏ i, c i := Finset.prod_nonneg fun _ _ => norm_nonneg _
  nth_rw 1 [← he]
  rw [L.map_smul_univ c a, norm_smul, Real.norm_of_nonneg hc, mul_comm]
  exact mul_le_mul_of_nonneg_right (h a ha) hc

lemma tuple {a : Fin n → X} (L : X →L[ℝ] Y) :
    ‖fun i => L (a i)‖ ≤ ‖L‖ * ‖a‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  exact fun i => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm a i) (norm_nonneg _))

def remainder (n : ℕ) (B : ℝ) : ℝ :=
  (Fintype.card (OrderedFinpartition n) : ℝ) * B ^ (n+1) * B ^ n

local notation "D" => iteratedFDeriv ℝ

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
variable {B : ℝ}

lemma chain {f : X → Y} {k : Y → Z}
    (hn : 2 ≤ n) (hB : 1 ≤ B)
    (hk : ContDiffAt ℝ n k (f x)) (hf : ContDiffAt ℝ n f x)
    (hb : jnorm (n-1) k (f x) ≤ B) (hu : jnorm (n-1) f x ≤ B)
    {a : Fin n → X} (ha : ‖a‖ ≤ B) :
    dist (D n (k ∘ f) x a)
      (D n k (f x) (fun i => fderiv ℝ f x (a i)) +
        fderiv ℝ k (f x) (D n f x a)) ≤ remainder n B := by
  have hc := Faa.norm_iteratedFDeriv_comp_sub_le hn hk hf hB
    (fun i _ hi => (iteratedFDeriv_le_jnorm (by omega)).trans hb)
    (fun i _ hi => (iteratedFDeriv_le_jnorm (by omega)).trans hu)
  rw [dist_eq_norm, ← sub_sub]
  let L := D n (k ∘ f) x -
    (D n k (f x)).compContinuousLinearMap (fun _ => fderiv ℝ f x) -
    (fderiv ℝ k (f x)).compContinuousMultilinearMap (D n f x)
  exact (L.le_opNorm_mul_pow_of_le ha).trans
    (mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans hB) _))

def rightCost (n : ℕ) (B : ℝ) : ℝ := remainder n B + B * (B*B)^n
def leftCost (n : ℕ) (B : ℝ) : ℝ := remainder n B + B * (B*B^n)

lemma chainRight {f : X → Y} {k : Y → Z}
    (hn : 2 ≤ n) (hB : 1 ≤ B)
    (hk : ContDiffAt ℝ n k (f x)) (hf : ContDiffAt ℝ n f x)
    (hb : jnorm n k (f x) ≤ B) (hu : jnorm (n-1) f x ≤ B)
    {a : Fin n → X} (ha : ‖a‖ ≤ B) :
    dist (D n (k ∘ f) x a) (fderiv ℝ k (f x) (D n f x a)) ≤ rightCost n B := by
  have h0 := zero_le_one.trans hB
  have hc := chain hn hB hk hf ((jnorm_mono (by omega)).trans hb) hu ha
  have hd : ‖fun i => fderiv ℝ f x (a i)‖ ≤ B*B :=
    tuple _ |>.trans (mul_le_mul ((fderiv_le_jnorm (by omega)).trans hu)
      ha (norm_nonneg _) h0)
  refine (dist_triangle _ _ _).trans (add_le_add hc ?_)
  rw [dist_eq_norm, add_sub_cancel_right]
  exact ((D n k (f x)).le_opNorm_mul_pow_of_le hd).trans
    (mul_le_mul_of_nonneg_right ((iteratedFDeriv_le_jnorm le_rfl).trans hb) (by positivity))

lemma canonErr
    (hn : 2 ≤ n) (hB : 1 ≤ B) (hv : Canon R v) (hx : x ∈ R.K)
    (hc : ContDiffAt ℝ n v x)
    (hu : jnorm (n-1) v x ≤ B) (hr : jnorm n R.r x ≤ B)
    {a : Fin n → X} (ha : ‖a‖ ≤ B) :
    dist (D n v x a) (D n v x (fun i => fderiv ℝ R.r x (a i))) ≤ leftCost n B := by
  have h0 := zero_le_one.trans hB
  have he : v ∘ R.r = v := funext hv
  have h := chain (k := v) hn hB (by rwa [R.fix hx]) (R.cd hx _)
    (by rwa [R.fix hx]) ((jnorm_mono (by omega)).trans hr) ha
  rw [he, R.fix hx] at h
  refine (dist_triangle _ _ _).trans (add_le_add h ?_)
  rw [dist_eq_norm, add_sub_cancel_left]
  exact ((fderiv ℝ v x).le_opNorm _).trans (mul_le_mul
    ((fderiv_le_jnorm (by omega)).trans hu)
    (((D n R.r x).le_opNorm_mul_pow_of_le ha).trans
      (mul_le_mul_of_nonneg_right ((iteratedFDeriv_le_jnorm le_rfl).trans hr)
        (by positivity))) (norm_nonneg _) h0)

lemma id_high (x : X) (hn : 2 ≤ n) : D n id x = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have he : fderiv ℝ id = fun _ => (.id ℝ X : X →L[ℝ] X) :=
      funext fun _ => (hasFDerivAt_id _).fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, he, iteratedFDeriv_const_of_ne (by omega)]
    ext; rfl

lemma jnorm_graph (hB : 1 ≤ B) (hx : ‖x‖ ≤ B)
    (hu : ContDiffAt ℝ n u x) (hb : jnorm n u x ≤ B) : jnorm n (graph u) x ≤ B := by
  change jnorm n (fun y => (id y,u y)) x ≤ _
  rw [jnorm_prodMk (f := id) contDiffAt_id hu]
  refine max_le (jnorm_le_iff.mpr ?_) hb
  rintro (_|_|n) _
  · simpa using hx
  · rw [norm_iteratedFDeriv_one, fderiv_id]
    exact norm_id_le.trans hB
  · rw [id_high _ (by omega), norm_zero]
    exact zero_le_one.trans hB

lemma graph_high (hn : 2 ≤ n) (hu : ContDiffAt ℝ n u x) (a : Fin n → X) :
    D n (graph u) x a = (0, D n u x a) := by
  change D n (fun y => (id y, u y)) x a = _
  rw [iteratedFDeriv_prodMk contDiffAt_id hu le_rfl, id_high _ hn]
  rfl

def pushCost (n : ℕ) (B : ℝ) := (remainder n B + rightCost n B) + B * rightCost n B

lemma pushErr
    (hn : 2 ≤ n) (hB : 1 ≤ B) (he : v ∘ F.base u = F.q ∘ graph u)
    (hu : ContDiffAt ℝ n u x)
    (hv : ContDiffAt ℝ n v (F.base u x))
    (hc : ContDiffAt ℝ n F.total (graph u x))
    (hju : jnorm (n-1) (graph u) x ≤ B)
    (hjv : jnorm (n-1) v (F.base u x) ≤ B)
    (hj : jnorm n F.total (graph u x) ≤ B)
    (hjb : jnorm (n-1) (F.base u) x ≤ B)
    {a : Fin n → X} (ha : ‖a‖ ≤ B) :
    dist (D n v (F.base u x) (fun i => fderiv ℝ (F.base u) x (a i)))
      (F.normal x (u x) (fderiv ℝ v (F.base u x)) (D n u x a)) ≤ pushCost n B := by
  have hp : ContDiffAt ℝ n F.p (graph u x) := hc.fst
  have hq : ContDiffAt ℝ n F.q (graph u x) := hc.snd
  have hb : ContDiffAt ℝ n (F.base u) x := hp.comp _ (cd_graph hu)
  rw [jnorm_prod hc, max_le_iff] at hj
  have h1 := chain hn hB hv hb hjv hjb ha
  rw [he] at h1
  have h2 := chainRight hn hB hq (cd_graph hu) hj.2 hju ha
  have h3 := chainRight hn hB hp (cd_graph hu) hj.1 hju ha
  rw [graph_high hn hu] at h2 h3
  suffices ∀ (a b c : Y) (t u : X) (L : X →L[ℝ] Y),
      dist a (b + L t) ≤ remainder n B → dist a c ≤ rightCost n B →
      dist t u ≤ rightCost n B → ‖L‖ ≤ B →
      dist b (c - L u) ≤ pushCost n B from
    this _ _ _ _ _ _ h1 h2 h3 ((fderiv_le_jnorm (by omega)).trans hjv)
  intro a b c t w L ha hb ht hL
  nth_rw 1 [← add_sub_cancel_right b (L t)]
  refine (dist_sub_sub_le _ _ _ _).trans (add_le_add
    ((dist_triangle _ a _).trans (add_le_add (by rwa [dist_comm]) hb)) ?_)
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at ht
  exact (L.le_opNorm _).trans (mul_le_mul hL ht (norm_nonneg _) (zero_le_one.trans hB))

def enlarge (k : ℕ) (B : ℝ) := max B ((k.factorial:ℝ) * B * B^k)

def cost (n : ℕ) (B : ℝ) :=
  let C := enlarge (n-1) B
  max 0 (leftCost n C + pushCost n C)

lemma cost_nonneg : 0 ≤ cost n B := le_max_left ..

lemma jcomp {f : X → Y} {k : Y → Z}
    (hB : 1 ≤ B) (hk : ContDiffAt ℝ n k (f x)) (hf : ContDiffAt ℝ n f x)
    (hb : jnorm n k (f x) ≤ B) (hu : jnorm n f x ≤ B) :
    jnorm n (k ∘ f) x ≤ enlarge n B :=
  (jnorm_comp hk hf).trans (le_max_of_le_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hb (by positivity))
      (pow_le_pow_left₀ (by positivity) (max_le hB hu) n)
      (by positivity)
      (mul_nonneg (by positivity) (zero_le_one.trans hB))))

end Jets

open Jets
local notation "D" => iteratedFDeriv ℝ

/-- The jet recurrence in a single order. -/
lemma Step.jet {N n : ℕ} {B C : ℝ}
    (hs : Step R g g' h d F) (hh : High R g g' h d N B F)
    (hu : Good R g h d u) (hv : Good R g' h d v) (hf : Sends R F u v)
    (hn : 2 ≤ n) (hn' : n ≤ N) (hC : 1 ≤ C) (hB : B ≤ C)
    (hx : x ∈ R.K) (hcx : ‖x‖ ≤ C) (hr : jnorm n R.r (F.base u x) ≤ C)
    (hdu : ContDiffAt ℝ n u x) (hdv : ContDiffAt ℝ n v (F.base u x))
    (hju : jnorm (n-1) u x ≤ C) (hjv : jnorm (n-1) v (F.base u x) ≤ C) :
    ‖D n v (F.base u x)‖ ≤ cost n C + 1 / 2 * ‖D n u x‖ := by
  let y := F.base u x
  have hy : y ∈ R.K := (hs.bij hu).mapsTo hx
  let S := fderiv ℝ u x
  let S' := fderiv ℝ v y
  let A := F.back R x (u x) S
  let H := F.normal x (u x) S'
  have hb : ‖A‖ ≤ C := (hh.back hx (hu.tube hx) (hu.slope hx)).trans hB
  have hq : ‖H‖ * ‖A‖ ^ n ≤ 1/2 :=
    hh.bunch hx (hu.tube hx) (hu.slope hx) (hv.slope hy) n hn hn'
  have hc : ContDiffAt ℝ n F.total (graph u x) :=
    (hh.cd hx (hu.tube hx)).of_le (by exact_mod_cast hn')
  have hj : jnorm n F.total (graph u x) ≤ C :=
    (jnorm_mono hn').trans ((hh.jets hx (hu.tube hx)).trans hB)
  have hk : n-1 ≤ n := by omega
  have hk' : ((n-1 : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast hk
  have hjg := jnorm_graph hC hcx (hdu.of_le hk') hju
  have hjb : jnorm (n-1) (F.base u) x ≤ enlarge (n-1) C := by
    rw [jnorm_prod hc, max_le_iff] at hj
    apply jcomp (f := graph u) hC ((hc.of_le hk').fst)
      (cd_graph (hdu.of_le hk')) _ hjg
    exact (jnorm_mono hk).trans hj.1
  have ht : C ≤ enlarge (n-1) C := le_max_left ..
  refine norm_le_ball (add_nonneg cost_nonneg (by positivity)) _ fun a ha => ?_
  let b (i : Fin n) := A (a i)
  have hba : ‖b‖ ≤ ‖A‖ :=
    (tuple A).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
  have h1 := canonErr hn (hC.trans ht) hv.canon hy hdv (hjv.trans ht) (hr.trans ht)
    (ha.trans (hC.trans ht))
  have h2 := pushErr hn (hC.trans ht) (hf.global hs.shell hu.canon hv.canon) hdu hdv hc
    (hjg.trans ht) (hjv.trans ht) (hj.trans ht) hjb (hba.trans (hb.trans ht))
  have he : (fun i => fderiv ℝ (F.base u) x (b i)) =
      (fun i => fderiv ℝ R.r y (a i)) := funext fun _ => hs.dp_back hu hx _
  rw [he] at h2
  have h3 : dist (D n v y a) (H (D n u x b)) ≤ cost n C :=
    (dist_triangle _ _ _).trans ((add_le_add h1 h2).trans (le_max_right ..))
  rw [add_comm]
  rw [dist_eq_norm] at h3
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add ?_ h3)
  refine (H.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
    ((D n u x).le_opNorm_mul_pow_of_le hba) (norm_nonneg _)).trans ?_)
  rw [mul_comm ‖D n u x‖, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hq (norm_nonneg _)

/-! ## Solver

Here each *length* is a signed time difference, and we have a set W of
good lengths and a distinguished one d₀. To solve we work with d₀; for all
the others we then get invariance too provided we have commutation.
-/

section
variable (R)

def Bound (n : ℕ) (B : ℝ) (u : X → Y) : Prop :=
  ∀ x ∈ R.K, jnorm n u x ≤ B

structure BaseBound (n : ℕ) (B : ℝ) : Prop where
  one : 1 ≤ B
  K {x : X} : x ∈ R.K → ‖x‖ ≤ B
  r : Bound R n B R.r

/-- Crude bound at the slice. Also a seed available. -/
structure Prepared (g : Gauge X Y) (h d : ℝ) (n : ℕ) (B : ℝ) : Prop where
  low {u : X → Y} : Good R g h d u → Bound R 1 B u
  seed : ∃ u, Good R g h d u ∧ Reg R n u ∧ Bound R n B u

variable (G : ℝ → Gauge X Y) (h d : ℝ) (A : ℝ → ℝ → Arrow X Y) (W : Set ℝ)

def Ready : Prop := ∀ {s t}, t - s ∈ W → Step R (G s) (G t) h d (A s t)

structure Solution (u : ℝ → X → Y) : Prop where
  good (s) : Good R (G s) h d (u s)
  sends {s t} : t - s ∈ W → Sends R (A s t) (u s) (u t)

structure Run (n : ℕ) (B : ℝ) : Prop where
  nonneg : 0 ≤ h
  lengths : W.Nonempty
  ready : Ready R G h d A W
  base : BaseBound R n B
  prepared (s) : Prepared R (G s) h d n B
  high {s t} : t - s ∈ W → High R (G s) (G t) h d n B (A s t)
  comp {s t p} {x : X} {z} : t - s ∈ W → p - t ∈ W → x ∈ R.K → (G s).tube h x z →
    (A t p).total ((A s t).total (x,z)) = (A s p).total (x,z)

end

/-! ### Iteration -/

def budget (B : ℝ) : ℕ → ℝ
 | 0 => B
 | n+1 => max (budget B n) (2 * cost (n+1) (budget B n))

lemma le_budget (B : ℝ) (n : ℕ) : B ≤ budget B n := by
  induction n with
  | zero => simp [budget]
  | succ n ih => rw [budget]; exact le_max_of_le_left ih

structure Strong (R : Retract X) (n : ℕ) (B : ℝ) (u : X → Y) : Prop where
  reg : Reg R n u
  bound : ∀ i ≤ n, Bound R i (budget B i) u

variable {G : ℝ → Gauge X Y} {A : ℝ → ℝ → Arrow X Y} {W : Set ℝ} {n : ℕ} {B : ℝ}

lemma Bound.mono (hb : Bound R n B u) {i : ℕ} (hi : i ≤ n)
    {C : ℝ} (hc : B ≤ C) : Bound R i C u :=
  fun x hx => (jnorm_mono hi).trans ((hb x hx).trans hc)

lemma Run.strong [CompleteSpace X] (hr : Run R G h d A W n B)
    (hn : 0 < n) {s t : ℝ} (ht : t-s ∈ W)
    (hu : Good R (G s) h d u) (hv : Good R (G t) h d v)
    (hf : Sends R (A s t) u v) (hs : Strong R n B u) :
    Strong R n B v := by
  have he := hr.ready ht
  have hh := hr.high ht
  have hd := he.reg hu hv.canon hf hs.reg (fun _ hx => hh.cd hx (hu.tube hx))
    (by exact_mod_cast hn.ne')
  refine ⟨hd, ?_⟩
  intro j hj
  induction j with
  | zero => exact ((hr.prepared t).low hv).mono (by decide) (le_budget ..)
  | succ i ih =>
    by_cases hi : 2 ≤ i+1
    swap
    · exact ((hr.prepared t).low hv).mono (by omega) (le_budget ..)
    have hi' : i ≤ n := by omega
    have hl : (↑(i+1 : ℕ) : ℕ∞ω) ≤ n := by exact_mod_cast hj
    have hc := le_budget B i
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (he.bij hu).surjOn hy
    have hb := ih hi' _ hy
    have ht := he.jet hh hu hv hf hi hj (hr.base.one.trans hc) hc hx
      ((hr.base.K hx).trans hc) (hr.base.r.mono hj hc _ hy)
      ((hs.reg _ hx).of_le hl) ((hd _ hy).of_le hl)
      (hs.bound i hi' x hx) hb
    rw [jnorm_succ]
    refine max_le (by rw [budget]; exact le_max_of_le_left hb) (ht.trans ?_)
    have hz := (iteratedFDeriv_le_jnorm le_rfl).trans (hs.bound _ hj x hx)
    have hm : 2 * cost (i+1) (budget B i) ≤ budget B (i+1) := by
      rw [budget]; exact le_max_right ..
    linarith only [hz, hm]

section Picard
variable (R A)

def advance (l : ℝ) (U : ℝ → X → Y) (t : ℝ) : X → Y :=
  (A (t-l) t).transform R (U (t-l))

variable (G h d)

def Fit (R : Retract X) (G : ℝ → Gauge X Y) (h d : ℝ) (U : ℝ → X → Y) : Prop :=
  ∀ s, Good R (G s) h d (U s)

def NearBy (a : ℝ) (U V : ℝ → X → Y) : Prop :=
  ∀ s x, x ∈ R.K → dist (U s x) (V s x) ≤ a * (G s).w x

variable {R G h d A} {l l' : ℝ} {U V : ℝ → X → Y}

lemma Fit.near (hU : Fit R G h d U) (hV : Fit R G h d V) :
    NearBy R G (2*h) U V := by
  intro s x hx
  rw [mul_assoc, two_mul]
  exact (dist_triangle _ _ _).trans (add_le_add ((hU s).tube hx)
    (by rw [dist_comm]; exact (hV s).tube hx))

private lemma lag (t : ℝ) (hl : l ∈ W) : t-(t-l) ∈ W := by simpa using hl

variable [CompleteSpace X]

namespace Ready

variable (hr : Ready R G h d A W)
include hr

lemma fit (hl : l ∈ W) (hU : Fit R G h d U) :
    Fit R G h d (advance R A l U) :=
  fun t => ((hr (lag t hl)).transform (hU _)).1

lemma sends (hl : l ∈ W) (hU : Fit R G h d U) (t : ℝ) :
    Sends R (A (t-l) t) (U (t-l)) (advance R A l U t) :=
  ((hr (lag t hl)).transform (hU _)).2

lemma fix (hl : l ∈ W) (hU : Fit R G h d U)
    (hs : ∀ t, Sends R (A (t-l) t) (U (t-l)) (U t)) :
    advance R A l U = U := by
  funext t
  refine (fit hr hl hU t).canon.ext (hU t).canon ?_
  intro y hy
  obtain ⟨x, hx, rfl⟩ := ((hr (lag t hl)).bij (hU _)).surjOn hy
  exact (sends hr hl hU t x hx).trans (hs t x hx).symm

lemma iter (hl : l ∈ W) (hU : Fit R G h d U) (i : ℕ) :
    Fit R G h d ((advance R A l)^[i] U) := by
  induction i with
  | zero => exact hU
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact fit hr hl ih

lemma iter_dist (hl : l ∈ W) (hh : 0 ≤ h) (hU : Fit R G h d U)
    (hV : Fit R G h d V) (i : ℕ) :
    NearBy R G ((1/2)^i * (2*h)) ((advance R A l)^[i] U) ((advance R A l)^[i] V) := by
  induction i with
  | zero => simpa using hU.near hV
  | succ i ih =>
    have h₁ := iter hr hl hU i
    have h₂ := iter hr hl hV i
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show (1/2)^(i+1) * (2*h) = (1/2)^i * (2*h) / 2 by rw [pow_succ]; ring]
    intro t
    exact (hr (lag t hl)).contract (h₂ _) (fit hr hl h₂ t) (sends hr hl h₂ t)
      (h₁ _) (sends hr hl h₁ t) (by positivity) (ih _)

omit hr in
private lemma rate (h w : ℝ) :
    Tendsto (fun i : ℕ => (1/2)^i * (2*h) * w) atTop (𝓝 0) := by
  have h0 : Tendsto (fun i : ℕ => (1/2:ℝ)^i) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_mul] using (h0.mul_const (2*h)).mul_const w

lemma iter_cauchy (hl : l ∈ W) (hh : 0 ≤ h) (hU : Fit R G h d U) (t : ℝ) (x : X) :
    CauchySeq (fun i => (advance R A l)^[i] U t x) := by
  refine cauchySeq_of_le_tendsto_0 _ ?_ (rate h ((G t).w (R.r x)))
  intro n m i hn hm
  rw [← (iter hr hl hU n t).canon x, ← (iter hr hl hU m t).canon x]
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [Function.iterate_add_apply, Function.iterate_add_apply]
  exact iter_dist hr hl hh (iter hr hl hU a) (iter hr hl hU b) i t _ (R.mem x)

lemma fix_unique (hl : l ∈ W) (hh : 0 ≤ h)
    (hU : Fit R G h d U) (hV : Fit R G h d V)
    (hu : advance R A l U = U) (hv : advance R A l V = V) : U = V := by
  funext t
  refine (hU t).canon.ext (hV t).canon fun x hx => dist_le_zero.mp ?_
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds (rate h ((G t).w x)) fun i => ?_
  simpa only [Function.iterate_fixed hu, Function.iterate_fixed hv]
    using iter_dist hr hl hh hU hV i t x hx

lemma unique (hw : W.Nonempty) (hh : 0 ≤ h)
    (hU : Solution R G h d A W U) (hV : Solution R G h d A W V) : U = V := by
  obtain ⟨l, hl⟩ := hw
  exact fix_unique hr hl hh hU.good hV.good
    (fix hr hl hU.good (fun t => hU.sends (lag t hl)))
    (fix hr hl hV.good (fun t => hV.sends (lag t hl)))

omit [CompleteSpace X] in
lemma image {s t : ℝ} (ht : t-s ∈ W) (hu : Good R (G s) h d u)
    (hf : Sends R (A s t) u v) :
    (A s t).total '' (graph u '' R.K) = graph v '' R.K := by
  have hb := (hr ht).bij hu
  have he (x) (hx : x ∈ R.K) :
      graph v ((A s t).base u x) = (A s t).total (graph u x) :=
    Prod.ext rfl (hf _ hx)
  apply Subset.antisymm
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, hb.mapsTo hx, he x hx⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := hb.surjOn hy
    exact ⟨_, ⟨_, hx, rfl⟩, (he x hx).symm⟩

lemma image_adv (hl : l ∈ W) (hU : Fit R G h d U) (t : ℝ) :
    graph (advance R A l U t) '' R.K =
      (A (t-l) t).total '' (graph (U (t-l)) '' R.K) :=
  (image hr (lag t hl) (hU _) (sends hr hl hU t)).symm

end Ready

namespace Run
variable (hr : Run R G h d A W n B)
include hr

lemma image_pair (hl : l ∈ W) (hl' : l' ∈ W) (hU : Fit R G h d U) (t : ℝ) :
    graph (advance R A l (advance R A l' U) t) '' R.K =
      (A (t-l-l') t).total '' (graph (U (t-l-l')) '' R.K) := by
  rw [Ready.image_adv hr.ready hl (Ready.fit hr.ready hl' hU),
    Ready.image_adv hr.ready hl' hU, image_image]
  apply Set.image_congr
  rintro _ ⟨x, hx, rfl⟩
  exact hr.comp (lag _ hl') (lag _ hl) hx ((hU _).tube hx)

lemma commute (hl : l ∈ W) (hl' : l' ∈ W) (hU : Fit R G h d U) :
    advance R A l (advance R A l' U) = advance R A l' (advance R A l U) := by
  funext t
  have h₁ := Ready.fit hr.ready hl (Ready.fit hr.ready hl' hU) t
  have h₂ := Ready.fit hr.ready hl' (Ready.fit hr.ready hl hU) t
  have him := hr.image_pair hl hl' hU t
  rw [sub_right_comm t, ← hr.image_pair hl' hl hU] at him
  refine h₁.canon.ext h₂.canon fun x hx => ?_
  obtain ⟨y, _, he⟩ := him.subset (mem_image_of_mem _ hx)
  have hey : y = x := congrArg Prod.fst he
  subst y
  exact congrArg Prod.snd he.symm

lemma solution_of_fix (hl : l ∈ W) (hU : Fit R G h d U)
    (hu : advance R A l U = U) : Solution R G h d A W U where
  good := hU
  sends {s t} ht := by
    have he : advance R A (t-s) U = U :=
      Ready.fix_unique hr.ready hl hr.nonneg (Ready.fit hr.ready ht hU) hU
        (by rw [hr.commute hl ht hU, hu]) hu
    simpa only [he, sub_sub_cancel] using Ready.sends hr.ready ht hU t

lemma iter_strong (hn : 0 < n) (hl : l ∈ W) (hU : Fit R G h d U)
    (hu : ∀ t, Strong R n B (U t)) (i : ℕ) :
    ∀ t, Strong R n B ((advance R A l)^[i] U t) := by
  induction i with
  | zero => exact hu
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := Ready.iter hr.ready hl hU i
    intro t
    exact hr.strong hn (lag t hl) (h _) (Ready.fit hr.ready hl h t)
      (Ready.sends hr.ready hl h t) (ih _)
end Run
end Picard

/-! ### Ascoli for slices -/

def approximants (R : Retract X) (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (n : ℕ) (B : ℝ) : Set (X → Y) :=
  {u | Canon R u ∧ Strong R n B u}

/-- Pointwise closure of a uniformly jet-bounded set. -/
def ClosedStrong (R : Retract X) (n : ℕ) (B : ℝ) (u : X → Y) : Prop :=
  u ∈ closure (approximants R Y n B)

section
variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

namespace ClosedStrong
open SmoothBranching.Extensions

lemma tends_base (hu : ClosedStrong R (n+1) B u)
    (hx : ContDiffAt ℝ (n+1 : ℕ) R.r x) :
    TendsCAt n (𝓝[approximants R Y (n+1) B] u) id u x := by
  let S := approximants R Y (n+1) B
  have : (𝓝[S] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hu
  obtain ⟨C, hc⟩ := exists_gt (jnorm (n+1) R.r x)
  let M := max (max 1 C) (budget B (n+1))
  apply TendsCAt.ascoli_of_pointwise (B := enlarge (n+1) M)
  · have hs : ∀ᶠ z in (𝓝[S] u) ×ˢ 𝓝 x, z.1 ∈ S :=
      tendsto_fst.eventually self_mem_nhdsWithin
    filter_upwards [hs,
      tendsto_snd.eventually (hx.eventually (by simp)),
      tendsto_snd.eventually (hx.continuousAt_jnorm.eventually (gt_mem_nhds hc))]
      with ⟨v,y⟩ hv hd hb
    have he : v ∘ R.r = v := funext hv.1
    have hk := hv.2.reg _ (R.mem y)
    have hj := hv.2.bound _ le_rfl _ (R.mem y)
    dsimp only [id_eq]
    rw [← he]
    exact ⟨by simpa only [Nat.cast_add, Nat.cast_one] using hk.comp _ hd,
      jcomp (le_max_of_le_left (le_max_left ..)) hk hd
        (le_max_of_le_right hj)
        (le_max_of_le_left (le_max_of_le_right hb.le))⟩
  · exact Eventually.of_forall fun y =>
      (continuous_apply y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

lemma reg (hu : ClosedStrong R (n+1) B u) : Reg R n u :=
  fun _ hx => (hu.tends_base (R.cd hx _)).contDiffAt

lemma tends {ι : Type*} {l : Filter ι} [l.NeBot] {U : ι → X → Y}
    (hu : ∀ᶠ i in l, ClosedStrong R (n+1) B (U i))
    (hv : Tendsto U l (𝓝 u)) (hx : x ∈ R.K) : TendsCAt n l U u x := by
  have hc : ClosedStrong R (n+1) B u :=
    isClosed_closure.mem_of_tendsto hv hu
  have hr := R.cd hx (n+1)
  have he := hr.eventually (by simp)
  refine ⟨hc.reg x hx, fun hk _ => ?_, fun k hk => ?_⟩
  · filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually he] with z hz hd
    exact (hz.tends_base hd).contDiffAt.of_le hk
  · intro s hs
    obtain ⟨t, ht, ht', ht''⟩ := exists_mem_nhds_isClosed_subset hs
    obtain ⟨a, ha, b, hb, hab⟩ :=
      mem_prod_iff.mp ((hc.tends_base hr).tendsto_jet k hk ht)
    obtain ⟨p, hp, hpa⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp ha
    change ∀ᶠ z in l ×ˢ 𝓝 x, D k (U z.1) z.2 ∈ s
    filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually he,
      tendsto_fst.eventually (hv.eventually (eventually_eventually_nhds.mpr hp)),
      tendsto_snd.eventually (eventually_mem_set.mpr hb)]
      with ⟨i,y⟩ hi hd hp hy
    let S := approximants R Y (n+1) B
    have : (𝓝[S] (U i)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hi
    have hj : Tendsto (fun v => D k v y) (𝓝[S] (U i)) (𝓝 (D k (U i) y)) :=
      ((hi.tends_base hd).tendsto_jet k hk).comp (tendsto_id.prodMk tendsto_const_nhds)
    refine ht'' (ht'.mem_of_tendsto hj ?_)
    filter_upwards [nhdsWithin_le_nhds hp, self_mem_nhdsWithin] with v hv hv'
    exact @hab (v,y) ⟨hpa ⟨hv,hv'⟩, hy⟩
end ClosedStrong

namespace Run

variable {U : ℝ → X → Y} {l : ℝ} (hr : Run R G h d A W (n+1) B)
include hr

/-- The finite-regularity solver, with top budget retained in the approximation sense. -/
theorem solve (hn : 1 ≤ n) :
    ∃ U, Solution R G h d A W U ∧ ∀ t, ClosedStrong R (n+1) B (U t) := by
  obtain ⟨l, hl⟩ := hr.lengths
  choose V hV hv₁ hv₂ using fun t => (hr.prepared t).seed
  let J (i : ℕ) := (advance R A l)^[i] V
  have hg (i) : Fit R G h d (J i) := Ready.iter hr.ready hl hV i
  have hs (i) (t) : J i t ∈ approximants R Y (n+1) B :=
    ⟨(hg i t).canon, hr.iter_strong (by omega) hl hV
      (fun t => ⟨hv₁ t, fun _ hi => (hv₂ t).mono hi (le_budget ..)⟩) i t⟩
  have hc (t x) : ∃ y, Tendsto (fun i => J i t x) atTop (𝓝 y) :=
    cauchySeq_tendsto_of_complete (Ready.iter_cauchy hr.ready hl hr.nonneg hV t x)
  choose U hu using hc
  have ht (t) : Tendsto (fun i => J i t) atTop (𝓝 (U t)) := tendsto_pi_nhds.mpr (hu t)
  have hc (t) : ClosedStrong R (n+1) B (U t) :=
    isClosed_closure.mem_of_tendsto (ht t)
      (Eventually.of_forall fun i => subset_closure (hs i t))
  have hj (t) {x} (hx : x ∈ R.K) :
      TendsCAt 1 atTop (fun i => J i t) (U t) x :=
    (ClosedStrong.tends (R := R) (n := n) (B := B)
      (Eventually.of_forall fun i => subset_closure (hs i t)) (ht t) hx).of_le
        (by exact_mod_cast hn)
  have hU : Fit R G h d U := by
    intro t
    refine ⟨fun x => ?_, fun _ hx => (hj t hx).contDiffAt, fun {x} hx => ?_, fun {x} hx => ?_⟩
    · exact tendsto_nhds_unique (hu t _) ((hu t x).congr fun i => ((hg i t).canon x).symm)
    · exact le_of_tendsto' ((hu t x).dist tendsto_const_nhds) (fun i => (hg i t).tube hx)
    · have hd := (hj t hx).fderiv_right (m := 0) (by simp)
      exact le_of_tendsto' ((hd.tendsto_apply tendsto_const_nhds).dist tendsto_const_nhds)
        (fun i => (hg i t).slope hx)
  refine ⟨U, hr.solution_of_fix hl hU (Ready.fix hr.ready hl hU fun t x hx => ?_), hc⟩
  let s := t-l
  let F := A s t
  have hst : t-s ∈ W := lag t hl
  have he := hr.ready hst
  have hp : Tendsto (fun i => F.total (x,J i s x)) atTop (𝓝 (F.total (x,U s x))) :=
    (he.cd hx ((hU s).tube hx)).continuousAt.tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (hu s x))
  have hy : (F.total (x,U s x)).1 ∈ R.K := he.shell.mem hx _
  have hnext := ((hj t hy).reindex (tendsto_add_atTop_nat 1)).tendsto_apply hp.fst_nhds
  refine tendsto_nhds_unique hnext (hp.snd_nhds.congr fun i => ?_)
  have hJ : J (i+1) = advance R A l (J i) := Function.iterate_succ_apply' ..
  rw [hJ]
  exact (Ready.sends hr.ready hl (hg i) t _ hx).symm

theorem closed (hn : 1 ≤ n) (hu : Solution R G h d A W U) (t : ℝ) :
    ClosedStrong R (n+1) B (U t) := by
  obtain ⟨_, hs, hc⟩ := hr.solve hn
  rw [Ready.unique hr.ready hr.lengths hr.nonneg hu hs]
  exact hc _

end Run

end

/-! ### Miscellaneous API -/

lemma Good.mono (hu : Good R g h d u) {h' d' : ℝ} (hh : h ≤ h') (hd : d ≤ d')
    (hw : ∀ x ∈ R.K, 0 ≤ g.w x) : Good R g h' d' u where
  canon := hu.canon
  reg := hu.reg
  tube hx := (hu.tube hx).trans (mul_le_mul_of_nonneg_right hh (hw _ hx))
  slope hx := (hu.slope hx).trans hd

variable {U V : ℝ → X → Y}

lemma Solution.unique [CompleteSpace X] (hu : Solution R G h d A W U)
    (hr : Ready R G h d A W) (hw : W.Nonempty) (h0 : 0 ≤ h)
    {h' d' : ℝ} (hv : Solution R G h' d' A W V)
    (hh : h' ≤ h) (hd : d' ≤ d) : U = V := by
  refine hr.unique hw h0 hu ⟨fun t => (hv.good t).mono hh hd ?_, hv.sends⟩
  obtain ⟨l, hl⟩ := hw
  exact fun _ => (hr (lag t hl)).w'

lemma Solution.periodic [CompleteSpace X] (hu : Solution R G h d A W U)
    (hr : Ready R G h d A W) (hw : W.Nonempty) (h0 : 0 ≤ h)
    {P : ℝ} (hg : Function.Periodic G P) (ha : ∀ s t, A (s+P) (t+P) = A s t) :
    Function.Periodic U P := by
  have hv : Solution R G h d A W (fun t => U (t+P)) :=
    ⟨fun t => hg t ▸ hu.good _, fun {s t} ht =>
      (ha s t) ▸ hu.sends (by simpa using ht)⟩
  exact congrFun (hr.unique hw h0 hv hu)

lemma Contract.height (hc : Contract R g g' h d F) (hh : 0 ≤ h) (hd : 0 ≤ d)
    (hv : Reg R 1 g'.f)
    (hx : x ∈ R.K) {z : Y} (hz : g.tube h x z)
    (herr : ‖F.dev g'.f x (g.f x)‖ ≤ h / 2 * g'.w (F.p (x,z))) :
    g'.tube h (F.p (x,z)) (F.q (x,z)) := by
  have h₀ : g.tube h x (g.f x) := by
    rw [Gauge.tube, dist_self]
    exact mul_nonneg hh (hc.w hx)
  have hb := hc.bound hv (fun _ _ => by rwa [Gauge.slope, dist_self]) hx hz h₀ hh hz
  rw [dist_eq_norm] at hb
  rw [Gauge.tube, dist_eq_norm]
  change ‖F.dev _ _ _‖ ≤ _
  refine (norm_le_norm_add_norm_sub' _ (F.dev g'.f x (g.f x))).trans
    ((add_le_add herr hb).trans ?_)
  rw [← add_mul, add_halves]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.GGT
