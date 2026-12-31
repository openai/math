module

public import OAI.ArithmeticGeometry.Langlands.LAND.Local.Layout
import OAI.NumberTheory.Langlands.CAT0Basic

/-! # Sampling slot clouds more and more accurately -/

@[expose] public section

noncomputable section
namespace OAI.ArithmeticGeometry.Langlands.LAND.Local

open NumberTheory.Langlands

open ArithmeticIntersections _root_.Filter _root_.Topology
open scoped Ac
open Measurements Slot ProbabilityTheory
open scoped NNRat

variable {D : Ac.{0}} [Tensor D] [Rows D] [QLinear D] (S : LMS D)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I J : Type} {c : Clock I} (L : Layout c) (V : UFrame J) (σ : J → I)

structure Samples where
  refines : Tendsto σ V.f c.U.f
  z (j : J) : Cloud S E (L.len (σ j))
  Y : J → Finset E
  strikes : J → Finset ℝ
  bound : J → ℕ
  ε : J → ℝ
  gates (j : J) : Gates (L.len (σ j))
  good j : (z j).Good (Y j) (strikes j) (bound j) (ε j) (gates j)
  labels y : ∀ᶠ j in V.f, L.scale (σ j) • y ∈ Y j
  calls k : ∀ᶠ j in V.f, k ∈ strikes j
  slots (t u) : ∀ᶠ j in V.f, L.n t (σ j) + L.n u (σ j) ≤ bound j
  lim : Tendsto ε V.f (𝓝 0)
  admits (t) (g : Layout.Gate c t) :
    ∀ᶠ j in V.f, ∀ h : L.Ok t (σ j), L.gate h g ∈ gates j _

variable {S E L V σ}

namespace Samples

open Probability.Langlands

variable (Z : Samples S E L V σ)

def raw (t : ℚ≥0) (y : E) (j : J) : S ((Z.z j).A.reps (L.idx t (σ j))) :=
  (Z.z j).x _ (L.scale (σ j) • y)

def root (t : ℚ≥0) (j : J) : S ((Z.z j).A.reps (L.idx t (σ j))) :=
  S.rep _ (Z.z j).center

def left (t u : ℚ≥0) (y : E) (j : J) :
    S ((Z.z j).A.reps (L.idx t (σ j) × L.idx u (σ j))) :=
  (Z.z j).left _ _ (L.scale (σ j) • y)

def right (t u : ℚ≥0) (y : E) (j : J) :
    S ((Z.z j).A.reps (L.idx t (σ j) × L.idx u (σ j))) :=
  (Z.z j).right _ _ (L.scale (σ j) • y)

def both (t u : ℚ≥0) (y : E) (j : J) :
    S ((Z.z j).A.reps (L.idx t (σ j) × L.idx u (σ j))) :=
  (Z.z j).both _ _ (L.scale (σ j) • y)

lemma fits (t : ℚ≥0) : ∀ᶠ j in V.f, L.n t (σ j) ≤ Z.bound j :=
  (Z.slots t t).mono fun _ h => (Nat.le_add_right ..).trans h

include Z in
lemma ok (t : ℚ≥0) : ∀ᶠ j in V.f, L.Ok t (σ j) :=
  Z.refines.eventually (L.ae t)

private lemma cal_eq {i : I} {t : ℚ≥0} (h : L.Ok t i) (y : E) :
    L.n t i * ‖L.scale i • y‖ ^ 2 = varSq t y := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_assoc, L.cal h, varSq]

omit [Tensor D] [Rows D] [QLinear D] in
lemma squeeze {δ f g : J → ℝ} {a : ℝ}
    (hd : Tendsto δ V.f (𝓝 0)) (hg : Tendsto g V.f (𝓝 a))
    (h : ∀ᶠ j in V.f, |f j - g j| ≤ δ j) : Tendsto f V.f (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hd)
  filter_upwards [h] with j hj
  rwa [dist_comm, Real.dist_eq]

private lemma squeezeSq {f : J → ℝ} {a : ℝ} (nn : ∀ j, 0 ≤ f j)
    (h : ∀ᶠ j in V.f, |f j ^ 2 - a| ≤ Z.ε j) : Tendsto f V.f (𝓝 (√a)) :=
  (squeeze Z.lim tendsto_const_nhds h).sqrt.congr fun j => Real.sqrt_sq (nn j)

lemma radius_lim (t : ℚ≥0) (y : E) :
    Tendsto (fun j => dist (Z.raw t y j) (Z.root t j)) V.f (𝓝 (radius t y)) := by
  refine Z.squeezeSq (fun _ => dist_nonneg) ?_
  filter_upwards [Z.ok t, Z.fits t, Z.labels y] with j ok k yj
  rw [← cal_eq ok]
  exact (Z.good j).radius k yj

lemma horiz (t : ℚ≥0) (y z : E) :
    Tendsto (fun j => dist (Z.raw t y j) (Z.raw t z j)) V.f (𝓝 (radius t (y-z))) := by
  refine Z.squeezeSq (fun _ => dist_nonneg) ?_
  filter_upwards [Z.ok t, Z.fits t, Z.labels y, Z.labels z] with j ok k yj zj
  rw [← cal_eq ok, smul_sub]
  exact (Z.good j).horiz k yj zj

lemma orth (t u : ℚ≥0) (y z : E) :
    Tendsto (fun j => dist (Z.left t u y j) (Z.right t u z j)) V.f
      (𝓝 (√(varSq t y + varSq u z))) := by
  refine Z.squeezeSq (fun _ => dist_nonneg) ?_
  filter_upwards [Z.ok t, Z.ok u, Z.slots t u, Z.labels y, Z.labels z] with j ot ou k yj zj
  rw [← cal_eq ot, ← cal_eq ou]
  exact (Z.good j).disjoint k yj zj

lemma call (t : ℚ≥0) (y : E) (r : ℝ) :
    Tendsto (fun j => gap (Z.right t t y j) (shift (Z.left t t y j) r)) V.f
      (𝓝 (callPayoff (gaussianReal 0 (2 * varSq t y).toNNReal) r)) := by
  refine squeeze Z.lim tendsto_const_nhds ?_
  filter_upwards [Z.ok t, Z.slots t t, Z.labels y, Z.calls r] with j ok k yj rj
  rw [← cal_eq ok, ← mul_assoc]
  exact (Z.good j).gaussian k yj rj

lemma blip (t) (y : E) (g : Layout.Gate c t) :
    ∀ᶠ j in V.f, ∀ h : L.Ok t (σ j),
      dist (S.gate (L.gate h g) (Z.raw t y j)) (Z.raw t y j) ≤ Z.ε j := by
  filter_upwards [Z.fits t, Z.labels y, Z.admits t g] with j k yj gj h
  rw [dist_comm]
  exact (Z.good j).gate k yj (gj h)

lemma combine (t u : ℚ≥0) (y : E) :
    Tendsto (fun j => dist (Z.left t u y j) (Z.both t u ((1/2 : ℝ) • y) j))
      V.f (𝓝 (radius (t+u) y / 2)) ∧
    Tendsto (fun j => dist (Z.right t u y j) (Z.both t u ((1/2 : ℝ) • y) j))
      V.f (𝓝 (radius (t+u) y / 2)) := by
  have h := (Z.orth t u y y).const_mul (1/2)
  rw [← varSq_add, ← radius, one_div_mul_eq_div] at h
  have hmid : ∀ᶠ j in V.f, dist (Z.both t u ((1/2 : ℝ) • y) j)
      (interp (Z.left t u y j) (Z.right t u y j) (1/2)) ≤ Z.ε j := by
    filter_upwards [Z.slots t u, Z.labels y, Z.labels ((1/2 : ℝ) • y)] with j k yj yj'
    rw [both, smul_comm]
    rw [smul_comm] at yj'
    exact (Z.good j).merge k yj yj'
  have a : 0 ≤ (1/2 : ℝ) := by norm_num
  have b : (1/2 : ℝ) ≤ 1 := by norm_num
  constructor
  · refine squeeze Z.lim h ?_
    filter_upwards [hmid] with j hj
    rw [dist_comm, ← dist_interp_left _ _ a b]
    exact (abs_dist_sub_le ..).trans hj
  · refine squeeze Z.lim h ?_
    filter_upwards [hmid] with j hj
    have k := dist_interp_right (Z.left t u y j) (Z.right t u y j) a b
    rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at k
    rw [dist_comm, ← k]
    exact (abs_dist_sub_le ..).trans hj

end Samples
end OAI.ArithmeticGeometry.Langlands.LAND.Local
