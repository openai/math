module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat.Order
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcBounds
import Mathlib.Analysis.Calculus.MeanValue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.CalcPolyAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Moderate cubes

Basic finite-difference estimates over a negligible step, for quantities in
normed spaces (e.g. coefficient, seam or functional spaces). `CubeModt` is
stable under composition by C² maps at convergent centers, and more
generally `PolyAt` maps.
For symbol-valued cubes see instead `CubePoly`.

The key trick: to check a mixed divided difference is moderate it suffices
to give a moderate linear approximation (e.g. tangent at center) with
error `δ²` times moderate at each vertex independently. This is also the
proof of the secant estimate `CubeModt.post_secant` allowing one to
transfer a moderate error comparison between two cubes *with a gain factor*.

-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat

set_option autoImplicit false
open scoped Accelerate FastAdditive

open scoped ContDiff
open Filter Topology

namespace Cube

variable {E F : Type*} [AddCommGroup E] [AddCommGroup F]
  [Module ℝ E] [Module ℝ F]
variable (δ : ℝ)

lemma map_diff {L : Type*} [FunLike L E F] [LinearMapClass L ℝ E F]
    (f : L) (x : Cube E) (i j : Slot) :
    f (diff δ x i j) = diff δ (fun i j => f (x i j)) i j := by
  cases i <;> cases j <;> simp [diff, diff1]

lemma diff_add (x y : Cube E) (i j : Slot) :
    diff δ (fun i j => x i j + y i j) i j = diff δ x i j + diff δ y i j := by
  cases i <;> cases j <;> simp [diff, diff1, add_sub_add_comm]

lemma diff_sub (x y : Cube E) (i j : Slot) :
    diff δ (fun i j => x i j - y i j) i j = diff δ x i j - diff δ y i j := by
  exact eq_sub_iff_add_eq.mpr ((diff_add δ (x - y) y i j).symm.trans
    (show diff δ ((x - y) + y) i j = diff δ x i j by rw [sub_add_cancel]))

lemma diff_smul (x : Cube E) (c : ℝ) (i j : Slot) :
    diff δ (fun i j => c • x i j) i j = c • diff δ x i j :=
  (map_diff δ (c • (LinearMap.id : E →ₗ[ℝ] E)) x i j).symm

lemma diff_prod (x : Cube E) (y : Cube F) (i j : Slot) :
    diff δ (fun i j => (x i j, y i j)) i j = (diff δ x i j, diff δ y i j) := by
  cases i <;> cases j <;> rfl

lemma diff_apply {ι : Type*} (x : Cube (ι → E)) (i j : Slot) (a : ι) :
    diff δ (fun i j => x i j a) i j = diff δ x i j a := by
  cases i <;> cases j <;> rfl

lemma diff_const (a : E) (i j : Slot) :
    diff δ (fun _ _ => a) i j = if i = none ∧ j = none then a else 0 := by
  cases i <;> cases j <;> simp [diff, diff1]

end Cube

namespace CubeModt
open Scale

variable {K : Scale} {δ : ℋ ℝ}

section

variable {E F : ℋ (Type*)} [∀ [Cur], NormedAddCommGroup E]
  [∀ [Cur], NormedSpace ℝ E] [∀ [Cur], NormedAddCommGroup F]
  [∀ [Cur], NormedSpace ℝ F]

variable {x y : ℋ (Cube E)} {z : ℋ (Cube F)}

lemma congr (hx : CubeModt K δ x) (e : Ev (x = y)) :
    CubeModt K δ y :=
  fun i j => (hx i j).congr (by evt [e]; rw [e])

lemma pure {a : ℋ E} (ha : K.Modt a) :
    CubeModt K δ (fun _ _ => a) := by
  intro i j
  simp only [Cube.diff_const]
  split
  · exact ha
  · exact Modt.zero

lemma zero : CubeModt K δ (fun _ _ => (0 : E)) := pure Modt.zero

lemma center (hx : CubeModt K δ x) : K.Modt (x none none) := hx none none

lemma add (hx : CubeModt K δ x) (hy : CubeModt K δ y) :
    CubeModt K δ (fun i j => x i j + y i j) := by
  intro i j; simp only [Cube.diff_add]
  exact (hx i j).add (hy i j)

lemma sub (hx : CubeModt K δ x) (hy : CubeModt K δ y) :
    CubeModt K δ (fun i j => x i j - y i j) := by
  intro i j; simp only [Cube.diff_sub]
  exact (hx i j).sub (hy i j)

lemma prod (hx : CubeModt K δ x) (hz : CubeModt K δ z) :
    CubeModt K δ (fun i j => (x i j, z i j)) := by
  intro i j; simp only [Cube.diff_prod]
  exact (hx i j).prodMk (hz i j)

lemma linear (hx : CubeModt K δ x) {L : ℋ (E →L[ℝ] F)} (hL : K.Modt L) :
    CubeModt K δ (fun i j => L (x i j)) := by
  intro i j; simp only [← Cube.map_diff]
  exact (hL.norm.mul (hx i j).norm).mono_norm (.all fun {_} => L.le_opNorm _)

lemma pi {ι : Type*} [Fintype ι] {x : ℋ (Cube (ι → E))}
    (hx : ∀ a, CubeModt K δ (fun i j => x i j a)) :
    CubeModt K δ x := by
  intro i j
  simp only [CubeModt, Cube.diff_apply] at hx
  apply (Modt.sum Finset.univ (fun a _ => (hx a i j).norm)).mono_norm
  apply Ev.all
  intro
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr
    (fun a => Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a))

private lemma scale {c : ℋ ℝ} {a : ℋ E} (hc : K.Modt c) (ha : K.Modt a) :
    K.Modt (c • a) :=
  (hc.norm.mul ha.norm).mono_norm (.all fun {_} => (norm_smul ..).le)

lemma mul_const (hx : CubeModt K δ x) {c : ℋ ℝ} (hc : K.Modt c) :
    CubeModt K δ (fun i j => c • x i j) := by
  intro i j; simp only [Cube.diff_smul]
  exact scale hc (hx i j)

lemma slope_col (hx : CubeModt K δ x) (hs : IsStep K δ) (i : Slot) (j : Bool) :
    K.Modt (δ⁻¹ • (x i (some j) - x i none)) := by
  cases i with
  | none => exact hx none (some j)
  | some i =>
    apply ((scale hs.negl.modt (hx (some i) (some j))).add (hx none (some j))).congr
    evt [hs.positive] with h
    simp [Cube.diff, Cube.diff1, h.ne']

lemma slope (hx : CubeModt K δ x) (hs : IsStep K δ) (i j : Slot) :
    K.Modt (δ⁻¹ • (x i j - x none none)) := by
  have h : K.Modt (δ⁻¹ • (x i none - x none none)) := by
    cases i with
    | none => simp only [sub_self, smul_zero]; exact Modt.zero
    | some i => exact hx (some i) none
  cases j with
  | none => exact h
  | some j =>
    exact ((hx.slope_col hs i j).add h).congr (.all fun {_} => by
      rw [← smul_add, sub_add_sub_cancel])

lemma negl (hx : CubeModt K δ x) (hs : IsStep K δ) (i j : Slot) :
    K.Negl (x i j - x none none) := by
  apply (hs.negl.norm.mul_modt (hx.slope hs i j).norm).mono_norm
  evt [hs.positive] with h
  rw [← norm_smul, smul_inv_smul₀ h.ne']

/-- Second order errors preserve moderate jets. -/
lemma of_small (hs : IsStep K δ) (hx : ∀ i j : Slot, K.Modt (δ⁻¹ • δ⁻¹ • x i j)) :
    CubeModt K δ x := by
  have relax {a : ℋ E} (ha : K.Modt (δ⁻¹ • a)) : K.Modt a := by
    apply (scale hs.negl.modt ha).congr
    evt [hs.positive] with e
    rw [smul_inv_smul₀ e.ne']
  have h i j := relax (hx i j)
  rintro (_ | i) (_ | j) <;> simp only [Cube.diff, Cube.diff1, smul_sub]
  · exact relax (h _ _)
  · exact (h _ _).sub (h _ _)
  · exact (h _ _).sub (h _ _)
  · exact ((hx _ _).sub (hx _ _)).sub ((hx _ _).sub (hx _ _))

lemma approx (hx : CubeModt K δ x) (hs : IsStep K δ)
    (h : ∀ i j : Slot, K.Modt (δ⁻¹ • δ⁻¹ • (y i j - x i j))) :
    CubeModt K δ y :=
  ((of_small (x := fun i j => y i j - x i j) hs h).add hx).congr
    (.all fun {_} => funext fun _ => funext fun _ => sub_add_cancel ..)

open Metric

/-- Two-point Taylor estimate, with moderate constant. -/
lemma remainder {p a b : ℋ E} {f : ℋ (E → F)}
    (hf : K.PolyAt 2 f p) (ha : K.Negl (a - p)) (hb : K.Negl (b - p)) :
    ∃ c : ℋ ℝ, K.Modt c ∧ Ev (‖f a - f b - fderiv ℝ f p (a - b)‖ ≤
      c * (‖a - p‖ + ‖b - p‖) * ‖a - b‖) := by
  have hd : K.PolyAt 1 (fderiv ℝ f) p := hf.fderiv le_rfl
  obtain ⟨r, t, h₁⟩ := monad_mvt (fun _ hy => (hd.transfer hy).has le_rfl)
  obtain ⟨s, h₂⟩ := monad_overspill
    (p := fun x => HasFDerivAt f (fderiv ℝ f x) x)
    (fun _ hy => ((hf.transfer hy).has (by norm_num)).1)
  refine ⟨_, (K.pow_mag t).bd.modt, ?_⟩
  -- Work in the negligible closed ball of this radius (both bounds apply there).
  let d : ℋ ℝ := ‖a - p‖ + ‖b - p‖
  have small (u : ℝ) : Ev (d ≤ K.val ^ u) := by
    have hd : K.Negl (d - 0) := by simpa only [sub_zero] using ha.norm.add hb.norm
    evt [hd.ev_ball u] with h
    exact (le_abs_self _).trans (by simpa [Real.dist_eq] using (mem_ball.mp h).le)
  evt [h₁, h₂, small r, small s] with h₁ h₂ hr hs
  have hx : a ∈ closedBall p d :=
    mem_closedBall_iff_norm.mpr (le_add_of_nonneg_right (norm_nonneg _))
  have hy : b ∈ closedBall p d :=
    mem_closedBall_iff_norm.mpr (le_add_of_nonneg_left (norm_nonneg _))
  refine (convex_closedBall p d).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x h => (h₂ x (closedBall_subset_closedBall hs h)).hasFDerivWithinAt) ?_ hy hx
  intro x h
  exact (h₁ x (closedBall_subset_closedBall hr h) p
    (mem_closedBall_self (Real.rpow_nonneg K.pos.le _))).trans <|
    mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp h) (Real.rpow_nonneg K.pos.le _)

/-- If two moderate cubes with the same center coincide up to a stronger
tolerance, this remains so after smooth composition. `c` may be arbitrarily
large, e.g. `δ⁻¹`. -/
lemma post_secant (hx : CubeModt K δ x) (hy : CubeModt K δ y)
    (hs : IsStep K δ) (he : Ev (x none none = y none none))
    {c : ℋ ℝ} (hc : CubeModt K δ (fun i j => c • (x i j - y i j)))
    {f : ℋ (E → F)} (hf : K.PolyAt 2 f (x none none)) :
    CubeModt K δ (fun i j => c • (f (x i j) - f (y i j))) := by
  -- Approximate at every vertex by pushing through the derivative at the center.
  apply (hc.linear (hf.has (by norm_num)).2).approx hs
  intro i j
  let a : ℋ E := x i j - x none none
  let b : ℋ E := y i j - y none none
  let d : ℋ E := c • (x i j - y i j)
  have ha : K.Modt (δ⁻¹ • a) := hx.slope hs i j
  have hb : K.Modt (δ⁻¹ • b) := hy.slope hs i j
  have hd : K.Modt (δ⁻¹ • d) :=
    (hc.slope hs i j).congr (by evt [he]; rw [he, sub_self, smul_zero, sub_zero])
  obtain ⟨r, hr, hh⟩ := remainder (b := y i j) hf (hx.negl hs i j)
    ((hy.negl hs i j).congr (by evt [he]; rw [he]))
  apply ((hr.mul (ha.norm.add hb.norm)).mul hd.norm).mono_norm
  -- The gain factor goes on the last factor, controlled by `hd` above.
  evt [he, hh]
  rw [map_smul, ← smul_sub, smul_smul, smul_smul, norm_smul]
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans (le_of_eq ?_)
  simp only [a, b, d, ← he, norm_smul, norm_mul]
  ring

lemma post_poly (hx : CubeModt K δ x) (hs : IsStep K δ)
    {f : ℋ (E → F)} (hf : K.PolyAt 2 f (x none none)) :
    CubeModt K δ (fun i j => f (x i j)) := by
  have h := pure (δ := δ) hx.center
  apply ((hx.post_secant h hs (Ev.all (by intros; rfl)) (c := 1)
    (by simpa only [one_smul] using hx.sub h) hf).add (pure hf.val)).congr
  apply Ev.all
  intro; funext i j
  rw [one_smul, sub_add_cancel]

lemma apply {L : ℋ (Cube (E →L[ℝ] F))}
    (hL : CubeModt K δ L) (hx : CubeModt K δ x) (hs : IsStep K δ) :
    CubeModt K δ (fun i j => L i j (x i j)) := by
  have hip := hL.prod hx
  have h := PolyAt.id (n := 2) hip.center
  exact (hip.post_poly hs (h.fst.clm_apply h.snd) :)

end

/-! ### Fixed-space versions -/

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {x : ℋ (Cube E)}

lemma cv (hx : CubeModt K δ x) (hs : IsStep K δ) {p : E}
    (hc : Cv (x none none) p) (i j : Slot) :
    Cv (x i j) p :=
  cv_transfer hc (hx.negl hs i j)

lemma const (a : E) : CubeModt K δ (fun _ _ => a) :=
  pure (.of_cv tendsto_const_nhds)

lemma clm (hx : CubeModt K δ x) (L : E →L[ℝ] F) :
    CubeModt K δ (fun i j => L (x i j)) :=
  hx.linear (.of_cv tendsto_const_nhds)

lemma post (hx : CubeModt K δ x) (hs : IsStep K δ) {p : E}
    (hc : Cv (x none none) p) {f : E → F} (hf : ContDiffAt ℝ 2 f p) :
    CubeModt K δ (fun i j => f (x i j)) :=
  hx.post_poly hs (.of_cv hf hc)

end CubeModt

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Beat
