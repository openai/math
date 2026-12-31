module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.InjectiveBox
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Division.ManDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant

/-!
# Arrays

For an arbitrary index set, pointwise operations between arrays (ℓ∞) with
finite-dimensional fibers preserve smooth dependence provided one has
smoothness on the closure of the range. This is useful in proving smooth
dependence into spaces whose norms involve suprema, e.g. weighted Hölder
spaces.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section
open scoped FastInstances FastInstances.Normed

section
namespace InjectiveBox.Fast
variable (ι E : Type) [NormedAddCommGroup E]

@[reducible] scoped instance (priority := 1001) :
    NormedAddCommGroup (InjectiveBox ι E) := by infer_instance

@[reducible] scoped instance (priority := 1001) [NormedSpace ℝ E] :
    NormedSpace ℝ (InjectiveBox ι E) := by infer_instance

end InjectiveBox.Fast
end

open scoped InjectiveBox.Fast

section
namespace InjectiveBox

open scoped ContDiff Topology
open Filter Set

variable {ι E F : Type}
variable [NormedAddCommGroup E] [NormedAddCommGroup F]

def ofFn (f : ι → E) : InjectiveBox ι E :=
  open scoped Classical in if h : ∃ C, ∀ i, ‖f i‖ ≤ C then mk f h else 0

lemma ofFn_eq {f : ι → E} (h : ∃ C, ∀ i, ‖f i‖ ≤ C) (i) : ofFn f i = f i := by
  rw [ofFn, dite_eq_left h]; rfl

def hull (x : InjectiveBox ι E) := closure (range x)

lemma apply_hull (x : InjectiveBox ι E) (i) : x i ∈ hull x := subset_closure (mem_range_self _)

lemma hull_bound {x : InjectiveBox ι E} {e} (he : e ∈ hull x) : ‖e‖ ≤ ‖x‖ :=
  (isClosed_le continuous_norm continuous_const).closure_subset_iff.mpr
    (range_subset_iff.mpr (norm_apply_le x)) he

lemma hull_compact [ProperSpace E] (x : InjectiveBox ι E) : IsCompact (hull x) :=
  (isCompact_closedBall 0 ‖x‖).of_isClosed_subset isClosed_closure fun _ he => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hull_bound he

lemma dist_apply_le (x y : InjectiveBox ι E) (i) : dist (x i) (y i) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_apply_le (x-y) i

lemma eventually_hull [ProperSpace E] {x : InjectiveBox ι E} {p : E → Prop}
    (h : ∀ e ∈ hull x, ∀ᶠ z in 𝓝 e, p z) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ hull y, p z := by
  obtain ⟨δ,hδ,hs⟩ := (hull_compact x).exists_cthickening_subset_open
    (isOpen_interior (s := {z | p z})) (fun _ he => mem_interior_iff_mem_nhds.mpr (h _ he))
  filter_upwards [Metric.closedBall_mem_nhds x hδ] with y hy
  have hsub : hull y ⊆ Metric.cthickening δ (hull x) :=
    closure_minimal (range_subset_iff.mpr fun i =>
      Metric.mem_cthickening_of_dist_le _ _ _ _ (apply_hull x i) ((dist_apply_le ..).trans hy))
      Metric.isClosed_cthickening
  exact fun _ hz => interior_subset (hs (hsub hz))

lemma hull_of_continuous {x : InjectiveBox ι E} {y : InjectiveBox ι F} {f : E → F}
    (hf : ContinuousOn f (hull x)) (e : ∀ i, f (x i) = y i) : MapsTo f (hull x) (hull y) :=
  (show MapsTo f (range x) (range y) from by rintro _ ⟨i,rfl⟩; exact ⟨i,(e i).symm⟩)
    |>.closure_of_continuousOn hf

def map (f : E → F) (x : InjectiveBox ι E) : InjectiveBox ι F :=
  ofFn (fun i => f (x i))

lemma map_apply [ProperSpace E] {f : E → F} {x : InjectiveBox ι E}
    (hf : ContinuousOn f (hull x)) (i) : map f x i = f (x i) := by
  obtain ⟨C,hC⟩ := (hull_compact x).exists_bound_of_continuousOn hf
  exact ofFn_eq ⟨C, fun _ => hC _ (apply_hull _ _)⟩ i

lemma eventually_map [ProperSpace E] {f : E → F} {x : InjectiveBox ι E}
    (hf : ∀ e ∈ hull x, ∀ᶠ z in 𝓝 e, ContinuousAt f z) :
    ∀ᶠ y in 𝓝 x, ∀ i, map f y i = f (y i) := by
  filter_upwards [eventually_hull hf] with _ c
  exact map_apply (fun _ hz => (c _ hz).continuousWithinAt)

lemma continuous_map [ProperSpace E] {f : E → F} (hf : Continuous f) :
    Continuous (map (ι := ι) f) := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.continuousAt_iff.mpr fun ε hε => ?_
  obtain ⟨δ,hδ,u⟩ := Metric.mem_uniformity_dist.mp
    ((hull_compact x).uniformContinuousAt_of_continuousAt f (fun _ _ => hf.continuousAt)
      (Metric.dist_mem_uniformity (half_pos hε)))
  refine ⟨δ,hδ,fun {y} hy => ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine (norm_le (half_pos hε).le (fun i => ?_)).trans_lt (half_lt_self hε)
  change ‖map f x i - map f y i‖ ≤ _
  rw [map_apply hf.continuousOn, map_apply hf.continuousOn, ← dist_eq_norm]
  rw [dist_comm] at hy
  exact le_of_lt (u ((dist_apply_le x y i).trans_lt hy) (apply_hull x i))

variable [NormedSpace ℝ E] [NormedSpace ℝ F]

def const : E →L[ℝ] InjectiveBox ι E :=
  family (fun _ => .id ℝ E) zero_le_one (fun _ =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun _ => (one_mul _).ge))

@[simp] lemma const_apply (x : E) (i : ι) : const x i = x := rfl

def pair : (InjectiveBox ι E × InjectiveBox ι F) →L[ℝ] InjectiveBox ι (E × F) :=
  family (fun i => (proj ℝ i).prodMap (proj ℝ i)) zero_le_one (fun i =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
      rw [one_mul]; exact max_le_max (norm_apply_le x.1 i) (norm_apply_le x.2 i)))

@[simp] lemma pair_apply (x : InjectiveBox ι E × InjectiveBox ι F) (i) :
    pair x i = (x.1 i, x.2 i) := rfl

lemma bound_diag (f : InjectiveBox ι (E →L[ℝ] F)) (i) :
    ‖(f i).comp (proj ℝ i)‖ ≤ ‖f‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x =>
    ((f i).le_opNorm (x i)).trans
      (mul_le_mul (norm_apply_le f i) (norm_apply_le x i) (norm_nonneg _) (norm_nonneg _))

def diag : InjectiveBox ι (E →L[ℝ] F) →L[ℝ] (InjectiveBox ι E →L[ℝ] InjectiveBox ι F) :=
  let L : InjectiveBox ι (E →L[ℝ] F) →ₗ[ℝ] (InjectiveBox ι E →L[ℝ] InjectiveBox ι F) := {
    toFun f := family _ (norm_nonneg _) (bound_diag f)
    map_add' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl)
    map_smul' _ _ := ContinuousLinearMap.ext fun _ => lp.ext (funext fun _ => rfl) }
  L.mkContinuous 1 fun f => by
    rw [one_mul]
    exact norm_family _ (norm_nonneg _) (bound_diag f)

@[simp] lemma diag_apply (f : InjectiveBox ι (E →L[ℝ] F)) (x) (i) :
    diag f x i = f i (x i) := rfl

variable [FiniteDimensional ℝ E] [CompleteSpace F]

private lemma hasFDerivAt_map {f : E → F} (hf : ContDiff ℝ 1 f) (x : InjectiveBox ι E) :
    HasFDerivAt (map f) (diag (map (fderiv ℝ f) x)) x := by
  obtain ⟨S,c,e,d⟩ := PDE.exists_secant_on (n := 0) isClosed_univ isOpen_univ
    Subset.rfl hf.contDiffOn
  let T (y : InjectiveBox ι E) := diag (map S (pair (y,x)))
  have ct : Continuous T :=
    diag.continuous.comp ((continuous_map c.continuous).comp
      (pair.continuous.comp (continuous_id.prodMk continuous_const)))
  have eT (y) : map f y - map f x = T y (y-x) := by
    ext i
    change map f y i - map f x i = _
    simp only [T, map_apply hf.continuous.continuousOn, diag_apply,
      map_apply c.continuous.continuousOn, pair_apply]
    exact e (y i) trivial (x i) trivial
  have eq : T x = diag (map (fderiv ℝ f) x) := by
    unfold T
    refine congrArg diag ?_
    refine lp.ext (funext fun i => ?_)
    rw [map_apply c.continuous.continuousOn, pair_apply, d _ trivial,
      map_apply (hf.continuous_fderiv (by decide)).continuousOn]
  rw [← eq, hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [ct.continuousAt (Metric.closedBall_mem_nhds (T x) hε)] with y hy
  rw [eT, ← sub_apply]
  exact (T y - T x).le_of_opNorm_le (by rwa [← dist_eq_norm]) _

lemma smooth_map_global {n : ℕ} {f : E → F} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (map (ι := ι) f) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero] at *
    exact continuous_map hf
  | succ n ih =>
    rw [Nat.cast_succ] at *
    rw [contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, diag.contDiff.comp (ih (hf.fderiv_right le_rfl)),
      hasFDerivAt_map (hf.of_le (by simp))⟩

lemma smooth_map {x : InjectiveBox ι E} {f : E → F}
    (hf : ∀ e ∈ hull x, ContDiffAt ℝ ∞ f e) : ContDiffAt ℝ ∞ (map f) x := by
  refine contDiffAt_infty.mpr fun n => ?_
  let s := {e | ContDiffAt ℝ n f e}
  have o : IsOpen s := isOpen_iff_mem_nhds.mpr fun _ he =>
    ContDiffAt.eventually he (by simp)
  obtain ⟨g,hg,eq⟩ := PDE.exists_global_contDiff (n := (n : ℕ∞ω))
    (WithTop.coe_le_coe.mpr (show (n : ℕ∞) ≤ ⊤ from le_top))
    (hull_compact x).isClosed o
    (fun _ h => contDiffAt_infty.mp (hf _ h) n)
    (show ContDiffOn ℝ n f s from fun _ h => ContDiffAt.contDiffWithinAt h)
  refine (smooth_map_global hg).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [eventually_hull (p := fun z => g z = f z) eq] with y hy
  exact congrArg ofFn (funext fun i => (hy _ (apply_hull y i)).symm)

omit [CompleteSpace F] in
lemma smooth_eventually_map {x : InjectiveBox ι E} {f : E → F}
    (hf : ∀ e ∈ hull x, ContDiffAt ℝ ∞ f e) :
    ∀ᶠ y in 𝓝 x, ∀ i, map f y i = f (y i) :=
  eventually_map fun e h =>
    (((hf e h).of_le (show 0 ≤ _ by simp)).eventually (by simp)).mono fun _ a => a.continuousAt

end InjectiveBox
end

section
namespace ADS.Ext.Ell.Engine

open scoped ContDiff Topology
open Filter Set

/-! ## Arrays on grids

Each index has two points. An array stores values at these points in the
form (value at the first point, divided difference). The weight in the
difference quotient could correspond to e.g. a Hölder power of distance
on some scale.
-/

structure GapGrid (ι : Type) where
  gap : ι → ℝ
  good : ∀ i, gap i ∈ Ioc (0 : ℝ) 1

abbrev GapGrid.Space {ι : Type} (_ : GapGrid ι) (E : Type) [NormedAddCommGroup E] :=
  InjectiveBox ι (E × E)

namespace GapGrid

variable {ι E F : Type}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
variable (G : GapGrid ι)

def δ : InjectiveBox ι ℝ :=
  InjectiveBox.mk G.gap ⟨1,fun i => by
    rw [Real.norm_of_nonneg (G.good i).1.le]
    exact (G.good i).2⟩

def test (i : ι) : Bool → (G.Space E →L[ℝ] E)
  | false => (ContinuousLinearMap.fst ℝ E E).comp (InjectiveBox.proj ℝ i)
  | true =>
      ((ContinuousLinearMap.fst ℝ E E) + G.gap i • ContinuousLinearMap.snd ℝ E E).comp
        (InjectiveBox.proj ℝ i)

def pack (i : ι) (u : Bool → E) : E × E :=
  (u false, (G.gap i)⁻¹ • (u true - u false))

lemma pack_test (x : G.Space E) (i) :
    G.pack i (fun b => G.test i b x) = x i := by
  change ((x i).1, _ • ((x i).1 + G.gap i • (x i).2 - (x i).1)) = _
  rw [add_sub_cancel_left, inv_smul_smul₀ (G.good i).1.ne']

lemma point_eq (i : ι) {x y : G.Space E} (h : ∀ b, G.test i b x = G.test i b y) :
    x i = y i := by
  rw [← G.pack_test x, ← G.pack_test y, funext h]

lemma ext {x y : G.Space E} (h : ∀ i b, G.test i b x = G.test i b y) : x = y :=
  lp.ext (funext fun i => G.point_eq i (h i))

lemma norm_pack_le (i : ι) (u : Bool → E) (C : ℝ) :
    ‖G.pack i u‖ ≤ C ↔ ‖u false‖ ≤ C ∧ ‖u true - u false‖ ≤ C * G.gap i := by
  rw [pack, Prod.norm_def, max_le_iff]
  dsimp only
  rw [norm_smul, norm_inv, Real.norm_of_nonneg (G.good i).1.le, ← div_eq_inv_mul,
    div_le_iff₀ (G.good i).1]

def embed (u : ι → Bool → E) : G.Space E := InjectiveBox.ofFn (fun i => G.pack i (u i))

lemma test_embed {u : ι → Bool → E} (h : ∃ C, ∀ i, ‖G.pack i (u i)‖ ≤ C) (i b) :
    G.test i b (G.embed u) = u i b := by
  have e : G.embed u i = G.pack i (u i) := InjectiveBox.ofFn_eq h i
  cases b
  · exact congrArg Prod.fst e
  · change (G.embed u i).1 + G.gap i • (G.embed u i).2 = _
    rw [e, pack]
    dsimp only
    rw [smul_inv_smul₀ (G.good i).1.ne', add_sub_cancel]

lemma embed_test (x : G.Space E) :
    G.embed (fun i b => G.test i b x) = x :=
  G.ext (G.test_embed ⟨_, fun i => (G.pack_test x i).symm ▸ InjectiveBox.norm_apply_le x i⟩)

lemma norm_le {x : G.Space E} {C} (hC : 0 ≤ C) :
    ‖x‖ ≤ C ↔ ∀ i, ‖G.test i false x‖ ≤ C ∧
      ‖G.test i true x - G.test i false x‖ ≤ C * G.gap i := by
  have e : ‖x‖ ≤ C ↔ ∀ i, ‖x i‖ ≤ C :=
    ⟨fun h i => (InjectiveBox.norm_apply_le ..).trans h, InjectiveBox.norm_le hC⟩
  rw [e]
  exact forall_congr' fun i => (by rw [← G.pack_test x, G.norm_pack_le])

lemma test_le (i b) (x : G.Space E) : ‖G.test i b x‖ ≤ 2 * ‖x‖ := by
  obtain ⟨h₀,h₁⟩ := (G.norm_le (norm_nonneg x)).mp le_rfl i
  rw [two_mul]
  cases b
  · exact h₀.trans (le_add_of_nonneg_right (norm_nonneg x))
  · exact (norm_le_norm_sub_add _ _).trans (add_le_add
      (h₁.trans (mul_le_of_le_one_right (norm_nonneg x) (G.good i).2)) h₀)

def merge : G.Space E × G.Space F →L[ℝ] G.Space (E × F) :=
  (InjectiveBox.diag (InjectiveBox.const
    (ContinuousLinearEquiv.prodProdProdComm ℝ E E F F).toContinuousLinearMap)).comp
    InjectiveBox.pair

@[simp] lemma test_merge (i b) (x : G.Space E × G.Space F) :
    G.test i b (G.merge x) = (G.test i b x.1, G.test i b x.2) := by
  cases b <;> rfl

def constant : E →L[ℝ] G.Space E :=
  InjectiveBox.const.comp (.inl ℝ E E)

@[simp] lemma test_constant (i b) (x : E) : G.test i b (G.constant x) = x := by
  cases b
  · rfl
  · change x + G.gap i • 0 = x
    rw [smul_zero, add_zero]

/-- Closed set of endpoint values. -/
def support (x : G.Space E) :=
  closure {e | ∃ i b, G.test i b x = e}

lemma test_support (x : G.Space E) (i b) : G.test i b x ∈ G.support x :=
  subset_closure ⟨_,_,rfl⟩

lemma support_le {x : G.Space E} {e} (he : e ∈ G.support x) : ‖e‖ ≤ 2 * ‖x‖ :=
  (isClosed_le continuous_norm continuous_const).closure_subset_iff.mpr
    (by rintro _ ⟨_,_,rfl⟩; exact G.test_le ..) he

lemma support_compact [FiniteDimensional ℝ E] (x : G.Space E) :
    IsCompact (G.support x) :=
  (isCompact_closedBall 0 (2 * ‖x‖)).of_isClosed_subset isClosed_closure fun _ he => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact G.support_le he

lemma support_merge {x : G.Space E × G.Space F} {z} (hz : z ∈ G.support (G.merge x)) :
    z.1 ∈ G.support x.1 ∧ z.2 ∈ G.support x.2 := by
  have : IsClosed (G.support x.1 ×ˢ G.support x.2) :=
    isClosed_closure.prod isClosed_closure
  refine this.closure_subset_iff.mpr ?_ hz
  rintro _ ⟨i,b,rfl⟩
  rw [test_merge]
  exact ⟨G.test_support _ i b, G.test_support _ i b⟩

lemma support_constant {x e : E} (he : e ∈ G.support (G.constant x)) : e = x :=
  isClosed_singleton.closure_subset_iff.mpr
    (by rintro _ ⟨_,_,rfl⟩; exact G.test_constant ..) he

lemma support_zero {e : E} (he : e ∈ G.support 0) : e = 0 :=
  G.support_constant (by rwa [map_zero])

lemma eventually_support [FiniteDimensional ℝ E] {x : G.Space E} {p : E → Prop}
    (h : ∀ e ∈ G.support x, ∀ᶠ z in 𝓝 e, p z) :
    ∀ᶠ y in 𝓝 x, ∀ z ∈ G.support y, p z := by
  obtain ⟨δ,hδ,hs⟩ := (G.support_compact x).exists_cthickening_subset_open
    (isOpen_interior (s := {z | p z})) (fun _ he => mem_interior_iff_mem_nhds.mpr (h _ he))
  filter_upwards [Metric.closedBall_mem_nhds x (half_pos hδ)] with y hy
  have hsub : G.support y ⊆ Metric.cthickening δ (G.support x) := by
    refine Metric.isClosed_cthickening.closure_subset_iff.mpr ?_
    rintro _ ⟨i,b,rfl⟩
    apply Metric.mem_cthickening_of_dist_le _ _ _ _ (G.test_support x i b)
    rw [dist_eq_norm, ← map_sub]
    refine (G.test_le ..).trans ?_
    rw [← dist_eq_norm, mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mp hy
  exact fun _ hz => interior_subset (hs (hsub hz))

/-- Pointwise map on endpoint values; unreliable if the results do not
give a bounded array after taking difference quotients. -/
def op (f : E → F) (x : G.Space E) : G.Space F :=
  G.embed (fun i b => f (G.test i b x))

/-- Scaled finite difference of a function, extended across zero gap. -/
def diff (f : E → F) : ℝ × E × E → F :=
  Division.quot Prod.fst (fun z => f (z.2.1 + z.1 • z.2.2) - f z.2.1)

lemma diff_scale (f : E → F) (t : ℝ) (x y : E) :
    t • diff f (t,x,y) = f (x + t • y) - f x := by
  have z (h : t = 0) : f (x + t • y) - f x = 0 := by simp [h]
  unfold diff
  exact Division.smul_quot (x := (t,x,y)) (f := Prod.fst) (by exact z)

lemma diff_eq {t : ℝ} (ht : t ≠ 0) (f : E → F) (x y : E) :
    diff f (t,x,y) = t⁻¹ • (f (x + t • y) - f x) := by
  rw [← diff_scale, inv_smul_smul₀ ht]

variable [FiniteDimensional ℝ E] [CompleteSpace F]

lemma smooth_diff {f : E → F} {z : ℝ × E × E}
    (hl : ContDiffAt ℝ ∞ f z.2.1)
    (hr : ContDiffAt ℝ ∞ f (z.2.1 + z.1 • z.2.2)) :
    ContDiffAt ℝ ∞ (diff f) z := by
  apply Division.contDiffAt_quot le_rfl contDiffAt_fst
  · have d := hr.comp z (show ContDiffAt ℝ ∞ (fun z => z.2.1 + z.1 • z.2.2) z from
      contDiffAt_snd.fst.add (contDiffAt_fst.smul contDiffAt_snd.snd))
    exact d.sub (hl.comp z contDiffAt_snd.fst)
  · rw [fderiv_fst]
    intro h
    have := DFunLike.congr_fun h (1,0,0)
    exact one_ne_zero this
  · exact Eventually.of_forall fun _ h => by rw [h, zero_smul, add_zero, sub_self]

/-- Superposition on the grid is smooth on data with values in a compact
set where the original function is smooth. -/
lemma smooth_op {x : G.Space E} {f : E → F}
    (hf : ∀ e ∈ G.support x, ContDiffAt ℝ ∞ f e) :
    ContDiffAt ℝ ∞ (G.op f) x ∧
      ∀ᶠ y in 𝓝 x, ∀ i b, G.test i b (G.op f y) = f (G.test i b y) := by
  let h (y : G.Space E) := InjectiveBox.pair (G.δ, y)
  have ch : ContDiff ℝ ∞ h :=
    (InjectiveBox.pair (ι := ι) (E := ℝ) (F := E × E)).contDiff.comp
      ((contDiff_const (c := G.δ)).prodMk contDiff_id)
  let lift (z : ℝ × E × E) := (f z.2.1, diff f z)
  have hl : ∀ z ∈ InjectiveBox.hull (h x), ContDiffAt ℝ ∞ lift z := by
    intro z hz
    have c : IsClosed (G.support x) := isClosed_closure
    have l : z.2.1 ∈ G.support x :=
      (c.preimage continuous_snd.fst).closure_subset_iff.mpr
        (range_subset_iff.mpr fun i => G.test_support x i false) hz
    have r : z.2.1 + z.1 • z.2.2 ∈ G.support x :=
      (c.preimage (continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd)))
        |>.closure_subset_iff.mpr (range_subset_iff.mpr fun i => G.test_support x i true) hz
    exact ((hf _ l).comp z contDiffAt_snd.fst).prodMk (smooth_diff (hf _ l) (hf _ r))
  have k (y : G.Space E) (i : ι) : G.pack i (fun b => f (G.test i b y)) = lift (h y i) := by
    exact Prod.ext rfl (diff_eq (G.good i).1.ne' f _ _).symm
  have eq (y) : G.op f y = InjectiveBox.map lift (h y) :=
    congrArg InjectiveBox.ofFn (funext (k y))
  constructor
  · rw [funext eq]
    exact (InjectiveBox.smooth_map hl).comp x ch.contDiffAt
  · filter_upwards [ch.continuous.continuousAt.eventually
      (InjectiveBox.smooth_eventually_map hl)] with y hy
    refine G.test_embed ⟨‖InjectiveBox.map lift (h y)‖, fun i => ?_⟩
    rw [k, ← hy]
    exact InjectiveBox.norm_apply_le ..

end ADS.Ext.Ell.Engine.GapGrid
end

namespace InjectiveBox

variable {ι X E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure BoundedGraph (R : X → E → Prop) (C : ℝ) : Prop where
  zero : R 0 0
  add {x y v w} : R x v → R y w → R (x+y) (v+w)
  smul {x v} : R x v → ∀ a : ℝ, R (a • x) (a • v)
  bound {x v} : R x v → ‖v‖ ≤ C * ‖x‖

private lemma BoundedGraph.unique {R : X → E → Prop} {C} (h : BoundedGraph R C)
    {x v w} (hv : R x v) (hw : R x w) : v = w := by
  have n := h.bound (h.add hv (h.smul hw (-1)))
  rw [neg_one_smul, neg_one_smul, add_neg_cancel, norm_zero, mul_zero, ← sub_eq_add_neg,
    norm_le_zero_iff, sub_eq_zero] at n
  exact n

variable [FiniteDimensional ℝ E]

lemma BoundedGraph.extend {R : X → E → Prop} {C} (h : BoundedGraph R C) (hC : 0 ≤ C) :
    ∃ L : X →L[ℝ] E, ‖L‖ ≤ cost ℝ E * C ∧ ∀ x v, R x v → L x = v := by
  let s : Submodule ℝ X := {
    carrier := {x | ∃ v, R x v}
    zero_mem' := ⟨_,h.zero⟩
    add_mem' := by rintro _ _ ⟨_,hx⟩ ⟨_,hy⟩; exact ⟨_,h.add hx hy⟩
    smul_mem' := by rintro _ _ ⟨_,hx⟩; exact ⟨_,h.smul hx _⟩ }
  choose f hf using (show ∀ x : s, ∃ v, R x v from fun x => x.property)
  let lin : s →ₗ[ℝ] E := {
    toFun := f
    map_add' x y := h.unique (hf _) (h.add (hf x) (hf y))
    map_smul' a x := h.unique (hf _) (h.smul (hf x) a) }
  let F := lin.mkContinuous C fun x => h.bound (hf x)
  obtain ⟨L,b,e⟩ := extend_coord s F
  have n := F.opNorm_le_bound hC fun x => h.bound (hf x)
  refine ⟨L,b.trans (mul_le_mul_of_nonneg_left n (cost_pos ..).le), fun x v hv => ?_⟩
  exact (e ⟨x,_,hv⟩).trans (h.unique (hf _) hv)

/-- Simultaneously extend linear operators, possibly with different domains,
in a common array. -/
lemma extend_graphs (R : ι → X → E → Prop) {C} (hC : 0 ≤ C)
    (h : ∀ i, BoundedGraph (R i) C) :
    ∃ L : X →L[ℝ] InjectiveBox ι E, ∀ i x v, R i x v → L x i = v := by
  choose M b e using fun i => (h i).extend hC
  exact ⟨family M (mul_nonneg (cost_pos ..).le hC) b, e⟩

end InjectiveBox

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
