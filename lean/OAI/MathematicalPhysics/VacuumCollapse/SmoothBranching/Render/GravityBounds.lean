module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.GravityFacts
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.GaugeSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.CubeSmooth
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Secant
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManJNormOps
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

/-!
# Bounds on gravitational operators

Pointwise jet and global cylinder gauge estimates for local operators.
Cube bounds give both Lipschitz estimates at a point and global smooth
dependence. The basic lemma is a cube bound on Nemytskii operators, proved
by induction on spatial regularity through the tangent lift; the base case
uses Taylor bounds for cubes. We use scaled cylinder jets but the basic
lemma needs no scaling.

Main API: each operator has a `_controls` lemma at the exact derivative loss.
For instance `(gravLin_controls k).smooth d (a := (g,h))` takes hypotheses
`((cdGauge (k+2)).prod (cdGauge (k+2))).mem (g,h)` and
`∃ N, ∀ x, x ≠ 0 → 1 ≤ N * |(mat (g x)).det|`, proving `SmoothNear` of order
`d` targeting `cdGauge k`. See also `.bound` (global estimates),
`.point` and `.lip` (pointwise estimates and estimates of differences).
`gravCyc` on the echo Banach spaces is smooth, with derivative `gravLin`.

To apply these ideas with other local jet expressions:
* The lower-level API is `germ_post` (raw) or `here_post` (scaled),
  for a Nemytskii operator of finite smoothness on a closed constraint set.
* For the smooth case build a `Controls` estimate. Use `Controls.slot`
  to select a field input, `.rj1`/ `.rj2`, `.pair`, `.post`, `.post_metric`, etc.
  See the proofs of the `_controls` lemmas for examples.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl EAlg WJ Matrix Filter Ultra Gauge
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

namespace Gravity
open SmoothBranching.Extensions

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-! ## Cube estimates for germs -/

/-- Postcomposition on value cubes, allowing a closed (not necessarily convex)
constraint on the vertices. -/
theorem box_post [FiniteDimensional ℝ E] {K : Set E} (hK : IsClosed K) (d : ℕ)
    {f : E → F} (hf : ∀ x ∈ K, ContDiffAt ℝ d f x) (r : ℝ) :
    ∃ C > 0, ∀ ⦃b : Box⦄, b.dim ≤ d → ∀ ⦃u : Cu E⦄,
      ofNorm.box b u r → b.At (u ∈ K) → ofNorm.box b (f u) C := by
  have ho : IsOpen {x | ContDiffAt ℝ d f x} :=
    isOpen_iff_mem_nhds.mpr fun _ hx =>
      (show ContDiffAt ℝ d f _ from hx).eventually (by simp)
  obtain ⟨g, hg, he⟩ := PDE.exists_global_contDiff
    (WithTop.coe_le_coe.mpr (show (d : ℕ∞) ≤ ⊤ from le_top)) hK ho (fun x => hf x)
    (fun _ hx => (show ContDiffAt ℝ d f _ from hx).contDiffWithinAt)
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : E) r).bddAbove_image
    hg.continuous_jnorm.continuousOn
  let S := ∑ j ∈ Finset.range (d+1), |A| * (2^d * r)^j / j.factorial
  refine ⟨max 1 S, lt_of_lt_of_le zero_lt_one (le_max_left ..), ?_⟩
  intro b hb u hu huk
  refine box_congr (y := f u) (x := g u) (box_of_N ?_)
    (fun _ hi => (he _ (huk hi)).self_of_nhds)
  have hr := (ofNorm_valid.box b).nonneg hu
  have hos : b.osc u ≤ 2^d * r := (b.osc_le_N u).trans ((N_of_box hu).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hb) hr))
  refine le_trans (b.N_le_of_contDiffAt (M := fun _ => |A|) (convex_closedBall (0 : E) r)
    (fun _ _ => hg.contDiffAt.of_le (by exact_mod_cast hb))
    (fun j hj z hz => (jnorm_le_iff.mp (hA ⟨z, hz, rfl⟩) j (hj.trans hb)).trans (le_abs_self _))
    (fun _ hi => mem_closedBall_zero_iff.mpr (box_at hu hi))) ?_
  refine le_trans ?_ (le_max_right 1 S)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ hb)) (fun _ _ _ => by positivity))
  exact Finset.sum_le_sum fun _ _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (b.osc_nonneg u) hos _) (abs_nonneg _))
    (Nat.cast_nonneg _)

variable {b : Box} {k : ℕ} {r : ℝ}

section
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {x : D} {u : D → E}

/-- The gauge of germs of `C^k` fields at a point, measured just by the jet. -/
@[expose] def germ (k : ℕ) (x : D) : Gauge (D → E) :=
  ⟨fun f r => ContDiffAt ℝ k f x ∧ jnorm k f x ≤ r⟩

theorem germ_mem : (germ k x).mem u ↔ ContDiffAt ℝ k u x :=
  ⟨fun ⟨_, h⟩ => h.1, fun h => ⟨_, h, le_rfl⟩⟩

theorem germ_valid (k : ℕ) (x : D) : (germ (E := E) k x).Valid where
  nonneg _ _ h := (jnorm_nonneg ..).trans h.2
  mono _ _ _ h hrs := ⟨h.1, h.2.trans hrs⟩
  closed _ r h := ⟨(h _ (lt_add_one r)).1, le_of_forall_gt_imp_ge_of_dense (fun _ hs => (h _ hs).2)⟩
  zero := ⟨contDiffAt_const, jnorm_zero_fun.le⟩
  add _ _ _ _ h h' :=
    ⟨h.1.add h'.1, (jnorm_add h.1 h'.1).trans (add_le_add h.2 h'.2)⟩
  smul a _ _ h :=
    ⟨contDiffAt_const.smul h.1, (jnorm_const_smul a h.1).le.trans
      (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))⟩

private abbrev Tan (D E : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E × (D →L[ℝ] E)

private theorem exists_lift_at (x : D) :
    ∃ L : (D → E) →ₗ[ℝ] Tan D E, ∀ u, DifferentiableAt ℝ u x → L u = (u x, fderiv ℝ u x) := by
  let S : Submodule ℝ (D → E) :=
    { carrier := {u | DifferentiableAt ℝ u x}
      zero_mem' := differentiableAt_const _
      add_mem' := fun h h' => DifferentiableAt.add h h'
      smul_mem' := fun c _ h => DifferentiableAt.const_smul h c }
  let T : S →ₗ[ℝ] Tan D E :=
    { toFun := fun u => (u.val x, fderiv ℝ u.val x)
      map_add' := fun u v => Prod.ext rfl (fderiv_add u.property v.property)
      map_smul' := fun c u => Prod.ext rfl (fderiv_const_smul u.property c) }
  obtain ⟨L, h⟩ := T.exists_extend
  exact ⟨L, fun u hu => DFunLike.congr_fun h ⟨u, hu⟩⟩

/-- Tangent lift of a field, extended linearly by choice. -/
private def liftField : (D → E) →ₗ[ℝ] D → Tan D E :=
  LinearMap.pi fun y => (exists_lift_at y).choose

private theorem liftField_eq (hu : ContDiffAt ℝ (k+1 : ℕ) u x) :
    liftField u =ᶠ[𝓝 x] fun y => (u y, fderiv ℝ u y) :=
  (hu.eventually (by simp)).mono fun y hy =>
    (exists_lift_at y).choose_spec _ (hy.differentiableAt (by simp))

private theorem germ_lift_iff (hu : ContDiffAt ℝ (k+1 : ℕ) u x) :
    germ k x (liftField u) r ↔ germ (k+1) x u r := by
  have h : ContDiffAt ℝ k u x := hu.of_le (Nat.cast_le.mpr (Nat.le_succ k))
  have h' : ContDiffAt ℝ k (fderiv ℝ u) x := hu.fderiv_right le_rfl
  have hc := (h.prodMk h').congr_of_eventuallyEq (liftField_eq hu)
  have e : jnorm k (liftField u) x = jnorm (k+1) u x := by
    rw [jnorm_congr (liftField_eq hu), jnorm_prodMk h h']
    refine le_antisymm (max_le (jnorm_mono (Nat.le_succ k)) ?_) ?_
    · rw [jnorm_succ']; exact le_max_right ..
    · rw [jnorm_succ']; exact max_le_max (norm_le_jnorm ..) le_rfl
  exact ⟨fun hh => ⟨hu, e.ge.trans hh.2⟩, fun hh => ⟨hc, e.le.trans hh.2⟩⟩

private def tangent (D : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] (f : E → F)
    (a : Tan D E) : Tan D F :=
  (f a.1, (fderiv ℝ f a.1).comp a.2)

private theorem liftField_comp (hu : ContDiffAt ℝ (k+1 : ℕ) u x) {f : E → F}
    (hf : ContDiffAt ℝ (k+1 : ℕ) f (u x)) {v : D → F} (he : v =ᶠ[𝓝 x] f ∘ u) :
    liftField v =ᶠ[𝓝 x] tangent D f ∘ liftField u := by
  have hv := (hf.comp x hu).congr_of_eventuallyEq he
  refine (liftField_eq hv).trans ?_
  filter_upwards [liftField_eq hu, hu.eventually (by simp),
    hu.continuousAt.eventually (hf.eventually (by simp)), he, he.fderiv (𝕜 := ℝ)]
    with y e hy hy' e₁ e₂
  rw [e₁, e₂, fderiv_comp _ (hy'.differentiableAt (by simp)) (hy.differentiableAt (by simp)),
    Function.comp_apply, Function.comp_apply, e]
  rfl

/-- Cube estimate on postcomposition of `C^k` germs. -/
theorem germ_post [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
    (d k : ℕ) {K : Set E} (hK : IsClosed K) {f : E → F}
    (hf : ∀ y ∈ K, ContDiffAt ℝ (d+k : ℕ) f y) (r : ℝ) :
    ∃ C > 0, ∀ ⦃x : D⦄ ⦃b : Box⦄, b.dim ≤ d → ∀ ⦃u : Cu (D → E)⦄ ⦃v : Cu (D → F)⦄,
      (germ k x).box b u r → b.At (u x ∈ K) → b.At (v =ᶠ[𝓝 x] f ∘ u) →
      (germ k x).box b v C := by
  induction k generalizing E F with
  | zero =>
    obtain ⟨C, hC, h⟩ := box_post hK d hf r
    refine ⟨C, hC, ?_⟩
    intro x b hb u v hu hk he
    have hx : ofNorm.box b (u x) r :=
      box_map hu (LinearMap.proj x) (fun a ha => (norm_le_jnorm 0 a x).trans ha.2)
    have hx' : ofNorm.box b (v x) C :=
      box_congr (h hb hx hk) (fun _ hi => (he hi).self_of_nhds.symm)
    refine (germ_valid (E := F) _ x).of_box_map (b := b) (A := C) (B := C)
      (x := v) (q := ofNorm) (LinearMap.proj x) ?_ ?_ hx'
    · exact fun a ha hax => ⟨germ_mem.mp ha, jnorm_zero.le.trans hax⟩
    · exact fun _ hi => germ_mem.mpr
        ((((hf _ (hk hi)).of_le (Nat.cast_le.mpr (Nat.zero_le _))).comp x
          (box_at hu hi).1).congr_of_eventuallyEq (he hi))
  | succ k ih =>
    have ht : ∀ a : Tan D E, a.1 ∈ K → ContDiffAt ℝ (d+k : ℕ) (tangent D f) a := by
      intro a ha
      have h := hf _ ha
      exact ((h.of_le (Nat.cast_le.mpr (Nat.le_succ _))).comp a contDiffAt_fst).prodMk
        (((h.fderiv_right le_rfl).comp a contDiffAt_fst).clm_comp contDiffAt_snd)
    obtain ⟨C, hC, h⟩ := ih (K := Prod.fst ⁻¹' K) (hK.preimage continuous_fst) ht
    refine ⟨C, hC, ?_⟩
    intro x b hb u v hu hk he
    have hl : (germ k x).box b (liftField u) r :=
      box_map hu liftField (fun a ha => (germ_lift_iff ha.1).mpr ha)
    have hc : b.At (ContDiffAt ℝ (k+1 : ℕ) f (u x)) := fun _ hi =>
      (hf _ (hk hi)).of_le (Nat.cast_le.mpr (Nat.le_add_left ..))
    have hv : (germ k x).box b (liftField v) C :=
      h hb hl (fun _ hi => by
          change (liftField u x).1 ∈ K
          rw [(liftField_eq (box_at hu hi).1).self_of_nhds]
          exact hk hi)
        (fun _ hi => liftField_comp (box_at hu hi).1 (hc hi) (he hi))
    refine (germ_valid (E := F) _ x).of_box_map (b := b) (A := C) (B := C)
      (x := v) (q := germ (E := Tan D F) k x) liftField ?_ ?_ hv
    · exact fun a ha => (germ_lift_iff (germ_mem.mp ha)).mp
    · exact fun _ hi => germ_mem.mpr
        (((hc hi).comp x (box_at hu hi).1).congr_of_eventuallyEq (he hi))

theorem germ_pair {u : Cu (D → E)} {v : Cu (D → F)}
    (hu : (germ k x).box b u r) (hv : (germ k x).box b v r) :
    (germ k x).box b (fun y => (u y, v y)) r := by
  let L : (D → E) × (D → F) →ₗ[ℝ] D → E × F :=
    { toFun := fun p y => (p.1 y, p.2 y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact box_map (box_prod_iff (x := (u, v)) |>.mpr ⟨hu, hv⟩) L fun p hp =>
    ⟨hp.1.1.prodMk hp.2.1, (jnorm_prodMk hp.1.1 hp.2.1).le.trans (max_le hp.1.2 hp.2.2)⟩

end

/-! ## Scaled germ gauge -/

variable {x : X}

@[expose] def here (k : ℕ) (x : X) : Gauge (X → E) :=
  ⟨fun u r => ContDiffAt ℝ k u x ∧ cnorm k u x ≤ r⟩

private def rescale (x : X) : (X → E) →ₗ[ℝ] X → E where
  toFun := dilate (rad x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem here_eq (hx : x ≠ 0) :
    here (E := E) k x = (germ k (dir x)).pull (rescale x) := by
  refine Gauge.ext fun u _ => and_congr ?_ Iff.rfl
  change ContDiffAt ℝ k u x ↔ ContDiffAt ℝ k (fun y => u (rad x • y)) (dir x)
  constructor
  · intro h
    exact (show ContDiffAt ℝ k u (rad x • dir x) by rwa [rad_smul_dir]).comp _
      (contDiffAt_id.const_smul (rad x))
  · intro h
    have h' : ContDiffAt ℝ k (fun y => u (rad x • (rad x)⁻¹ • y)) x :=
      h.comp x (f := fun y => (rad x)⁻¹ • y) (contDiffAt_id.const_smul (rad x)⁻¹)
    simpa only [smul_inv_smul₀ (rad_pos_iff.mpr hx).ne'] using h'

theorem here_valid (k : ℕ) (hx : x ≠ 0) : (here (E := E) k x).Valid := by
  rw [here_eq hx]
  exact (germ_valid ..).pull (map_add _) (map_smul _)

private theorem box_here {u : Cu (X → E)} (hx : x ≠ 0) :
    (here k x).box b u r ↔ (germ k (dir x)).box b (dilate (rad x) u) r := by
  rw [here_eq hx]
  exact box_pull_iff (q := germ k (dir x)) (x := u) (rescale x)

theorem here_post [FiniteDimensional ℝ E]
    (d k : ℕ) {K : Set E} (hK : IsClosed K) {f : E → F}
    (hf : ∀ y ∈ K, ContDiffAt ℝ (d+k : ℕ) f y) (r : ℝ) :
    ∃ C > 0, ∀ ⦃x : X⦄, x ≠ 0 → ∀ ⦃b : Box⦄, b.dim ≤ d →
      ∀ ⦃u : Cu (X → E)⦄ ⦃v : Cu (X → F)⦄,
      (here k x).box b u r → b.At (u x ∈ K) → b.At (v =ᶠ[𝓝 x] f ∘ u) →
      (here k x).box b v C := by
  obtain ⟨C, hC, h⟩ := germ_post (D := X) d k hK hf r
  refine ⟨C, hC, ?_⟩
  intro x hx b hb u v hu hk he
  refine (box_here hx).mpr (h hb ((box_here hx).mp hu) ?_ ?_)
  · exact fun _ hi => by
      change u (rad x • dir x) ∈ K
      rw [rad_smul_dir]
      exact hk hi
  · have ht : Tendsto (fun y => rad x • y) (𝓝 (dir x)) (𝓝 x) := by
      have ha : Continuous (fun y : X => rad x • y) := by fun_prop
      simpa only [rad_smul_dir] using ha.tendsto (dir x)
    exact fun _ hi => (he hi).comp_tendsto ht

private theorem sphere_bound (k : ℕ) (f : X → E)
    (hf : ∀ y, y ≠ 0 → ContDiffAt ℝ k f y) :
    ∃ C > 0, ∀ ⦃x : X⦄, x ≠ 0 → germ k (dir x) f C := by
  have h : ∀ y : X, rad y = 1 → ContDiffAt ℝ k f y :=
    fun y hy => hf y (rad_pos_iff.mp (by rw [hy]; exact zero_lt_one))
  have hc : ContinuousOn (jnorm k f) {y | rad y = 1} :=
    fun y hy => (h y hy).continuousAt_jnorm.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_rad_eq 1).bddAbove_image hc
  exact ⟨max 1 C, zero_lt_one.trans_le (le_max_left ..), fun x hx =>
    ⟨h _ (rad_dir hx), (hC ⟨_, rad_dir hx, rfl⟩).trans (le_max_right ..)⟩⟩

private theorem here_rj1 [FiniteDimensional ℝ E] (d k : ℕ) (r : ℝ) :
    ∃ C > 0, ∀ ⦃x : X⦄, x ≠ 0 → ∀ ⦃b : Box⦄, b.dim ≤ d →
      ∀ ⦃u : Cu (X → E)⦄, (here (k+1) x).box b u r →
      (here k x).box b (rj1 u) C := by
  obtain ⟨A, -, hA⟩ := sphere_bound k rad (fun _ => contDiffAt_rad)
  let convert : Tan X E × ℝ → Jet1 E :=
    fun z => (z.1.1, fun i => z.2 • z.1.2 (Pi.single i 1))
  have hc : ∀ y ∈ Set.univ, ContDiffAt ℝ (d+k : ℕ) convert y := fun _ _ =>
    contDiffAt_fst.fst.prodMk (contDiffAt_pi.mpr fun i => contDiffAt_snd.smul
      (contDiffAt_fst.snd.clm_apply contDiffAt_const))
  obtain ⟨C, hC, h⟩ := germ_post (D := X) d k isClosed_univ hc (max r A)
  refine ⟨C, hC, ?_⟩
  intro x hx b hb u hu
  let w : Cu (X → E) := dilate (rad x) u
  have hw := (box_here hx).mp hu
  have hl : (germ k (dir x)).box b (liftField w) (max r A) :=
    ((germ_valid ..).box b).mono (box_map hw liftField
      (fun _ ha => (germ_lift_iff ha.1).mpr ha)) (le_max_left ..)
  have hr := (germ_valid ..).box_const
    ((germ_valid ..).mono (hA hx) (le_max_right r A)) b
  refine (box_here hx).mpr (h hb (germ_pair hl hr) (fun _ _ => Set.mem_univ _) ?_)
  intro _ hi
  change dilate (rad x) (rj1 u) =ᶠ[𝓝 (dir x)] fun y => convert (liftField w y, rad y)
  rw [← rj1_dilate (rad_nonneg x)]
  change rj1 w =ᶠ[𝓝 (dir x)] _
  have hlift := liftField_eq (u := w) (box_at hw hi).1
  filter_upwards [hlift] with y hy
  rw [hy]
  rfl

private def decode (z : Jet1 (Jet1 E) × X) : Jet2 E :=
  (z.1.1, fun i j => (z.1.2 i).2 j - z.2 i • z.1.1.2 j)

private theorem decode_eq {u : X → E} (hx : x ≠ 0) (h : ContDiffAt ℝ 2 u x) :
    rj2 u x = decode (rj1 (rj1 u) x, dir x) := by
  have hj : ContDiffAt ℝ 1 (rj1 u) x := rj1_cd hx h le_rfl
  refine Prod.ext rfl (funext fun i => funext fun j => ?_)
  let L : Jet1 E →L[ℝ] E := (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ..)
  have he : pd i ((rad : X → ℝ) • pd j u) x = L (pd i (rj1 u) x) := by
    change pd i (L ∘ rj1 u) x = _
    rw [pd_comp L.differentiableAt (hj.differentiableAt one_ne_zero), L.fderiv]
  change rad x ^ 2 • pd i (pd j u) x =
    rad x • L (pd i (rj1 u) x) - dir x i • (rad x • pd j u x)
  have hp : ContDiffAt ℝ 1 (pd j u) x := h.pd _ le_rfl
  rw [← he, pd_smul (differentiableAt_rad hx) (hp.differentiableAt one_ne_zero),
    pd_rad _ hx, smul_add, smul_comm (dir x i), add_sub_cancel_left, sq, mul_smul]

theorem here_pair (hx : x ≠ 0) {u : Cu (X → E)} {v : Cu (X → F)}
    (hu : (here k x).box b u r) (hv : (here k x).box b v r) :
    (here k x).box b (fun y => (u y, v y)) r :=
  (box_here hx).mpr (germ_pair ((box_here hx).mp hu) ((box_here hx).mp hv))

private theorem here_dir (k : ℕ) :
    ∃ C > 0, ∀ ⦃x : X⦄, x ≠ 0 → here k x dir C := by
  obtain ⟨C, hC, h⟩ := sphere_bound k dir (fun _ => contDiffAt_dir)
  refine ⟨C, hC, fun x hx => ?_⟩
  rw [here_eq hx]
  have e : rescale x dir = dir := funext fun y => dir_smul (rad_pos_iff.mpr hx) y
  exact show germ k (dir x) (rescale x dir) C by rw [e]; exact h hx

private theorem here_rj2 [FiniteDimensional ℝ E] (d k : ℕ) (r : ℝ) :
    ∃ C > 0, ∀ ⦃x : X⦄, x ≠ 0 → ∀ ⦃b : Box⦄, b.dim ≤ d →
      ∀ ⦃u : Cu (X → E)⦄, (here (k+2) x).box b u r →
      (here k x).box b (rj2 u) C := by
  obtain ⟨s, -, hs⟩ := here_rj1 (E := E) d (k+1) r
  obtain ⟨A, -, hA⟩ := here_rj1 (E := Jet1 E) d k s
  obtain ⟨B, -, hB⟩ := here_dir k
  have hc : ContDiff ℝ (d+k : ℕ) (decode (E := E)) := by unfold decode; fun_prop
  obtain ⟨C, hC, h⟩ := here_post d k isClosed_univ (fun _ _ => hc.contDiffAt) (max A B)
  refine ⟨C, hC, ?_⟩
  intro x hx b hb u hu
  have ha := hA hx hb (hs hx hb hu)
  have hz := (here_valid k hx).box_const (hB hx) b
  refine h hx hb (here_pair hx (((here_valid k hx).box b).mono ha (le_max_left ..))
    (((here_valid k hx).box b).mono hz (le_max_right ..))) (fun _ _ => Set.mem_univ _) ?_
  intro _ hi
  change rj2 u =ᶠ[𝓝 x] fun y => decode (rj1 (rj1 u) y, dir y)
  filter_upwards [(box_at hu hi).1.eventually (by simp [-Nat.cast_add]), eventually_ne_nhds hx] with y hy hy'
  exact decode_eq hy' (hy.of_le (Nat.cast_le.mpr (Nat.le_add_left 2 k)))

/-! ## Controls

Package the local estimate so that each application is a single theorem, even
though the bounds can be used in several ways. The `safe` condition may encode
a quantitative domain restriction, like a lower bound on the absolute metric
determinant; the parameter for that condition is independent of the norm bound.
-/

variable {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]

/-- The space of inputs to the local operator. -/
structure Source (A : Type) [AddCommGroup A] [Module ℝ A] where
  space : Gauge A
  loc : X → Gauge A
  safe : X → ℝ → A → Prop
  valid : space.Valid
  locValid {x : X} : x ≠ 0 → (loc x).Valid
  drop {x : X} {a M} : x ≠ 0 → space a M → loc x a M
  stable (M N : ℝ) : ∃ δ > 0, ∃ N', ∀ ⦃x a a'⦄, x ≠ 0 →
    loc x a M → safe x N a → loc x (a' - a) δ → safe x N' a'

namespace Source

/-- A field with no domain preconditions. -/
@[expose] def field (k : ℕ) : Source (X → E) where
  space := cdGauge k
  loc := here k
  safe := fun _ _ _ => True
  valid := cdGauge_valid k
  locValid := here_valid k
  drop hx h := ⟨h.1.contDiffAt hx, h.3 hx⟩
  stable _ _ := ⟨1, zero_lt_one, 0, fun _ _ _ _ _ _ _ => trivial⟩

/-- Metric input with uniform nondegeneracy. -/
@[expose] def metric (k : ℕ) : Source Tensor :=
  { field k with
    safe := fun x N g => 1 ≤ N * |(mat (g x)).det|
    stable := by
      intro M N
      let f (g : G) := N * |(mat g).det|
      have hf : Continuous f := continuous_const.mul mat.continuous.matrix_det.abs
      obtain ⟨d, hd, h⟩ := Metric.mem_uniformity_dist.mp
        ((isCompact_closedBall 0 M).uniformContinuousAt_of_continuousAt f
          (fun _ _ => hf.continuousAt) (Metric.dist_mem_uniformity (half_pos zero_lt_one)))
      refine ⟨d/2, half_pos hd, 2*N, ?_⟩
      intro x a a' _ ha hs ha'
      have h1 := mem_closedBall_zero_iff.mpr ((norm_le_cnorm k a x).trans ha.2)
      have h2 : dist (a x) (a' x) < d := by
        rw [dist_comm, dist_eq_norm]
        exact ((norm_le_cnorm k (a' - a) x).trans ha'.2).trans_lt (half_lt_self hd)
      have he : dist (f (a x)) (f (a' x)) < (1:ℝ)/2 := h h2 h1
      rw [Real.dist_eq] at he
      have := (abs_lt.mp he).2
      change 1 ≤ f (a x) at hs
      rw [mul_assoc]
      change 1 ≤ 2 * f (a' x)
      linarith }

/-- Product, carrying domain conditions only from the first slot. -/
@[expose] def withRight (s : Source A) (t : Source B) : Source (A × B) where
  space := s.space.prod t.space
  loc x := (s.loc x).prod (t.loc x)
  safe x N a := s.safe x N a.1
  valid := s.valid.prod t.valid
  locValid hx := (s.locValid hx).prod (t.locValid hx)
  drop hx h := ⟨s.drop hx h.1, t.drop hx h.2⟩
  stable M N := by
    obtain ⟨δ, hp, N', h⟩ := s.stable M N
    exact ⟨δ, hp, N', fun _ _ _ hx ha hs ha' => h hx ha.1 hs ha'.1⟩

end Source

/-- Uniform local estimates on cubes of fields, of every dimension.
The key locality property: only the jets *at the one point* are
constrained. See `Controls.point` and `Controls.lip`.

The `at_zero` field allows transferring this to global statements, see
`Controls.box`, `Controls.bound`, `Controls.smooth`.
-/
structure Controls (s : Source A) (k : ℕ) (f : A → X → E) : Prop where
  localBox (d : ℕ) (M N : ℝ) : ∃ C > 0, ∀ ⦃x : X⦄, x ≠ 0 → ∀ ⦃b : Box⦄, b.dim ≤ d →
    ∀ ⦃a : Cu A⦄, (s.loc x).box b a M → b.At (s.safe x N a) →
      (here k x).box b (f a) C
  at_zero {a} : s.space.mem a → f a 0 = 0

namespace Controls

variable {s : Source A} {f : A → X → E}

theorem point (h : Controls s k f) (M N : ℝ) :
    ∃ C > 0, ∀ ⦃x : X⦄, x ≠ 0 → ∀ ⦃a⦄, s.loc x a M → s.safe x N a → here k x (f a) C := by
  obtain ⟨C, hp, hC⟩ := h.localBox 0 M N
  exact ⟨C, hp, fun x hx a ha hs => of_const_box (hC hx le_rfl
    ((s.locValid hx).box_const ha (Box.unit ∅)) (fun _ _ => hs))⟩

/-- Lipschitz bounds at one point, by dimension-one cubes. -/
theorem lip (h : Controls s k f) (M N : ℝ) :
    ∃ C > 0, ∀ ⦃x : X⦄, x ≠ 0 → ∀ ⦃a a' r⦄,
      s.loc x a M → s.safe x N a → s.loc x a' M → s.safe x N a' →
      s.loc x (a - a') r → here k x (f a - f a') (C * r) := by
  -- As in SmoothNear.lip_boxes.
  let K := max 1 (M+M)
  obtain ⟨C, hp, hC⟩ := h.localBox 1 K N
  refine ⟨C, hp, ?_⟩
  intro x hx a a' r ha hs ha' hs' hr
  have hv := s.locValid hx
  have hw := here_valid (E := E) k hx
  have hm : M ≤ K := (le_add_of_nonneg_left (hv.nonneg ha)).trans (le_max_right ..)
  refine hw.closed fun s' hs'lt => ?_
  have hlt := (lt_div_iff₀' hp).mpr hs'lt
  let t := min 1 (s'/C)
  have ht : 0 < t := lt_min zero_lt_one ((hv.nonneg hr).trans_lt hlt)
  have hd : s.loc x (a - a') (K*t) := by
    rcases min_choice 1 (s'/C) with (e : t = _) | (e : t = _)
    · rw [e, mul_one]; exact hv.mono (hv.sub ha ha') (le_max_right ..)
    · exact hv.mono hr ((show r ≤ t from e ▸ hlt.le).trans
        (le_mul_of_one_le_left ht.le (le_max_left ..)))
  let b := Box.unit ∅
  have hi : 0 ∉ b.axes := Finset.notMem_empty _
  have H := hC hx (b := b.extend 0 t ht (min_le_left ..))
    (by rw [Box.dim_extend hi]; exact le_rfl)
    ((hv.box_cjoin_iff hi).mpr ⟨hv.box_const (hv.mono ha' hm) b,
      hv.box_const (hv.mono ha hm) b, hv.box_const hd b⟩)
    ((onCube_cjoin hi a' a (s.safe x N)).mpr ⟨fun _ _ => hs', fun _ _ => hs⟩)
  have H' := ((hw.box_extend_faces_iff hi (x := f a') (y := f a)
    (z := f (cjoin 0 a' a))
    (fun _ hj => congrArg f (cjoin_zero hi a' a hj))
    (fun _ hj => congrArg f (cjoin_one hi a' a hj))).mp H).2.2
  exact hw.mono (of_const_box H') ((le_div_iff₀' hp).mp (min_le_right ..))

theorem box (h : Controls s k f) (d : ℕ) (M N : ℝ) :
    ∃ C > 0, ∀ ⦃b : Box⦄, b.dim ≤ d → ∀ ⦃a : Cu A⦄, s.space.box b a M →
      (∀ x, x ≠ 0 → b.At (s.safe x N a)) → (cdGauge k).box b (f a) C := by
  obtain ⟨C, hp, hC⟩ := h.localBox d M N
  refine ⟨C, hp, ?_⟩
  intro b hb a ha hs
  have hz : ofNorm.box b (f a 0) 0 :=
    box_congr (ofNorm_valid.box b).zero fun _ hi => (h.at_zero ⟨_, box_at ha hi⟩).symm
  have hx (x : X) (hne : x ≠ 0) : (here k x).box b (f a) C :=
    hC hne hb (fun j hj => s.drop hne (ha j hj)) (hs x hne)
  intro j hj
  refine ⟨⟨?_, fun hne => (hx _ hne j hj).1⟩, hp.le, fun hne => (hx _ hne j hj).2⟩
  exact norm_le_zero_iff.mp
    ((box_pull_iff (q := ofNorm) (x := f a) (LinearMap.proj 0)).mpr hz j hj)

theorem bound (h : Controls s k f) (M N : ℝ) :
    ∃ C > 0, ∀ ⦃a⦄, s.space a M → (∀ x, x ≠ 0 → s.safe x N a) → cdGauge k (f a) C := by
  obtain ⟨C, hp, hC⟩ := h.box 0 M N
  exact ⟨C, hp, fun a ha hs => of_const_box (hC le_rfl
    (s.valid.box_const ha (Box.unit ∅)) (fun x hx _ _ => hs x hx))⟩

theorem smooth (h : Controls s k f) (d : ℕ) {a : A} (ha : s.space.mem a)
    (hs : ∃ N, ∀ x, x ≠ 0 → s.safe x N a) :
    s.space.SmoothNear (cdGauge k) d f a := by
  refine ⟨s.valid, cdGauge_valid _, ha, fun r => ?_⟩
  obtain ⟨N, hN⟩ := hs
  obtain ⟨M, hM⟩ := ha
  obtain ⟨δ, hp, N', hN'⟩ := s.stable M N
  obtain ⟨C, -, hC⟩ := h.box d r N'
  exact ⟨δ, hp, C, fun b hb y hy hym => hC hb hym (fun x hx _ hi =>
    hN' hx (s.drop hx hM) (hN x hx) (s.drop hx (hy hi)))⟩

/-! ## Composition rules -/

theorem slot {L : A → X → E} (hL : IsLinearMap ℝ L)
    (h : ∀ ⦃x : X⦄, x ≠ 0 → ∀ ⦃a M⦄, s.loc x a M → here k x (L a) M)
    (hz : ∀ ⦃a M⦄, s.space a M → L a 0 = 0) :
    Controls s k L where
  at_zero := fun ⟨_, ha⟩ => hz ha
  localBox _ M _ := ⟨max 1 M, zero_lt_one.trans_le (le_max_left ..),
    fun _ hx b _ _ ha _ => ((here_valid k hx).box b).mono
      (box_map ha hL.mk' (fun _ ha => h hx ha)) (le_max_right ..)⟩

theorem pair (h : Controls s k f) {g : A → X → F} (hg : Controls s k g) :
    Controls s k (fun a x => (f a x, g a x)) where
  at_zero ha := Prod.ext (h.at_zero ha) (hg.at_zero ha)
  localBox d M N := by
    obtain ⟨C, hp, hC⟩ := h.localBox d M N
    obtain ⟨C', -, hC'⟩ := hg.localBox d M N
    refine ⟨max C C', hp.trans_le (le_max_left ..), ?_⟩
    intro x hx b hb a ha hs
    exact here_pair hx (((here_valid k hx).box b).mono (hC hx hb ha hs) (le_max_left ..))
      (((here_valid k hx).box b).mono (hC' hx hb ha hs) (le_max_right ..))

protected theorem dir (s : Source A) (k : ℕ) : Controls s k (fun _ => dir) where
  at_zero _ := dir_zero
  localBox _ _ _ := by
    obtain ⟨C, hp, hC⟩ := here_dir k
    exact ⟨C, hp, fun _ hx b _ _ _ _ => (here_valid k hx).box_const (hC hx) b⟩

variable [FiniteDimensional ℝ E]

protected theorem rj1 (h : Controls s (k+1) f) : Controls s k (fun a => rj1 (f a)) where
  at_zero ha := Prod.ext (h.at_zero ha) (funext fun i => rpd_at_zero i _)
  localBox d M N := by
    obtain ⟨R, -, hR⟩ := h.localBox d M N
    obtain ⟨C, hp, hC⟩ := here_rj1 (E := E) d k R
    exact ⟨C, hp, fun _ hx _ hb _ ha hs => hC hx hb (hR hx hb ha hs)⟩

protected theorem rj2 (h : Controls s (k+2) f) : Controls s k (fun a => rj2 (f a)) where
  at_zero {a} ha := by
    refine Prod.ext (h.rj1.at_zero ha) ?_
    change rad (0 : X)^2 • (j2 (f a) 0).2 = 0
    rw [rad_zero, sq, zero_mul, zero_smul]
  localBox d M N := by
    obtain ⟨R, -, hR⟩ := h.localBox d M N
    obtain ⟨C, hp, hC⟩ := here_rj2 (E := E) d k R
    exact ⟨C, hp, fun _ hx _ hb _ ha hs => hC hx hb (hR hx hb ha hs)⟩

theorem post (h : Controls s k f) (g : E → F) (K : ℝ → Set E) (hK : ∀ N, IsClosed (K N))
    (hg : ∀ N y, y ∈ K N → ContDiffAt ℝ ∞ g y)
    (hs : ∀ x N a, x ≠ 0 → s.safe x N a → f a x ∈ K N) :
    Controls s k (fun a => puncture (fun x => g (f a x))) where
  at_zero _ := puncture_at_zero _
  localBox d M N := by
    obtain ⟨R, -, hR⟩ := h.localBox d M N
    obtain ⟨C, hp, hC⟩ := here_post d k (hK N)
      (fun y hy => (hg N y hy).of_le (WithTop.coe_le_coe.mpr le_top)) R
    exact ⟨C, hp, fun x hx _ hb _ ha hsa => hC hx hb (hR hx hb ha hsa)
      (fun _ hi => hs x N _ hx (hsa hi)) (fun _ _ => puncture_ev _ hx)⟩

theorem post_all (h : Controls s k f) (g : E → F)
    (hg : ∀ y, ContDiffAt ℝ ∞ g y) :
    Controls s k (fun a => puncture (fun x => g (f a x))) :=
  h.post g (fun _ => Set.univ) (fun _ => isClosed_univ) (fun _ y _ => hg y)
    (fun _ _ _ _ _ => Set.mem_univ _)

end Controls

/-- The domain condition of a source ensures quantitative nondegeneracy of a field. -/
@[expose] def Source.Ensures (s : Source A) (g : A → Tensor) : Prop :=
  ∀ x N a, x ≠ 0 → s.safe x N a → 1 ≤ N * |(mat (g a x)).det|

namespace Controls

variable {s : Source A}

theorem post_metric [FiniteDimensional ℝ E] {f : A → X → E}
    (h : Controls s k f) (g : E → F) (p : E → G) (hp : Continuous p)
    (hg : ∀ y, (mat (p y)).det ≠ 0 → ContDiffAt ℝ ∞ g y)
    (hs : s.Ensures (fun a x => p (f a x))) :
    Controls s k (fun a => puncture (fun x => g (f a x))) := by
  refine h.post g (fun N => {y | 1 ≤ N * |(mat (p y)).det|})
    (fun _ => isClosed_le continuous_const
      (continuous_const.mul (mat.continuous.comp hp).matrix_det.abs)) ?_ hs
  intro N y hy
  apply hg
  intro he
  change 1 ≤ N * |(mat (p y)).det| at hy
  rw [he, abs_zero, mul_zero] at hy
  exact zero_lt_one.not_ge hy

variable {g h t : A → Tensor} {l : A → BlockField} {v : A → VField}

protected theorem canonical (hg : Controls s (k+1) g) (hd : s.Ensures g) :
    Controls s k (fun a => canonical (g a)) := by
  unfold canonical
  exact hg.rj1.post_metric (fun y => (1, 1, chr y)) Prod.fst continuous_fst
    (fun _ hy => contDiffAt_const.prodMk (contDiffAt_const.prodMk
      (chr_cd contDiffAt_id hy))) hd

protected theorem grav (hg : Controls s (k+2) g) (hd : s.Ensures g) :
    Controls s k (fun a => grav (g a)) := by
  unfold grav
  exact hg.rj2.post_metric (ein 0) (fun y => y.1.1) continuous_fst.fst
    (fun _ hy => ein_cd contDiffAt_const contDiffAt_id hy) hd

protected theorem gravLin (hg : Controls s (k+2) g) (hh : Controls s (k+2) h)
    (hd : s.Ensures g) :
    Controls s k (fun a => gravLin (g a) (h a)) := by
  unfold gravLin
  exact (hg.rj2.pair hh.rj2).post_metric (fun y => fderiv ℝ (ein 0) y.1 y.2)
    (fun y => y.1.1.1) continuous_fst.fst.fst
    (fun _ hy => (ein_fderiv_cd contDiffAt_fst hy).clm_apply contDiffAt_snd) hd

protected theorem gravPrin (hg : Controls s k g) (hh : Controls s (k+2) h)
    (hd : s.Ensures g) :
    Controls s k (fun a => gravPrin (g a) (h a)) := by
  unfold gravPrin
  exact (hg.pair hh.rj2).post_metric (fun y => prin y.1 y.2.2) Prod.fst continuous_fst
    (fun _ => prin_cd contDiffAt_fst contDiffAt_snd.snd) hd

protected theorem divert (hg : Controls s (k+1) g) (ht : Controls s (k+1) t)
    (hd : s.Ensures g) :
    Controls s k (fun a => divert (g a) (t a)) := by
  unfold divert
  exact ((Controls.dir s k).pair (hg.rj1.pair ht.rj1)).post_metric
    (fun y => dJet y.1 y.2.1 y.2.2) (fun y => y.2.1.1) continuous_snd.fst.fst
    (fun y hy => dJet_cd (x := y) (k := ∞)
      (η := Prod.fst) (g := fun z => z.2.1) (s := fun z => z.2.2)
      contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd hy) hd

protected theorem divertLin (hg : Controls s (k+1) g) (hh : Controls s (k+1) h)
    (ht : Controls s k t) (hd : s.Ensures g) :
    Controls s k (fun a => divertLin (g a) (h a) (t a)) := by
  unfold divertLin
  exact (hg.rj1.pair (hh.rj1.pair ht)).post_metric
    (fun y => fderiv ℝ chr y.1 y.2.1 *ᵥ y.2.2) (fun y => y.1.1) continuous_fst.fst
    (fun y hy => ContDiffAt.matrix_mulVec
      ((chr_fderiv_cd (x := y) (k := ∞) (g := Prod.fst)
        contDiffAt_fst hy).clm_apply contDiffAt_snd.fst) contDiffAt_snd.snd) hd

protected theorem gaugeZ (hl : Controls s k l) (hv : Controls s (k+1) v) :
    Controls s k (fun a => gaugeZ (l a) (v a)) := by
  unfold gaugeZ
  exact ((Controls.dir s k).pair (hl.pair hv.rj1)).post_all
    (fun y => zJet y.1 y.2.1 y.2.2)
    (fun _ => zJet_cd contDiffAt_fst contDiffAt_snd.fst contDiffAt_snd.snd)

protected theorem gaugeC (hl : Controls s (k+1) l) (hh : Controls s (k+1) h) :
    Controls s k (fun a => gaugeC (l a) (h a)) := by
  unfold gaugeC
  exact (hl.rj1.pair hh.rj1).post_all
    (fun y => cJet y.1 y.2)
    (fun _ => cJet_cd contDiffAt_fst contDiffAt_snd)

theorem field_bound_hom {k' : ℕ} {f : (X → E) → X → F}
    (h : Controls (.field k') k f) (hf : ∀ (c : ℝ) u, f (c • u) = c • f u) :
    ∃ C > 0, ∀ ⦃u r⦄, cdGauge k' u r → cdGauge k (f u) (C*r) := by
  obtain ⟨C, hp, hC⟩ := h.bound 1 0
  exact ⟨C, hp, (op_of_unit (cdGauge_valid k') (cdGauge_valid k) (f := f)
    (fun a x _ => hf a x)
    (fun _ hu => hC hu (fun _ _ => trivial))).2⟩

theorem field (k : ℕ) : Controls (.field k) k (fun a : X → E => a) :=
  slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ ha => ha)
    (fun _ _ ha => ha.1.at_zero)

theorem metric (k : ℕ) : Controls (.metric k) k (fun a => a) :=
  slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ ha => ha)
    (fun _ _ ha => ha.1.at_zero)

theorem fieldFst (k : ℕ) (s : Source A) :
    Controls ((Source.field (E := E) k).withRight s) k Prod.fst :=
  slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ ha => ha.1)
    (fun _ _ ha => ha.1.1.at_zero)

theorem metricFst (k : ℕ) (s : Source A) :
    Controls ((Source.metric k).withRight s) k Prod.fst :=
  slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ ha => ha.1)
    (fun _ _ ha => ha.1.1.at_zero)

theorem fieldSnd (s : Source A) (k : ℕ) :
    Controls (s.withRight (.field (E := E) k)) k Prod.snd :=
  slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ ha => ha.2)
    (fun _ _ ha => ha.2.1.at_zero)

end Controls
end Gravity

open Gravity

/-! ## Estimates for the field operators -/

theorem canonical_controls (k : ℕ) : Controls (.metric (k+1)) k canonical :=
  (Controls.metric _).canonical (fun _ _ _ _ ha => ha)

theorem grav_controls (k : ℕ) : Controls (.metric (k+2)) k grav :=
  (Controls.metric _).grav (fun _ _ _ _ ha => ha)

theorem gravLin_controls (k : ℕ) :
    Controls ((Source.metric (k+2)).withRight (.field (k+2))) k
      (fun a => gravLin a.1 a.2) :=
  (Controls.metricFst _ _).gravLin (.fieldSnd _ _) (fun _ _ _ _ ha => ha)

theorem gravPrin_controls (k : ℕ) :
    Controls ((Source.metric k).withRight (.field (k+2))) k
      (fun a => gravPrin a.1 a.2) :=
  (Controls.metricFst _ _).gravPrin (.fieldSnd _ _) (fun _ _ _ _ ha => ha)

theorem divert_controls (k : ℕ) :
    Controls ((Source.metric (k+1)).withRight (.field (k+1))) k
      (fun a => divert a.1 a.2) :=
  (Controls.metricFst _ _).divert (.fieldSnd _ _) (fun _ _ _ _ ha => ha)

theorem divertLin_controls (k : ℕ) :
    Controls ((Source.metric (k+1)).withRight
      ((Source.field (k+1)).withRight (.field k))) k
      (fun a => divertLin a.1 a.2.1 a.2.2) := by
  refine (Controls.metricFst _ _).divertLin (h := fun a : Tensor × Tensor × Tensor => a.2.1)
    (t := fun a => a.2.2)
    ?_ ?_ (fun _ _ _ _ ha => ha)
  · exact .slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ ha => ha.2.1)
      (fun _ _ ha => ha.2.1.1.at_zero)
  · exact .slot ⟨fun _ _ => rfl, fun _ _ => rfl⟩ (fun _ _ _ _ ha => ha.2.2)
      (fun _ _ ha => ha.2.2.1.at_zero)

theorem gaugeZ_controls (k : ℕ) :
    Controls ((Source.field k).withRight (.field (k+1))) k
      (fun a => gaugeZ a.1 a.2) :=
  (Controls.fieldFst _ _).gaugeZ (.fieldSnd _ _)

theorem gaugeC_controls (k : ℕ) :
    Controls ((Source.field (k+1)).withRight (.field (k+1))) k
      (fun a => gaugeC a.1 a.2) :=
  (Controls.fieldFst _ _).gaugeC (.fieldSnd _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem rj1_controls (k : ℕ) : Controls (.field (k+1)) k (rj1 (E := E)) :=
  (Controls.field _).rj1

theorem rj2_controls (k : ℕ) : Controls (.field (k+2)) k (rj2 (E := E)) :=
  (Controls.field _).rj2

theorem rj1_bound (k : ℕ) :
    ∃ C > 0, ∀ ⦃f : X → E⦄ ⦃r⦄, cdGauge (k+1) f r → cdGauge k (rj1 f) (C*r) :=
  (rj1_controls k).field_bound_hom rj1_linear.smul

theorem rj2_bound (k : ℕ) :
    ∃ C > 0, ∀ ⦃f : X → E⦄ ⦃r⦄, cdGauge (k+2) f r → cdGauge k (rj2 f) (C*r) :=
  (rj2_controls k).field_bound_hom rj2_linear.smul

/-! ## Differentiation on the echo spaces -/

variable {p k : ℕ}

/-- A good echoing metric satisfies the domain condition for our estimates. -/
theorem det_bound_of_echo {g : Tensor} (hp : 0 < p) (he : Echo p g) (hg : Good g)
    (hc : ∀ x, x ≠ 0 → ContinuousAt g x) :
    ∃ N, ∀ x, x ≠ 0 → 1 ≤ N * |(mat (g x)).det| := by
  let h₀ := fun x => (mat (g x)).det⁻¹
  let h := puncture h₀
  have hh : Echo p h :=
    (he.post (fun y => (mat y).det⁻¹)).congr fun _ hx => (puncture_eq h₀ hx).symm
  have hi : IsCd 0 h := isCd_zero_iff.mpr ⟨puncture_at_zero _, fun x hx =>
    ((mat.continuous.matrix_det.continuousAt.comp (hc x hx)).inv₀
      (det_ne_of_good hg hx)).congr (puncture_ev h₀ hx).symm⟩
  obtain ⟨N, hN⟩ := hh.cd_mem (k := 0) hp hi
  refine ⟨N, fun x hx => ?_⟩
  have ha := hN.3 hx
  rw [cnorm_zero, show h x = (mat (g x)).det⁻¹ from puncture_eq h₀ hx, Real.norm_eq_abs, abs_inv] at ha
  exact (div_le_iff₀ (abs_pos.mpr (det_ne_of_good hg hx))).mp
    ((one_div _).le.trans ha)

/-- The gravitational operator as a map between Banach spaces. -/
@[expose] def gravCyc (k : ℕ) (g : Cyc p (k+2) G) : Cyc p k G :=
  Cyc.lift p k (grav g.val)

theorem echo_grav {g : Tensor} (hg : Echo p g) : Echo p (grav g) := by
  have he : dilate (2 ^ (p : ℤ)) g = g := funext hg
  have he' := grav_dilate (a := 2 ^ (p : ℤ)) (by positivity) g
  rw [he] at he'
  exact congrFun he'.symm

variable {g : Cyc p (k+2) G}

private theorem smooth_grav_val (hp : 0 < p) (hg : Good g.val) (d : ℕ) :
    ofNorm.SmoothNear (cdGauge k) d (fun y => grav y.val) g := by
  have hh := (grav_controls k).smooth d (a := g.val) ⟨_, g.ball⟩
    (det_bound_of_echo hp g.echo hg (fun _ => g.isCd.continuousAt))
  have hv : (cdGauge (k+2)).SmoothNear (cdGauge k) d grav (Cyc.valₗ g) :=
    Cyc.valₗ_apply g ▸ hh
  have hop : (ofNorm.op (cdGauge (k+2))).mem
      (Cyc.valₗ (k := k+2) (E := G) (p := p) (n := 4)) := by
    refine ⟨1, zero_le_one, ?_⟩
    intro y r hr
    rw [Cyc.valₗ_apply, one_mul]
    exact y.norm_le.mp hr
  simpa only [Cyc.valₗ_apply] using hv.pre (z := g) Cyc.valₗ ofNorm_valid ⟨_, le_rfl⟩ hop

theorem eventually_gravCyc_val (hp : 0 < p) (hg : Good g.val) :
    ∀ᶠ y in 𝓝 g, (gravCyc k y).val = grav y.val := by
  rw [← around_ofNorm]
  filter_upwards [(smooth_grav_val hp hg 0).eventually] with y hy
  obtain ⟨C, hC⟩ := hy.apply_mem
  exact Cyc.val_lift_of_mem ⟨C, echo_grav y.echo, hC⟩

theorem gravCyc_val (hp : 0 < p) (hg : Good g.val) :
    (gravCyc k g).val = grav g.val :=
  (eventually_gravCyc_val hp hg).self_of_nhds

theorem gravCyc_cd (hp : 0 < p) (hg : Good g.val) :
    ContDiffAt ℝ ∞ (gravCyc k) g := by
  refine contDiffAt_infty.mpr fun n => SmoothNear.contDiffAt ?_ (Nat.lt_succ_self n)
  refine (smooth_grav_val hp hg (n+1)).lift ofNorm_valid Cyc.valₗ ?_ ?_
  · exact fun r => ⟨r, fun y _ h => y.norm_le.mpr (by rwa [← Cyc.valₗ_apply])⟩
  · rw [around_ofNorm]
    filter_upwards [eventually_gravCyc_val hp hg] with y hy
    exact ⟨⟨_, le_rfl⟩, (Cyc.valₗ_apply _).trans hy⟩

theorem fderiv_gravCyc_val (hp : 0 < p) (hg : Good g.val) (h : Cyc p (k+2) G) :
    (fderiv ℝ (gravCyc k) g h).val = gravLin g.val h.val := by
  funext x
  by_cases hx : x = 0
  · rw [hx, Cyc.at_zero, gravLin, puncture_at_zero]
  let γ := fun t : ℝ => g + t • h
  have h0 : γ 0 = g := by simp [γ]
  have hγ : HasDerivAt γ h 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const h).const_add g
  have hd : HasFDerivAt (gravCyc k) (fderiv ℝ (gravCyc k) g) (γ 0) := by
    rw [h0]
    exact ((gravCyc_cd hp hg).differentiableAt (by decide)).hasFDerivAt
  have hz := (Cyc.eval x).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hγ)
  rw [← Cyc.eval_apply]
  refine hz.unique ?_
  have hdg : (mat ((γ 0).val x)).det ≠ 0 := by rw [h0]; exact det_ne_of_good hg hx
  have hs : 2 ≤ ((k+2 : ℕ) : ℕ∞ω) := Nat.cast_le.mpr (Nat.le_add_left 2 k)
  have hj : HasDerivAt (fun t => rj2 (γ t).val x) (rj2 h.val x) 0 := by
    simp only [γ, Cyc.val_add, Cyc.val_smul]
    exact rj2_linear.deriv_line (g.isCd.of_le hs) (h.isCd.of_le hs)
  have hr := grav_deriv (g := fun t => (γ t).val) hx hdg hj
  rw [h0] at hr
  refine hr.congr_of_eventuallyEq ?_
  have ht : Filter.Tendsto γ (𝓝 0) (𝓝 g) := h0 ▸ hγ.continuousAt
  filter_upwards [ht.eventually (eventually_gravCyc_val hp hg)] with t ht
  simp only [Function.comp_apply, Cyc.eval_apply, ht]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
