module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Probe
import OAI.MathematicalPhysics.NewtonianGravity.FastBox
import OAI.MathematicalPhysics.NewtonianGravity.Two.Density.Shadow
import OAI.MathematicalPhysics.NewtonianGravity.Corner.DwellTheorem
import OAI.MathematicalPhysics.NewtonianGravity.Bound
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Calculus.Deriv.Prod

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Corner

open Filter
open scoped ContDiff Topology FastNormed

/-! ### Cesàro means along antidiagonals -/

section

open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {f : K → E → ℝ} {x : E}

lemma uniform_bound (hf : ∀ b, CConv k (𝓝 b) x f (f b)) :
    ∃ M > 0, ∀ᶠ y in 𝓝 x, ∀ b, CBound k (f b) y M := by
  have tube : ∀ᶠ z in (atTop ×ˢ 𝓝 x) ×ˢ 𝓝ˢ Set.univ, CBound k (f z.2) z.1.2 z.1.1 := by
    refine isCompact_univ.mem_prod_nhdsSet_of_forall fun b _ => ?_
    obtain ⟨M, _, h⟩ := (hf b).eventually_bound k le_rfl
    filter_upwards [(tendsto_snd.prodMk tendsto_fst.snd).eventually h,
      tendsto_fst.fst.eventually (eventually_ge_atTop M)] with _ h₁ h₂ using h₁.mono h₂
  obtain ⟨M, hM, h⟩ := ((eventually_gt_atTop 0).and tube.curry.curry).exists
  exact ⟨M, hM, h.mono fun _ hy b => hy.self_of_nhdsSet _ (Set.mem_univ b)⟩

/-- Average along the steps of an orbit of length `n`. -/
def average (f : K → E → ℝ) (n : ℕ) (y : E) :=
  (n : ℝ)⁻¹ * ∑ i ∈ range n, f (i, (n - 1 - i : ℕ)) y

lemma cesaro (hf : ∀ b, CConv k (𝓝 b) x f (f b)) :
    CConv k atTop x (average f) (f ⊤) := by
  obtain ⟨cd, s, hs, h⟩ := cConv_nat.mp (hf ⊤)
  obtain ⟨C, hC, bd⟩ := uniform_bound hf
  refine cConv_nat.mpr ⟨cd, s ∩ {y | ∀ b, CBound k (f b) y C}, inter_mem hs bd, fun ε hε => ?_⟩

  -- In the bulk we have a small error with all required derivatives.
  have top : Tendsto (fun z : ℕ × ℕ => ((z.1, z.2) : K)) atTop (𝓝 ⊤) := by
    rw [← prod_atTop_atTop_eq]
    have e := ENat.tendsto_natCast_nhds_top
    exact (e.comp tendsto_fst).prodMk_nhds (e.comp tendsto_snd)
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self.mp (top.eventually (h (ε / 2) (half_pos hε)))

  -- Bound the error at step (i,j) by M i + M j, averaging to ε/2.
  let M (i : ℕ) := if N ≤ i then ε / 4 else C + C
  have pos i : 0 ≤ M i := by unfold M; split <;> positivity
  have lim : Tendsto M atTop (𝓝 (ε / 4)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop N).mono fun _ hi => (ite_eq_left hi).symm)
  filter_upwards [lim.cesaro.eventually (ge_mem_nhds (show ε / 4 < ε / 2 by linarith)),
    eventually_gt_atTop 0] with n hM hn y ⟨hy, bd'⟩
  have step (i j : ℕ) : CBound k (f (i, j) - f ⊤) y (M i + M j) := by
    have always := (bd' (i, j)).sub (bd' ⊤)
    by_cases hi : N ≤ i
    · by_cases hj : N ≤ j
      · simpa [M, hi, hj, show ε / 4 + ε / 4 = ε / 2 by ring] using hN i j hi hj y hy
      · exact always.mono ((ite_eq_right hj).symm.trans_le (le_add_of_nonneg_left (pos i)))
    · exact always.mono ((ite_eq_right hi).symm.trans_le (le_add_of_nonneg_right (pos j)))
  have sum := (CBound.sum (S := range n) (fun i _ => step i (n - 1 - i))).const_smul (n : ℝ)⁻¹
  refine (sum.mono ?_).congr (.of_forall fun z => ?_)
  · rw [abs_of_nonneg (by positivity), sum_add_distrib, sum_range_reflect, mul_add]
    exact (add_le_add hM hM).trans_eq (add_halves ε)
  · simp only [Pi.sub_apply, average, smul_eq_mul, sum_sub_distrib, sum_const, card_range,
      nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ (show (n : ℝ) ≠ 0 by positivity)]

end

open ContinuousLinearMap

namespace Dwell

/-- The unstable part of a linear map restricted to a graph. -/
def reduced {S U : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (L : S × U →L[ℝ] S × U) (G : U →L[ℝ] S) : U →L[ℝ] U :=
  ((snd ℝ S U).comp L).comp (G.prod 1)

-- Work with finite-dimensional real normed spaces (box for faster typeclass synthesis).
open scoped FastBox FastBoxCLM

variable {S U : Type} [FastBox S] [FastBox U]
local notation "X" => S × U

lemma smooth_reduced :
    ContDiff ℝ ∞ (det ∘ Function.uncurry (reduced (S := S) (U := U))) := by
  apply Two.smooth_det.comp
  have h := contDiff_id (𝕜 := ℝ) (n := ∞) (E := (X →L[ℝ] X) × (U →L[ℝ] S))
  have g := (prodL ℝ).contDiff.comp (h.snd.prodMk (contDiff_const (c := (1 : U →L[ℝ] U))))
  exact (((contDiff_const (c := snd ℝ S U)).clm_comp h.fst).clm_comp g :)

lemma reduced_diag (A : S →L[ℝ] S) (B : U →L[ℝ] U) (G : U →L[ℝ] S) :
    reduced (A.prodMap B) G = B := rfl

/-- At a base point insensitive to the second argument, differentiate holding it fixed. -/
lemma freeze {E F : Type} [FastBox E] [FastBox F]
    {a : ℝ → E} {b : ℝ → F} {p : ℝ} {g : E × F → ℝ}
    (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p)
    (hg : DifferentiableAt ℝ g (a p, b p)) (eq : ∀ u, g (a p, u) = g (a p, b p)) :
    HasDerivAt (fun y => g (a y, b y)) (deriv (fun y => g (a y, b p)) p) p := by
  let L := fderiv ℝ g (a p, b p)
  have left : HasDerivAt (fun y => g (a y, b p)) (L (deriv a p, 0)) p :=
    hg.hasFDerivAt.comp_hasDerivAt p (ha.hasDerivAt.prodMk (hasDerivAt_const ..))
  have right : HasDerivAt (fun y => g (a p, b y)) (L (0, deriv b p)) p :=
    hg.hasFDerivAt.comp_hasDerivAt p ((hasDerivAt_const ..).prodMk hb.hasDerivAt)
  have zero := (right.congr_of_eventuallyEq (.of_forall (fun _ => (eq _).symm))).unique
    (hasDerivAt_const ..)
  rw [left.deriv, ← add_zero (L _), ← zero, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact hg.hasFDerivAt.comp_hasDerivAt p (ha.hasDerivAt.prodMk hb.hasDerivAt)

/-! ### Unstable stretch -/

variable {F : ℝ → S × U → S × U} {A : S →L[ℝ] S} {B : U ≃L[ℝ] U}
  {Ω : Set ℝ} {r q ε : ℝ}
  (d : Dwell ∞ F A B Ω r q ε)

local notation "Z" => ℝ × X

/-- Point about to take a step. -/
def source (b : K) (z : Z) : X :=
  d.sol z (b.1, b.2 + 1)

/-- Image of the initial vertical plane at the current step, as a graph over U. -/
def graph (i : ℕ∞) (z : Z) (u : U) : S :=
  (d.sol (z.1, z.2.1, u) (i, 0)).1

def slope (b : K) (z : Z) : U →L[ℝ] S :=
  fderiv ℝ (d.graph b.1 z) (d.source b z).2

/-- Stretch factor of a step along a segment:
the derivative determinant in U coordinates, on the graph. -/
def stretch (b : K) (z : Z) : ℝ :=
  (reduced (fderiv ℝ (F z.1) (d.source b z)) (d.slope b z)).det

variable {p : ℝ} {x : S × U}

lemma source_zero (hp : p ∈ Ω) (fix : F p 0 = 0) (b : K) : d.source b (p, 0) = 0 := by
  simp only [source, d.sol_zero hp fix, ContinuousMap.zero_apply]

lemma stretch_zero (hp : p ∈ Ω) (fix : F p 0 = 0) (lin : fderiv ℝ (F p) 0 = A.prodMap B)
    (b : K) :
    d.stretch b (p, 0) = B.toContinuousLinearMap.det := by
  rw [stretch, d.source_zero hp fix, lin, reduced_diag]

include d in
lemma near (hp : p ∈ Ω) (hx : ‖x‖ < r) :
    ∀ᶠ z in 𝓝 (p, x), z.1 ∈ Ω ∧ ‖z.2‖ < r :=
  (continuousAt_fst.eventually (d.isOpen.mem_nhds hp)).and
    (continuousAt_snd.norm.eventually (gt_mem_nhds hx))

lemma near_vertical (hx : ‖x‖ < r) : ∀ᶠ u in 𝓝 x.2, ‖(x.1, u)‖ < r :=
  (continuousAt_const.prodMk continuousAt_id).norm.eventually (gt_mem_nhds hx)

/-! ### Telescoping along a finite orbit -/

def jacobian (n : ℕ) (z : Z) (i : ℕ) : ℝ :=
  (fderiv ℝ (fun u => (d.path n z.1 (z.2.1, u) i).2) z.2.2).det

/-- Jacobian of the incoming unstable value with respect to the outgoing one. -/
def across (n : ℕ) (z : Z) : ℝ :=
  (fderiv ℝ (fun u => (d.ends n z.1 (z.2.1, u)).2) z.2.2).det

lemma jacobian_zero (n : ℕ) (z : Z) : d.jacobian n z 0 = d.across n z := rfl

lemma jacobian_last (hp : p ∈ Ω) (hx : ‖x‖ < r) (n : ℕ) :
    d.jacobian n (p, x) n = 1 := by
  have eq : (fun u => (d.path n p (x.1, u) n).2) =ᶠ[𝓝 x.2] _root_.id :=
    (near_vertical hx).mono fun _ hy => congrArg Prod.snd (d.path_last hp hy n)
  rw [jacobian, eq.fderiv_eq, fderiv_id]
  exact LinearMap.det_id

lemma graph_path (hp : p ∈ Ω) (hx : ‖x‖ < r) {n i : ℕ} (hi : i ≤ n) :
    d.graph i (p, x) (d.path n p x i).2 = (d.path n p x i).1 := by
  -- Stop the same orbit earlier, prescribing its actual unstable value then.
  have seg := d.segment hp hx n
  have sub : Segment (F p) r i (d.path n p x) :=
    ⟨fun k hk => seg.norm k (hk.trans hi), fun k hk => seg.step k (hk.trans_le hi)⟩
  have e := d.ends_eq hp sub
  rw [d.path_zero hp hx] at e
  exact (congrArg Prod.fst e :)

lemma source_path (n i : ℕ) (hi : i < n) :
    d.source (i, (n - 1 - i : ℕ)) (p, x) = d.path n p x i := by
  rw [path, show n - i = n - 1 - i + 1 by omega, Nat.cast_add, Nat.cast_one]
  rfl

lemma jacobian_step (hp : p ∈ Ω) (hx : ‖x‖ < r) {n i : ℕ} (hi : i < n) :
    d.jacobian n (p, x) (i + 1) =
      d.stretch (i, (n - 1 - i : ℕ)) (p, x) * d.jacobian n (p, x) i := by
  let g (k : ℕ) (v : U) := (d.path n p (x.1, v) k).2
  let G := d.graph i (p, x)
  let u := g i x.2
  let w := d.path n p x i
  have hw : (G u, u) = w := Prod.ext (d.graph_path hp hx hi.le) rfl
  have small := (d.segment hp hx n).norm i hi.le

  have hu : ‖(x.1, u)‖ < r :=
    mk_norm_lt.mpr ⟨(norm_fst_le x).trans_lt hx, (norm_snd_le w).trans_lt small⟩
  have sol (b c : ℕ∞) (v : U) (hv : ‖(x.1, v)‖ < r) :
      DifferentiableAt ℝ (fun t => d.sol (p, x.1, t) (b, c)) v :=
    ((d.cd_eval_sol hp hv b c).differentiableAt (by simp)).comp v (f := fun t => (p, x.1, t))
      (differentiableAt_const _ |>.prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  have dg : DifferentiableAt ℝ (g i) x.2 := (sol _ _ _ hx).snd
  have dG : DifferentiableAt ℝ G u := (sol _ _ _ hu).fst
  have dF : DifferentiableAt ℝ (F p) w :=
    ((d.smooth p hp w small.le).differentiableAt (by simp)).comp w (f := fun y => (p, y))
      ((differentiableAt_const _).prodMk differentiableAt_id)

  -- The next unstable value is obtained by taking a step on the graph.
  let H v := (F p (G v, v)).2
  have eq : g (i + 1) =ᶠ[𝓝 x.2] H ∘ g i := by
    filter_upwards [near_vertical hx] with v hv
    have e : (G (g i v), g i v) = d.path n p (x.1, v) i :=
      Prod.ext (d.graph_path hp hv hi.le) rfl
    change _ = (F p (G (g i v), g i v)).2
    rw [e, (d.segment hp hv n).step i hi]

  have dH : HasFDerivAt H (reduced (fderiv ℝ (F p) w) (fderiv ℝ G u)) u := by
    have step : HasFDerivAt (F p) (fderiv ℝ (F p) w) (G u, u) := hw.symm ▸ dF.hasFDerivAt
    exact (step.snd.comp u (f := fun v => (G v, v)) (dG.hasFDerivAt.prodMk (hasFDerivAt_id _)) :)
  have deriv := ((dH.comp x.2 dg.hasFDerivAt).congr_of_eventuallyEq eq).fderiv
  rw [stretch, slope, d.source_path n i hi]
  change (fderiv ℝ (g (i + 1)) x.2).det = _
  rw [deriv]
  exact LinearMap.det_comp _ _

lemma transmission (hp : p ∈ Ω) (hx : ‖x‖ < r) (pos : ∀ b, 0 < d.stretch b (p, x)) (n : ℕ) :
    0 < d.across n (p, x) ∧
    Real.log (d.across n (p, x)) / n = -average (fun b z => Real.log (d.stretch b z)) n (p, x) := by
  let f (i : ℕ) := d.stretch (i, (n - 1 - i : ℕ)) (p, x)
  have eq k (hk : k ≤ n) :
      d.across n (p, x) * ∏ i ∈ Finset.range k, f i = d.jacobian n (p, x) k := by
    induction k with
    | zero => simp [jacobian_zero]
    | succ k ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ih (Nat.le_of_succ_le hk), mul_comm,
        d.jacobian_step hp hx hk]
  have mul := (eq n le_rfl).trans (d.jacobian_last hp hx n)
  rw [eq_inv_of_mul_eq_one_left mul]
  refine ⟨inv_pos.mpr (Finset.prod_pos fun _ _ => pos _), ?_⟩
  rw [Real.log_inv, Real.log_prod (fun _ _ => (pos _).ne'), neg_div, div_eq_inv_mul]
  rfl

/-! ### Passage to the limit -/

include d in
lemma small_zero : ‖(0 : X)‖ < r := by simpa using d.r_pos

def bulk (p : ℝ) :=
  (reduced (fderiv ℝ (F p) 0) (fderiv ℝ (d.unstable p) 0)).det

lemma stretch_top (hp : p ∈ Ω) (hx : ‖x‖ < r) (fix : F p 0 = 0) :
    d.stretch ⊤ (p, x) = d.bulk p := by
  have src : d.source ⊤ (p, x) = 0 := d.top hp hx fix
  have eq : d.graph ⊤ (p, x) =ᶠ[𝓝 0] d.unstable p := by
    have h : ‖(x.1, (0 : U))‖ < r :=
      mk_norm_lt.mpr ⟨(norm_fst_le x).trans_lt hx, by simpa using d.r_pos⟩
    exact (near_vertical h).mono fun _ hu => (congrArg Prod.fst (d.right hp hu) :)
  rw [stretch, slope, src, Prod.snd_zero]
  change (reduced _ (fderiv ℝ (d.graph ⊤ (p, x)) 0)).det = _
  rw [eq.fderiv_eq, bulk]

lemma bulk_deriv (hp : p ∈ Ω) (fix : F p 0 = 0) (lin : fderiv ℝ (F p) 0 = A.prodMap B) :
    HasDerivAt d.bulk (deriv (fun y => (reduced (fderiv ℝ (F y) 0) 0).det) p) p := by
  have cf : ContDiffAt ℝ ∞ (Function.uncurry F) (p, 0) := d.smooth _ hp _ d.small_zero.le
  have cu : ContDiffAt ℝ ∞ (Function.uncurry d.unstable) (p, 0) :=
    d.cd_unstable hp (by simpa using d.r_pos)
  have df := (cf.fderiv (m := ∞) contDiffAt_const (by simp)).differentiableAt (by simp)
  have du := (cu.fderiv (m := ∞) contDiffAt_const (by simp)).differentiableAt (by simp)
  have h := freeze df du (smooth_reduced.differentiable (by simp) _) fun G => by
    simp only [Function.comp_apply, Function.uncurry_apply_pair, lin, reduced_diag]
  rw [(d.unstable_tangent hp fix lin).fderiv] at h
  exact h

lemma conv_stretch (hp : p ∈ Ω) (hx : ‖x‖ < r) (b : K) :
    CConv ∞ (𝓝 b) (p, x) d.stretch (d.stretch b) := by
  have src : CConv ∞ (𝓝 b) (p, x) d.source (d.source b) :=
    d.conv_sol hp hx (continuousAt_fst.prodMk (continuousAt_snd.add continuousAt_const))
  let y := d.source b (p, x)
  have hy : ‖y‖ < r := d.bound hp hx _ _
  have hy' : ‖(x.1, y.2)‖ < r :=
    mk_norm_lt.mpr ⟨(norm_fst_le x).trans_lt hx, (norm_snd_le y).trans_lt hy⟩
  have graph : CConv ∞ (𝓝 b) ((p, x), y.2)
      (fun a => Function.uncurry (d.graph a.1)) (Function.uncurry (d.graph b.1)) := by
    have h := cConv_id (k := ∞) (l := 𝓝 b) (x := ((p, x), y.2))
    have arg := h.fst.fst.prodMk (h.fst.snd.fst.prodMk h.snd)
    have lim : Tendsto (fun a => (a.1, 0)) (𝓝 b) (𝓝 ((b.1, 0) : K)) :=
      continuousAt_fst.prodMk continuousAt_const
    exact ((arg.post (d.conv_sol hp hy' lim)).fst :)
  have tilt := graph.fderiv_param src.snd (by simp)

  have ff := cConv_fixed (l := 𝓝 b)
    ((d.near hp hy).mono fun _ h => d.smooth _ h.1 _ h.2.le)
  have df := (cConv_id.fst.prodMk src).post (ff.fderiv_right (by simp))
  exact ((df.prodMk tilt).comp_left
    (.of_forall fun _ => smooth_reduced.contDiffAt) :)

/-- Determinant transmission and its response to parameter change.
Assume the parameter increases the determinant of the unstable block of the linearization.
Then log-determinant of the backwards unstable transmission across the segment, per step,
converges (in C¹ for all variables) to a function of parameter alone with negative slope. -/
theorem det_rate (hp : p ∈ Ω) (fix : ∀ᶠ y in 𝓝 p, F y 0 = 0)
    (lin : fderiv ℝ (F p) 0 = A.prodMap B) (pos : 0 < B.toContinuousLinearMap.det)
    (slope : 0 < deriv (fun y => (reduced (fderiv ℝ (F y) 0) 0).det) p) :
    (∀ᶠ z in 𝓝 (p, 0), ∀ n, 0 < d.across n z) ∧
    ∃ f : ℝ → ℝ, deriv f p < 0 ∧
      CConv 1 atTop (p, 0)
        (fun n z => Real.log (d.across n z) / n) (fun z => f z.1) := by
  have zero := fix.self_of_nhds
  have near := d.near hp d.small_zero
  have cv := d.conv_stretch hp d.small_zero
  have hpos (b : K) : 0 < d.stretch b (p, 0) := by
    rw [d.stretch_zero hp zero lin]
    exact pos
  have bulk_pos : 0 < d.bulk p := by
    rw [bulk, lin, reduced_diag]
    exact pos

  -- Uniform positivity of every step; hence the exact product formula.
  have hp' : ∀ᶠ z in 𝓝 (p, 0), ∀ b ∈ Set.univ, 0 < d.stretch b z := by
    refine tube isCompact_univ fun b _ => ?_
    rw [nhds_prod_eq]
    exact (cv b).tendsto.eventually (lt_mem_nhds (hpos b))
  have exact_rate := (near.and hp').mono fun _ ⟨⟨h₁, h₂⟩, h₃⟩ =>
    d.transmission h₁ h₂ (fun b => h₃ b (Set.mem_univ b))

  refine ⟨exact_rate.mono (fun _ h n => (h n).1), fun y => -Real.log (d.bulk y), ?_, ?_⟩
  · rw [((d.bulk_deriv hp zero lin).log bulk_pos.ne').fun_neg.deriv]
    exact neg_neg_of_pos (div_pos slope bulk_pos)
  · -- Log and average.
    let g (b : K) (z : Z) := Real.log (d.stretch b z)
    have log (b : K) : CConv (1 : ℕ) (𝓝 b) (p, 0) g (g b) :=
      ((cv b).of_le (by simp)).comp_left
        ((lt_mem_nhds (hpos b)).mono fun _ h => Real.contDiffAt_log.mpr h.ne')
    apply (cesaro log).neg.congr
    · exact (tendsto_snd.eventually exact_rate).mono fun w hw => (hw w.1).2
    · filter_upwards [near, continuousAt_fst.eventually fix] with ⟨y, x⟩ ⟨hy, hx⟩ hy₀
      rw [← d.stretch_top hy hx hy₀]

end Dwell

end OAI.MathematicalPhysics.NewtonianGravity.Corner

/-!
## Linear alignment at the probe saddle

Pass from increasing traces (in the two separate blocks) to increasing determinant
of the unstable block. We work in fixed coordinates, aligning the axes with stable
and unstable directions just at the reference spin.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Pair Filter Corner.Dwell
open scoped Topology FastNormed

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hyperbolicity, with sensitivity of the unstable volume. -/
def Hyperbolic (p : ℝ) (M : ℝ → E × E →L[ℝ] E × E) : Prop :=
  (∃ (A : E →L[ℝ] E) (B : E ≃L[ℝ] E), ‖A‖ < 1 ∧ ‖B.symm.toContinuousLinearMap‖ < 1 ∧
    0 < B.toContinuousLinearMap.det ∧ M p = A.prodMap B) ∧
  0 < deriv (fun y => (reduced (M y) 0).det) p

lemma Hyperbolic.congr {p : ℝ} {M N : ℝ → E × E →L[ℝ] E × E}
    (h : Hyperbolic p M) (eq : N =ᶠ[𝓝 p] M) : Hyperbolic p N := by
  refine ⟨?_, h.2.trans_eq (eq.symm.fun_comp (fun L => (reduced L 0).det)).deriv_eq⟩
  rw [eq.self_of_nhds]
  exact h.1

/-- One saddle block. -/
structure Rising (p : ℝ) (M : ℝ → End) : Prop where
  diff : DifferentiableAt ℝ M p
  area : ∀ᶠ y in 𝓝 p, (M y).det = 1
  high : 2 < tr (M p)
  slope : 0 < deriv (fun y => tr (M y)) p

/-- Linear map in new coordinates. -/
def reframe {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E ≃L[ℝ] F) (L : F →L[ℝ] F) : E →L[ℝ] E :=
  g.symm.toContinuousLinearMap.comp (L.comp g.toContinuousLinearMap)

end

variable {p : ℝ} {M : ℝ → End}

lemma reframe_trace (g : Pair ≃L[ℝ] Pair) (L : End) :
    tr (reframe g L) = tr L := by
  change tr (g.symm.toContinuousLinearMap * (L * g.toContinuousLinearMap)) = _
  have eq : g.toContinuousLinearMap * g.symm.toContinuousLinearMap = 1 :=
    ContinuousLinearMap.ext g.apply_symm_apply
  rw [tr_mul_comm, mul_assoc, eq, mul_one]

lemma Rising.reframe_saddle (h : Rising p M) (g : Pair ≃L[ℝ] Pair) :
    Rising p (fun y => reframe g (M y)) where
  diff := ((g.symm.arrowCongr g.symm).differentiableAt.comp _ h.diff :)
  area := h.area.mono fun y hy =>
    (LinearMap.det_conj (M y).toLinearMap g.symm.toLinearEquiv).trans hy
  high := by rw [reframe_trace]; exact h.high
  slope := by simp_rw [reframe_trace]; exact h.slope

lemma eigen {L : End} (hd : L.det = 1) {a : ℝ} (root : a * (tr L - a) = 1) :
    ∃ v : Pair, v ≠ 0 ∧ L v = a • v := by
  have det : (L + (-a) • (1 : End)).det = 0 := by
    rw [det_add, hd, mul_smul_comm, mul_one, map_smul, tr_adj, smul_eq_mul, det_smul, det_one]
    linear_combination -root
  obtain ⟨v, hv, h⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.det_eq_zero_iff_ker_ne_bot.mp det)
  change L v + (-a) • v = 0 at hv
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at hv
  exact ⟨v, h, hv⟩

lemma diagonalize {L : End} (hd : L.det = 1) (ht : 2 < tr L) :
    ∃ (g : Pair ≃L[ℝ] Pair) (a b : ℝ), 0 < a ∧ a < 1 ∧ 1 < b ∧
      reframe g L = mat a 0 0 b := by
  have cont : Continuous (fun s => s * (tr L - s)) :=
    continuous_id.mul (continuous_const.sub continuous_id)
  obtain ⟨a, ⟨a0, a1⟩, ha⟩ := intermediate_value_Ioo zero_le_one cont.continuousOn
    (a := 0) (show (1 : ℝ) ∈ Set.Ioo _ _ from ⟨by simp, by rw [one_mul]; linarith⟩)
  let b := tr L - a
  have hb : b * (tr L - b) = 1 := by
    rw [show tr L - b = a by dsimp [b]; ring, mul_comm]
    exact ha
  have b1 : 1 < b := by dsimp [b]; linarith
  obtain ⟨v, hv, ev⟩ := eigen hd ha
  obtain ⟨w, hw, ew⟩ := eigen hd hb
  have inv : (cols (v, w)).IsInvertible := by
    rw [isInvertible_iff, det_cols]
    intro h
    obtain ⟨c, rfl⟩ := (area_eq_zero_iff hv).mp h
    rw [map_smul, ev, smul_comm, smul_left_inj hw] at ew
    exact (a1.trans b1).ne ew
  obtain ⟨g, hg⟩ := inv
  refine ⟨g, a, b, a0, a1, b1, ContinuousLinearMap.ext fun z => g.injective ?_⟩
  change g (g.symm (L (g z))) = _
  have eq : ⇑g = ⇑(cols (v, w)) := congrArg (fun f : End => ⇑f) hg
  rw [g.apply_symm_apply, eq, cols_apply, cols_apply, mat_apply]
  simp only [map_add, map_smul, ev, ew, zero_mul, add_zero, zero_add, smul_smul]
  rw [mul_comm a, mul_comm b]

lemma Rising.slope_axis (h : Rising p M) {a b : ℝ} (ab : a < b) (hb : 0 < b)
    (diag : M p = mat a 0 0 b) :
    0 < deriv (fun y => (reduced (M y) 0).det) p := by
  let D := deriv M p
  have d : HasDerivAt M D p := h.diff.hasDerivAt
  have det : tr (adj (M p) * D) = 0 := by
    have det' := (Pair.hasFDerivAt_det _).comp_hasDerivAt p d
    exact det'.unique ((hasDerivAt_const p 1).congr_of_eventuallyEq h.area)
  have trace : 0 < tr D :=
    h.slope.trans_eq (tr.hasFDerivAt.comp_hasDerivAt p d).deriv

  let proj : End →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.apply ℝ Pair e₂)
  have eq : (fun y => (reduced (M y) 0).det) = proj ∘ M :=
    funext fun y => LinearMap.det_ring (reduced (M y) 0).toLinearMap
  rw [eq, (proj.hasFDerivAt.comp_hasDerivAt p d).deriv]
  change 0 < (D e₂).2
  apply pos_of_mul_pos_right _ (sub_pos.mpr ab).le
  have e : (b - a) * (D e₂).2 = b * tr D := by
    rw [diag, adj_mat, neg_zero, tr_eq, mul_apply_pair, mul_apply_pair, mat_apply, mat_apply] at det
    rw [tr_eq]
    linear_combination -det
  exact (mul_pos hb trace).trans_eq e.symm

lemma Rising.hyperbolic (h : Rising p M) :
    ∃ g : Pair ≃L[ℝ] Pair, Hyperbolic p (fun y => reframe g (M y)) := by
  obtain ⟨g, a, b, a0, a1, b1, diag⟩ := diagonalize h.area.self_of_nhds h.high
  have b0 := zero_lt_one.trans b1
  refine ⟨g, ?_, (h.reframe_saddle g).slope_axis (a1.trans b1) b0 diag⟩
  let B := Units.mk0 b b0.ne' • ContinuousLinearEquiv.refl ℝ ℝ
  refine ⟨a • 1, B, ?_, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg a0.le]; exact a1
  · change ‖b⁻¹ • (1 : ℝ →L[ℝ] ℝ)‖ < 1
    rw [norm_smul, norm_one, mul_one, norm_inv, Real.norm_of_nonneg b0.le]
    exact inv_lt_one_of_one_lt₀ b1
  · have e : B.toContinuousLinearMap.det = b * 1 := LinearMap.det_ring B.toLinearEquiv.toLinearMap
    rw [e, mul_one]; exact b0
  · apply diag.trans
    exact ContinuousLinearMap.ext fun x => by
      rw [mat_apply, zero_mul, zero_mul, add_zero, zero_add]
      rfl

/-! ### Combining the two blocks -/

def shuffle := ContinuousLinearEquiv.prodProdProdComm ℝ ℝ ℝ ℝ ℝ

lemma contract_prod {A B : ℝ →L[ℝ] ℝ} (hA : ‖A‖ < 1) (hB : ‖B‖ < 1) :
    ‖A.prodMap B‖ < 1 := by
  refine lt_of_le_of_lt ((A.prodMap B).opNorm_le_bound (by positivity) ?_) (max_lt hA hB)
  intro x
  rw [Prod.norm_def]
  exact max_le ((A.le_opNorm_of_le (norm_fst_le x)).trans (mul_le_mul_of_nonneg_right
    (le_max_left ..) (norm_nonneg x))) ((B.le_opNorm_of_le (norm_snd_le x)).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg x)))

lemma prod_det (A B : ℝ →L[ℝ] ℝ) : (A.prodMap B).det = A.det * B.det :=
  LinearMap.det_prodMap A.toLinearMap B.toLinearMap

variable {N : ℝ → End}

lemma growing_prod {f g : ℝ → ℝ} (fpos : 0 < f p) (gpos : 0 < g p)
    (hf : 0 < deriv f p) (hg : 0 < deriv g p) :
    0 < deriv (fun y => f y * g y) p := by
  rw [deriv_fun_mul (differentiableAt_of_deriv_ne_zero hf.ne')
    (differentiableAt_of_deriv_ne_zero hg.ne')]
  exact add_pos (mul_pos hf gpos) (mul_pos fpos hg)

lemma Hyperbolic.prod (hM : Hyperbolic p M) (hN : Hyperbolic p N) :
    Hyperbolic p (fun y => reframe shuffle ((M y).prodMap (N y))) := by
  obtain ⟨⟨A, B, a, b, ab, h⟩, dM⟩ := hM
  obtain ⟨⟨A', B', a', b', ab', h'⟩, dN⟩ := hN
  refine ⟨⟨A.prodMap A', B.prodCongr B', contract_prod a a', (contract_prod b b' :), ?_, ?_⟩, ?_⟩
  · exact (mul_pos ab ab').trans_eq (prod_det _ _).symm
  · dsimp only
    rw [h, h']
    rfl
  · change 0 < deriv (fun y => ((reduced (M y) 0).prodMap (reduced (N y) 0)).det) p
    simp only [prod_det]
    apply growing_prod _ _ dM dN
    · rw [h]; exact ab
    · rw [h']; exact ab'

lemma Rising.both (hM : Rising p M) (hN : Rising p N) :
    ∃ g : Axes 3, Aligned 3 g ∧ Hyperbolic p (fun y => reframe g ((M y).prodMap (N y))) := by
  obtain ⟨e, he⟩ := hM.hyperbolic
  obtain ⟨n, hn⟩ := hN.hyperbolic
  exact ⟨shuffle.trans (e.prodCongr n), ⟨e, n, fun _ _ => rfl⟩, (he.prod hn :)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density

/-! ## Construction -/

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Density

open Probe Corner Pair Filter
open scoped Topology ContDiff FastNormed PortCache FrameCache

variable {T : Setup} {d : ℕ}

local notation "X" => SplitCoord d
local notation "Z" => ℝ × X

/-! ### Passing along a chain -/

/-- Relation by a limit passage at zero bindings. -/
def Rel (T : Setup) (z : Z) (a b : Z → Center d) : Prop :=
  ∃ (F : ℝ → Cross d) (Fk : ℕ → ℝ → Cross d),
    Shadow T.toStation (fun _ => 1) (fun _ => id) atTop (z.1, a z, 0) Fk F ∧
      ∀ᶠ t in 𝓝 z, (F t.1 (a t, 0)).1 = b t

lemma Rel.trans (good : T.Good) {z : Z} {a b c : Z → Center d}
    (h : Rel T z a b) (k : Rel T z b c) : Rel T z a c := by
  obtain ⟨F, _, hf, e⟩ := h
  obtain ⟨G, _, hg, f⟩ := k
  rw [← e.self_of_nhds] at hg
  obtain ⟨_, sh⟩ := hf.join_seq hg good.toGood

  refine ⟨_, _, sh, ?_⟩
  filter_upwards [e, f] with t et ft
  change (G t.1 ((F t.1 (a t, 0)).1, 0)).1 = _
  rw [et, ft]

lemma Runs.of_chain {P : Probe d} (good : T.Good) {n : ℕ} (hn : 0 < n) {z : Z}
    (w : ℕ → Z → Center d)
    (start : P.entry n =ᶠ[𝓝 z] w 0)
    (finish : P.exit n =ᶠ[𝓝 z] w n)
    (step : ∀ i, i < n → Rel T z (w i) (w (i + 1))) :
    P.Runs T n z := by
  have aux i (hi : 1 ≤ i) (hin : i ≤ n) : Rel T z (w 0) (w i) := by
    induction i, hi using Nat.le_induction with
    | base => exact step _ hn
    | succ i _ ih => exact (ih (Nat.le_of_succ_le hin)).trans good (step i hin)
  obtain ⟨F, Fk, sh, eq⟩ := aux n hn le_rfl
  rw [← start.eq_of_nhds] at sh
  refine ⟨F, Fk, ?_, sh.conv, sh.patch_nhds⟩
  filter_upwards [start, finish, eq] with _ a b c
  rw [a, b, c]

/-! ### Dwelling -/

local instance : FastBox (Half d) := {}

lemma probe_at (good : T.Good) {F : ℝ → Cross d} {c : ℝ → Center d} {p : ℝ} {g : Axes d}
    (h : Actual T F (𝓝 (p, c p, 0))) (hc : CAt ∞ c p)
    (pl : Planar d (c p)) (inside : ‖c p‖ < T.r)
    (fix : ∀ᶠ j in 𝓝 p, (F j (c j, 0)).1 = c j)
    (align : Aligned d g)
    (hyp : Hyperbolic p (fun j => reframe g ((F j).block (c j, 0)))) :
    ∃ P : Probe d, P.Good T p := by
  -- Center map at zero bindings, in aligned coordinates.
  let pt (j : ℝ) (x : X) := c j + g x
  let H (j : ℝ) (x : X) := g.symm ((F j (pt j x, 0)).1 - c j)
  have here j : pt j 0 = c j := by simp only [pt, map_zero, add_zero]
  have fixed : ∀ᶠ j in 𝓝 p, H j 0 = 0 := by
    filter_upwards [fix] with j e
    simp only [H, here, e, sub_self, map_zero]

  have cp := hc.comp (p, (0 : X)) (f := Prod.fst) cAt_fst
  have arg : CAt ∞ (fun z => (z.1, pt z.1 z.2, (0 : Pair))) (p, 0) := by
    have cg := (ContDiff.cAt (g.contDiff (n := ∞))).comp (p, (0 : X)) cAt_snd
    exact cAt_fst.prodMk ((cp.add cg).prodMk .const)
  rw [← here] at h
  have cd : CAt ∞ (Function.uncurry H) (p, 0) := by
    have out := CAt.comp _ (g := Function.uncurry F) (by exact h.smooth) arg
    exact ((ContDiff.cAt g.symm.contDiff).comp _ (out.fst.sub cp) :)
  have gen := arg.continuousAt.eventually h.eventually
  have hyp' : Hyperbolic p (fun j => fderiv ℝ (H j) 0) := by
    apply hyp.congr
    filter_upwards [(tendsto_id.prodMk_nhds tendsto_const_nhds).eventually gen] with j hj
    have dpt : HasFDerivAt (pt j) g.toContinuousLinearMap 0 :=
      g.hasFDerivAt.const_add (c j)
    have step := (Cross.hasFDerivAt_block hj.passes.diff).comp (f := pt j) 0 dpt
    rw [← here]
    exact ((g.symm.hasFDerivAt.comp _ (step.sub_const (c j))).fderiv :)

  -- Dwell in a small ball contained in the passage domain.
  rw [nhds_prod_eq] at gen
  obtain ⟨s, hs, t, ht, ok⟩ := eventually_prod_iff.mp gen
  obtain ⟨R, hR, tiny⟩ := Metric.eventually_nhds_iff.mp ht
  obtain ⟨⟨A, B, hA, hB, pos, lin⟩, slope⟩ := hyp'
  obtain ⟨q, hq, q1⟩ := exists_between (max_lt hA hB)
  obtain ⟨r, hr, rR, Ω, hp, ⟨D⟩⟩ := dwell_local (by simp)
    (max_lt_iff.mp hq).1 (max_lt_iff.mp hq).2 q1 cd.ev fixed.self_of_nhds lin hR zero_lt_one

  let P : Probe d := ⟨c, g, Function.uncurry D.stable, Function.uncurry D.unstable,
    fun n => Function.uncurry (D.ends n)⟩
  have near {Y : Type} [NormedAddCommGroup Y] :
      ∀ᶠ z in 𝓝 (p, (0 : Y)), z.1 ∈ Ω ∧ ‖z.2‖ < r :=
    (continuousAt_fst.eventually (D.isOpen.mem_nhds hp)).and
      (continuousAt_snd.norm.eventually (gt_mem_nhds (by simpa using hr)))
  obtain ⟨det, rate⟩ := D.det_rate hp fixed lin pos slope
  have zero := fixed.self_of_nhds
  refine ⟨P, hc, pl, inside, align,
    near.mono (fun _ h => D.cd_stable h.1 h.2), near.mono (fun _ h => D.cd_unstable h.1 h.2),
    D.stable_zero hp zero, D.unstable_zero hp zero, D.stable_tangent hp zero lin,
    D.unstable_tangent hp zero lin, D.conv_ends hp (by simpa using hr), det, rate, ?_⟩

  filter_upwards [continuousAt_fst.eventually hs, near.eventually_nhds] with z hz near' n hn
  let w (i : ℕ) (z : Z) := pt z.1 (D.path n z.1 z.2 i)
  refine Runs.of_chain good hn w ?_ ?_ ?_
  · exact near'.mono fun _ ⟨hj, hx⟩ => congrArg (pt _) (D.path_zero hj hx n).symm
  · exact near'.mono fun _ ⟨hj, hx⟩ => congrArg (pt _) (D.path_last hj hx n).symm
  · intro i hi
    have small := near'.self_of_nhds
    have bd := (D.segment small.1 small.2 n).norm i hi.le
    have step := ok hz (tiny (by rw [dist_zero_right]; exact bd.trans rR))
    refine ⟨F, _, (Shadow.fixed step :), ?_⟩
    filter_upwards [near'] with ⟨j, x⟩ ⟨hj, hx⟩
    have map_pt y : pt j (H j y) = (F j (pt j y, 0)).1 := by
      simp only [pt, H, g.apply_symm_apply, add_sub_cancel]
    exact (map_pt _).symm.trans (congrArg (pt j) ((D.segment hj hx n).step i hi))

/-! ### Both dimensions -/

/-- Two plane blocks along a planar fixed point curve. -/
def blocks (F : ℝ → Cross 3) (c : ℝ → Pair) (p : ℝ) : FrmLin :=
  FrmLin.restrict ((F p).block ((c p, 0), 0))

lemma both (good : T.Good) {F : ℝ → Cross 3} {c : ℝ → Pair} {p : ℝ}
    (h : Actual T F (𝓝 (p, (c p, 0), 0))) (hc : CAt ∞ c p) (inside : ‖c p‖ < T.r)
    (fix : ∀ᶠ j in 𝓝 p, (F j ((c j, 0), 0)).1 = (c j, 0))
    (east : Rising p (fun j => (blocks F c j).1))
    (north : Rising p (fun j => (blocks F c j).2))
    (hd : d = 2 ∨ d = 3) :
    ∃ P : Probe d, P.Good T p := by
  have arg : ContinuousAt (fun j => ((j, (c j, 0), 0) : ℝ × Port 3)) p :=
    continuousAt_id.prodMk ((hc.continuousAt.prodMk continuousAt_const).prodMk continuousAt_const)
  have gen := arg.eventually h.eventually
  rcases hd with rfl | rfl
  · obtain ⟨g, hyp⟩ := east.hyperbolic
    have plane : Actual T (fun j => (F j).plane) (𝓝 (p, c p, 0)) :=
      h.plane (continuousAt_fst.prodMk (Port.incl.continuous.continuousAt.comp continuousAt_snd))
    refine probe_at (g := g) good plane hc trivial inside ?_ trivial (hyp.congr ?_)
    · exact fix.mono fun _ e => (congrArg Prod.fst e :)
    · filter_upwards [gen] with j hj
      exact congrArg (reframe g) (Cross.block_plane hj.passes.diff)
  · obtain ⟨g, align, hyp⟩ := east.both north
    refine probe_at good h (hc.prodMk .const) rfl ?_ fix align (hyp.congr ?_)
    · exact max_lt inside (by simpa using good.r_pos)
    · filter_upwards [gen] with j hj
      exact congrArg (reframe g) (hj.passes.diag rfl).1.symm

/-! ### Variation of spin -/

lemma rising_near {M : ℝ → End} {u : ℝ → ℝ} {p : ℝ}
    (base : u p = 1) (incr : 0 < deriv u p)
    (high : 2 < tr (M 1)) (slope : 0 < deriv (tr ∘ M) 1)
    (cd : ContDiffAt ℝ 1 (M ∘ u) p)
    (area : ∀ᶠ j in 𝓝 p, (M (u j)).det = 1) :
    ∀ᶠ j in 𝓝 p, Rising j (M ∘ u) := by
  rw [← base] at high slope
  have pos : 0 < deriv ((tr ∘ M) ∘ u) p := by
    rw [deriv_comp p (differentiableAt_of_deriv_ne_zero slope.ne')
      (differentiableAt_of_deriv_ne_zero incr.ne')]
    exact mul_pos slope incr
  have smooth : ContDiffAt ℝ 1 ((tr ∘ M) ∘ u) p := tr.contDiff.comp_contDiffAt p cd
  have d := smooth.derivWithin (m := 0) (by simp)
  filter_upwards [cd.eventually (by simp), area.eventually_nhds,
    smooth.continuousAt.eventually (lt_mem_nhds high),
    d.continuousAt.eventually (lt_mem_nhds pos)] with _ c a h s
  exact ⟨c.differentiableAt one_ne_zero, a, h, s⟩

lemma smooth_blocks {F : ℝ → Cross 3} {c : ℝ → Pair} {p : ℝ}
    (h : Actual T F (𝓝 (p, (c p, 0), 0))) (hc : CAt ∞ c p) :
    ContDiffAt ℝ 1 (blocks F c) p := by
  have hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p, (c p, 0), 0) := h.contDiffAt
  have arg : ContDiffAt ℝ ∞ (fun j => (((c j, 0), 0) : Port 3)) p :=
    (hc.contDiffAt.prodMk contDiffAt_const).prodMk contDiffAt_const
  have df := hf.fderiv (g := fun j => ((c j, 0), 0)) arg (by simp)
  let R := FrmLin.restrict.comp (Cross.pickBlock 3)
  exact ((R.contDiff.comp_contDiffAt p df).of_le (show 1 ≤ (∞ : ℕ∞ω) by simp) :)

public theorem probeProof : ProbeSpec := by
  rintro T good ⟨F, c, h⟩

  -- Undo the parametrization by relative spin.
  let p := T.spin 1
  let u (j : ℝ) := j / T.σ
  have base : u p = 1 := by simp [u, p, Setup.spin, good.σ_pos.ne']
  have spin : (fun j => T.spin (u j)) = id := by
    funext j
    exact mul_div_cancel₀ _ good.σ_pos.ne'
  have du : HasDerivAt u (1 / T.σ) p := (hasDerivAt_id' p).div_const _
  have incr : 0 < deriv u p := du.deriv.symm ▸ one_div_pos.mpr good.σ_pos
  have cu : ContDiff ℝ ∞ u := contDiff_id.div_const _
  have lim : Tendsto u (𝓝 p) (𝓝 1) := base ▸ du.continuousAt

  have actual : Actual T (F ∘ u) (𝓝 (p, (c (u p), 0), 0)) := by
    rw [Actual, ← spin, base]
    have fst : Tendsto Prod.fst (𝓝 (p, (((c 1, 0), 0) : Port 3))) (𝓝 p) := continuousAt_fst
    exact h.realizes.comp
      ((lim.comp fst).prodMk_nhds continuousAt_snd)
      (.of_forall fun _ => cu.contDiffAt)
  have hc : CAt ∞ (c ∘ u) p :=
    CAt.comp p (by rw [base]; exact h.smooth) (ContDiff.cAt cu)

  have path : ContinuousAt (fun j => (j, (((c (u j), 0), 0) : Port 3))) p :=
    continuousAt_id.prodMk ((hc.continuousAt.prodMk continuousAt_const).prodMk continuousAt_const)
  have gen := path.eventually actual.eventually
  let M := blocks F c
  have cd : ContDiffAt ℝ 1 (M ∘ u) p :=
    (smooth_blocks (c := c ∘ u) actual hc :)
  have area : ∀ᶠ j in 𝓝 p, (M (u j)).Good :=
    gen.mono fun _ hj => (hj.passes.diag rfl).2

  -- Both traces are still high and strictly increasing nearby.
  have e := rising_near (M := fun v => (M v).1) base incr
    h.expanding.east h.expanding.slopeEast cd.fst (area.mono fun _ a => a.1)
  have n := rising_near (M := fun v => (M v).2) base incr
    h.expanding.north h.expanding.slopeNorth cd.snd (area.mono fun _ a => a.2)
  have inside : ‖c (u p)‖ < T.r := by rw [base]; exact h.inside
  filter_upwards [gen, hc.eventually, hc.continuousAt.norm.eventually (gt_mem_nhds inside),
    (lim.eventually h.fixed).eventually_nhds, e, n] with _ hj smooth hi fix east north _ hd
  exact both good hj smooth hi fix east north hd

end OAI.MathematicalPhysics.NewtonianGravity.Two.Density
