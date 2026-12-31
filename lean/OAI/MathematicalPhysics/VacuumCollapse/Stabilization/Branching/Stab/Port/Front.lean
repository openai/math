module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBWard
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.StabPBLease
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabCuspPlayer
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.FrontSeal
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabDeskLatch
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.SeamLaw
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tester
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Beat.Sun
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Roof
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Cal.Header.StabGenericHeaderZoom
import Mathlib.Geometry.Manifold.PartitionOfUnity
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.EAlg.Reduced.ReducedAPI
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierSobolev
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Port.Sky.Flight
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Front

open scoped Names

open_stabilization_methods

/-!
# Tests for forward darkness

Hj5.1. After recovery by the beat argument, the remaining gauge and
scale ambiguity is killed using auxiliary stability and marker
detection.

* Echo estimates; blackout.
* Slot tests, especially the marker argument (lit and blank).
* Application, starting with forward vacuum and periodic constraints
  (`makeVacuum`, `makeStrong`, `makeWardReceive`).
* Finish receive test in an invariant space of dark fields, after
  nudging to insert a marker (`makeEarn`).
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section
open SmoothBranching.Extensions
open scoped Extensions.Matrix

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Branching.EAlg SmoothBranching.EAlg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

namespace Echo

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma belt {N : Type} [TopologicalSpace N] {K : Set N}
    (hK : IsCompact K) {f : E → N → F} (lin : IsLinearMap ℝ f)
    (hc : ∀ v, Continuous (f v)) :
    ∃ C, 0 ≤ C ∧ ∀ v x, x ∈ K → ‖f v x‖ ≤ C * ‖v‖ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let L : E →L[ℝ] C(K, F) := LinearMap.toContinuousLinearMap {
    toFun v := ⟨_, (hc v).comp continuous_subtype_val⟩
    map_add' v w := ContinuousMap.ext fun x => congrFun (lin.map_add v w) x
    map_smul' c v := ContinuousMap.ext fun x => congrFun (lin.map_smul c v) x }
  exact ⟨_, norm_nonneg L, fun v x hx => ((L v).norm_coe_le_norm ⟨x, hx⟩).trans (L.le_opNorm _)⟩

/-- Allowed growth of a sequence of slot coefficients on the grid. -/
def Past (r P : ℝ) (v : ℤ → E) : Prop :=
  ∃ D, ∀ m : ℤ, m ≤ 0 → ‖v m‖ ≤ D * Real.exp (-r * (m*P))

variable {r P : ℝ} {v : ℤ → E} {k : ℕ}

/-- Grid decay, using only a local echo. -/
lemma grid (past : Past 2 P v) {f : E → V 4 → F}
    (lin : IsLinearMap ℝ f) (cd : ∀ w, ContDiff ℝ k (f w))
    {w : Ground F}
    (echo : ∀ (m : ℤ) (x : V 3), (fun z => w.uncurry (z + tx (m*P) 0))
      =ᶠ[𝓝 (tx 0 x)] f (v m)) :
    Ha.GridRate P k w := by
  let I := Fin (k+1)
  let jets (e : E) (x : V 3) (i : I) := iteratedFDeriv ℝ i.val (f e) (tx 0 x)
  have cd' e (z) (i : I) : ContDiffAt ℝ i.val (f e) z :=
    (cd e).contDiffAt.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt)
  have jlin : IsLinearMap ℝ jets := {
    map_add := fun e e' => by
      funext x i
      dsimp only [jets]
      rw [lin.map_add]
      exact iteratedFDeriv_add_apply (cd' _ _ i) (cd' _ _ i)
    map_smul := fun c e => by
      funext x i
      dsimp only [jets]
      rw [lin.map_smul]
      exact iteratedFDeriv_const_smul_apply (cd' _ _ i) }
  obtain ⟨C, hC, b⟩ := belt (show IsCompact Ha.ki from isCompact_rad_le _) jlin
    (fun e => continuous_pi fun i =>
      ((cd e).continuous_iteratedFDeriv (by exact_mod_cast Nat.le_of_lt_succ i.isLt)).comp
        (continuous_const.tx continuous_id))
  obtain ⟨D, past⟩ := past
  refine ⟨C*D, fun m hm x hx => jnorm_le_iff.mpr fun i hi => ?_⟩
  rw [show tx (m*P) x = tx 0 x + tx (m*P) 0 by rw [← tx_add, zero_add, add_zero],
    ← iteratedFDeriv_comp_add_right, ((echo m x).iteratedFDeriv ℝ i).self_of_nhds,
    mul_assoc]
  exact (norm_le_pi_norm (jets (v m) x) ⟨i, Nat.lt_succ_of_le hi⟩).trans
    ((b _ _ hx).trans (mul_le_mul_of_nonneg_left (past m hm) hC))

/-- Full past bound for finite-dimensional echoing slots. -/
lemma through (past : Past r P v) (hP : 0 < P) {f : E → ℝ → F}
    (lin : IsLinearMap ℝ f) (hc : ∀ w, Continuous (f w))
    {w : ℝ → F} (echo : ∀ (m : ℤ) t, w (t + m*P) = f (v m) t) (T : ℝ) :
    ∃ C, ∀ t ≤ T, ‖w t‖ ≤ C * Real.exp (-r * t) := by
  let g (e : E) (t : ℝ) := Real.exp (r*t) • f e t
  have h : IsLinearMap ℝ g := {
    map_add := fun _ _ => by funext t; simp [g, lin.map_add, smul_add]
    map_smul := fun _ _ => by funext t; simp [g, lin.map_smul]; exact smul_comm ..
  }
  obtain ⟨C, hC, b⟩ := belt (K := Icc T (T+P)) isCompact_Icc h
    (fun e => (continuous_const.mul continuous_id).rexp.smul (hc e))
  obtain ⟨D, past⟩ := past
  refine ⟨C*D, fun t ht => ?_⟩
  let m := ⌊(t-T)/P⌋
  have hm : (m:ℝ)*P ≤ t-T := (le_div_iff₀ hP).mp (Int.floor_le _)
  have hm' : t-T < ((m:ℝ)+1)*P := (div_lt_iff₀ hP).mp (Int.lt_floor_add_one _)
  have bm : m ≤ 0 := by
    exact_mod_cast nonpos_of_mul_nonpos_left (hm.trans (sub_nonpos.mpr ht)) hP
  let s := t - m*P
  have bs := (b (v m) s ⟨by unfold s; linarith, by unfold s; linarith⟩).trans
    (mul_le_mul_of_nonneg_left (past m bm) hC)
  have eq : s + m*P = t := sub_add_cancel ..
  rw [← mul_le_mul_iff_right₀ (Real.exp_pos (r*s)), mul_left_comm _ (C*D), ← Real.exp_add,
    show r*s + -r*t = -r * (m*P) by rw [← eq]; ring, mul_assoc C]
  unfold g at bs
  rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, ← echo, eq] at bs

open scoped Manifold

/-! ### Extension with grid bounds -/

/-- Patch local extensions with prescribed values (given by `R`). -/
lemma patch {R : V 4 → F → Prop}
    (h : ∀ x, ∃ f, ContDiffAt ℝ k f x ∧
        ∀ᶠ y in 𝓝 x, ∀ u, R y u → f y = u) :
    ∃ f, ContDiff ℝ k f ∧ ∀ y u, R y u → f y = u := by
  have cv (x) : Convex ℝ {w | ∀ u, R x u → w = u} :=
    fun _ hw _ hv _ _ _ _ hab u hu => by rw [hw u hu, hv u hu, ← add_smul, hab, one_smul]
  obtain ⟨f, hf⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, V 4) (n := k) cv
    (by
      intro x
      obtain ⟨g, c, e⟩ := h x
      exact ⟨_, (c.eventually (by simp)).and e, g,
        contMDiffOn_iff_contDiffOn.mpr (fun _ h => h.1.contDiffWithinAt), fun _ h => h.2⟩)
  exact ⟨_, contMDiff_iff_contDiff.mp f.contMDiff, hf⟩

/-- First extend an entire linear family. Linearity only required on the open
region; extensions can start out unrelated. -/
lemma extend_linear {U : Set (V 4)} {f : E → V 4 → F}
    (lin : ∀ x ∈ U, IsLinearMap ℝ (f · x))
    (cd : ∀ w x, x ∈ closure U → ContDiffAt ℝ k (f w) x) :
    ∃ g : E → V 4 → F, IsLinearMap ℝ g ∧ (∀ w, ContDiff ℝ k (g w)) ∧
      ∀ w, EqOn (g w) (f w) U := by
  let b := Module.finBasis ℝ E
  have h (i) : ∃ g, ContDiff ℝ k g ∧ EqOn g (f (b i)) U := by
    obtain ⟨g, hg, e⟩ := patch (k := k) (R := fun x u => x ∈ U ∧ f (b i) x = u) (by
      intro x
      by_cases hx : x ∈ closure U
      · exact ⟨_, cd _ _ hx, .of_forall (fun _ _ hu => hu.2)⟩
      · exact ⟨fun _ => 0, contDiffAt_const, (isClosed_closure.isOpen_compl.eventually_mem hx).mono
          (fun _ h _ hu => (h (subset_closure hu.1)).elim)⟩)
    exact ⟨_, hg, fun _ hx => e _ _ ⟨hx, rfl⟩⟩
  choose g cg eg using h
  let L := b.constr ℝ g
  have eq (e) : L e = ∑ i, (b.repr e i) • g i := by
    conv_lhs => rw [← b.sum_repr e, map_sum]
    simp [L]
  refine ⟨_, L.isLinear, (fun w => ?_), fun w x hx => ?_⟩
  · change ContDiff _ _ (fun x => L w x)
    simp_rw [eq, Finset.sum_apply, Pi.smul_apply]
    exact ContDiff.sum fun i _ => contDiff_const.smul (cg i)
  · rw [eq, Finset.sum_apply]
    let m := (lin _ hx).mk' _
    have := congrArg m (b.sum_repr w)
    rw [map_sum] at this
    simp_rw [map_smul] at this
    simpa only [Pi.smul_apply, fun i => eg i hx] using! this

/-- Extend a field given on a periodic region, with grid
bounds. Move an extension from the initial grid by the echo law,
then glue, so the extensions are exact echoes near this grid and
its translates. -/
lemma extend (past : Past 2 P v) (hP : 0 < P)
    {U : Set (V 4)} (u : ∀ x ∈ U, ∀ m : ℤ, x - tx (m*P) 0 ∈ U)
    {f : E → V 4 → F}
    (lin : ∀ x ∈ U, IsLinearMap ℝ (f · x))
    (cd : ∀ w x, x ∈ closure U → ContDiffAt ℝ k (f w) x)
    (echo : ∀ m x, x ∈ U → f (v m) (x + tx P 0) = f (v (m+1)) x) :
    ∃ w : Ground F, EqOn w.uncurry (f (v 0)) U ∧
      ContDiff ℝ k w.uncurry ∧ Ha.GridRate P k w := by
  have time : Continuous (fun y : V 4 => y 0) := continuous_apply _
  obtain ⟨g, lg, cg, eg⟩ := extend_linear lin cd
  let copy m y := g (v m) (y - tx (m*P) 0)
  have eq (y) (hy : y ∈ U) (m) : copy m y = f (v 0) y := by
    have per : Function.Periodic (copy · y) 1 := by
      intro n
      dsimp only [copy]
      rw [eg _ (u _ hy _), eg _ (u _ hy _), ← echo n _ (u _ hy _), sub_add,
        ← tx_sub, Int.cast_add, Int.cast_one, add_mul, one_mul,
        add_sub_cancel_right, sub_self]
    simpa [copy, eg _ hy] using per.zsmul m 0
  let R (x) z := (x ∈ U ∧ f (v 0) x = z) ∨ ∃ m : ℤ, |x 0 / P - m| < 1/4 ∧ copy m x = z
  obtain ⟨w, cw, ew⟩ := patch (R := R) (k := k) (by
    intro x
    let i := round (x 0 / P)
    refine ⟨copy i, ((cg _).comp (contDiff_id.sub contDiff_const)).contDiffAt, ?_⟩
    have ev : ∀ᶠ y in 𝓝 x, |y 0 / P - i| < 3/4 :=
      ContinuousAt.eventually_lt (ContinuousAt.abs
        (((time.div_const P).continuousAt).sub continuousAt_const))
        continuousAt_const
        ((abs_sub_round _).trans_lt (by norm_num))
    filter_upwards [ev] with y hy
    rintro _ (⟨hu, rfl⟩ | ⟨m, hm, rfl⟩)
    · exact eq _ hu i
    · have : -1 < (i:ℝ) - m ∧ (i:ℝ) - m < 1 := by
        constructor <;> linarith only [abs_lt.mp hm, abs_lt.mp hy]
      norm_cast at this
      rw [show m = i by omega])
  refine ⟨Ground.curry w, by simpa using (show EqOn w _ U from
    fun _ h => ew _ _ (.inl ⟨h, rfl⟩)), by simpa, grid past lg cg (fun m x => ?_)⟩
  rw [Ground.uncurry_curry]
  have ev : ∀ᶠ y in 𝓝 (tx 0 x), |(y 0 + m*P) / P - m| < 1/4 :=
    ContinuousAt.eventually_lt (ContinuousAt.abs
      ((((time.continuousAt).add continuousAt_const).div_const P).sub
        continuousAt_const))
      continuousAt_const (by simp [hP.ne'])
  exact ev.mono fun _ h => ew _ _ (.inr ⟨m, h, by simp [copy]⟩)

end Echo

/-! ## Killing the diffeomorphism generator by auxiliary blackout -/

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ

local notation "G" => Ten ℝ
variable {u v : Ground G}

def seen (u v : Ground G) : V 4 → G :=
  fun x => ten (fderiv ℝ Reduced.decode (u.uncurry x) (v.uncurry x))

lemma cd_seen {n : ℕ∞ω} {x} (hu : ContDiffAt ℝ n u.uncurry x)
    (hv : ContDiffAt ℝ n v.uncurry x) : ContDiffAt ℝ n (seen u v) x :=
  ten.contDiff.comp_contDiffAt _
    (((Reduced.decode_cd contDiffAt_id).fderiv_right le_rfl |>.comp x hu).clm_apply hv)

lemma scale_eq (x) : Beat.scale x = Real.exp (seam .i x) := by
  simp [Beat.scale, seam, Cyl.scaleLog, Cyl.Ch.sgn]

lemma phys (u) : Beat.phys (met u) = gland .i u := by
  funext x
  unfold Beat.phys Beat.scaled met
  rw [scale_eq, ← map_smul, ← mat_gland, ten_mat]

lemma scaled (u v) : Beat.scaled (seen u v) = dGland .i u v := by
  funext x
  rw [Beat.scaled, seen, Reduced.fderiv_decode, map_smul, ten_mat, scale_eq, ← mul_smul,
    ← Real.exp_add]
  rfl

/-- Pure gauge plus scaling, restated for the reduced variables. -/
lemma via_drape {w : Ground (V 4)} {x : V 4} {c : ℝ}
    (hg : Reduced.Good (u.uncurry x))
    (hv : seen u v x = Beat.gauge (met u) w.uncurry x + c • ten (met u x)) :
    v.uncurry x = drape .i u w x + (c / 2) • Reduced.scale := by
  let d : Ground G := fun _ _ => (c / 2) • Reduced.scale
  have hd : dGland .i u d x = c • Beat.phys (met u) x := by
    rw [dGland, show d.uncurry x = (c / 2) • Reduced.scale from rfl, Matrix.mulVec_smul,
      Reduced.lift_scale, ← mul_smul (c/2), div_mul_cancel₀ _ (by norm_num),
      smul_comm, phys]
    rfl
  rw [← sub_eq_iff_eq_add]
  change (v - d : Ground G).uncurry x = _
  rw [eq_drape_iff _ hg, dGland_sub, hd, ← scaled, Beat.scaled, hv, Beat.gauge,
    smul_add, smul_inv_smul₀ (show Beat.scale x ≠ 0 from Real.exp_ne_zero _),
    smul_comm (Beat.scale x) c, ← phys]
  exact add_sub_cancel_right ..

/-! ### Gauge equation on the closure -/

lemma jet {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Ground E) (z) : f.j1.uncurry z = j1 f.uncurry z := by
  simp [Ground.j1, Ground.uncurry, j1]

lemma read {i : Setup} {pad c : ℝ} {v v' : Ground G}
    (ht : i.Timed pad)
    (he : ∀ z ∈ i.sensors, v.uncurry z = v'.uncurry z + c • Reduced.scale) :
    i.readX v = i.readX v' := by
  funext m j
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc (fun t _ => ?_)
  refine MeasureTheory.setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet (fun x hx => ?_)
  by_cases h : i.recvX j t x = 0
  · simp [h]
  have fp : tx t x ∈ Ha.footprint (i.recvX j) :=
    ⟨subset_closure (by simpa [Function.mem_support] using h),
      by simpa using hx⟩
  have := he _ (mem_iUnion.mpr ⟨j, .inl (.inl fp)⟩)
  simp only [Ground.uncurry_apply, tx_zero, sp_tx] at this
  simp [this, dotProduct_add, Reduced.scale, ht.scale]

lemma constraint [WardAPI] {s : Scene} {u v v' : Ground G}
    {U : Set (V 4)} (hU : IsOpen U) (hs : s.setup.sensors ⊆ closure U)
    (hv : ContDiff ℝ 1 v.uncurry) (hv' : ∀ z ∈ closure U, ContDiffAt ℝ 1 v'.uncurry z)
    {c : ℝ}
    (he : ∀ z ∈ U, v.uncurry z = v'.uncurry z + c • Reduced.scale)
    {x} (hx : x ∈ closure U) (desk : s.Desk .i u x) :
    (s.dC u v).uncurry x = (s.dC u v').uncurry x := by
  have cj {f : V 4 → G} (hf : ∀ z ∈ closure U, ContDiffAt ℝ 1 f z) :
      ContinuousOn (j1 f) (closure U) := fun z hz =>
    (j1_cd (m := 0) (hf z hz) (by simp)).continuousAt.continuousWithinAt
  have ej : EqOn (j1 v.uncurry)
      (fun z => j1 v'.uncurry z + (c • Reduced.scale, 0)) (closure U) := by
    refine EqOn.of_subset_closure (fun z hz => ?_) (cj (fun _ _ => hv.contDiffAt))
      ((cj hv').add continuousOn_const) subset_closure (fun _ => id)
    rw [j1_congr (g := fun z => v'.uncurry z + c • Reduced.scale)
      ((hU.eventually_mem hz).mono he)]
    exact Prod.ext rfl (by funext i; simp [j1, grad, pd, fderiv_add_const])
  obtain ⟨_, -, ht⟩ := desk.shape.timed
  rw [desk.dC_eq, desk.dC_eq, read ht.setup
    (fun y hy => congrArg Prod.fst (ej (hs hy))), jet, jet, ej hx]
  have sh : Reduced.shift₁ ((c, 0), 0) = (0, c • Reduced.scale, 0) := by
    simp [Reduced.shift₁, Reduced.shift]; rfl
  dsimp only
  rw [show (0, j1 v'.uncurry x + (c • Reduced.scale, 0)) =
    (0, j1 v'.uncurry x) + Reduced.shift₁ ((c, 0), 0) by rw [sh]; exact Prod.ext (zero_add _).symm rfl,
    map_add, Reduced.fderiv_C_shift (by exact desk.good), add_zero]

open scoped ENat

lemma const_profile {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : E) :
    Profile 4 (fun _ _ => d) :=
  ⟨contDiff_const, fun _ _ _ => rfl⟩

lemma down {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} (hk : 4 ≤ k) {d : Ground E} (h : Profile k d) : Profile 4 d :=
  ⟨h.cd.of_le (WithTop.coe_le_coe.mpr hk), h.per⟩

lemma shape {P : ℝ} {i : Setup} {k : ℕ∞} (hi : i.RightI k P) (hk : 4 ≤ k) :
    Shape 4 i.shrink := by
  obtain ⟨_, p, t⟩ := hi.timed
  refine ⟨⟨?_, ?_⟩, ⟨_, p, t, fun _ _ h => (h rfl).elim, fun _ _ h => (h rfl).elim⟩,
    hi.periodic.span_pos⟩
  · obtain ⟨a, b, c, d, e, f, g⟩ := hi.smooth
    exact ⟨down hk a, fun _ => down hk (b _), fun _ => down hk (c _),
      fun _ => down hk (d _), fun _ => down hk (e _), fun _ => down hk (f _),
      fun _ => down hk (g _)⟩
  · exact ⟨const_profile _, const_profile _, const_profile _, const_profile _⟩

/-- Once forward rigidity gives a smooth vector plus scale in the
open inside, auxiliary stability kills the vector there, provided
it has a controlled extension. -/
lemma blackout [BarrierAPI] [WardAPI] [SiegeAPI]
    {i : Setup} {θ : Turf} {P : ℝ} {k : ℕ∞} (hi : HallI i u k P)
    (hk : 1000000 ≤ k) (ha : ArmorI θ i u P) (hθ : θ.Valid)
    (hf : ∀ t x, x ∈ ki → i.shrink.F u t x = 0)
    {U : Set (V 4)} (hU : IsOpen U)
    (hb : ∀ z ∈ closure U, rad (sp z) < 0.133)
    (hp : ∀ z ∈ closure U, PDE.PastStep (met u) (closure U) z)
    (hs : i.sensors ⊆ closure U)
    (hv : ContDiff ℝ 1 v.uncurry)
    (hc : ∀ t x, x ∈ ki → i.shrink.dC u v t x = 0)
    {w : Ground (V 4)} (hw : ContDiff ℝ 100 w.uncurry)
    (hg : GridRate P 100 w) {c : ℝ}
    (eq : ∀ x ∈ U, seen u v x = Beat.gauge (met u) w.uncurry x + c • ten (met u x)) :
    EqOn w.uncurry 0 U ∧ ∀ x ∈ U, v.uncurry x = (c/2) • Reduced.scale := by
  have inki : closure U ⊆ sp ⁻¹' ki := fun x hx => (hb x hx).le
  have less : (3 : ℕ∞ω) ≤ k := WithTop.coe_le_coe.mpr ((by decide : (3:ℕ∞) ≤ 1000000).trans hk)
  have cu (z) := (hi.profile.cd.of_le less).contDiffAt (x := z)
  have cw (z) := (hw.of_le (by decide : (2 : ℕ∞ω) ≤ 100)).contDiffAt (x := z)
  have desk (z) (hz : z ∈ closure U) : i.shrink.Desk .i u z :=
    ⟨shape hi.setup ((by decide : (4:ℕ∞) ≤ 1000000).trans hk), rfl, cu z, hi.good _ _ (inki hz)⟩
  have zero (z) (hz : z ∈ closure U) : (i.shrink.C u).j1.uncurry z = 0 := by
    have e : (i.shrink.C u).uncurry =ᶠ[𝓝 z] 0 := by
      filter_upwards [(continuous_rad.comp continuous_sp).continuousAt
        (ge_mem_nhds (hb _ hz))] with x hx
      exact (hi.clear hk ha.stable hf).1 _ _ hx
    rw [jet, j1_congr e]
    exact Prod.ext rfl (by funext; simp [j1, grad, pd])
  let v' := Ground.curry (drape .i u w)
  have cv (z) (hz : z ∈ closure U) : ContDiffAt ℝ 1 v'.uncurry z := by
    rw [Ground.uncurry_curry]
    exact drape_cd _ ((cu z).of_le (by decide)) (cw z) (desk z hz).good
  have he (z) (hz : z ∈ U) : v.uncurry z = v'.uncurry z + (c/2) • Reduced.scale := by
    rw [Ground.uncurry_curry]
    exact via_drape (desk z (subset_closure hz)).good (eq z hz)
  have aux (z) (hz : z ∈ closure U) : (i.shrink.aux .x u w).uncurry z = 0 := by
    exact (Aux.N_eq_zero .x (desk _ hz).good).mp <|
      ((desk _ hz).aux_x' (cw z) (zero z hz) (fun y hy => desk y (hs hy))).trans <|
        (constraint (s := i.shrink) hU hs hv cv he hz (desk z hz)).symm.trans
          (hc _ _ (inki hz))
  have endgame := hi.blackout hk ha hθ isClosed_closure inki hp hs .x w
    (fun z _ => cw z) aux (fun _ _ _ _ => hw.contDiffAt) hg
  refine ⟨fun z hz => congrArg Prod.fst (endgame z (subset_closure hz)), fun z hz => ?_⟩
  have jet0 := endgame z (subset_closure hz)
  rw [jet] at jet0
  rw [he z hz, Ground.uncurry_curry, drape, jet0]
  simp [lie]

end

/-!
# Reading a slot by its marker

Hj5.1: three detections in the forward PBH argument. First use
corner precision over an open ray family to detect chart slot
variations. Then use a tape marker: a nonzero TT vector sample
below the horizon, on a longitudinal line that also has a blank.
Smooth terms are eliminated by longitudinal Taylor comparison,
leaving only the varied leading coefficient. This detects spin
and scale. Finally pure slot stability detects the remaining
variation.
-/

section
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port
open _root_.Set _root_.Filter Branching.Frame SmoothBranching.Frame
open scoped Topology _root_.ContDiff SmoothBranching.FastInstances SmoothBranching.Weyl.Fast

open scoped _root_.Matrix Matrix.Norms.Elementwise SmoothBranching.FastInstances.Elementwise Cusp.Fast
sb_fix_matrix

/-! ## The corner reading detects all chart slots -/

section
open SmoothBranching.Bichar
variable {P : ℝ} {g : Met} {a : ℕ} {r : Rates} {s : ℝ → Slot a}

lemma unzoom (r : Rates) (e : Phase) (t) :
    r.dilPhase t (r.dilPhase (-t) e) = e := by
  unfold Rates.dilPhase
  simp [← mul_assoc, ← mul_inv, ← Rates.dil_add, Rates.dil_zero]

lemma undo {b : Slot a} (hb : b.OK) (e : Phase) :
    (b.push (b.back e)).2 = e.2 := by
  simp only [Slot.push, Slot.back]
  rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ (hb.unit_DX _), Matrix.transpose_one, Matrix.one_mulVec]

lemma labels_open [ZoomAPI] (hb : Ready P g r s)
    {U : Set Sky} (ho : IsOpen U) :
    IsOpen {l | ∃ z ∈ U, Label g r s z.t z.phase l} := by
  rw [isOpen_iff_mem_nhds]
  rintro l ⟨z, hz, hl⟩
  have H := hl.facts hb
  have pair : ContinuousAt (fun x => (z.t, x)) l :=
    continuousAt_const.prodMk_nhds continuousAt_id
  have lim := H.cd_ofLabel.continuousAt.tendsto.comp pair.tendsto
  rw [H.ofLabel_eq] at lim
  have sky : ContinuousAt (Sky.ofPhase z.t) z.phase :=
    (continuousAt_const.tx continuousAt_fst).prodMk_nhds continuousAt_snd
  have hm := (sky.tendsto.comp lim).eventually
    (ho.eventually_mem (by simpa [Sky.ofPhase, Sky.phase, Sky.t]))
  filter_upwards [hm, pair.eventually H.eventually_reaches] with x hx hr
  refine ⟨_, hx, ?_⟩
  simpa [Sky.ofPhase, Sky.phase, Sky.t, Function.comp] using hr.spec

/-- Past reading of the corner cannot decay this fast on a whole
labelled open family, unless the chart slot vanishes. The varied
slot `w` is sampled at the indicated echoes of zero only. -/
lemma corner_detect [ZoomAPI] [FloquetAPI] (hb : Ready P g r s)
    {U : Set Sky} (ho : IsOpen U) (hl : ∃ z ∈ U, HasLabel g r s z.t z.phase)
    {w : Slot a}
    (hc : ∀ z ∈ U, ∀ᶠ k : ℕ in atTop,
      |Sky.corner s (fun _ => w) (z.atTime g (-(k*P)))| <
      Real.exp (-(k*P) * (0.02 * common a * r.κ))) :
    w.X = 0 := by
  by_contra h
  obtain ⟨l, ⟨z, hz, hL⟩, e⟩ := slot_detect hb.valid (hb.good 0).ok h (labels_open hb ho)
    (by obtain ⟨_, hz, l, h⟩ := hl; exact ⟨l, _, hz, h⟩)
  have past : Tendsto (fun k : ℕ => -(k*P)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hb.pos)
  obtain ⟨k, small, big⟩ := ((hc z hz).and
    ((past.prodMk (hL.tendsto.comp past)).eventually e)).exists
  have per : s (-(k*P)) = s 0 := by simpa using hb.periodic.int_mul (-(k : ℤ)) 0
  simp only [Function.comp_apply, comoving, unzoom, per, undo (hb.good 0).ok] at big
  apply small.not_ge
  simp only [Sky.corner, Sky.atTime, Sky.t, Sky.ofPhase, tx_zero, sp_tx, per]
  exact big

end

namespace Marker

/-- In comoving variables, a point lit from one page in the tape. -/
structure Lit (θ : Turf) (r : Rates) (P : ℝ) (p : Page) (x : V 3) : Prop where
  single (j : ℤ) : j ≠ 0 → r.dil (j*P) * x ∉ tsupport p
  ink : Weyl.Dv θ.L p x ≠ 0

def Blank (r : Rates) (P : ℝ) (p : Page) (y : V 3) : Prop :=
  ∀ j : ℤ, r.dil (j*P) * y ∉ tsupport p

variable {θ : Turf} {r : Rates} {P : ℝ}

def axis : V 2 := Pi.single 0 1

lemma axis_ne : axis ≠ 0 := by simp [axis]

/-! ## A marker to insert at a station -/

theorem bump (θ : Turf) {u : ℝ} {U : Set (V 3)} (hu : U ∈ 𝓝 (tx u axis)) :
    ∃ p : Page, Page.Built θ p ∧ tsupport p ⊆ U ∧ Weyl.Dv θ.L p (tx u axis) ≠ 0 := by
  obtain ⟨R, hR⟩ := exists_gt (max 1 |u|)
  obtain ⟨R1, Ru⟩ := max_lt_iff.mp hR
  have Ra : ‖axis‖ = 1 := by simp [axis, Pi.norm_single]
  have box : Page.box R ∈ 𝓝 (tx u axis) :=
    inter_mem
      (((continuous_pi fun i : Fin 2 => continuous_apply i.succ).norm.continuousAt)
        (Icc_mem_nhds (by simp [Ra, inv_lt_one_of_one_lt₀ R1]) (by simpa [Ra])))
      ((continuous_apply 0).abs.continuousAt (ge_mem_nhds (by simpa)))
  obtain ⟨ε, hε, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hu box)
  let f : ContDiffBump (tx u axis) := ⟨_, _, half_pos hε, half_lt_self hε⟩
  let l : V 3 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let g z := Real.exp (l z) • axis
  let q : Page := (f.hasCompactSupport.smul_right (f' := g)).toSchwartzMap
    (f.contDiff.smul (l.contDiff.exp.smul contDiff_const))
  have sq : tsupport q ⊆ U ∩ Page.box R :=
    (tsupport_smul_subset_left f g).trans (by rw [f.tsupport_eq]; exact sub)
  refine ⟨Page.long θ q, ⟨R, by positivity, q, fun _ h => (sq (subset_closure h)).2, rfl⟩,
    ?_, ?_⟩
  · exact (Page.tsupport_long ..).trans (sq.trans inter_subset_left)
  · have D n : ⇑(Weyl.Dv n q) =ᶠ[𝓝 (tx u axis)] g := by
      induction n with
      | zero =>
        rw [Weyl.Dv_zero]
        exact f.eventuallyEq_one.mono fun _ h => (congrArg (· • g _) h).trans (one_smul ..)
      | succ n ih =>
        filter_upwards [ih.eventuallyEq_nhds] with z hz
        rw [Nat.add_comm n, Weyl.Dv_add, Weyl.Dv_one, Weyl.D1_apply,
          ((l.hasFDerivAt.exp.smul_const axis).congr_of_eventuallyEq hz).fderiv]
        simp [l, g]
    rw [Page.long, ← Weyl.Dv_add, (D _).self_of_nhds]
    exact smul_ne_zero (Real.exp_pos _).ne' axis_ne

lemma angle_norm (u : ℝ) (t : ℝ) (r : Rates) :
    ‖sp (r.dil t * tx u axis)‖ = Real.exp (t * r.b 0) := by
  have : sp (r.dil t * tx u axis) = Pi.single 0 (Real.exp (t * r.b 0)) := by
    ext i
    simp only [sp, Pi.mul_apply, tx_succ, Rates.dil, Rates.speed_succ, axis]
    by_cases hi : i = 0 <;> simp [hi]
  rw [this, Pi.norm_single, Real.norm_of_nonneg (Real.exp_pos _).le]

/-- A bump and two sampling locations, arbitrarily far in negative
longitudinal coordinate, making respectively a lit and a blank
test. This persists for nearby rates and period. -/
lemma design (hr : r.Valid θ.a) (hP : 0 < P) (B : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ u < B, ∃ v < B, ∃ p : Page, Page.Built θ p ∧
      ∀ᶠ z in 𝓝 (r, P), ∀ (tape : Page) (a : ℝ), a ≠ 0 →
        Function.support (⇑(tape - a • p)) ⊆ Page.box R →
          Lit θ z.1 z.2 tape (tx u axis) ∧ Blank z.1 z.2 tape (tx v axis) := by
  let b (z : Rates × ℝ) := z.2 * z.1.b 0
  let k (z : Rates × ℝ) := z.2 * z.1.κ
  have bc : Continuous b := continuous_snd.mul
    ((continuous_apply _).comp continuous_fst.snd.fst)
  have kc : Continuous k := continuous_snd.mul continuous_fst.fst
  obtain ⟨d, d0, db⟩ := exists_between (mul_pos hP (hr.b_pos 0))
  -- For sufficiently early indices the sample misses the box
  -- in angle. Later indices miss longitudinally by choice of u.
  obtain ⟨N, N0, hN⟩ := ((eventually_le_atBot 0).and
    ((Real.tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const d0)).eventually
      (gt_mem_nhds (inv_pos.mpr hR)))).exists
  obtain ⟨u, uB, hu⟩ := ((eventually_lt_atBot B).and
    ((tendsto_id.const_mul_atBot (Real.exp_pos (N * k (r, P)))).eventually
      (eventually_lt_atBot (-R)))).exists
  obtain ⟨v, vu⟩ := exists_lt u
  let U := {y : V 3 | ‖sp y‖ ∈ Ioo (Real.exp (-d)) (Real.exp d)} \ {tx v axis}
  have mem : U ∈ 𝓝 (tx u axis) := inter_mem
    (((continuous_pi fun i : Fin 2 => continuous_apply i.succ).norm.continuousAt)
      (Ioo_mem_nhds (by simp [axis, Pi.norm_single, d0]) (by simp [axis, Pi.norm_single, d0])))
    (isOpen_ne_fun continuous_id' continuous_const |>.mem_nhds
      (fun e => vu.ne (congrFun e.symm 0)))
  obtain ⟨p, hp, s, non⟩ := bump θ mem
  refine ⟨u, uB, v, vu.trans uB, p, hp, ?_⟩
  have ev : ∀ᶠ z in 𝓝 (r, P), Real.exp (N * k z) * u < -R :=
    (((continuous_const.mul kc).rexp.mul continuous_const).continuousAt) (gt_mem_nhds hu)
  filter_upwards [bc.continuousAt (lt_mem_nhds db), kc.continuousAt
    (lt_mem_nhds (mul_pos hP hr.κ_pos)), ev] with z zb zk zu q a ha sq
  change d < b z at zb
  change 0 < k z at zk
  have away (j : ℤ) (w) (hw : w ≤ u) : z.1.dil (j*z.2) * tx w axis ∉ Page.box R := by
    intro hx
    rcases le_total (j : ℝ) N with h|h
    · have le : (j:ℝ) * b z ≤ N * d :=
        (mul_le_mul_of_nonneg_right h (d0.trans zb).le).trans
          (mul_le_mul_of_nonpos_left zb.le N0)
      have := hx.1.1
      change R⁻¹ ≤ ‖sp _‖ at this
      rw [angle_norm, mul_assoc] at this
      exact hN.not_ge (this.trans (Real.exp_le_exp.mpr le))
    · have un : u ≤ 0 := nonpos_of_mul_nonpos_right
        (zu.trans (neg_neg_of_pos hR)).le (Real.exp_pos _)
      have le : Real.exp (j * k z) * w ≤ Real.exp (N * k z) * u :=
        (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le).trans
          (mul_le_mul_of_nonpos_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h zk.le)) un)
      have := (abs_le.mp (mem_ofPred_eq ▸ hx.2)).1
      rw [Pi.mul_apply, Rates.dil, Rates.speed_zero, tx_zero, mul_assoc] at this
      exact zu.not_ge (this.trans le)
  have sq' := closure_minimal sq (Page.isClosed_box _)
  have sqU : tsupport q ⊆ Page.box R ∪ U := by
    rw [← sub_add_cancel q (a • p)]
    exact (tsupport_add (q - a • p : Page) (a • p : Page)).trans
      (union_subset_union sq' ((tsupport_smul_subset_right (fun _ => a) p).trans s))
  have narrow (w) (hw : w ≤ u) (j : ℤ) (h : z.1.dil (j*z.2) * tx w axis ∈ tsupport q) :
      j = 0 ∧ w ≠ v := by
    obtain ⟨hθ, ne⟩ := (sqU h).resolve_left (away j w hw)
    rw [mem_ofPred_eq, angle_norm, mul_assoc, mem_Ioo, Real.exp_lt_exp, Real.exp_lt_exp] at hθ
    have j₀ : j = 0 := by
      have jl : -1 < (j:ℝ) := by
        rw [← mul_lt_mul_iff_left₀ (d0.trans zb), neg_one_mul]
        exact (neg_lt_neg zb).trans hθ.1
      have jr : (j:ℝ) < 1 := by
        rw [← mul_lt_mul_iff_left₀ (d0.trans zb), one_mul]
        exact hθ.2.trans zb
      norm_cast at jl jr
      omega
    exact ⟨j₀, fun e => ne (by simp [e, j₀, Rates.dil_zero])⟩
  refine ⟨⟨fun j hj h => hj (narrow u le_rfl j h).1, ?_⟩, fun j h => (narrow v vu.le j h).2 rfl⟩
  have zero : Weyl.Dv θ.L (q - a • p) (tx u axis) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => by
      have := sq' (Page.tsupport_dv _ _ h)
      exact away 0 u le_rfl (by simpa [Rates.dil_zero]))
  rw [← sub_add_cancel q (a • p), map_add, map_smul]
  change Weyl.Dv θ.L (q - a • p) (tx u axis) + a • Weyl.Dv θ.L p (tx u axis) ≠ 0
  rw [zero, zero_add]
  exact smul_ne_zero ha non

/-! ## Detecting a leading coefficient by longitudinal Taylor comparison -/

open Branching.Cusp SmoothBranching.Cusp Branching.EAlg SmoothBranching.EAlg

section Taylor

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma taylor (n : ℕ) {f : V 3 → E} (hf : ContDiff ℝ n f) :
    ∃ C, ∀ x ∈ Metric.closedBall 0 1, f =ᶠ[𝓝 x] 0 →
      ∀ y ∈ Metric.closedBall 0 1, ∀ R : ℝ, dist y x ≤ R → ‖f y‖ ≤ C * R ^ n := by
  induction n generalizing E with
  | zero =>
    obtain ⟨C, h⟩ := (isCompact_closedBall 0 1).exists_bound_of_continuousOn hf.continuous.continuousOn
    exact ⟨C, fun _ _ _ y hy _ _ => by simpa using h y hy⟩
  | succ n ih =>
    obtain ⟨C, h⟩ := ih (hf.fderiv_right (by simp))
    refine ⟨C, fun x hx hx0 y hy R hR => ?_⟩
    specialize h x hx (by simpa using hx0.fderiv (𝕜 := ℝ))
    have hm := ((convex_closedBall 0 1).inter (convex_closedBall x R)).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ => hf.differentiable (by simp) _)
      (fun z hz => h z hz.1 R hz.2)
      (x := x) ⟨hx, Metric.mem_closedBall_self (dist_nonneg.trans hR)⟩ ⟨hy, hR⟩
    rw [hx0.self_of_nhds, Pi.zero_apply, sub_zero] at hm
    rw [pow_succ, ← mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left (by rwa [← dist_eq_norm])
      ((norm_nonneg _).trans (h y hy R hR)))

def sample (r : Rates) (P : ℝ) (x : V 3) (n : ℤ) : V 3 :=
  r.dil (-(n*P)) * x

lemma tendsto_sample (hr : Bright θ r) (hP : 0 < P) (x) :
    Tendsto (sample r P x) atTop (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := tendsto_neg_atTop_atBot.comp (tendsto_intCast_atTop_atTop.atTop_mul_const hP)
  simpa only [zero_mul] using! (Real.tendsto_exp_atBot.comp (h.atBot_mul_const
    (hr.valid.speed_pos i))).mul_const (x i)

lemma dist_sample {x y : V 3} (hxy : sp x = sp y) (n : ℤ) :
    dist (sample r P x n) (sample r P y n) = Real.exp (-(n*P) * r.κ) * ‖x-y‖ := by
  rw [dist_eq_norm, ← Real.norm_of_nonneg (Real.exp_pos _).le, ← norm_smul]
  congr 1
  rw [sample, sample, ← mul_sub]
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · simp [show x j.succ = y j.succ from congrFun hxy j]

lemma below (hr : Bright θ r) : r.m < θ.S := by
  unfold Rates.m Rates.mean
  have h := (abs_lt.mp hr.near).2
  unfold Turf.Splan at h
  linarith only [h, hr.valid.α_pos 0, hr.valid.α_pos 1]

lemma extract (hr : Bright θ r) (hP : 0 < P) {x y}
    (hxy : sp x = sp y) {f : V 3 → E} (hf : ContDiff ℝ θ.S f)
    (hy : ∀ᶠ n in atTop, f =ᶠ[𝓝 (sample r P y n)] 0) :
    Tendsto (fun n : ℤ => (r.vol (n*P))⁻¹ • f (sample r P x n)) atTop (𝓝 0) := by
  obtain ⟨C, h⟩ := taylor θ.S hf
  have rate : Tendsto (fun n : ℤ =>
      C * ‖x-y‖ ^ θ.S * Real.exp (n*P * r.κ * (r.m - θ.S))) atTop (𝓝 0) := by
    rw [← mul_zero (C * ‖x-y‖ ^ θ.S)]
    exact Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp
      (((tendsto_intCast_atTop_atTop.atTop_mul_const hP).atTop_mul_const
        hr.valid.κ_pos).atTop_mul_const_of_neg (sub_neg.mpr (below hr))))
  refine squeeze_zero_norm' ?_ rate
  have ev z := tendsto_sample hr hP z (Metric.closedBall_mem_nhds _ zero_lt_one)
  filter_upwards [ev x, ev y, hy] with n hx hy hz
  rw [norm_smul]
  refine (mul_le_mul_of_nonneg_left (h _ hy hz _ hx _ (dist_sample hxy n).le)
    (norm_nonneg _)).trans ?_
  rw [Rates.vol, ← Real.exp_mul, ← Real.exp_neg, Real.norm_of_nonneg (Real.exp_pos _).le,
    mul_pow, ← Real.exp_nat_mul,
    show n*P * r.κ * (r.m - θ.S) =
      -(n*P * r.κ * -r.m) + θ.S * (-(n*P) * r.κ) by ring, Real.exp_add]
  exact le_of_eq (by ring)

end Taylor

/-! ## Read playback in one slot -/

def point (w : View θ) (ξ : V 3) : Sample θ :=
  (tx 0 (w.frame.X ξ), w)

/-- Linearized playback in comoving chart coordinates when the chart slot
does not vary. -/
def read [Engine] (cut P : ℝ) (p : Page) (w v : View θ) (ξ : V 3) : Ten ℝ :=
  fderiv ℝ (emit θ cut P (fun _ => p)) (point w ξ) (0, v)

variable {cut : ℝ} {p : Page} {w v : View θ}

section Single

lemma room (hP : 0 < P) (hw : w.Well cut) (x : V 3) :
    ∀ᶠ n in atTop, ‖w.frame.X (sample w.r P x n)‖ < 0.6 := by
  filter_upwards [(tendsto_sample hw.bright hP x)
    (Metric.closedBall_mem_nhds _ hw.pos)] with n hn
  exact (mem_ball_zero_iff.mp (hw.small (mem_image_of_mem _ hn))).trans (by norm_num)

variable [FlashAPI] (hθ : θ.Valid)
include hθ

lemma vanish (hw : w.Well cut) (x : V 3) (n j : ℤ)
    (hx : w.r.dil (↑(j-n)*P) * x ∉ tsupport p) :
    flash θ cut (j*P) p =ᶠ[𝓝 (point w (sample w.r P x n))] 0 := by
  apply FlashAPI.vanish hθ _ _ hw.toFine
  rw [tx_zero, sp_tx, sub_zero, hw.ok.inv_X, sample, ← mul_assoc, ← Rates.dil_add]
  rwa [Int.cast_sub, sub_mul] at hx

variable [Engine] [EmitAPI]

lemma single (hP : 0 < P) (hw : w.Well cut) {x : V 3}
    (hp : Fed θ P (fun _ => p))
    (hx : Lit θ w.r P p x) :
    ∀ᶠ n : ℤ in atTop,
      read cut P p w v (sample w.r P x n) =
      fderiv ℝ (flash θ cut (n*P) p) (point w (sample w.r P x n)) (0, v) := by
  filter_upwards [room hP hw x] with n hn
  unfold read point
  congr 1
  apply (EmitAPI.sum hθ hP hp (by simpa using hn.le) hw).2.unique
  apply hasSum_single
  intro j hj
  refine (vanish hθ hw x n j (hx.single _ (sub_ne_zero.mpr hj))).fderiv_eq.trans ?_
  simp

lemma blank (hP : 0 < P) (hw : w.Well cut) {x : V 3}
    (hp : Fed θ P (fun _ => p)) (hs : ShortTape (fun _ => p))
    (hx : Blank w.r P p x) (hx0 : x ≠ 0) :
    ∀ᶠ n in atTop, read cut P p w v =ᶠ[𝓝 (sample w.r P x n)] 0 := by
  filter_upwards [room hP hw x] with n hn
  let ξ := sample w.r P x n
  let z := tx 0 (w.frame.X ξ)
  have hz : ‖sp z‖ ≤ 0.6 := by simpa [z] using hn.le
  have hd : sp z ≠ w.frame.X 0 := by
    intro h
    obtain h' := congrArg w.frame.inv h
    rw [sp_tx, hw.ok.inv_X, hw.ok.inv_X] at h'
    exact hx0 (funext fun i => (mul_eq_zero.mp (congrFun h' i)).resolve_left
      (w.r.dil_pos _ _).ne')
  obtain ⟨U, hU, hu⟩ := (EmitAPI.off_short hθ hP hp hs hw hz hd).2
  let f (j : ℤ) := flash θ cut (j*P) p
  have hu' : {j | EqOn (f j) 0 U}ᶜ.Finite := hu
  have ev : ∀ᶠ t in 𝓝 (point w ξ), ∀ j, f j t = 0 := by
    filter_upwards [hU,
      (eventually_all_finite hu').mpr (fun j _ => vanish hθ hw x n j (hx _))]
      with t ht he j
    by_cases h : EqOn (f j) 0 U
    · exact h ht
    · exact he j h
  have X := (w.frame.contDiff_X (k := 0)).continuous.continuousAt (x := ξ)
  have cont : ContinuousAt (point w) ξ :=
    (continuousAt_const.tx X).prodMk_nhds continuousAt_const
  filter_upwards [X.norm.eventually (ge_mem_nhds hn), cont.eventually ev.eventually_nhds]
    with a ha he
  have hs' := (EmitAPI.sum hθ hP hp (z := (point w a).1)
    (by simpa [point] using ha) hw).2
  have hf (j : ℤ) : fderiv ℝ (f j) (point w a) = 0 :=
    ((show f j =ᶠ[𝓝 _] 0 from he.mono fun _ h => h j).fderiv_eq.trans (by simp))
  have hz' : fderiv ℝ (emit θ cut P (fun _ => p)) (point w a) = 0 := by
    apply hs'.unique
    change HasSum (fun j => fderiv ℝ (f j) (point w a)) _
    simp [hf]
  simp [read, hz']

end Single

section Lead

def mulVecR (x : V 2) : Mat 10 2 →L[ℝ] Ten ℝ :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun m => m *ᵥ x, fun _ _ => Matrix.add_mulVec ..⟩,
      fun c m => Matrix.smul_mulVec c m x⟩

lemma tangent {A B C E F : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : A → F} {g : B → F} {h : C → E}
    {a : A} {b : B} {c : C} (u : A) (v : B) (w : C)
    (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g b)
    (hh : ContDiffAt ℝ ∞ h c)
    (d : ℝ) (L : E →L[ℝ] F)
    (eq : ∀ t : ℝ, f (a + t • u) = d • g (b + t • v) - L (h (c + t • w))) :
    fderiv ℝ f a u = d • fderiv ℝ g b v - L (fderiv ℝ h c w) := by
  have d1 := (hf.differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt u
  have d2 := (hg.differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt v
  have d3 := (hh.differentiableAt (by decide)).hasFDerivAt.hasLineDerivAt w
  unfold HasLineDerivAt at *
  exact d1.unique (((d2.const_smul d).sub (L.hasFDerivAt.comp_hasDerivAt 0 d3)).congr_of_eventuallyEq
    (.of_forall eq))

theorem identify [TransportAPI] [FlashAPI] (hθ : θ.Valid)
    (hw : w.Fine) (hr : v.r = 0) (hx : v.frame.X = 0)
    (p : Page) (P cut : ℝ) (x : V 3) (n : ℤ) :
    fderiv ℝ (View.leadError cut p) (n*P, x, w) (0, 0, v) =
      (w.r.vol (n*P))⁻¹ •
        fderiv ℝ (flash θ cut (n*P) p) (point w (sample w.r P x n)) (0, v) -
      fderiv ℝ View.J w v *ᵥ w.r.rot (-(n*P)) *ᵥ Weyl.Dv θ.L p x := by
  let Δ := (n:ℝ)*P
  let z := tx 0 (w.frame.X (sample w.r P x n))
  let y := w.r.rot (-Δ) *ᵥ Weyl.Dv θ.L p x
  refine tangent (0, 0, v) (0, v) v (FlashAPI.cd_lead hθ cut p Δ x hw)
    (FlashAPI.cd hθ cut Δ p z hw) (TransportAPI.smooth hθ hw).cd_J
    (w.r.vol Δ)⁻¹ (mulVecR y) (fun t => ?_)
  have rates : (w + t • v : View θ).r = w.r := by
    change w.r + t • v.r = w.r
    simp [hr]
  have chart (ξ) : (w + t • v : View θ).frame.X ξ = w.frame.X ξ := by
    change (w.frame + t • v.frame : Slot θ.a).X ξ = _
    rw [(Slot.lin_X _).map_add, (Slot.lin_X _).map_smul, hx]
    simp
  simp only [View.leadError, flash, z, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_zero, add_zero, rates, chart, ← Matrix.mulVec_mulVec, tx_zero, sp_tx,
    sub_zero]
  rfl

theorem lead [FlashAPI] (hθ : θ.Valid)
    (hP : 0 < P) (hw : w.Well cut) (v : View θ) (p : Page) (x : V 3) :
    Tendsto (fun n : ℤ =>
      fderiv ℝ (View.leadError cut p) (n*P, x, w) (0, 0, v)) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := FlashAPI.lead hθ hw.pos (isCompact_singleton (x := w))
    (by simpa using hw.toFine) 1 ‖x‖
  have large : Tendsto (fun n : ℤ => (n:ℝ)*P) atTop atTop :=
    tendsto_intCast_atTop_atTop.atTop_mul_const hP
  have neg : (-0.45) * θ.α < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (by unfold Turf.α; positivity)
  have small := Real.tendsto_exp_atBot.comp ((large.const_mul_atTop_of_neg neg).atBot_mul_const
    hw.bright.valid.κ_pos)
  have rate := ((small.const_mul C).mul_const (Weyl.size (1 + θ.S ^ 4) p)).mul_const
    ‖((0:ℝ), (0:V 3), v)‖
  rw [mul_zero, zero_mul, zero_mul] at rate
  apply squeeze_zero_norm' _ rate
  filter_upwards [large.eventually (eventually_ge_atTop (-‖x‖))] with n hn
  have h := hC w rfl _ hn x le_rfl p
  rw [norm_iteratedFDeriv_one] at h
  exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

end Lead

lemma det_zero {M : Mat 2 2} {u : V 2} (hu : u ≠ 0) (h : M *ᵥ u = 0) :
    M.det = 0 := by
  by_contra hn
  have : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)
  exact hu ((Matrix.mulVec_injective_iff_isUnit.mpr this) (by simp [h]))

lemma detect_kernel {c : ℝ}
    (hd : w.DialFacts v c (0, 0, v.frame.spin)) {u : V 2} (hu : u ≠ 0)
    (h : Tendsto (fun n : ℤ => fderiv ℝ View.J w v *ᵥ w.r.rot (-(n*P)) *ᵥ u)
      atTop (𝓝 0)) :
    c = 0 ∧ v.frame.spin = 0 := by
  have K : IsCompact (Metric.closedBall 0 1 ∩ {M : Mat 2 2 | M.det = 1}) :=
    (isCompact_closedBall ..).inter_right (isClosed_eq continuous_id.matrix_det continuous_const)
  have cont : Continuous fun M : Mat 2 2 => fderiv ℝ View.J w v *ᵥ M *ᵥ u :=
    continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)
  obtain ⟨M, ⟨-, det⟩, e⟩ := (K.image cont).isClosed.mem_of_tendsto h (.of_forall fun _ =>
    mem_image_of_mem _ ⟨mem_closedBall_zero_iff.mpr (w.r.norm_rot_le _), w.r.rot_det _⟩)
  have z := congrArg (w.π *ᵥ ·) e
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, hd.π_J, Matrix.neg_mulVec, neg_eq_zero,
    Matrix.mulVec_mulVec] at z
  have := det_zero hu z
  rw [Matrix.det_mul, show M.det = 1 from det, mul_one] at this
  simp [Matrix.det_fin_two, View.change, Rates.b, Rates.ω] at this
  simpa using (add_eq_zero_iff_of_nonneg (mul_self_nonneg c) (mul_self_nonneg _)).mp this

variable [Engine] [FlashAPI] [EmitAPI] [TransportAPI]

/-- At a lit marker, smoothness through order `θ.S` detects scale
and spin. A single TT vector suffices. -/
lemma detect (hθ : θ.Valid) (hP : 0 < P) (hw : w.Well cut)
    (hp : Fed θ P (fun _ => p)) (hs : ShortTape (fun _ => p))
    {c : ℝ} (hu : v.u = c • Reduced.scale)
    (hr : v.r = 0) (hchart : v.frame.X = 0) {x y : V 3}
    (hx : Lit θ w.r P p x) (hy : Blank w.r P p y) (hy0 : y ≠ 0)
    (hxy : sp x = sp y) {f : V 3 → Ten ℝ} (hf : ContDiff ℝ θ.S f)
    (he : ∀ᶠ n in atTop, f =ᶠ[𝓝 (sample w.r P x n)] read cut P p w v ∧
      f =ᶠ[𝓝 (sample w.r P y n)] read cut P p w v) :
    c = 0 ∧ v.frame = 0 := by
  have dial : w.DialFacts v c (0, 0, v.frame.spin) := by
    apply TransportAPI.dial hθ hw.toFine hu _ rfl
    intro ξ
    have large := hw.bright.valid.large
    rw [hw.ok.pre_X (by omega), hchart, Pi.zero_apply, Matrix.mulVec_zero]
    simp [Rates.speed, Rates.κ, Rates.b]
  suffices c = 0 ∧ v.frame.spin = 0 by
    refine ⟨this.1, Slot.ext_X ?_ this.2⟩
    rw [hchart]
    exact funext fun ξ => (Slot.lin_X ξ).map_zero.symm
  apply detect_kernel (P := P) dial hx.ink
  have val := extract hw.bright hP hxy hf (by
    filter_upwards [he, blank (v := v) hθ hP hw hp hs hy hy0] with _ e g using e.2.trans g)
  have := val.sub (lead hθ hP hw v p x)
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [he, single (v := v) hθ hP hw hp hx] with _ e s
  rw [e.1.self_of_nhds, s, identify hθ hw.toFine hr hchart, sub_sub_cancel]

/-- A lit test and a blank test, both eventually sampled in the open
region. -/
def Readable (i : Input θ) (P : ℝ) (p : Page) (U : Set (V 4)) : Prop :=
  ∃ x y : V 3, Lit θ i.r P p x ∧ Blank i.r P p y ∧ y ≠ 0 ∧ sp x = sp y ∧
    ∀ᶠ n in atTop, tx 0 ((i.frame 0).X (sample i.r P x n)) ∈ U ∧
      tx 0 ((i.frame 0).X (sample i.r P y n)) ∈ U

/-- If chart slot is stationary and the playback solution varies by
scaling only (on the region), detection fires. -/
lemma Readable.detect {U : Set (V 4)} {i j : Input θ} (h : Readable i P p U)
    (hθ : θ.Valid) (hP : 0 < P) (hw : (i.view 0).Well cut)
    (hp : Fed θ P (fun _ => p)) (hs : ShortTape (fun _ => p))
    (hr : j.r = 0) (hchart : (j.frame 0).X = 0)
    (hU : IsOpen U) (hc : Continuous (j.u 0))
    {c : ℝ} (hu : ∀ z ∈ U, j.u.uncurry z = c • Reduced.scale)
    (hrem : ContDiff ℝ θ.S (j.u 0 - i.dplay j cut P (fun _ => p) 0 0)) :
    c = 0 ∧ j.frame 0 = 0 := by
  obtain ⟨x, y, hx, hy, hy0, hxy, he⟩ := h
  let X := (i.frame 0).X
  have xc : ContDiff ℝ θ.S X := Slot.contDiff_X _
  have hu0 (ξ) (hz : tx 0 (X ξ) ∈ U) : j.u 0 (X ξ) = c • Reduced.scale := by
    simpa using hu _ hz
  have tip : j.u 0 (X 0) = c • Reduced.scale :=
    tendsto_nhds_unique_of_eventuallyEq
      (((hc.comp xc.continuous).tendsto 0).comp (tendsto_sample hw.bright hP x))
      tendsto_const_nhds (he.mono fun _ h => hu0 _ h.1)
  have scale : (i.dview j 0).u = c • Reduced.scale := by
    simpa [View.u, Input.dview, Input.tip, Slot.pt, hchart] using tip
  let f := fun ξ => c • Reduced.scale -
    (j.u 0 - i.dplay j cut P (fun _ => p) 0 0) (X ξ)
  have eq {ξ} (hz : tx 0 (X ξ) ∈ U) :
      f =ᶠ[𝓝 ξ] read cut P p (i.view 0) (i.dview j 0) := by
    filter_upwards [(continuousAt_const.tx xc.continuous.continuousAt) (hU.mem_nhds hz)]
      with η hη
    unfold f
    rw [Pi.sub_apply, hu0 _ hη, sub_sub_cancel, EmitAPI.dplay hθ hP _ _ hw, map_zero,
      Pi.zero_apply, add_zero]
    rfl
  exact Marker.detect (f := f) hθ hP hw hp hs scale hr hchart hx hy hy0 hxy
    (contDiff_const.sub (hrem.comp xc)) (he.mono fun _ h => ⟨eq h.1, eq h.2⟩)

end Marker

/-! ## Vanishing of remaining slot variation -/

section

open Branching.Cusp SmoothBranching.Cusp

variable {P : ℝ}

lemma rate_zero {r : ℝ} {f : ℝ → ℝ} (h : ∀ t, HasDerivAt f (r * f t) t)
    (h0 : f 0 = 0) (t) : f t = 0 := by
  have d (s) : HasDerivAt (fun t => Real.exp (t * -r) * f t) 0 s := by
    convert! ((hasDerivAt_id' s).mul_const (-r)).exp.mul (h s) using 1
    ring
  have k := is_const_of_deriv_eq_zero (fun s => (d s).differentiableAt) (fun s => (d s).deriv) t 0
  rwa [h0, mul_zero, mul_eq_zero_iff_left (Real.exp_pos _).ne'] at k

lemma frame_zero [FloquetAPI] {a : ℕ} {g : Bichar.Met} {r : Rates} {s : ℝ → Slot a}
    (hb : Aligned P g r s) {w : ℝ → Slot a}
    (hw : ∀ t, HasDerivAt w (lin g r t (s t) 0 0 (w t)) t)
    (h0 : w 0 = 0) (t) : w t = 0 := by
  have knob0 : knob a 0 = 0 := by
    refine Slot.ext_X ?_ rfl
    funext x
    rw [knob_X, (Slot.lin_X x).map_zero]
    simp [Rates.speed, Rates.κ, Rates.b]
  let F := floquet P g r s
  have h : F.Valid P g r s := FloquetAPI.floquet_valid hb
  suffices F.get t (w t) = 0 by rw [← h.put_get t (w t), this, map_zero]
  funext i
  refine rate_zero (r := i.rate r) (f := fun t => F.get t (w t) i) ?_ (by simp [h0]) t
  intro u
  simpa [knob0] using (h.diag u w 0 0).mp (by simpa using hw u) i

variable {θ : Turf} [Engine] [LocatorAPI] [CastAPI] [FloquetAPI]

/-- Vanishing of remaining slots: the tip jets vanish, so we have the
pure slot equation. Its frame part is now homogeneous with zero
initial data. Its wave part is then too stable to occur. -/
lemma remaining (hθ : θ.Valid) {i j : Input θ} (hp : i.Prepared P)
    (ha : Aligned P i.met i.r i.frame)
    (hl : i.Law univ) (hd : i.DLaw j univ)
    (hr : j.r = 0) (h0 : j.frame 0 = 0)
    (hc : ContDiff ℝ (depth θ) j.g)
    {U : Set (V 4)} (hU : IsOpen U) (htip : ∀ t, i.tip t ∈ closure U)
    (hg : EqOn j.g 0 U)
    (hb : ∀ t : ℝ, ∃ C : ℝ, ∀ s ≤ t, ‖j.wave s‖ ≤ C * Real.exp (-i.margin * s)) :
    j.q = 0 := by
  let k : Input θ := (0, 0, 0, j.q)
  have kc : ContDiff ℝ (depth θ) k.g := show ContDiff _ _ (fun _ : V 4 => (0 : Aux)) from contDiff_const
  have cj {f : V 4 → Aux} (hf : ContDiff ℝ (depth θ) f) :
      Continuous (jar (depth θ) f) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (Jar.cd (m := 0) (by simpa using hf.contDiffAt)).continuousAt
  have eq : EqOn (jar (depth θ) k.g) (jar (depth θ) j.g) (closure U) :=
    EqOn.closure (fun _ hx =>
      Jar.jar_congr ((hU.eventually_mem hx).mono fun _ h => (hg h).symm))
      (cj kc) (cj hc)
  have dl : i.DLaw k univ := by
    intro t ht
    have lens : i.dlens k (depth θ) t = i.dlens j (depth θ) t := by
      simp only [Input.dlens, hr, eq (htip t)]
      rfl
    rw [LocatorAPI.dfield kc.contDiffAt, lens, ← LocatorAPI.dfield hc.contDiffAt]
    exact hd t ht
  have dm : i.dmet k = 0 := by
    funext x
    exact map_zero _
  have kc' : k.Class (buffer θ) univ := ⟨.zero, .zero⟩
  have frame : ∀ t, j.frame t = 0 := frame_zero ha (fun t => by
    have h := dl.dframed hp.toBase kc' hθ t trivial
    rw [dm] at h
    exact h) h0
  have kw : k = (0 : Input θ).setWave j.wave := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun t => ?_)))
    exact Prod.ext (frame t) rfl
  funext t
  obtain ⟨C, b⟩ := hb t
  refine Prod.ext (frame t) ?_
  rw [kw] at dl
  exact CastAPI.ancient hθ hp hl (dl.mono (subset_univ _)) b

end

end

/-! # Application

## Forward vacuum and periodic constraints -/

open scoped SmoothBranching.RealArith SmoothBranching.Ultra.UPar
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter Branching.EAlg SmoothBranching.EAlg
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise

sb_fix_matrix

open Branching.Ha SmoothBranching.Ha SmoothBranching.Distr
open Cal (SiteCore SiteData)
open scoped ENat

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

lemma inner {x : V 4} (hx : rad (sp x) < 0.12) : sp x ∈ ki :=
  le_trans hx.le (by norm_num : (0.12:ℝ) ≤ 0.133)

lemma high {θ : Turf} (h : θ.Valid) :
    (1000000 : ℕ∞) ≤ ↑(θ.S * 90 / 100 : ℕ) := by
  exact_mod_cast (show 1000000 ≤ θ.S * 90 / 100 by upar at h.tower)

lemma grid_const {P : ℝ} {θ : Turf} {a : Song θ} (hP : 0 < P)
    (cd : ContDiff ℝ 200 a.u.uncurry) (p : Song.shift P 1 a = a) :
    GridRate P 200 a.u := by
  have past : Echo.Past 2 P (fun _ => (1 : ℝ)) := by
    refine ⟨1, fun m hm => ?_⟩
    rw [norm_one, one_mul, Real.one_le_exp_iff]
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm) hP.le)
  have period : Function.Periodic a.u P := by
    intro t
    have : a.u (t + (1:ℤ) * P) = a.u t := congrArg (fun w : Song θ => w.u t) p
    simpa only [Int.cast_one, one_mul] using this
  refine Echo.grid past ((LinearMap.id.smulRight a.u.uncurry).isLinear)
    (fun w => contDiff_const.smul cd) (fun m x => .of_forall fun z => ?_)
  change _ = (1:ℝ) • a.u.uncurry z
  simp only [Ground.uncurry, Pi.add_apply, sp_add, tx_zero, sp_tx, add_zero, one_smul]
  rw [← zsmul_eq_mul, period.zsmul m]

open MeasureTheory in
local instance : (MeasureTheory.volume : Measure Sky).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (MeasureTheory.volume : Measure (V 4))
    (MeasureTheory.volume : Measure (V 3))

lemma q_same [Calculus] {X : Sq (V 4 → V 4)} {g : Bichar.Met}
    {z : Sky} (hz : Sm (Sky.cov g) z)
    (e : X =ᵈ[z.1] 0) : Beat.qdot g X =ᵈ[z] 0 := by
  have tr {Y : Sq (V 4 → V 4)} (w : Weak Y z.1) : Transverse Y Prod.fst z := by
    refine ⟨.of_forall fun _ => contDiffAt_fst, w, fun η hn h => (hn ?_).elim⟩
    rw [fderiv_fst] at h
    exact ContinuousLinearMap.ext fun x => DFunLike.congr_fun h (x, 0)
  have p := Calculus.pull_same (tr e.weak_zero) (tr Weak.zero) e
  have hl : Sm (dotDual ∘ Sky.cov g) z :=
    Sm.comp (.of_forall fun _ => (dotDual (I := Fin 4)).contDiff.contDiffAt) hz
  have q := p.clm_apply hl
  exact q.trans (.of_forall fun _ => map_zero _)

variable [Tracks] [Stage] [SiteCore] [SiteData] [Cusp.Engine]

/-- The prelaser invariant and its consequences in the shrinking chamber. -/
structure Base (b : Scope e n) : Prop where
  ok : b.OK
  deck : Decking e false b.s
  ready : b.τ.Ready
  circle : b.τ.Circle
  built : Page.Built e.θ b.τ.tape
  fort : Fort e.θ b.τ.setup b.s.east b.s.xi b.s.cap b.τ.u b.s.v (e.θ.S * 90 / 100 : ℕ) b.P

lemma baseOf [StoryAPI] [LatchAPI] [PaletteAPI] (hb : b.OK) : Base b :=
  let h := hb.render.bare
  ⟨hb, h.deck, h.ready, h.circle, hb.render.built, h.deck.outline.fort⟩

namespace Base

variable (h : Base b)
include h

lemma story : Story e false b.s := h.deck.duet.story

lemma basic : b.τ.Basic := h.deck.duet.play.toBasic

lemma gum {x : V 4} (hx : rad (sp x) < 0.133) :
    b.g =ᶠ[𝓝 x] met b.τ.u := by
  filter_upwards [(continuous_rad.comp continuous_sp).continuousAt (ge_mem_nhds hx)]
    using fun y hy => h.story.mantle.i _ hy

lemma gum_phys {x : V 4} (hx : rad (sp x) < 0.12) :
    Beat.phys b.g =ᶠ[𝓝 x] gland .i b.τ.u := by
  rw [← phys]
  filter_upwards [h.gum (hx.trans (by norm_num))] with y hy
  simp only [Beat.phys, Beat.scaled, hy]

lemma sliced {x : V 4} (hx : rad (sp x) < 0.12) : Sliced (b.g x) := by
  rw [(h.gum (hx.trans (by norm_num))).self_of_nhds]
  exact (Reduced.sliced_decode _).2 (h.fort.hallI.good _ _ (inner hx))

/-- Background constraint and vacuum. -/
lemma clear [BarrierAPI] :
    (∀ t, EqOn (b.τ.scene.C b.τ.u t) 0 ki) ∧
    ∀ x, rad (sp x) < 0.12 → ein 0 (WJ.j2 (Beat.phys b.g) x) = 0 := by
  obtain ⟨hc, he⟩ := h.fort.hallI.clear (high h.ready.valid) h.fort.armorI.stable h.fort.west_eq
  rw [h.basic.shrink]
  refine ⟨fun t x hx => hc t x hx, fun x hx => ?_⟩
  rw [WJ.j2_congr (h.gum_phys hx)]
  simpa only [weft] using he x (inner hx)

variable [LawAPI] {a : Song e.θ}

lemma cd (ha : b.τ.Plays a) : ContDiff ℝ 200 a.u.uncurry := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  rw [← tx_sp x]
  refine ((ha.1.tune h.basic).smooth _ (mem_univ _) _).of_le ?_
  exact_mod_cast (show 200 ≤ e.θ.xt / 100 by unfold Turf.xt; upar at h.ready.valid.tower)

/-- Linearized constraint and vacuum for songs with past control. -/
lemma close [SiegeAPI] (ha : b.τ.Plays a) (hz : a.force = 0) (hg : GridRate b.P 200 a.u) :
    (∀ t, EqOn (b.τ.scene.dC b.τ.u a.u t) 0 ki) ∧
    ∀ x, rad (sp x) < 0.12 →
      fderiv ℝ (ein 0) (WJ.j2 (Beat.phys b.g) x)
        (WJ.j2 (Beat.scaled (seen b.τ.u a.u)) x) = 0 := by
  have hf (t x) (hx : x ∈ ki) : b.τ.setup.shrink.dF b.τ.u a.u t x = 0 := by
    have hf : b.τ.dF a.u t x = a.force t x := (ha.1.tune h.basic).eqn t (mem_univ _) hx
    have hk : b.τ.k = 0 := h.deck.cues.k
    rw [Take.dF, h.basic.shrink, hk, He.Damp.op_off, add_zero, hz] at hf
    exact hf
  obtain ⟨hc, he⟩ := h.fort.hallI.«seal» (high h.ready.valid)
    h.fort.armorI h.ready.valid h.fort.west_eq _ (fun _ _ => (h.cd ha).contDiffAt) hf hg
  rw [h.basic.shrink]
  refine ⟨fun t x hx => hc t x hx, fun x hx => ?_⟩
  rw [WJ.j2_congr (h.gum_phys hx), scaled]
  simpa only [dWeft] using he x (inner hx)

end Base

section
variable [StoryAPI] [LatchAPI] [PaletteAPI] [BarrierAPI]

public theorem makeVacuum : VacuumAPI := ⟨fun hb => (baseOf hb).clear.2⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Front.makeVacuum

public theorem makeStrong [Gear.Climate] [Wedge.StageAPI] [LawAPI] [SiegeAPI] : StrongAPI := by
  constructor
  intro e n b hb
  have h := baseOf hb
  refine ⟨Play.Ray.sealed hb.render h.ready h.circle, h.clear.1, fun _ ha p hz _ =>
    (h.close ha hz (grid_const h.ready.pos (h.cd ha) p)).1⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Front.makeStrong

end

namespace Base

variable (h : Base b)
include h

lemma flood : b.η ≤ 2 := by
  have : (-1 : ℝ) ≤ e.θ.frost := by upar at h.ready.valid.tower
  rarith [this, h.ready.warmup, h.ok.fast, h.ok.slack]

variable [MacroAPI]

/-- Ancient slot control; any rate above η will do. -/
lemma past (v : V n) {r} (hr : b.η ≤ r) :
    Echo.Past r b.P (fun m => (b.A ^ m) v) := by
  obtain ⟨C, hC, ha⟩ := h.ok.macros.A_back
  refine ⟨C * ‖v‖, fun m hm => (ha m hm v).trans ?_⟩
  rw [mul_right_comm]
  have : (m : ℝ) * b.P ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hm) h.ready.pos.le
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right (neg_le_neg hr) this)) (by positivity)

lemma played (v : V n) : b.τ.Plays (b.mode v) := (h.ok.macros.mode v).plays

lemma silent (v : V n) : (b.mode v).drive = 0 := (h.ok.macros.mode v).drive.trans (map_zero _)

lemma no_force (v : V n) : (b.mode v).force = 0 := by
  change Drive.force (b.mode v).drive = _
  rw [h.silent, map_zero]

variable [LawAPI]

lemma grid (v : V n) : GridRate b.P 200 (b.mode v).u := by
  refine Echo.grid (h.past v h.flood) ?_ (fun w => h.cd (h.played w))
    (fun m _ => .of_forall fun z => ?_)
  · constructor
    · intro v w; rw [map_add]; rfl
    · intro r v; rw [map_smul]; rfl
  rw [← h.ok.macros.mode_shift]
  simp [Ground.uncurry, sp_add]

end Base

section
variable [LawAPI] [GeometryAPI] [MacroAPI]

public theorem makeWardReceive [StoryAPI] [LatchAPI] [PaletteAPI] [VacuumAPI] [SiegeAPI] :
    WardReceiveAPI where
  constraint hb v :=
    let h := baseOf hb
    (h.close (h.played v) (h.no_force v) (h.grid v)).1
  vacuum {e} {n} {b} hb v x hx := by
    have h := baseOf hb
    have hh := hb.geom.inside_heart hx
    obtain ⟨_, rad, sm, field⟩ := hb.geom.heart_warm hh
    have hn := (continuous_rad.comp continuous_sp).continuousAt.eventually (gt_mem_nhds rad)
    refine ⟨sm, hn.mono (fun _ => h.sliced), hn.mono (fun y => hb.ein_zero y), ?_, .of_eq ?_⟩
    · change Weak (seen _ _) x
      exact Sm.weak ((field.and ((hb.macros.mode v).field hh)).mono
        (fun _ hz => cd_seen hz.1 hz.2))
    · exact hn.mono fun y hy _ =>
        (h.close (h.played v) (h.no_force v) (h.grid v)).2 y hy

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Front.makeWardReceive

end

/-! ## Filling -/

structure Spot (b : Scope e n) : Prop extends Base b where
  zones : b.Zones
  hut : b.Hut
  reply : b.Reply

namespace Spot

variable (h : Spot b)
include h

lemma per (m : ℤ) : Function.Periodic b.sheet.gap (tx (m * b.P) 0) := by
  obtain ⟨_, hl⟩ := h.hut.matched.labeling
  have p := hl.periodic.sheet
  have step t x : b.sheet.r (t + b.P) x = b.sheet.r t x :=
    congrArg (fun g => g.r t x) p
  have q : Function.Periodic b.sheet.gap (tx b.P 0) := by
    intro z
    change rad (sp _) - b.sheet.r _ _ = _
    dsimp only [RadGraph.base]
    rw [sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero, step]
    rfl
  rw [← smul_zero (m : ℝ) (A := V 3), tx_smul, Int.cast_smul_eq_zsmul]
  exact q.zsmul m

lemma closure_eq : closure b.inside = b.closedInside := by
  refine Subset.antisymm (closure_minimal (fun _ hx => (h.zones.inside_heart hx).1)
    h.zones.closedInside_closed) ?_
  intro z hz
  have hx : rad (sp z) ≤ b.sheet.r (z 0) (angle (sp z)) := sub_nonpos.mp hz
  let f (t : ℝ) := tx (z 0) (t • sp z)
  have lim : Tendsto f (𝓝[<] 1) (𝓝 z) := by
    have e : f 1 = z := by simp [f]
    have : Continuous f := (txCLE 3).continuous.comp
      (continuous_const.prodMk (continuous_id.smul continuous_const))
    exact e ▸ this.continuousAt.continuousWithinAt
  apply mem_closure_of_tendsto lim
  obtain ⟨_, hl⟩ := h.hut.matched.labeling
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  change rad (sp (tx _ _)) - b.sheet.r _ _ < 0
  dsimp only [RadGraph.base, f]
  rw [sp_tx, tx_zero, angle_smul ht.1, rad_smul, abs_of_pos ht.1, sub_neg]
  exact (mul_le_mul_of_nonneg_left hx ht.1.le).trans_lt
    (mul_lt_of_lt_one_left (hl.valid.pos _ _) ht.2)

end Spot

local notation "Dark" => Scope.darkSpace

/-- Filled gauge on the interior along with the consequence for remote
optical observations if the gauge vanishes. -/
structure Filled (b : Scope e n) (v : V n) (X : V 4 → V 4) (c : ℝ) : Prop where
  front : Tent.Front b (b.hRecv v) X c
  cd : ∀ x ∈ b.closedInside, ContDiffAt ℝ 100 X x
  tail : EqOn X 0 b.inside → ∀ z ∈ b.O, ∀ t, t < z.t →
    (z.atTime b.g t).1 ∉ e.safety.tent → b.read (b.mode v) (z.atTime b.g t) = 0

namespace Spot

variable (h : Spot b)
include h

lemma dark (v : Dark b .receive) : b.Dark .receive v :=
  (h.reply.dark_iff _ _).2 v.property

/-- Dark space invariance. -/
def step (h : Spot b) (m : ℤ) (v : Dark b .receive) : Dark b .receive :=
  ⟨_, (h.reply.dark_iff _ _).1 (h.reply.dark_receive_shift (h.dark v) m)⟩

lemma step_zero (v) : h.step 0 v = v :=
  Subtype.ext (by simp [step])

variable [LawAPI] [MacroAPI]

lemma w_cd (v : V n) (x) : ContDiffAt ℝ 200 (b.hRecv v) x :=
  cd_seen ((h.fort.hallI.profile.cd.of_le
    (WithTop.coe_le_coe.mpr ((by decide : (200 : ℕ∞) ≤ 1000000).trans
      (high h.ready.valid)))).contDiffAt) (h.toBase.cd (h.toBase.played v)).contDiffAt

variable [Tent.API]

lemma fill [DayAPI] [Beat.SunAPI] [Calculus] (best : b.Best .receive)
    (v : Dark b .receive) : ∃ X c, Filled b v X c := by
  have r := h.hut.toRoof
  have d := DayAPI.shade best _ (h.dark v)
  obtain ⟨Z, f, s⟩ := Beat.SunAPI.recover d
  have hv : ∀ x ∈ b.inside, (Beat.Shade.mk b.g (b.hRecv v) (b.yRecv v)).Vacuum x :=
    fun _ hx => d.vacuum hx
  have tr : ∀ x ∈ b.inside, x ∉ e.safety.tent → Tent.Trace b.g (b.hRecv v) Z f x := by
    intro x hx no
    obtain ⟨hw, hf, he⟩ := s.trace hx no
    exact ⟨hw, hf, he⟩
  obtain ⟨Y, c, fr, eq⟩ := Tent.API.fill_front r hv tr
  have high' : ContDiff ℝ (100+2) b.g := h.hut.high.of_le (by
    exact_mod_cast (show 100+2 ≤ e.θ.display by
      unfold Turf.display Turf.xt; upar at h.ready.valid.tower))
  obtain ⟨X, fr', cd⟩ := Tent.API.front_extend r (k := 100) (by decide) fr
    (fun _ _ => high'.contDiffAt) (fun x _ => (h.w_cd v x).of_le (by decide))
  refine ⟨X, c, fr', cd, fun vanish z hz t ht no => ?_⟩
  obtain ⟨yx, _⟩ := Tent.API.front_uniq r fr fr' (fun _ _ => rfl)
  have mem := h.zones.recv_past (h.zones.O_recv hz) ht.le
  have ez : Z =ᵈ[(z.atTime b.g t).1] 0 :=
    (eq _ mem.1 no).symm.trans (.of_eq (mem_of_superset (h.zones.inside_open.mem_nhds mem.1)
      (fun _ hx _ => yx.trans vanish hx)))
  have cm := Sky.sm_cov (hv _ mem.1).sm (hv _ mem.1).sliced mem.2.1
  exact Same.eq (f := b.read (b.mode v)) (g := 0)
    ((s.tail rfl _ hz _ ht no).trans (q_same cm ez))

omit [LawAPI] [Tent.API] in
lemma echo (v : Dark b .receive) (m : ℤ) (z) :
    b.hRecv (h.step m v) (z + tx b.P 0) = b.hRecv (h.step (m+1) v) z := by
  have sh : Song.shift b.P 1 (b.mode (h.step m v)) = b.mode (h.step (m+1) v) := by
    rw [h.ok.macros.mode_shift]
    change b.mode ((b.A ^ (1:ℤ)) ((b.A ^ m) v)) = b.mode ((b.A ^ (m+1)) v)
    rw [add_comm, zpow_add]
    rfl
  change seen b.τ.u (b.mode (h.step m v)).u _ = seen b.τ.u (b.mode (h.step (m+1) v)).u _
  rw [← sh]
  simp [seen, Ground.uncurry, sp_add, h.toBase.basic.period _]

omit [LawAPI] in
lemma extend {X : Dark b .receive → V 4 → V 4} {c : Dark b .receive → ℝ}
    (fill : ∀ v, Filled b v.val (X v) (c v)) (v : Dark b .receive) :
    ∃ w : Ground (V 4), EqOn w.uncurry (X v) b.inside ∧
      ContDiff ℝ 100 w.uncurry ∧ GridRate b.P 100 w := by
  have past : Echo.Past 2 b.P (h.step · v) := h.toBase.past v h.toBase.flood
  have r := h.hut.toRoof
  rw [← h.step_zero v]
  refine Echo.extend (k := 100) past h.ready.pos ?_ ?_ ?_ ?_
  · intro x hx m
    change b.sheet.gap _ < 0
    rwa [(h.per m).sub_eq]
  · intro x hx
    constructor
    · intro u v
      have eq : b.hRecv ((u+v).val) = b.hRecv u + b.hRecv v := by
        simp only [Scope.hRecv, Submodule.coe_add, map_add]; rfl
      exact (Tent.API.front_uniq r (fill _).front
        (Tent.API.front_add r (fill u).front (fill v).front) (fun z _ => congrFun eq z)).1 hx
    · intro d v
      have eq : b.hRecv ((d • v).val) = d • b.hRecv v := by
        simp only [Scope.hRecv, Submodule.coe_smul_of_tower, map_smul]; rfl
      exact (Tent.API.front_uniq r (fill _).front
        (Tent.API.front_smul r d (fill v).front) (fun z _ => congrFun eq z)).1 hx
  · rw [h.closure_eq]
    exact fun v => (fill v).cd
  · intro m x hx
    exact (Tent.API.front_uniq r (Tent.API.front_shift r (fill _).front) (fill _).front
      (fun z _ => h.echo v m z)).1 hx

end Spot

structure Residual (b : Scope e n) : Prop where
  scale (v : Dark b .receive) : ∃ c, ∀ x ∈ b.inside,
    (b.mode v).u.uncurry x = (c : ℝ) • Reduced.scale
  quiet (v : Dark b .receive) : ∀ z ∈ b.O, ∀ t, t < z.t →
    (z.atTime b.g t).1 ∉ e.safety.tent → b.read (b.mode v) (z.atTime b.g t) = 0

lemma Spot.finishFill [LawAPI] [MacroAPI] [WardReceiveAPI] [DayAPI] [Beat.SunAPI]
    [Calculus] [Tent.API] [WardAPI] [BarrierAPI] [SiegeAPI] (h : Spot b) (best : b.Best .receive) :
    Residual b := by
  choose X c fill using h.fill best
  suffices hh : ∀ v : Dark b .receive, EqOn (X v) 0 b.inside ∧ ∀ x ∈ b.inside,
      (b.mode v).u.uncurry x = (c v / 2) • Reduced.scale from
    ⟨fun v => ⟨_, (hh v).2⟩, fun v => (fill v).tail (hh v).1⟩
  intro v
  obtain ⟨w, ew, cd, grid⟩ := h.extend fill v
  have cl := h.closure_eq
  have hb : ∀ z ∈ closure b.inside, rad (sp z) < 0.133 :=
    cl ▸ fun z hz => (h.hut.radius hz).trans (by norm_num)
  have hs : b.τ.setup.sensors ⊆ closure b.inside :=
    fun z hz => subset_closure (h.hut.hem.laid.inside z (.inl hz))
  have hc := WardReceiveAPI.constraint h.ok v
  rw [h.toBase.basic.shrink] at hc
  suffices he : ∀ x ∈ b.inside, seen b.τ.u (b.mode v).u x =
      Beat.gauge (met b.τ.u) w.uncurry x + c v • ten (met b.τ.u x) by
    obtain ⟨zero, q⟩ := blackout h.fort.hallI (high h.ready.valid) h.fort.armorI h.ready.valid
      h.fort.west_eq h.zones.inside_open hb (by rw [cl]; exact h.hut.step) hs
      ((h.toBase.cd (h.toBase.played v)).of_le (by decide))
      (fun t _ hx => hc t hx) cd grid he
    exact ⟨ew.symm.trans zero, q⟩
  intro x hx
  have eg := h.toBase.gum (hb _ (subset_closure hx))
  have ep : Beat.phys b.g =ᶠ[𝓝 x] Beat.phys (met b.τ.u) := by
    filter_upwards [eg] with y hy
    simp only [Beat.phys, Beat.scaled, hy]
  have ex : w.uncurry =ᶠ[𝓝 x] X v := ew.eventuallyEq_of_mem (h.zones.inside_open.mem_nhds hx)
  rw [Beat.gauge, ← WJ.j1_congr ep, WJ.j1_congr ex, ← eg.self_of_nhds]
  exact (fill v).front.eq _ hx

/-! ## Corner detection -/

open SmoothBranching.Geometry SmoothBranching.Geometry.Sheet

namespace Spot

variable (h : Spot b)
include h

lemma hasLabel [ZoomGentleAPI] [LabelAPI] :
    ∃ z ∈ b.O, Frame.HasLabel b.g b.τ.rates b.slots z.t z.phase := by
  obtain ⟨z, hz⟩ := h.zones.O_nonempty
  obtain ⟨m, hm⟩ := exists_int_gt (-z.t / b.P)
  replace hm := (div_lt_iff₀ h.ready.pos).mp hm
  let y := z.shift (m * b.P)
  have pos : 0 ≤ y.t := by simp [y]; rarith [hm]
  have hy : y ∈ b.O := h.zones.O.shift hz m
  have yr := h.zones.O_recv hy
  have ha := yr.2.2.1
  refine ⟨y, hy, h.hut.matched.zoom.ray.mpr ⟨ha, ?_⟩⟩
  have ne := (h.zones.recv_past yr pos).2.2.2.2
  obtain ⟨_, hl⟩ := h.hut.matched.labeling
  rwa [Sky.t_atTime, Sky.phase_atTime, hl.label_ray ha (ha.lives 0 pos)] at ne

lemma untented [Cal.HeaderFace] {z : Sky} (hz : z ∈ b.recv) :
    ∀ᶠ t in atBot, (z.atTime b.g t).1 ∉ e.safety.tent := by
  have lim := continuous_fst.continuousAt.tendsto.comp hz.2.2.1.defect
  filter_upwards [lim.eventually (eventually_gt_nhds (by norm_num : (-0.01:ℝ) < 0))] with t ht
  intro inTent
  let x := (Bichar.ray b.g z.t z.phase t).1
  have small : rad x < 0.001 := by
    have := (h.hut.safety.tube_tent _ inTent).trans h.hut.header.farm.rho_lt
    simpa only [Sky.atTime, Sky.ofPhase, sp_tx] using this
  have big : 0.0995 < b.sheet.r t (angle x) := (h.hut.header.front.band t _).1
  change -0.01 < rad x - b.sheet.r t (angle x) at ht
  exact (ht.trans (sub_lt_sub small big)).not_ge (by norm_num)

lemma chart [ZoomGentleAPI] [LabelAPI] [Frame.ZoomAPI] [Frame.FloquetAPI]
    [Cal.HeaderFace] [MacroAPI] (res : Residual b) (v : Dark b .receive) :
    ((b.mode v).slots 0).frame.X = 0 := by
  apply corner_detect h.hut.ready h.zones.O.isOpen h.hasLabel
  intro z hz
  have hr := h.zones.O_recv hz
  have past : Tendsto (fun k : ℕ => -(k*b.P)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const h.ready.pos)
  filter_upwards [h.ok.macros.corner hr v 0, past.eventually (h.untented hr),
    past.eventually (eventually_lt_atBot z.t)] with k hk no lt
  have zero := res.quiet (h.step k v) _ hz _ lt no
  dsimp only [step] at zero
  dsimp only at hk
  rw [zero_sub, zero, zero_add, ← h.ok.macros.mode_shift] at hk
  simpa [Sky.corner, Turf.α, Frame.common] using hk

end Spot

/-! ## Slot detection -/

namespace Spot

variable (h : Spot b)
include h

lemma prepared [Cusp.LocatorAPI] : b.τ.tip.Prepared b.P :=
  have bs := h.toBase.basic
  have m : b.τ.tip.Motion univ := ⟨bs.reg.baseReg, bs.law,
    bs.slots.of_le (by unfold Turf.xt; upar at h.ready.valid.tower)⟩
  ⟨m.lamp h.ready.valid, bs.pos, bs.periodic, bs.damped⟩

lemma tip (t) : b.τ.tip.tip t ∈ closure b.inside := by
  rw [h.closure_eq]
  change b.sheet.gap (tx t ((b.τ.slots t).frame.X 0)) ≤ 0
  rw [← h.hut.red]
  obtain ⟨_, hl⟩ := h.hut.matched.labeling
  exact (hl.valid.gap_pt t _).le

lemma margin : b.η ≤ b.τ.tip.margin := by
  refine le_trans (b := 6 * b.τ.γ) (by rarith [h.ok.fast, h.ok.slack]) ?_
  unfold Take.γ
  change _ ≤ 0.001 * e.θ.α * b.τ.rates.κ
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by upar at h.ready.valid.tower)
    h.hut.rates_valid.weights.κ_pos.le

variable [MacroAPI]

lemma rate (v) : (b.mode v).tip.r = 0 := by
  change Drive.rates (b.mode v).drive = 0
  rw [h.toBase.silent, map_zero]

lemma high_cd (v) : ContDiff ℝ (Cusp.depth e.θ) (b.mode v).tip.g :=
  let profile := (h.ok.macros.mode v).profile
  contDiff_const.prodMk (profile.cd.of_le (by
    exact_mod_cast (show Cusp.depth e.θ ≤ e.θ.S / 10 by
      unfold Cusp.depth Cusp.N; upar at h.ready.valid.tower)))

variable [LawAPI]

lemma tune (v) : b.τ.TuneOn true univ (b.mode v) :=
  (h.toBase.played v).1.tune h.toBase.basic

lemma growth (v) : ∀ t : ℝ, ∃ C : ℝ, ∀ s ≤ t,
    ‖(b.mode v).tip.wave s‖ ≤ C * Real.exp (-b.τ.tip.margin * s) := by
  apply Echo.through (h.toBase.past v h.margin) h.ready.pos
    (f := fun v => (b.mode v).tip.wave)
  · constructor
    · intro v w; rw [map_add]; rfl
    · intro d v; rw [map_smul]; rfl
  · intro w
    exact continuous_iff_continuousAt.mpr fun t =>
      ((h.tune w).slots t (mem_univ _)).snd.continuousAt
  · intro m t
    rw [← h.ok.macros.mode_shift]
    rfl

lemma rem (v) :
    ContDiff ℝ e.θ.S ((b.mode v).tip.u 0 -
      b.τ.tip.dplay (b.mode v).tip b.τ.cut b.P (fun _ => b.τ.tape) 0 0) := by
  have tape : (b.mode v).tape = 0 := by
    change Drive.tape (b.mode v).drive = 0
    rw [h.toBase.silent, map_zero]
  have spool : b.τ.Spool (b.mode v).tape := by rw [tape]; exact .zero
  obtain ⟨_, hb, _⟩ :=
    ((h.tune v).slice_mem h.toBase.basic spool .univ (mem_univ _)).mp (h.toBase.played v).2
  suffices ContDiff ℝ e.θ.S (b.τ.drem (b.mode v) 0) by
    rw [Take.drem_apply, Take.dcusp_apply, tape] at this
    exact this
  exact Micro.TorBall.contDiff hb (by unfold Turf.mid; push_cast; rarith [])

lemma gone [ZoomGentleAPI] [LabelAPI] [Frame.ZoomAPI] [Frame.FloquetAPI]
    [Cal.HeaderFace] [Cusp.FlashAPI] [Cusp.EmitAPI] [Cusp.TransportAPI]
    [Cusp.LocatorAPI] [Cusp.CastAPI] [SupportAPI] (res : Residual b)
    (r : Marker.Readable b.τ.tip b.P b.τ.tape b.inside) (v : Dark b .receive) :
    (v : V n) = 0 := by
  obtain ⟨c, hc⟩ := res.scale v
  have ct : Continuous ((b.mode v).tip.u 0) := by
    have := (h.toBase.cd (h.toBase.played v)).continuous.comp
      ((txCLE 3).continuous.comp ((continuous_const (y := 0)).prodMk continuous_id))
    exact this.congr (fun x => Ground.uncurry_tx _ _ _)
  have bs := h.toBase.basic
  obtain ⟨_, pos, inPage⟩ := bs.tape
  obtain ⟨_, radius, support⟩ := h.built.exists_box
  obtain ⟨rfl, zero⟩ := r.detect h.ready.valid h.ready.pos (bs.reg.view (mem_univ 0))
    (Cusp.fed_const pos inPage) ⟨_, radius, fun _ => support⟩ (h.rate _) (h.chart res v)
    h.zones.inside_open ct hc (h.rem _)
  have hg : EqOn (b.mode v).u.uncurry 0 b.inside := fun x hx => (hc x hx).trans (zero_smul ..)
  exact h.ok.support.detect hg (remaining h.ready.valid h.prepared bs.aligned bs.law
    (h.tune v).law (h.rate _) zero (h.high_cd _) h.zones.inside_open h.tip
    (fun _ hx => Prod.ext rfl (hg hx)) (h.growth v))

end Spot

/-! ## Marker insertion -/

namespace Marker

def face {θ : Turf} (s : Show θ) : ℝ :=
  s.site.shell.sheet.zFace s.site.i s.rates s.ref.s axis

variable (h : Spot b)
include h

lemma framed : b.s.Framed :=
  ⟨h.hut.period.symm, h.hut.matched.aligned, h.hut.matched.red, h.hut.matched.cd⟩

variable [ZoomGentleAPI]

lemma sampled {u} (hu : u < face b.s) :
    ∀ᶠ n : ℤ in atTop,
      tx 0 ((b.τ.tip.frame 0).X (sample b.τ.rates b.P (tx u axis) n)) ∈ b.inside := by
  have g := h.hut.matched.zoom.gap (tx u axis)
  rw [tx_zero, sp_tx] at g
  have past : Tendsto (fun n : ℤ => -(n * b.P)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_intCast_atTop_atTop.atTop_mul_const h.ready.pos)
  filter_upwards [(past.prodMk tendsto_const_nhds).eventually
    (g.eventually (eventually_lt_nhds (sub_neg.mpr hu)))] with n hn
  rw [scaledGap, div_lt_iff₀ (mul_pos (h.hut.matched.zoom.slope_pos _)
    (b.τ.rates.dil_pos _ _)), zero_mul] at hn
  have e : b.slots (-(n*b.P)) = b.slots 0 := by
    simpa only [Int.cast_neg, neg_mul, zero_add] using h.hut.ready.periodic.int_mul (-n) 0
  change b.sheet.gap (tx 0 ((b.slots 0).X _)) < 0
  rw [← (h.per n).sub_eq, ← tx_sub, zero_sub, sub_zero, ← e]
  exact hn

lemma read_samples {u v} (hu : u < face b.s) (hv : v < face b.s)
    (lit : Lit e.θ b.τ.rates b.P b.τ.tape (tx u axis))
    (blank : Blank b.τ.rates b.P b.τ.tape (tx v axis)) :
    Readable b.τ.tip b.P b.τ.tape b.inside :=
  have ne : tx v axis ≠ 0 := by
    intro hz
    apply axis_ne
    rw [← sp_tx v axis, hz]
    rfl
  ⟨_, _, lit, blank, ne, by simp only [sp_tx], (sampled h hu).and (sampled h hv)⟩

open SmoothBranching.Ultra

lemma steady [Cal.HeaderFace] [Cal.HeaderStrong] {σ : Hy (Show e.θ)}
    (d : Nudge e b.s σ) (fam : Ev σ.Framed) :
    Near (𝓝 (face b.s)) (face σ) := by
  have tip t := h.hut.radius (h.closure_eq ▸ h.tip t)
  have gap := h.hut.header.zoomLimit (σ := @σ) (framed h) fam d.strong
    (fun t => (d.west _ (tip t)).of_le (by exact_mod_cast Nat.add_le_add_left (by decide) _))
    d.rates (fun t ht => (d.frame t ht).of_le
      (by exact_mod_cast (show 5 ≤ e.θ.a + 30 by omega)))
  have const : Tendsto (fun _ => axis) uf (𝓝 axis) := tendsto_const_nhds
  have zz := (gap.zFace axis).tendsto_apply const
  exact zz

end Marker

variable [StoryAPI] [LatchAPI] [PaletteAPI] [GeometryAPI] [HutAPI] [ReplyAPI]

lemma spotOf (hb : b.OK) : Spot b :=
  ⟨baseOf hb, hb.geom, hb.hut, hb.reply⟩

open Marker SmoothBranching.Ultra

variable [DayAPI] [MarkerAPI] [Cal.HeaderFace] [Cal.HeaderStrong] [ZoomGentleAPI]

lemma insert (best : b.Best .receive) :
    ∃ c : Scope e n, c.Best .receive ∧ Readable c.τ.tip c.P c.τ.tape c.inside := by
  have h := spotOf best.ok
  obtain ⟨R, pos, make⟩ := MarkerAPI.insert b.s h.ok.render
  obtain ⟨u, hu, v, hv, p, hp, test⟩ := design (θ := e.θ) h.hut.rates_valid h.ready.pos (face b.s) pos
  obtain ⟨σ, d, w⟩ := make p hp
  have ok := DayAPI.nudge best d
  have fam : Ev σ.Framed := by
    filter_upwards [ok] with i ⟨c, eq, best⟩
    rw [← eq]
    exact framed (spotOf best.ok)
  have zoom : Tendsto (fun i => face (@σ i)) uf (𝓝 (face b.s)) := steady h d fam
  have rp : Tendsto (fun i => ((@σ i).rates, (@σ i).P)) uf (𝓝 (b.τ.rates, b.P)) :=
    Tendsto.prodMk_nhds d.rates (tendsto_const_nhds.congr' (EventuallyEq.symm d.limit.close.period))
  obtain ⟨i, ⟨c, eq, hc⟩, hw, ht, hu', hv'⟩ :=
    (ok.and (w.and ((rp.eventually test).and (zoom.eventually
      ((eventually_gt_nhds hu).and (eventually_gt_nhds hv)))))).exists
  rw [← eq] at hw ht hu' hv'
  obtain ⟨_, a, k⟩ := hw
  exact ⟨c, hc, read_samples (spotOf hc.ok) hu' hv' (ht _ _ a k).1 (ht _ _ a k).2⟩

public theorem makeEarn [LawAPI] [MacroAPI] [WardReceiveAPI] [Beat.SunAPI] [Calculus]
    [Tent.API] [WardAPI] [BarrierAPI] [SiegeAPI] [LabelAPI] [Frame.ZoomAPI] [Frame.FloquetAPI]
    [Cusp.FlashAPI] [Cusp.EmitAPI] [Cusp.TransportAPI] [Cusp.LocatorAPI] [Cusp.CastAPI]
    [SupportAPI] : EarnAPI where
  earn best := by
    obtain ⟨_, hc, r⟩ := insert best
    have h := spotOf hc.ok
    exact ⟨_, hc.ok, fun v dark => h.gone (h.finishFill hc) r
      ⟨v, (h.reply.dark_iff _ _).mp dark⟩⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] Stabilization.Branching.Stab.Port.Front.makeEarn

end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Front
