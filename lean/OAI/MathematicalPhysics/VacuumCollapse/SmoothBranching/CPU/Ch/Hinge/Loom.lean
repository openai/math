module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge.Color
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import Mathlib.MeasureTheory.Group.Integral

/-!
# Integration for the waves

Both the frequency representation and the source contribution use compact
integrals (`mix`). A separate Leibniz computation compares a moving
time-integral with the same integral with limits frozen. These rules keep
track only of differentiability and quantitative bounds in the output
variable; differentiability involving other parameters is used qualitatively.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix FilterAll Ultra.Grow

open Filter Set Topology MeasureTheory
open Ultra Param EAlg Bichar
open scoped ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

open scoped Tree.Fast FastInstances.Normed
local notation "X" => V 4
local notation "Y" => V 3
local notation "U" => Ten ℂ

sb_fix_matrix

section
open SmoothBranching.Extensions

open WJ
open Micro (ft)

section
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Joint smoothness along a compact parameter set. -/
structure Wound (n : ℕ) (K : Set A) (f : A → X → M) (z : X) : Prop where
  compact : IsCompact K
  cd (k : A) : k ∈ K →
    ContDiffAt ℝ n (fun w : X × A => f w.2 w.1) (z,k)

namespace Wound

variable {n : ℕ} {K : Set A} {f : A → X → M} {z : X} (h : Wound n K f z)
include h

lemma mono {m : ℕ} (le : m ≤ n) : Wound m K f z :=
  ⟨h.compact,fun _ a => (h.cd _ a).of_le (Nat.cast_le.mpr le)⟩

lemma near : ∀ᶠ y in 𝓝 z, Wound n K f y :=
  (h.compact.eventually_forall_of_forall_eventually
    (fun k hk => (h.cd k hk).eventually (by simp))).mono fun _ g => ⟨h.compact,g⟩

lemma each {k : A} (hk : k ∈ K) : ContDiffAt ℝ n (f k) z :=
  (h.cd k hk).comp (f := fun x => (x,k)) z (contDiffAt_id.prodMk contDiffAt_const)

lemma cont : ContinuousOn (fun k => f k z) K :=
  fun k hk => ((h.cd k hk).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma diff {m : ℕ} (le : m+1 ≤ n) : Wound m K (fun k => fderiv ℝ (f k)) z := by
  refine ⟨h.compact,fun k hk => ?_⟩
  refine ContDiffAt.fderiv (f := fun p : X × A => f p.2) ?_ contDiffAt_fst
    (show (m : ℕ∞ω) + 1 ≤ n by exact_mod_cast le)
  exact (h.cd k hk).comp ((z,k),z) (contDiffAt_snd.prodMk contDiffAt_fst.snd)

lemma slope {m : ℕ} (le : m+1 ≤ n) (i : Fin 4) :
    Wound m K (fun k => pd i (f k)) z :=
  ⟨h.compact,fun k hk => ((h.diff le).cd k hk).clm_apply contDiffAt_const⟩

end Wound

end

section
variable {A : Type} [MeasureSpace A]
  {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]

def mix (K : Set A) (f : A → X → M) (z : X) : M := ∫ k in K, f k z

variable [NormedAddCommGroup A] [OpensMeasurableSpace A]
  [IsFiniteMeasureOnCompacts (volume (α := A))]

structure Mean (K : Set A) (f : A → M) (v : M) : Prop where
  compact : IsCompact K
  cont : ContinuousOn f K
  eq : v = ∫ k in K, f k

namespace Mean

variable {K : Set A} {f : A → M} {v : M} {N : Type}
  [NormedAddCommGroup N] [NormedSpace ℝ N]

lemma integrable (h : Mean K f v) : IntegrableOn f K :=
  h.cont.integrableOn_compact h.compact

variable [CompleteSpace M] [CompleteSpace N]

lemma map (h : Mean K f v) (L : M →L[ℝ] N) :
    Mean K (fun k => L (f k)) (L v) := by
  refine ⟨h.compact,L.continuous.comp_continuousOn h.cont,?_⟩
  rw [L.integral_comp_comm h.integrable, ← h.eq]

lemma prodMk {g : A → N} {w : N} (hf : Mean K f v) (hg : Mean K g w) :
    Mean K (fun k => (f k,g k)) (v,w) := by
  have c := hf.cont.prodMk hg.cont
  have i := c.integrableOn_compact (μ := volume) hf.compact
  exact ⟨hf.compact,c,Prod.ext
    (hf.eq.trans ((ContinuousLinearMap.fst ℝ M N).integral_comp_comm i))
    (hg.eq.trans ((ContinuousLinearMap.snd ℝ M N).integral_comp_comm i))⟩

lemma pi {I : Type} [Fintype I] [Nonempty I]
    {g : A → I → M} {w : I → M} (h : ∀ j, Mean K (fun k => g k j) (w j)) :
    Mean K g w := by
  have cp := (h (Classical.ofNonempty)).compact
  have c := continuousOn_pi.mpr (fun j => (h j).cont)
  exact ⟨cp,c,funext fun j =>
    (h j).eq.trans ((ContinuousLinearMap.proj (R := ℝ) j).integral_comp_comm
      (c.integrableOn_compact cp))⟩

end Mean

namespace Wound

variable [NormedSpace ℝ A] {K : Set A} {z : X}

section
variable {n : ℕ} {f : A → X → M} (h : Wound n K f z)
include h

omit [OpensMeasurableSpace A] [IsFiniteMeasureOnCompacts (volume (α := A))] in
lemma mean : Mean K (fun k => f k z) (mix K f z) := ⟨h.compact,h.cont,rfl⟩

lemma mixed : ContDiffAt ℝ n (mix K f) z :=
  contDiffAt_setIntegral_compact h.compact h.cd (by simp)

lemma iter :
    iteratedFDeriv ℝ n (mix K f) z = ∫ k in K, iteratedFDeriv ℝ n (f k) z :=
  iteratedFDeriv_setIntegral_compact h.compact h.cd

lemma slope_mix (le : 1 ≤ n) (i : Fin 4) :
    pd i (mix K f) z = mix K (fun k => pd i (f k)) z := by
  have w := h.mono le
  have hd := hasFDerivAt_setIntegral_compact (μ := volume) w.compact
    (f := fun z k => f k z) (x := z) (fun k hk => by simpa using w.cd k hk)
  unfold pd mix
  rw [hd.fderiv]
  exact ContinuousLinearMap.integral_apply ((h.diff (m := 0) le).mean.integrable) _

lemma mean_pd (le : 1 ≤ n) (i : Fin 4) :
    Mean K (fun k => pd i (f k) z) (pd i (mix K f) z) := by
  rw [h.slope_mix le]
  exact (h.slope (m := 0) le i).mean

variable [CompleteSpace M]

lemma mean_one (le : 1 ≤ n) :
    Mean K (fun k => j1 (f k) z) (j1 (mix K f) z) :=
  h.mean.prodMk (Mean.pi (fun i => h.mean_pd le i))

lemma mean_two (le : 2 ≤ n) :
    Mean K (fun k => j2 (f k) z) (j2 (mix K f) z) := by
  have le' : 1 ≤ n := by omega
  refine (h.mean_one le').prodMk (Mean.pi (fun i => Mean.pi (fun j => ?_)))
  change Mean K (fun k => pd i (pd j (f k)) z) (pd i (pd j (mix K f)) z)
  have g : pd j (mix K f) =ᶠ[𝓝 z] mix K (fun k => pd j (f k)) :=
    h.near.mono fun _ w => w.slope_mix le' j
  have eq : pd i (pd j (mix K f)) z = pd i (mix K (fun k => pd j (f k))) z :=
    g.pd_eq
  rw [eq]
  exact (h.slope (m := 1) le j).mean_pd le_rfl i

end

lemma mean_slate {f : A → CFld} (h : Wound 2 K f z) (c : Coeff) :
    Mean K (fun k => slate c (f k) z) (slate c (mix K f) z) :=
  (h.mean_two le_rfl).map (LC.residL _ _ (c z).toComplex)

lemma mean_readout {f : A → CFld} (h : Wound 1 K f z) (c : Coeff) :
    Mean K (fun k => readout c (f k) z) (readout c (mix K f) z) :=
  (h.mean_one le_rfl).map (scan (c z))

end Wound

end

section
variable {A : Type} [MeasureSpace A] [NormedAddCommGroup A]
  [OpensMeasurableSpace A] [IsFiniteMeasureOnCompacts (volume (α := A))]

omit [OpensMeasurableSpace A] in
lemma mix_point {K : Set A} (cp : IsCompact K) (ne : K.Nonempty)
    {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] (f : A → M) :
    ∃ k ∈ K, ‖∫ y in K, f y‖ ≤ ‖f k‖ * (volume.real K + 1) := by
  let c := ‖∫ y in K, f y‖ / (volume.real K + 1)
  by_contra! h
  have b k hk : ‖f k‖ < c := (lt_div_iff₀ (by positivity)).mpr (h k hk)
  have p := lt_of_le_of_lt (norm_nonneg _) (b _ ne.some_mem)
  exact (norm_setIntegral_le_of_norm_le_const cp.measure_lt_top (fun k e => (b k e).le)).not_gt
    ((mul_lt_mul_of_pos_left (lt_add_one _) p).trans_eq (div_mul_cancel₀ _ (by positivity)))

variable [Scale] [Fact Scale.Ok]

structure Tote (K : Hy (Set A)) (d : Hy ℝ) : Prop where
  compact : Ev (IsCompact K)
  ne : Ev K.Nonempty
  bound : volume.real K + 1 ≲[sub] hh ^ d

namespace Tote

variable {K : Hy (Set A)} {d a : Hy ℝ} (h : Tote K d)
  {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
include h

omit [OpensMeasurableSpace A] in
lemma pop (sd : Std YY d) (f : Hy (A → M)) :
    ∃ k : Hy A, Ev (k ∈ K) ∧
      ‖∫ y in K, f y‖ ≲[powb] ‖f k‖ := by
  obtain ⟨k,b⟩ := ev_exists.mp (filter_all _ => mix_point ¡h.compact ¡h.ne f)
  refine ⟨k,b.mono (·.1), Budget.Bound.trans
    (.of_le (.of_forall (norm_nonneg _)) (b.mono (·.2))) ?_⟩
  ugrow [h.bound.mono sub_le_powb, scaleOk.powb_rpow sd]

omit [OpensMeasurableSpace A] in
lemma negligible (sd : Std YY d) {f : Hy (A → M)}
    (hf : ∀ k : Hy A, Ev (k ∈ K) → ‖f k‖ ≺[powb] 1) :
    ‖∫ y in K, f y‖ ≺[powb] 1 :=
  let ⟨k,m,b⟩ := h.pop sd f
  fun e => hf k m (e.trans b)

lemma typed [NormedSpace ℝ A] {f : Hy (A → CFld)} {z : Hy X} {p : Hy ℝ}
    (hw : ∀ m : Hy ℕ, Std YY m → Ev (Wound m K f z))
    (hf : ∀ k : Hy A, Ev (k ∈ K) → Typed p a (f k) z) :
    Typed p (a+d) (mix K f) z := by
  intro n sn
  refine ⟨(hw n sn).mono fun g => g.mixed,fun m le => ?_⟩
  have sm := sn.of_le le
  obtain ⟨k,b⟩ := ev_exists.mp (filter_all _ =>
    mix_point ¡h.compact ¡h.ne (fun y => iteratedFDeriv ℝ m (f y) z))
  have v := ((hf k (b.mono (·.1))).jet sm).2 m (.of_forall le_rfl)
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    ((v.mul h.bound).trans (.of_ev_eq ?_))
  · filter_upwards [hw m sm,b] with _ g b
    rw [g.iter]
    exact b.2
  · filter_upwards [scaleOk.pos] with _ g
    rw [← Real.rpow_add g, sub_add_eq_add_sub]

end Tote

end

section
variable {A : Type} [MeasureSpace A] [NormedAddCommGroup A]
  [OpensMeasurableSpace A] [SecondCountableTopology A]
  [IsLocallyFiniteMeasure (volume (α := A))] [SFinite (volume (α := A))]

private lemma ft_mix {K : Set A} (ck : IsCompact K)
    {B : Set X} (cb : IsCompact B) {w : X → ℝ} (cw : Continuous w)
    (sw : ∀ z ∉ B, w z = 0) {f : A → CFld}
    (cf : ContinuousOn (fun v => f v.2 v.1) (B ×ˢ K))
    (q : X) :
    ft (fun z => w z • mix K f z) q = ∫ k in K, ft (fun z => w z • f k z) q := by
  have eq (g : CFld) : ft (fun z => w z • g z) q =
      ∫ z in B, Micro.cis (-(q ⬝ᵥ z)) • w z • g z :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro z hz; simp only [sw z hz,zero_smul,smul_zero])).symm
  simp_rw [eq,mix,← integral_smul]
  refine integral_integral_swap ?_
  rw [Measure.prod_restrict]
  refine ContinuousOn.integrableOn_compact (cb.prod ck) ?_
  exact (Micro.continuous_cis.comp (show Continuous (fun v : X × A => -(q ⬝ᵥ v.1)) by fun_prop)).continuousOn.smul
    ((cw.comp continuous_fst).continuousOn.smul cf)

variable [NormedSpace ℝ A] [Scale] [Fact Scale.Ok] [Kit]

lemma Tote.patch_peak {K : Hy (Set A)} {t d : Hy ℝ} (h : Tote K d) (sd : Std YY d)
    {f : Hy (A → CFld)}
    (w : ∀ z : Hy X, Ev (z 0 ∈ ahead t) → Ev (Wound 0 K f z))
    (x : Hy Y) (q : Hy X) :
    ∃ k : Hy A, Ev (k ∈ K) ∧
      ‖ft (patchOf t x (mix K f)) q‖ ≲[powb] ‖ft (patchOf t x (f k)) q‖ := by
  obtain ⟨k,a,b⟩ := h.pop sd (fun k => ft (patchOf t x (f k)) q)
  refine ⟨k,a,Budget.Bound.trans (.of_ev_eq ?_) b⟩
  have c : Ev (Continuous (patch t x)) :=
    Low.continuous ⟨_,.const _,typed_patch t x⟩
  have ok : Ev (∀ z, z 0 ∈ ahead t → Wound 0 K f z) :=
    ev_forall.mpr fun z => ev_imp.mpr (w z)
  filter_upwards [h.compact,c,patch_inner t x,patch_out t x,ok] with _ ck cw p s w
  refine congrArg norm (ft_mix ck
    (isCompact_closedBall (tx (mid t) x) (hh ^ tin)) cw ?_ ?_ q)
  · exact fun z e => s z (lt_of_not_ge fun g =>
      e (Metric.mem_closedBall.mpr ((dist_eq_norm ..).trans_le g)))
  · exact fun _ e => ((w _ (Ioo_subset_Icc_self
      (p _ (by simpa [Metric.mem_closedBall,dist_eq_norm] using e.1)))).cd _ e.2
        ).continuousAt.continuousWithinAt

end

/-! ## Ending at the observation time -/

def run (s : ℝ) (f : ℝ → CFld) : CFld :=
  fun z => ∫ r in s..z 0, f r z

lemma run_freeze {s : ℝ} {z : X} (le : s ≤ z 0) (f : ℝ → CFld) :
    run s f z = mix (Icc s (z 0)) f z := by
  rw [run,mix,intervalIntegral.integral_of_le le,integral_Icc_eq_integral_Ioc]

namespace Wound

variable {s : ℝ} {f : ℝ → CFld} {z : X}

section
variable {n : ℕ} (h : Wound n (uIcc s (z 0)) f z)
include h

private lemma ahead : ∀ᶠ y in 𝓝 z, Wound n (uIcc s (y 0)) f y := by
  let p := fun v : X × ℝ => (v.1,(1-v.2) • s + v.2 • v.1 0)
  have cp : Continuous p := by unfold p; fun_prop
  have a : ∀ᶠ y in 𝓝 z, ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ n (fun w => f w.2 w.1) (p (y,t)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht =>
      cp.continuousAt.eventually ((h.cd (p (z,t)).2 ?_).eventually (by simp)))
    rw [← segment_eq_uIcc,segment_eq_image]
    exact ⟨t,ht,rfl⟩
  filter_upwards [a] with y e
  refine ⟨isCompact_uIcc,fun r hr => ?_⟩
  rw [← segment_eq_uIcc,segment_eq_image] at hr
  obtain ⟨t,ht,rfl⟩ := hr
  exact e t ht

lemma running : ContDiffAt ℝ n (run s f) z :=
  contDiffAt_const.integral (r₀ := fun w => f w.2 w.1)
    (contDiffAt_apply ..) h.cd (by simp)

private lemma end_deriv :
    HasDerivAt (fun t => ∫ r in s..t, f r z) (f (z 0) z) (z 0) := by
  have c : ContDiffAt ℝ n (fun t => f t z) (z 0) :=
    (h.cd _ right_mem_uIcc).comp (f := fun t => (z,t)) _
      (contDiffAt_const.prodMk contDiffAt_id)
  refine intervalIntegral.integral_hasDerivAt_right h.cont.intervalIntegrable ?_ c.continuousAt
  obtain ⟨_,e,o,m⟩ := mem_nhds_iff.mp (c.eventually (by simp))
  exact ContinuousAt.stronglyMeasurableAtFilter o (fun t ht => (show ContDiffAt ℝ n _ t from e ht).continuousAt) _ m

end

private lemma pd_freeze (h : Wound 1 (uIcc s (z 0)) f z) (i : Fin 4) :
    pd i (fun y => ∫ r in s..(z 0), f r y) z = run s (fun r => pd i (f r)) z := by
  rcases le_total s (z 0) with le|le
  · simp_rw [run, intervalIntegral.integral_of_le le, ← integral_Icc_eq_integral_Ioc]
    rw [uIcc_of_le le] at h
    exact h.slope_mix le_rfl i
  · simp_rw [run, intervalIntegral.integral_of_ge le, ← integral_Icc_eq_integral_Ioc]
    rw [uIcc_of_ge le] at h
    exact pd_neg.trans (congrArg Neg.neg (h.slope_mix le_rfl i))

private lemma pd_diag {g : X × ℝ → U} {v : U}
    (c : DifferentiableAt ℝ g (z,z 0))
    (d : HasDerivAt (fun t => g (z,t)) v (z 0)) (i : Fin 4) :
    pd i (fun y => g (y,y 0)) z =
      pd i (fun y => g (y,z 0)) z + if i = 0 then v else 0 := by
  let L := fderiv ℝ g (z,z 0)
  have r : L (0,1) = v :=
    (c.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)).hasDerivAt.unique d
  have l := c.hasFDerivAt.comp (f := fun y => (y,z 0)) z (hasFDerivAt_prodMk_left z (z 0))
  have a := c.hasFDerivAt.comp (f := fun y : X => (y,y 0)) z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_apply (𝕜 := ℝ) 0 z))
  unfold pd
  rw [show (fun y => g (y,y 0)) = g ∘ (fun y => (y,y 0)) from rfl,
    show (fun y => g (y,z 0)) = g ∘ (fun y => (y,z 0)) from rfl,
    a.fderiv, l.fderiv]
  let e : X := Pi.single i 1
  change L (e,e 0) = L (e,0) + _
  rw [show (e,e 0) = (e,0) + (0,e 0) from by simp, map_add]
  congr 1
  by_cases h : i = 0
  · rw [show e 0 = 1 by simp [e,h], r, ite_eq_left h]
  · rw [show e 0 = 0 by simp [e,Ne.symm h], show ((0,0) : X × ℝ) = 0 from rfl,
      map_zero, ite_eq_right h]

lemma pd_run (h : Wound 1 (uIcc s (z 0)) f z) (i : Fin 4) :
    pd i (run s f) z =
      run s (fun r => pd i (f r)) z + if i = 0 then f (z 0) z else 0 := by
  rw [← pd_freeze h]
  refine pd_diag (g := fun v => ∫ r in s..v.2, f r v.1) ?_ h.end_deriv i
  have c : ContDiffAt ℝ (1 : ℕ) (fun v => ∫ r in s..v.2, f r v.1) (z,z 0) :=
    contDiffAt_const.integral (r₀ := fun w => f w.2 w.1.1) contDiffAt_snd
      (fun r hr => (h.cd r hr).comp (f := fun w => (w.1.1,w.2)) ((z,z 0),r)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)) (by simp)
  exact c.differentiableAt (by simp)

lemma run_one (h : Wound 1 (Icc s (z 0)) f z) (le : s ≤ z 0)
    (zero : f (z 0) z = 0) :
    j1 (run s f) z = j1 (mix (Icc s (z 0)) f) z := by
  have w : Wound 1 (uIcc s (z 0)) f z := by rwa [uIcc_of_le le]
  refine Prod.ext (run_freeze le f) (funext fun i => ?_)
  change pd i _ z = pd i _ z
  rw [w.pd_run,zero,ite_self,add_zero,run_freeze le,h.slope_mix le_rfl]

lemma run_hess (h : Wound 2 (Icc s (z 0)) f z) (le : s ≤ z 0)
    (zero : ∀ᶠ y in 𝓝 z, f (y 0) y = 0) (i j : Fin 4) :
    hess (run s f) z i j = hess (mix (Icc s (z 0)) f) z i j +
      if i = 0 ∧ j = 0 then pd 0 (f (z 0)) z else 0 := by
  have w : Wound 2 (uIcc s (z 0)) f z := by rwa [uIcc_of_le le]
  unfold hess
  have eq (i j : Fin 4) :
      pd i (pd j (run s f)) z = pd i (pd j (mix (Icc s (z 0)) f)) z +
        if i = 0 then pd j (f (z 0)) z else 0 := by
    have g₁ : pd j (run s f) =ᶠ[𝓝 z] run s (fun r => pd j (f r)) := by
      filter_upwards [w.ahead,zero] with y wy e
      rw [(wy.mono (by decide)).pd_run,e,ite_self,add_zero]
    have g₂ : pd j (mix (Icc s (z 0)) f) =ᶠ[𝓝 z]
        mix (Icc s (z 0)) (fun r => pd j (f r)) :=
      h.near.mono fun _ h => h.slope_mix (by decide) j
    rw [g₁.pd_eq,g₂.pd_eq,(w.slope le_rfl j).pd_run,run_freeze le,
      (h.slope (m := 1) le_rfl j).slope_mix le_rfl]
  by_cases e : j = 0
  · simp only [eq,e,and_true]
  · have c₁ : ContDiffAt ℝ 2 (run s f) z := by simpa using w.running
    have c₂ : ContDiffAt ℝ 2 (mix (Icc s (z 0)) f) z := by simpa using h.mixed
    rw [pd_comm c₁ i j,pd_comm c₂ i j,eq,ite_eq_right e,ite_eq_right (mt And.right e)]

/-- Only a single endpoint term remains when the displacement jump is zero. -/
lemma slate_run (h : Wound 2 (Icc s (z 0)) f z) (le : s ≤ z 0)
    (zero : ∀ᶠ y in 𝓝 z, f (y 0) y = 0) {c : Coeff} (a : (c z).a 0 0 = -1) :
    slate c (run s f) z = slate c (mix (Icc s (z 0)) f) z + pd 0 (f (z 0)) z := by
  have a' : (c z).toComplex.a 0 0 = -1 := a
  simp only [slate,LC.resid,j2,(h.mono (by decide)).run_one le zero.self_of_nhds,
    boxJet,h.run_hess le zero,smul_add,Finset.sum_add_distrib]
  have cell (i j : Fin 4) (v : U) : (c z).toComplex.a i j •
      (if i = 0 ∧ j = 0 then v else 0) =
      if j = 0 then (if i = 0 then -v else 0) else 0 := by
    by_cases e : i = 0 <;> by_cases d : j = 0 <;> simp [e,d,a']
  simp only [cell,Finset.sum_ite_eq' ,Finset.mem_univ,ite_true]
  abel

end Wound

/-! ## Integral short solution operators -/

variable [Scale] [Fact Scale.Ok] [Kit] {s t : Hy ℝ} {u : Hy CFld}

def Confined (u : CFld) : Prop := ∀ z, 0.35 < ‖sp z‖ → u z = 0

def Single (t : Hy ℝ) (u : Hy CFld) : Prop :=
  ∀ x : Hy Y, ∀ {q : Hy X} {e : Hy ℝ},
    Freq q e → Ev (floorRate < e) → 1 ≲[powb] ‖ft (patchOf t x u) q‖ →
      Hue t x q e

/-- Strengthened form of `Gleam` with explicit cost. -/
structure Flare (t d : Hy ℝ) (u : Hy CFld) : Prop where
  supp : Ev (Confined u)
  cost (z : Hy X) : Ev (z 0 ∈ ahead t) → Typed high d u z
  residual (z : Hy X) : Ev (z 0 ∈ ahead t) → ‖slate coeffs u z‖ ≺[powb] 1
  single : Single t u

lemma Flare.gleam {d : Hy ℝ} (h : Flare t d u) (sd : Std YY d) (ht : Port t) :
    Gleam t u where
  coat := patch_coat sd h.cost
  hue := h.single
  echo r hr := by
    have e : Exposed r u := ⟨h.supp,d,sd,fun _ => h.cost _ hr⟩
    exact e.echo (filter_all _ => Ioo_subset_Icc_self ((¡ht.ahead_inner) ¡hr))
      (fun _ => h.residual _ hr)

namespace Tote

variable {A : Type} [MeasureSpace A] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [OpensMeasurableSpace A] [IsLocallyFiniteMeasure (volume (α := A))]
  {K : Hy (Set A)} {d : Hy ℝ} {f : Hy (A → CFld)}

lemma residual (h : Tote K d) (sd : Std YY d) {z : Hy X} (w : Ev (Wound 2 K f z))
    (r : ∀ k : Hy A, Ev (k ∈ K) → ‖slate coeffs (f k) z‖ ≺[powb] 1) :
    ‖slate coeffs (mix K f) z‖ ≺[powb] 1 :=
  fun b => h.negligible sd r (b.trans
    (.of_ev_eq (w.mono fun g => congrArg norm (g.mean_slate coeffs).eq)))

variable [SecondCountableTopology A] [SFinite (volume (α := A))]

lemma single (h : Tote K d) (sd : Std YY d)
    (w : ∀ z : Hy X, Ev (z 0 ∈ ahead t) → Ev (Wound 0 K f z))
    (r : ∀ k : Hy A, Ev (k ∈ K) → Single t (f k)) :
    Single t (mix K f) :=
  fun x q _ fq gt sig =>
    let ⟨k,m,b⟩ := h.patch_peak sd w x q
    r k m x fq gt (sig.trans b)

lemma flare (h : Tote K d) (sd : Std YY d) {a : Hy ℝ}
    (w : ∀ z : Hy X, Ev (z 0 ∈ ahead t) →
      ∀ m : Hy ℕ, Std YY m → Ev (Wound m K f z))
    (r : ∀ k : Hy A, Ev (k ∈ K) → Flare t a (f k)) :
    Flare t (a+d) (mix K f) where
  supp := by
    have s : Ev (∀ k ∈ K, Confined (f k)) := ev_forall.mpr fun k =>
      ev_imp.mpr fun m => (r k m).supp
    filter_upwards [h.compact,s] with _ c s z hz
    exact (setIntegral_congr_fun c.measurableSet
      (show EqOn (fun k => f k z) (fun _ => 0) K from fun k m => s k m z hz)).trans
      (integral_zero _ _)
  cost z hz := h.typed (w z hz) (fun k m => (r k m).cost z hz)
  residual z hz := h.residual sd (w z hz _ (.const _)) (fun k m => (r k m).residual z hz)
  single := h.single sd (fun z hz => w z hz _ (.const _)) (fun k m => (r k m).single)

end Tote

lemma Trip.tote (h : Trip s t) : Tote (Icc s t) 0 where
  compact := .of_forall (by intro; exact isCompact_Icc)
  ne := h.le.mono nonempty_Icc.mpr
  bound := by
    have v : Ev (volume.real (Icc s t) = t-s) :=
      h.le.mono fun e => by simp [measureReal_def,e]
    simp only [Real.rpow_zero]
    exact .add (Budget.Bound.trans (.of_ev_eq v)
      ((prism.engine.valid.short h.slot).mono level_le_sub)) .rfl

section
omit [Scale] [Fact Scale.Ok] [Kit]

lemma integral_star {A : Type} [MeasurableSpace A] (μ : Measure A) (f : A → U) :
    ∫ k, star (f k) ∂μ = star (∫ k, f k ∂μ) :=
  (starL' ℝ).integral_comp_comm _

namespace Wound

variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  {K : Set A} {f g : A → CFld} {n : ℕ} {z : X}

lemma pair (h : Wound n K f z) (j : Wound n K g z) :
    Wound n K (f + star g) z :=
  ⟨h.compact,fun k m => (h.cd k m).add
    ((starL' ℝ).contDiff.contDiffAt.comp _ (j.cd k m))⟩

lemma mix_pair [MeasureSpace A] [OpensMeasurableSpace A]
    [IsFiniteMeasureOnCompacts (volume (α := A))]
    (h : Wound n K f z) (j : Wound n K g z) :
    mix K (f + star g) =ᶠ[𝓝 z] mix K f + star (mix K g) := by
  filter_upwards [h.near,j.near] with _ h j
  simp only [mix,Pi.add_apply,Pi.star_apply]
  rw [← integral_star]
  exact integral_add h.mean.integrable
    ((starL' ℝ).toContinuousLinearMap.integrable_comp j.mean.integrable)

end Wound
end

/-- Frozen integral of one sign's impulses. -/
def spool (s t : ℝ) := mix (M := U) (Icc s t)

omit [Scale] [Fact Scale.Ok] [Kit] in
lemma spool_self (s : ℝ) (f : ℝ → CFld) : spool s s f = 0 := by
  funext z
  simp [spool,mix]

structure Stream (s t : Hy ℝ) (f : Hy (ℝ → CFld)) : Prop where
  confined : Ev (∀ r, Confined (f r))
  wound {n : Hy ℕ} (sn : Std YY n) (x : Hy Y) :
    Ev (Wound n (Icc s t) f (tx t x))
  gleam : Gleam t (spool s t f)

variable {f g : Hy (ℝ → CFld)}

lemma Trip.stream (h : Trip s t) {d : Hy ℝ} (sd : Std YY d)
    (cf : Ev (∀ r, Confined (f r)))
    (w : ∀ z : Hy X, Ev (z 0 ∈ ahead t) →
      ∀ n : Hy ℕ, Std YY n → Ev (Wound n (Icc s t) f z))
    (r : ∀ k : Hy ℝ, Ev (k ∈ Icc s t) → Flare t d (f k)) :
    Stream s t f :=
  ⟨cf,fun sn _ => w _ (ahead_left t) _ sn,
    (h.tote.flare (.const _) w r).gleam (sd.map (· + 0)) h.stop⟩

structure Torrent (s t : Hy ℝ) (f g : Hy (ℝ → CFld)) (v : Hy VecFld) : Prop where
  trip : Trip s t
  front : Stream s t f
  back : Stream s t g
  zero (x : Hy Y) : Ev (∀ᶠ y in 𝓝 (tx t x), (f + star g) (y 0) y = 0)
  jump : Low floorRate (velocity ((f + star g) t) t - v)

omit [Scale] [Fact Scale.Ok] [Kit] in
lemma ev_ext {A B : Type} [Nonempty A] {p q : Hy (A → B)}
    (h : ∀ x : Hy A, Ev (p x = q x)) : Ev (p = q) := by
  simp only [funext_iff]
  exact ev_forall.mpr h

namespace Torrent

variable {v : Hy VecFld} (h : Torrent s t f g v)
include h

lemma echo : Echo coeffs t (spool s t f + star (spool s t g)) :=
  (h.front.gleam.echo t (ahead_left _)).add (h.back.gleam.echo t (ahead_left _)).star

lemma wound {n : Hy ℕ} (sn : Std YY n) (x : Hy Y) :
    Ev (Wound n (Icc s t) (f + star g) (tx t x)) :=
  filter_all _ => (¡(h.front.wound sn x)).pair ¡(h.back.wound sn x)

lemma joint (x : Hy Y) :
    Ev (spool s t (f + star g) =ᶠ[𝓝 (tx t x)] spool s t f + star (spool s t g)) :=
  filter_all _ =>
    (¡(h.front.wound (.const 0) x)).mix_pair ¡(h.back.wound (.const 0) x)

lemma lit : Lit t (run s (f + star g)) where
  supp := by
    filter_upwards [h.front.confined,h.back.confined] with _ a b z hz
    have e r : (f + star g) r z = 0 := by simp [a r z hz,b r z hz]
    simp only [run,e,intervalIntegral.integral_zero]
  cd sn := ev_forall.mpr fun x => by
    filter_upwards [h.wound sn x,h.trip.le] with _ w le
    apply Wound.running
    simpa [uIcc_of_le le] using w

lemma freeze_one (x : Hy Y) :
    Ev (j1 (run s (f + star g)) (tx t x) =
      j1 (spool s t f + star (spool s t g)) (tx t x)) :=
  filter_all _ => ((¡(h.wound (.const 1) x)).run_one ¡h.trip.le
    (¡(h.zero x)).self_of_nhds).trans (j1_congr ¡(h.joint x))

lemma freeze :
    Dim t (run s (f + star g) - (spool s t f + star (spool s t g))) := by
  refine ⟨h.lit.sub h.echo.lit, Low.zero.congr ?_, Low.zero.congr ?_⟩
  · refine ev_ext fun x => ?_
    exact (h.freeze_one x).mono fun e => (sub_eq_zero.mpr (congrArg Prod.fst e)).symm
  · refine ev_ext fun x => ?_
    filter_upwards [h.freeze_one x,h.lit.vel_sub h.echo.lit] with _ e g
    rw [g]
    exact (sub_eq_zero.mpr (congrFun (congrArg Prod.snd e) 0)).symm

lemma residual :
    Low floorRate (sliceAt (slate coeffs (run s (f + star g))) t - v) := by
  obtain ⟨G,_,good⟩ := prism.glass.compact
  refine (h.echo.low.add h.jump).congr (ev_ext fun x => ?_)
  filter_upwards [good,h.trip.stop.mem,h.trip.le,h.wound (.const 2) x,h.zero x,h.joint x]
    with _ a m le w e j
  simp only [Pi.add_apply,Pi.sub_apply,sliceAt]
  rw [← slate_congr _ j,w.slate_run le e (a.2.1 _ (a.2.2 (tx t x) m)).2, add_sub_assoc]
  rfl

end Torrent

omit [Kit] [Fact Scale.Ok] in
lemma Dim.congr {v : Hy CFld} (hu : Dim t u) (e : Ev (u = v)) :
    Dim t v where
  lit := {
    supp := by
      filter_upwards [hu.lit.supp,e] with _ a e
      rwa [← e]
    cd := fun sm => by
      filter_upwards [hu.lit.cd sm,e] with _ a e
      rwa [← e]
  }
  low := hu.low.congr (e.mono fun e => congrArg (sliceAt · t) e)
  vel := hu.vel.congr (e.mono fun e => congrArg (velocity · t) e)

lemma Torrent.closed {v : Hy VecFld} (h : Torrent s s f g v) :
    Dim s (run s (f + star g)) :=
  h.freeze.congr (.of_forall (by intro; rw [spool_self,spool_self,star_zero,add_zero,sub_zero]))

lemma Trip.duhamel [Gate.StressAPI] (h : Trip s t)
    (hu : ∀ r : Hy ℝ, Ev (r ∈ Icc s t) → Lit r u)
    (src : ∀ r : Hy ℝ, Ev (r ∈ Icc s t) →
      Torrent s r f g (sliceAt (slate coeffs u) r))
    {v : Hy CFld} (hom : ∀ r : Hy ℝ, Ev (r ∈ Icc s t) → Echo coeffs r v)
    (hs : Dim s (u-v)) :
    Dim t (u - (v + (spool s t f + star (spool s t g)))) := by
  have d : Dim t ((u-v) - run s (f + star g)) := by
    refine h.short_dim ?_ (hs.sub (src s (h.le.mono left_mem_Icc.mpr)).closed)
    intro r m
    have w := src r m
    have u₁ := hu r m
    have v₁ := hom r m
    refine ⟨(u₁.sub v₁.lit).sub w.lit, (w.residual.neg.sub v₁.low).congr ?_⟩
    filter_upwards [u₁.slate_sub v₁.lit coeffs,(u₁.sub v₁.lit).slate_sub w.lit coeffs]
      with _ e₁ e₂
    rw [e₂,e₁]
    abel
  exact (d.add (src t (h.le.mono right_mem_Icc.mpr)).freeze).congr
    (.of_forall (by intro; abel))

end

/-!
# Short waves by Fourier synthesis

We write a short wave as an integral of packets (`flit`). This has the
advantage of manifestly exact data identities for the combined impulse
displacement. We also prove agreement with the compact spatial kernel and a
formula testing seam errors on the Fourier side.
-/

open WJ SpK
open Micro (ft cis)
open scoped Real

def pack (F : Sym) (i : Bool) (s : ℝ) (k : Y) (v : U) : CFld :=
  fun z => F.χ (sp z) • raylet F i s k v z

def lip (F : Sym) (f : VecFld) : VecFld := fun x => F.χ x • f x

def normal : ℝ := ((2 * π)^3)⁻¹

def seed (F : Sym) (f : VecFld) (k : Y) : U :=
  normal • ft (lip F f) k

def mote (F : Sym) (i : Bool) (s : ℝ) (f : VecFld) (k : Y) : CFld :=
  pack F i s k (seed F f k)

/-- The spacetime wave emitted at time `s`. -/
def flit (F : Sym) (i : Bool) (s : ℝ) (f : VecFld) : CFld :=
  fun z => ∫ k, mote F i s f k z

def field (F : Sym) := insert (0 : Y) F.spectrum

structure Cut (F : Sym) : Prop where
  inner (x : Y) : ‖x‖ ≤ 0.28 → F.χ x = 1
  outer (x : Y) : 0.35 < ‖x‖ → F.χ x = 0

section

variable (F : Sym) (i : Bool) (s : ℝ) (f : VecFld)

lemma seed_star (k : Y) : seed F (star f) k = star (seed F f (-k)) := by
  have e : lip F (star f) = star (lip F f) := by
    funext x; simp [lip,star_smul]
  rw [seed,e,ft_star,seed,star_smul,star_trivial normal]

lemma pack_smul (k : Y) (r : ℝ) (v : U) :
    pack F i s k (r • v) = r • pack F i s k v := by
  funext z
  simp only [pack,raylet,Pi.smul_apply,Matrix.mulVec_smul]
  rw [smul_comm _ r,smul_comm _ r]

lemma pack_off {k : Y} (h : k ∉ F.spectrum) (v : U) :
    pack F i s k v = 0 := by
  funext z
  simp [pack,raylet,F.amp_zero _ _ _ _ h]

lemma mote_off {k : Y} (h : k ∉ field F) :
    mote F i s f k = 0 :=
  pack_off _ _ _ (fun e => h (mem_insert_of_mem _ e)) _

lemma flit_mix :
    flit F i s f = mix (field F) (mote F i s f) := by
  funext z
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro k h; rw [mote_off _ _ _ _ h]; rfl)).symm

lemma flit_zero : flit F i s 0 = 0 := by
  funext z
  simp [flit,mote,seed,Micro.ft,lip,pack,raylet]

end

section
variable {F : Sym} {s t : ℝ} {f : VecFld}

namespace Cut
variable (d : Cut F)
include d

lemma pack_eq {z : X} (h : ‖sp z‖ < 0.28)
    (i : Bool) (s : ℝ) (k : Y) (v : U) :
    pack F i s k v =ᶠ[𝓝 z] raylet F i s k v :=
  (continuous_sp.norm.continuousAt.eventually (gt_mem_nhds h)).mono
    fun _ a => by rw [pack,d.inner _ a.le,one_smul]

lemma pack_confined (i : Bool) (s : ℝ) (k : Y) (v : U) :
    Confined (pack F i s k v) := fun z h => by rw [pack,d.outer _ h,zero_smul]

lemma flit_confined (i : Bool) (s : ℝ) (f : VecFld) :
    Confined (flit F i s f) := by
  intro z h
  simp only [flit,mote,d.pack_confined _ _ _ _ z h,integral_zero]

lemma flit_null
    (null : ∀ x, ‖x‖ ≤ 0.35 → ∀ k v, double F s k v (tx s x) = 0)
    (f : VecFld) (x : Y) :
    (flit F true s f + star (flit F true s (star f))) (tx s x) = 0 := by
  simp only [Pi.add_apply,Pi.star_apply,flit]
  rw [← integral_star,← integral_neg_eq_self (fun k => star _)]
  have a (k : Y) :
      star (mote F true s (star f) (-k) (tx s x)) = -mote F true s f k (tx s x) := by
    rw [mote,seed_star,neg_neg,mote,pack,pack,star_smul,star_trivial,sp_tx]
    rcases le_or_gt ‖x‖ 0.35 with h|h
    · have e := null x h k (seed F f k)
      rw [double,Pi.add_apply,Pi.star_apply] at e
      rw [eq_neg_of_add_eq_zero_right e,smul_neg]
    · rw [d.outer _ h,zero_smul,zero_smul,neg_zero]
  simp only [a,integral_neg,add_neg_cancel]

end Cut

structure Solid (n : ℕ) (F : Sym) (s t : ℝ) : Prop where
  cut : Cut F
  reg : F.Regular n 1 s t

namespace Solid

variable {n : ℕ} (d : Solid n F s t)
include d

lemma compact : IsCompact (field F) := d.reg.compact.insert _

lemma lip_cont (cf : Continuous f) : Continuous (lip F f) :=
  d.reg.χ.continuous.smul cf

lemma lip_support (f : VecFld) : HasCompactSupport (lip F f) :=
  compact_zero compact_disk (fun x h => by rw [lip,d.reg.aperture h,zero_smul])

lemma seed_cd (cf : Continuous f) : ContDiff ℝ n (seed F f) :=
  (contDiff_const (c := normal)).smul ((Micro.contDiff_ft (d.lip_cont cf) (d.lip_support f)).of_le
    (WithTop.coe_le_coe.mpr le_top))

private lemma pack_pic (i : Bool) (r : ℝ) (k : Y) (v : U) (z : X) :
    pack F i r k v z =
      normal⁻¹ • (F.pic 1 i r (z 0) (sp z) 0 k *ᵥ v) := by
  simp only [Sym.pic_wave,d.cut.inner 0 (by norm_num),Sym.wave,
    zero_dotProduct,mul_one,sub_zero,Pi.one_apply,one_smul,Matrix.smul_mulVec]
  rw [smul_smul,div_eq_mul_inv,mul_comm (F.χ _),← mul_assoc,normal,
    inv_mul_cancel₀ (by positivity),one_mul]
  rfl

lemma pack_cd {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {y : A}
    {r : A → ℝ} {z : A → X} {k : A → Y} {v : A → U}
    (hr : r y = s) (hz : z y 0 = t)
    (cr : ContDiffAt ℝ n r y) (cz : ContDiffAt ℝ n z y)
    (ck : ContDiffAt ℝ n k y) (cv : ContDiffAt ℝ n v y) (i : Bool) :
    ContDiffAt ℝ n (fun q => pack F i (r q) (k q) (v q) (z q)) y := by
  subst s t
  simp only [d.pack_pic]
  refine (contDiffAt_const (c := normal⁻¹)).smul (cdAt_mulVec ?_ cv)
  exact (d.reg.pic i (sp (z y)) 0 (k y)).comp
    (f := fun q => ((r q,z q 0,sp (z q),0),k q)) y
    ((cr.prodMk (((contDiffAt_apply ..).comp _ cz).prodMk
      ((contDiff_sp.contDiffAt.comp _ cz).prodMk contDiffAt_const))).prodMk ck)

lemma pack_at (i : Bool) (k : Y) (v : U) {z : X} (hz : z 0 = t) :
    ContDiffAt ℝ n (pack F i s k v) z :=
  d.pack_cd (z := fun z => z) rfl hz contDiffAt_const contDiffAt_id
    contDiffAt_const contDiffAt_const i

lemma mote_cd (cf : Continuous f) (i : Bool) (k : Y) {z : X} (hz : z 0 = t) :
    ContDiffAt ℝ n (fun w : X × Y => mote F i s f w.2 w.1) (z,k) :=
  d.pack_cd (z := Prod.fst) rfl hz contDiffAt_const contDiffAt_fst contDiffAt_snd
    ((d.seed_cd cf).contDiffAt.comp _ contDiffAt_snd) i

lemma wound (cf : Continuous f) (i : Bool) {z : X} (hz : z 0 = t) :
    Wound n (field F) (mote F i s f) z :=
  ⟨d.compact,fun k _ => d.mote_cd cf i k hz⟩

private lemma seed_joint {f : ℝ → VecFld}
    (cf : ∀ y, ContDiffAt ℝ n (fun w : ℝ × Y => f w.1 w.2) (s,y)) (k : Y) :
    ContDiffAt ℝ n (fun p : ℝ × Y => seed F (f p.1) p.2) (s,k) := by
  have eq (p : ℝ × Y) :
      ft (lip F (f p.1)) p.2 = ∫ y in disk, cis (-(p.2 ⬝ᵥ y)) • F.χ y • f p.1 y :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (by
      intro y e; rw [lip,d.reg.aperture e,zero_smul,smul_zero])).symm
  simp only [seed,eq]
  refine (contDiffAt_const (c := normal)).smul
    (contDiffAt_setIntegral_compact compact_disk (fun y _ => ?_) (by simp))
  have b := (d.reg.χ.contDiffAt.comp ((s,k),y) contDiffAt_snd).smul
    ((cf y).comp (f := fun v => (v.1.1,v.2)) ((s,k),y)
      (contDiffAt_fst.fst.prodMk contDiffAt_snd))
  have a : ContDiffAt ℝ n (fun v : (ℝ × Y) × Y => -(v.1.2 ⬝ᵥ v.2)) ((s,k),y) := by
    unfold dotProduct; fun_prop
  exact (Micro.contDiff_cis.contDiffAt.comp _ a).smul b

lemma joint {f : ℝ → VecFld}
    (cf : ∀ y, ContDiffAt ℝ n (fun w : ℝ × Y => f w.1 w.2) (s,y)) (i : Bool)
    {z : X} (hz : z 0 = t) :
    ContDiffAt ℝ n (fun w : X × ℝ => flit F i w.2 (f w.2) w.1) (z,s) := by
  simp only [flit_mix,mix]
  refine contDiffAt_setIntegral_compact d.compact (fun k _ => ?_) (by simp)
  exact d.pack_cd (z := fun w => w.1.1) rfl hz contDiffAt_fst.snd
    contDiffAt_fst.fst contDiffAt_snd
    ((d.seed_joint cf k).comp (f := fun v => (v.1.2,v.2)) ((z,s),k)
      (contDiffAt_fst.snd.prodMk contDiffAt_snd)) i

private lemma mote_int (cf : Continuous f) (i : Bool) {z : X} (hz : z 0 = t) :
    Integrable (fun k => mote F i s f k z) :=
  Continuous.integrable_of_hasCompactSupport (continuous_iff_continuousAt.mpr fun k =>
    (d.mote_cd cf i k hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id))
    (compact_zero d.compact (by intro k hk; rw [mote_off _ _ _ _ hk]; rfl))

private lemma pic_int (cf : Continuous f) (i : Bool) (x : Y) :
    Integrable (fun p : Y × Y => F.pic 1 i s t x p.1 p.2 *ᵥ f p.1) := by
  have c : Continuous (fun p : Y × Y => F.pic 1 i s t x p.1 p.2) :=
    continuous_iff_continuousAt.mpr fun p =>
      (d.reg.pic i x p.1 p.2).continuousAt.comp (x := p)
        (f := fun p : Y × Y => ((s,t,x,p.1),p.2)) (by fun_prop)
  refine (c.matrix_mulVec (cf.comp continuous_fst)).integrable_of_hasCompactSupport
    (compact_zero (compact_disk.prod d.reg.compact) ?_)
  intro p h
  have e : F.pic 1 i s t x p.1 p.2 = 0 :=
    by_contra fun a => h (d.reg.toEnvelope.bounds_pic a).2
  rw [e,Matrix.zero_mulVec]

private lemma mote_pic (cf : Continuous f) (i : Bool) (x k : Y) :
    intV (fun y => F.pic 1 i s t x y k *ᵥ f y) = mote F i s f k (tx t x) := by
  have c : Integrable (lip F f) := (d.lip_cont cf).integrable_of_hasCompactSupport (d.lip_support _)
  rw [mote,seed,Micro.ft, ← intV_eq (Micro.integrable_ft_integrand c k),
    ← intV_smul_real,pack,raylet,mulVec_intV,← intV_smul,← intV_smul_real]
  congr 1
  funext y
  simp only [Sym.pic_wave,Sym.wave,Pi.one_apply,one_smul,Matrix.smul_mulVec,lip,
    Matrix.mulVec_smul,sp_tx]
  rw [dotProduct_comm y k,sub_eq_add_neg,Micro.cis_add,mul_smul]
  rw [div_eq_mul_inv,mul_smul,mul_smul]
  rw [smul_comm (F.χ y) _,smul_comm (F.χ y) _,smul_comm (F.χ y) _]

  rw [smul_comm ((2*π)^3)⁻¹ _]
  rfl

lemma flit_send (cf : Continuous f) (i : Bool) :
    sliceAt (flit F i s f) t = (F.kernel 1 i s t).send f := by
  funext x
  simp only [sliceAt, flit, send_apply, Sym.kernel_pic, intV_mulVec]
  rw [intV_swap (d.pic_int cf i x)]
  simp only [d.mote_pic cf]
  exact (intV_eq (d.mote_int cf i rfl)).symm

end Solid

/-! ## Seam readings -/

abbrev Reply := Y → U → VecFld

def disp (F : Sym) (s : ℝ) : Reply :=
  fun k v => sliceAt (pack F false s k v) s

def dr (F : Sym) (s : ℝ) : Reply :=
  fun k v => velocity (pack F true s k v) s

def jump (F : Sym) (s : ℝ) : Reply :=
  fun k v => dr F s k v + star (dr F s (-k) (star v))

def code (c : Coeff) (F : Sym) (s : ℝ) : Reply :=
  fun k v => sliceAt (readout c (pack F true s k v)) s

def strike (F : Sym) (s : ℝ) (f : VecFld) :=
  velocity (flit F true s f) s + star (velocity (flit F true s (star f)) s)

def ink : ContDiffBump (0 : Y) := ⟨0.24,0.25,by norm_num,by norm_num⟩

def inked (g : VecFld) : VecFld := fun x => ink x • g x

lemma ink_one {x : Y} (h : ‖x‖ ≤ 0.24) : ink x = 1 :=
  ink.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact h)

lemma ink_zero {x : Y} (h : 0.25 ≤ ‖x‖) : ink x = 0 :=
  ink.zero_of_le_dist (by rw [dist_zero_right]; exact h)

def plane (k : Y) (v : U) : VecFld := fun x => cis (x ⬝ᵥ k) • v

def wash (B : Reply) (k : Y) (v : U) := inked (B k v - plane k v)

def dose (F : Sym) (f : VecFld) (k : Y) :=
  ‖ft (lip F f) k‖⁻¹ • seed F f k

structure Weft (F : Sym) (f h : VecFld) (B : Reply) : Prop where
  hom (k : Y) (r : ℝ) (v : U) (x : Y) : B k (r • v) x = r • B k v x
  joint : Continuous (fun p : Y × Y => B p.2 (seed F f p.2) p.1)
  box : ∃ K : Set Y, IsCompact K ∧ ∀ k ∉ K, ∀ v x, B k v x = 0
  eq (x : Y) : h x = ∫ k, B k (seed F f k) x

lemma dose_unit (F : Sym) (f : VecFld) (k : Y) :
    ‖dose F f k‖ ≤ |normal| := by
  rw [dose,seed,norm_smul,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
    Real.norm_eq_abs,mul_comm |normal|,← mul_assoc]
  exact mul_le_of_le_one_left (abs_nonneg _) inv_mul_le_one

namespace Weft

variable {h : VecFld} {B : Reply} (w : Weft F f h B)
include w

lemma scale (k : Y) :
    wash B k (seed F f k) = ‖ft (lip F f) k‖ • wash B k (dose F f k) := by
  have e : seed F f k = ‖ft (lip F f) k‖ • dose F f k := by
    by_cases q : ft (lip F f) k = 0
    · simp [seed,q]
    · rw [dose,smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr q),one_smul]
  rw [e]
  funext x
  simp only [wash,inked,Pi.sub_apply,w.hom,Pi.smul_apply,plane]
  rw [smul_comm (cis ..),← smul_sub,smul_comm (ink x)]

lemma integrable (x : Y) : Integrable (fun k => B k (seed F f k) x) := by
  obtain ⟨_,c,b⟩ := w.box
  exact Continuous.integrable_of_hasCompactSupport
    (w.joint.comp (continuous_const.prodMk continuous_id)) (compact_zero c (fun k hk =>
      b k hk _ x))

omit w in
private lemma cis_integrable {A : Type} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {μ : Measure A} {g : A → U} {p : A → ℝ}
    (cp : Continuous p) (ig : Integrable g μ) : Integrable (fun x => cis (p x) • g x) μ :=
  ig.mono ((Micro.continuous_cis.comp cp).aestronglyMeasurable.smul ig.1)
    (.of_forall fun _ => by rw [norm_smul,Micro.norm_cis,one_mul])

private lemma density (ig : Integrable (seed F f)) :
    Integrable (fun p : Y × Y => wash B p.2 (seed F f p.2) p.1) := by
  simp only [wash,inked,Pi.sub_apply,plane,smul_sub,smul_comm _ (cis _)]
  have ci : Continuous (ink : Y → ℝ) := ink.continuous
  have ii : Integrable (ink : Y → ℝ) :=
    ci.integrable_of_hasCompactSupport ink.hasCompactSupport
  refine Integrable.sub ?_ (cis_integrable (by fun_prop) (ii.smul_prod ig))
  obtain ⟨K,c,b⟩ := w.box
  refine ((ci.comp continuous_fst).smul w.joint).integrable_of_hasCompactSupport
    (compact_zero (ink.hasCompactSupport.isCompact.prod c) ?_)
  rintro ⟨x,k⟩ e
  change ink x • B k (seed F f k) x = 0
  by_cases a : k ∈ K
  · have z : ink x = 0 := image_eq_zero_of_notMem_tsupport (fun m => e ⟨m,a⟩)
    rw [z,zero_smul]
  · rw [b k a,smul_zero]

lemma wash_eq (cd : ContDiff ℝ 4 (lip F f)) (cp : HasCompactSupport (lip F f)) (q : Y) :
    ft (inked (h - lip F f)) q = ∫ k, ft (wash B k (seed F f k)) q := by
  have c : ContDiff ℝ (4 : ℕ) (lip F f) := by simpa using cd
  have ig : Integrable (seed F f) :=
    (Micro.integrable_ft c cp (by simp)).smul normal
  have a (x : Y) :
      inked (h - lip F f) x = ∫ k, wash B k (seed F f k) x := by
    simp only [wash,inked,Pi.sub_apply,plane]
    rw [integral_smul, integral_sub (w.integrable x) (cis_integrable (by fun_prop) ig),
      ← w.eq]
    have e := congrFun (Micro.ift_ft_of_compact c cp (by simp)) x
    simp only [seed,smul_comm _ normal,integral_smul]
    rw [← e]
    simp only [Micro.ift,Fintype.card_fin,normal,dotProduct_comm x]
  simp only [Micro.ft,a,← integral_smul]
  exact integral_integral_swap (cis_integrable (by fun_prop) (w.density ig))

end Weft

namespace Solid

variable (d : Solid 1 F s s)
include d

private lemma joint_j1 (cf : Continuous f) (i : Bool) :
    Continuous (fun p : Y × Y => j1 (mote F i s f p.2) (tx s p.1)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have c := d.mote_cd cf i p.2 (z := tx s p.1) rfl
  have g : ContDiffAt ℝ 0 (fun w : X × Y => fderiv ℝ (mote F i s f w.2) w.1)
      (tx s p.1,p.2) := by
    refine ContDiffAt.fderiv (𝕜 := ℝ) (f := fun w : X × Y => mote F i s f w.2) ?_ contDiffAt_fst
      (show (0 : ℕ∞ω) + 1 ≤ (1 : ℕ) by simp)
    exact c.comp (f := fun w : (X × Y) × X => (w.2,w.1.2)) ((tx s p.1,p.2),tx s p.1)
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have h : ContinuousAt (fun w : X × Y => j1 (mote F i s f w.2) w.1) (tx s p.1,p.2) :=
    c.continuousAt.prodMk (continuousAt_pi.mpr fun j =>
      g.continuousAt.clm_apply continuousAt_const)
  exact h.comp (x := p) (f := fun p : Y × Y => (tx s p.1,p.2))
    (((txCLE 3).continuous.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_fst)).prodMk continuousAt_snd)

omit d in
private lemma hom_j1 (i : Bool) (k : Y) (r : ℝ) (v : U) (z : X) :
    j1 (pack F i s k (r • v)) z = r • j1 (pack F i s k v) z := by
  rw [pack_smul]
  exact Prod.ext rfl (funext fun _ => pd_const_smul r)

private lemma probe_weft (cf : Continuous f) (i : Bool)
    (L : Y → Jet1 U →L[ℝ] U) (c : Continuous L) :
    Weft F f (fun x => L x (j1 (flit F i s f) (tx s x)))
      (fun k v x => L x (j1 (pack F i s k v) (tx s x))) := by
  have b (k : Y) (h : k ∉ field F) (v : U) (x : Y) :
      L x (j1 (pack F i s k v) (tx s x)) = 0 := by
    have off : k ∉ F.spectrum := fun e => h (mem_insert_of_mem _ e)
    rw [pack_off _ _ _ off]
    have a : j1 (0 : CFld) (tx s x) = 0 := Prod.ext rfl (funext fun _ => pd_zero)
    rw [a,map_zero]
  exact {
    hom := by intro k r v x; rw [hom_j1,map_smul]
    joint := (c.comp continuous_fst).clm_apply (d.joint_j1 cf i)
    box := ⟨_,d.compact,b⟩
    eq := by
      intro x
      rw [flit_mix]
      exact (((d.wound cf i (z := tx s x) rfl).mean_one le_rfl).map (L x)).eq.trans
        (setIntegral_eq_integral_of_forall_compl_eq_zero (fun k h => b k h _ _))
  }

lemma disp_weft (cf : Continuous f) :
    Weft F f (sliceAt (flit F false s f) s) (disp F s) :=
  d.probe_weft cf false (fun _ => ContinuousLinearMap.fst ..) continuous_const

lemma code_weft (cf : Continuous f) (c : Coeff) (g : Continuous (fun x => c (tx s x))) :
    Weft F f (sliceAt (readout c (flit F true s f)) s) (code c F s) :=
  d.probe_weft cf true (fun x => scan (c (tx s x))) (scan.continuous.comp g)

private lemma dr_weft (cf : Continuous f) :
    Weft F f (velocity (flit F true s f) s) (dr F s) :=
  d.probe_weft cf true
    (fun _ => (ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ..))
    continuous_const

lemma jump_weft (cf : Continuous f) :
    Weft F f (strike F s f) (jump F s) := by
  have p := d.dr_weft cf
  have m := d.dr_weft (f := star f) ((starL' ℝ).continuous.comp cf)
  have e (k : Y) : star (seed F f k) = seed F (star f) (-k) := by
    rw [seed_star,neg_neg]
  constructor
  · intro k r v x
    simp [jump,p.hom,star_smul,smul_add]
  · simp only [jump,Pi.star_apply,Pi.add_apply,e]
    exact p.joint.add
      (m.joint.comp (continuous_fst.prodMk continuous_snd.neg)).star
  · obtain ⟨K,c,b⟩ := p.box
    refine ⟨_,c.union (c.image continuous_neg),fun k hk v x => ?_⟩
    have plus := b k (fun g => hk (.inl g))
    have minus := b (-k) (fun g => hk (.inr ⟨_,g,neg_neg k⟩))
    simp [jump,plus,minus]
  · intro x
    simp only [jump,strike,Pi.add_apply,Pi.star_apply,e]
    rw [integral_add (p.integrable x),integral_star,p.eq,m.eq,
      integral_neg_eq_self (fun k => dr F s k (seed F (star f) k) x)]
    exact (starL' ℝ).toContinuousLinearMap.integrable_comp (m.integrable x).comp_neg

end Solid

end

/-! ## Low-frequency tests for seam operators -/

variable [Scale] [Fact Scale.Ok]

lemma typed_cis {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {p : Hy ℝ} {x : Hy A} {g : Hy (A → ℝ)}
    (h : Typed p 0 (fun z => g z - g x) x) : Typed p 0 (fun z => cis (g z)) x := by
  have c : Typed 0 0 cis 0 := by
    intro n sn
    refine ⟨.of_forall Micro.contDiff_cis.contDiffAt, fun i e => ?_⟩
    simp only [mul_zero,sub_zero,Real.rpow_zero]
    exact sub.bound_one.mpr (((sn.of_le e).map (fun i => ‖iteratedFDeriv ℝ i cis 0‖)).subpow_ok
      hh⁻¹)
  have a : Typed p 0 (fun z => cis (g z - g x)) x :=
    Typed.comp (by simpa using c) h
  have b : Typed p 0 (fun _ => cis (g x)) x := .const (by simpa using
    (Budget.Bound.rfl (b := sub) (x := 1)))
  simpa only [← Micro.cis_add,sub_add_cancel,add_zero] using a.mul b

def cmul : ℂ →L[ℝ] U →L[ℝ] U := ContinuousLinearMap.lsmul ℝ ℂ

lemma low_plane {p : Hy ℝ} {k : Hy Y} (fq : Freq k p)
    {v : Hy U} (hv : Lim ‖v‖) : Low p (plane k v) := by
  refine ⟨_,.const (0 + 0),fun x => Typed.bilinear cmul (typed_cis ?_)
    (.const (by simpa using hv.mono level_le_sub))⟩
  have a : Typed p (-p) (fun _ => k) x := .const fq.bound
  have h : Typed p (p + -p) (fun y => (y-x) ⬝ᵥ k) x :=
    Typed.id_sub.bilinear dotProductB a
  simpa only [sub_dotProduct,add_neg_cancel] using h

lemma Low.printed {p : Hy ℝ} {f : Hy VecFld} (hf : Low p f) (hp : Ev (0 ≤ p)) :
    Low p (inked f) :=
  Low.smul ⟨0,.const _,fun _ => (typed_bump ink _).mono_p hp⟩ hf

omit [Scale] [Fact Scale.Ok] in
lemma tucked_ink (f : Hy VecFld) : Tucked (inked f) := by
  refine ⟨0,.of_forall (fun x h => ?_)⟩
  rw [sub_zero] at h
  change ink x • f x = _
  rw [ink_zero ((show (0.25 : ℝ) ≤ 1 by norm_num).trans h.le),zero_smul]

variable [Kit] {f h : Hy VecFld}

lemma cut : Ev (Cut plates) :=
  prism.cut.mono fun c => ⟨fun x => (c x).1,fun x => (c x).2⟩

lemma typed_lip {d : Hy ℝ} {x : Hy Y} (hf : Typed high d f x) :
    Typed high d (lip plates f) x :=
  (((prism.engine.χ_typed x).mono_p high_pos).smul hf).congr_cost (.of_forall (zero_add _))

lemma tucked_lip (f : Hy VecFld) : Tucked (lip plates f) := by
  refine ⟨0,?_⟩
  filter_upwards [cut] with _ c x hx
  rw [sub_zero] at hx
  rw [lip,c.outer _ (lt_trans (by norm_num) hx),zero_smul]

lemma Low.lipped (hf : Low high f) : Low high (lip plates f) :=
  let ⟨_,sd,g⟩ := hf
  ⟨_,sd,fun x => typed_lip (g x)⟩

namespace Firm

variable (hf : Firm f)
include hf

private lemma trim (u : Hy (Y → ℝ)) (g : Hy VecFld)
    (eu : Ev (∀ x, g x = u x • f x ∧ |u x| ≤ 1 ∧ (‖x‖ ≤ 0.24 → u x = 1)))
    (l : Low high g) : Low floorRate (f - g) := by
  refine (hf.low.sub l).negligible high_std (.of_forall floor_pos.le) ?_
  intro x
  simp only [Pi.sub_apply]
  by_cases a : Ev (‖x‖ ≤ 0.24)
  · have e : Ev (‖f x - g x‖ = 0) := by
      filter_upwards [eu,a] with _ e a
      rw [(e x).1,(e x).2.2 a,one_smul,sub_self,norm_zero]
    ugrow [e]
  · have b := hf.fade (Past.of_le (by norm_num) ((ev_not.mpr a).mono le_of_not_ge))
    vgrow [b,eu.mono (fun h => (h x).1),eu.mono (fun h => (h x).2.1)]

lemma ink_error : Low floorRate (f - inked f) :=
  hf.trim (fun x => ink x) _ (.of_forall (fun _ =>
    ⟨rfl,(abs_of_nonneg ink.nonneg).trans_le ink.le_one,ink_one⟩)) (hf.low.printed high_pos)

lemma lip_error : Low floorRate (f - lip plates f) :=
  hf.trim plates.χ _ (filter_all _ => fun x => ⟨rfl,(¡prism.engine.χ_bound) x,
    fun e => (¡cut).inner x (e.trans (by norm_num))⟩) hf.low.lipped

lemma residue (hh : Low floorRate h) :
    Low floorRate (inked (h - lip plates f) + lip plates f) := by
  have a := (hh.add hf.lip_error).printed (.of_forall floor_pos.le)
  refine ((a.add hf.ink_error).sub hf.lip_error).congr ?_
  apply Ev.of_forall
  intro
  funext x
  simp only [inked,Pi.add_apply,Pi.sub_apply,smul_sub,smul_add]
  abel

end Firm

lemma dose_lim (f : Hy VecFld) (k : Hy Y) : Lim ‖dose plates f k‖ :=
  Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (dose_unit ..)))
    (.const _)

structure Tame (B : Hy Reply) : Prop where
  moderate (k : Hy Y) {v : Hy U} (x : Hy Y) : Lim ‖v‖ → ‖B k v x‖ ≲[powb] 1
  low {k : Hy Y} {p : Hy ℝ} {v : Hy U} :
    Freq k p → Ev (p ≤ floorRate) → Lim ‖v‖ → Low floorRate (B k v)

def Accurate (B : Hy Reply) : Prop :=
  ∀ {k : Hy Y} {p : Hy ℝ} {v : Hy U} (x : Hy Y), Freq k p →
    Ev (floorRate < p ∧ p ≤ high) → Lim ‖v‖ → Ev (‖x‖ ≤ 0.26) →
    ‖B k v x - plane k v x‖ ≺[powb] 1

def ghost (B : Reply) (k : Y) (v : U) : VecFld := fun x =>
  cis (-(x ⬝ᵥ k)) • B k v x - v

/-- Symbol error gains and varies slowly. -/
def Blurred (B : Hy Reply) : Prop :=
  ∀ {k : Hy Y} {p : Hy ℝ} {v : Hy U} (x : Hy Y), Freq k p →
    Ev (floorRate < p ∧ p ≤ high) → Lim ‖v‖ → Ev (‖x‖ ≤ 0.26) →
    Typed tin (0.15 * b) (ghost B k v) x

variable {B : Hy Reply}

lemma weave_peak (w : Ev (Weft plates f h B)) (lf0 : Low high f) (q : Hy Y) :
    ∃ k : Hy Y, ‖ft (inked (h - lip plates f)) q‖ ≲[sub]
      max 1 ‖k-q‖ ^ 4 * (‖ft (lip plates f) k‖ * ‖ft (wash B k (dose plates f k)) q‖) := by
  obtain ⟨k,e⟩ := pop_weight (u := sub) (fun k => ft (wash B k (seed plates f k)) q) q
  refine ⟨k,Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_)
    (e.trans (.of_ev_eq ?_))⟩
  · filter_upwards [w,lf0.lipped.cd (.const 4),(tucked_lip f).compact] with _ w c p
    rw [w.wash_eq (by simpa using c) p]
    exact norm_integral_le_integral_norm _
  · filter_upwards [w] with _ w
    have ft_s (c : ℝ) (g : VecFld) : ft (c • g) q = c • ft g q := Micro.ft_real_smul ..
    rw [w.scale,ft_s,norm_smul,norm_norm]

omit [Kit] [Scale] [Fact Scale.Ok] in
lemma wash_ft (B : Reply) (k : Y) (v : U) (q : Y) :
    ft (wash B k v) q = ft (inked (ghost B k v)) (q-k) := by
  rw [← Micro.ft_cis_smul]
  congr 2
  funext x
  simp only [wash,inked,Pi.sub_apply,plane,ghost]
  rw [dotProduct_comm k x,smul_comm (cis ..) (ink _),smul_sub (cis ..),
    smul_smul (cis ..), ← Micro.cis_add,add_neg_cancel,Micro.cis_zero,one_smul]

lemma Blurred.gain (g : Blurred B) {k : Hy Y} {p : Hy ℝ} {v : Hy U}
    (fq : Freq k p) (hi : Ev (floorRate < p ∧ p ≤ high)) (hv : Lim ‖v‖) {q : Hy Y}
    (sig : 1 ≲[powb] ‖ft (wash B k v) q‖) :
    ‖k-q‖ ≲[sub] hh ^ (-tin) ∧ ‖ft (wash B k v) q‖ ≲[sub] hh ^ (0.15 * b) := by
  have a (x : Hy Y) : Typed tin (0.15 * b) (inked (ghost B k v)) x := by
    by_cases hx : Ev (‖x‖ ≤ 0.26)
    · exact (((typed_bump ink _).mono_p (.of_forall tin_pos.le)).smul
        (g x fq hi hv hx)).congr_cost (.of_forall (zero_add _))
    refine Typed.zero.congr ?_
    filter_upwards [ev_not.mpr hx] with _ e
    filter_upwards [continuous_norm.continuousAt.eventually
      (lt_mem_nhds (lt_of_not_ge e))] with y h
    rw [inked,ink_zero (le_trans (by norm_num) h.le),zero_smul]
  simp only [wash_ft] at sig ⊢
  obtain ⟨x,b⟩ := (tucked_ink (ghost B k v)).pop_ft (u := sub) (q-k)
  refine ⟨Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _)) ?_) (Low.ft_cap
    ⟨_,.const _,a⟩ (tucked_ink _) (.of_forall tin_pos.le) sig), b.trans (a x).val⟩
  exact .of_forall ((norm_sub_rev ..).trans_le (le_max_right ..))

omit [Scale] [Fact Scale.Ok] [Kit] in
lemma ink_bound (g : VecFld) (x : Y) : ‖inked g x‖ ≤ ‖g x‖ := by
  rw [inked,norm_smul,Real.norm_of_nonneg ink.nonneg]
  exact mul_le_of_le_one_left (norm_nonneg _) ink.le_one

lemma Accurate.quiet (g : Accurate B) {k : Hy Y} {p : Hy ℝ} {v : Hy U}
    (fq : Freq k p) (hi : Ev (floorRate < p ∧ p ≤ high)) (hv : Lim ‖v‖) (q : Hy Y) :
    ‖ft (wash B k v) q‖ ≺[powb] 1 := by
  obtain ⟨x,b⟩ := (tucked_ink (B k v - plane k v)).pop_ft (u := powb) q
  by_cases hx : Ev (‖x‖ ≤ 0.26)
  · exact fun e => g x fq hi hv hx ((e.trans b).trans (.of_le (.of_forall (norm_nonneg _))
      (.of_forall (ink_bound ..))))
  · have a : Ev (‖inked (B k v - plane k v) x‖ = 0) :=
      (ev_not.mpr hx).mono fun h => by
        rw [inked,ink_zero (le_trans (by norm_num) (lt_of_not_ge h).le),zero_smul,norm_zero]
    unfold wash
    ugrow [b,a]

omit [Kit] [Fact Scale.Ok] in
lemma Tame.response (g : Tame B) (k : Hy Y) {v : Hy U} (hv : Lim ‖v‖) (x : Hy Y) :
    ‖wash B k v x‖ ≲[powb] 1 := by
  refine Budget.Bound.trans (.of_le (.of_forall (norm_nonneg _))
    (.of_forall (ink_bound ..))) ?_
  simp only [Pi.sub_apply]
  vgrow [g.moderate k x hv, hv.mono level_le_powb,
    show Ev (‖plane k v x‖ = ‖v‖) from .of_forall
      (by intro; rw [plane,norm_smul,Micro.norm_cis,one_mul])]

private lemma Tame.trim (g : Tame B) (w : Ev (Weft plates f h B))
    (hf : Firm f) (price : Low high h)
    (test : Accurate B ∨ (Blurred B ∧ Low floorRate h)) :
    Low floorRate (inked h - f) := by
  have a : Low floorRate (inked (h - lip plates f)) := by
    refine seam_cut ((price.sub hf.low.lipped).printed high_pos)
      (tucked_ink _) hf.low.lipped (tucked_lip f) ?_
      (fun k => wash B k (dose plates f k)) (weave_peak w hf.low)
      (fun k => tucked_ink _) (fun k => g.response k (dose_lim ..)) ?_ ?_
    · refine ⟨0,?_⟩
      filter_upwards [cut] with _ c x hx
      rw [sub_zero] at hx
      rw [Pi.add_apply,inked,ink_zero ((lt_trans (by norm_num) hx).le),
        zero_smul,zero_add,lip,c.outer _ (lt_trans (by norm_num) hx),zero_smul]
    · exact fun k p fq le =>
        ((g.low fq le (dose_lim ..)).sub
          ((low_plane fq (dose_lim ..)).mono le)).printed (.of_forall floor_pos.le)
    · intro k q p fq hi sig
      rcases test with t|⟨t,lh⟩
      · exact (t.quiet fq hi (dose_lim ..) q sig).elim
      obtain ⟨near,gain⟩ := t.gain fq hi (dose_lim ..) sig
      exact ⟨near,gain,hf.residue lh⟩
  refine ((a.sub (hf.lip_error.printed (.of_forall floor_pos.le))).sub hf.ink_error).congr ?_
  apply Ev.of_forall
  intro
  funext x
  simp only [Pi.sub_apply,inked,smul_sub]
  abel

lemma Tame.correct (g : Tame B) (a : Accurate B) (w : Ev (Weft plates f h B))
    (hf : Firm f) (ht : Firm h) : Low floorRate (h-f) :=
  (ht.ink_error.add (g.trim w hf ht.low (.inl a))).congr
    (.of_forall (sub_add_sub_cancel ..))

lemma Tame.recover (g : Tame B) (a : Blurred B) (w : Ev (Weft plates f h B))
    (hf : Firm f) (l : Low floorRate h) : Low floorRate f :=
  ((l.printed (.of_forall floor_pos.le)).sub
    (g.trim w hf (l.mono floor_le) (.inr ⟨a,l⟩))).congr (.of_forall (sub_sub_cancel ..))

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Hinge
