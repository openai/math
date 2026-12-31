module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical.Restore
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.SystemDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Eikonal.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Redevelop
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.CurvatureFn
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Conormal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsTX
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinear
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorMatrixTopology
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Packing estimates and solution on a patch

In the far-strip patch proof, `Twins` provides a little language for
absolute and difference-jet bounds in two runs (reference and perturbed).
We include the estimate used for the frame rotation angle, then prepare
reference and gate frames with the requisite bounds. This will yield
`InputOK`. For `OutputOK`, we use the same paired estimates for system
states and extracted metrics, now with a conormal derivative.

The result `makePatch` feeds these to the physical propagation proof
(`Restore`); cf. CLK W2.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical

open scoped VacuumCollapse.Extensions.Matrix

set_option autoImplicit false
sb_fix_matrix

noncomputable section

section
open SmoothBranching.Extensions
open _root_.Set _root_.Filter
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
variable {α : Type} {k j : ℕ}

/-- A pointwise pair certificate. -/
structure Twin (k : ℕ) (x : V 4) (e : ℝ) (u v : V 4 → F) (C : ℝ) : Prop where
  cd : ContDiffAt ℝ k u x
  cd' : ContDiffAt ℝ k v x
  norm : jnorm k u x ≤ C
  diff : jnorm k (v-u) x ≤ C * e

namespace Twin

variable {x : V 4} {u v u' v' : V 4 → F} {e C C' : ℝ}

lemma mono (h : Twin k x e u v C) (he : 0 ≤ e) (hle : C ≤ C') : Twin k x e u v C' :=
  ⟨h.cd, h.cd', h.norm.trans hle, h.diff.trans (mul_le_mul_of_nonneg_right hle he)⟩

lemma refl (hc : ContDiffAt ℝ k u x) (hn : jnorm k u x ≤ C) (he : 0 ≤ e) :
    Twin k x e u u C := by
  refine ⟨hc, hc, hn, ?_⟩
  rw [sub_self, jnorm_zero_fun]
  exact mul_nonneg ((jnorm_nonneg ..).trans hn) he

lemma norm' (h : Twin k x e u v C) (he : e ≤ 1) : jnorm k v x ≤ C + C := by
  have h₁ := jnorm_add (f := v-u) (h.cd'.sub h.cd) h.cd
  rw [sub_add_cancel] at h₁
  exact h₁.trans (add_le_add (h.diff.trans
    (mul_le_of_le_one_right ((jnorm_nonneg ..).trans h.norm) he)) h.norm)

lemma dist_le (h : Twin k x e u v C) : dist (v x) (u x) ≤ C * e := by
  rw [dist_eq_norm]
  exact (norm_le_jnorm k (v-u) x).trans h.diff

lemma congr (h : Twin k x e u v C) (hu : u' =ᶠ[𝓝 x] u) (hv : v' =ᶠ[𝓝 x] v) :
    Twin k x e u' v' C :=
  ⟨h.cd.congr_of_eventuallyEq hu, h.cd'.congr_of_eventuallyEq hv,
    (jnorm_congr hu).trans_le h.norm, (jnorm_congr (hv.sub hu)).trans_le h.diff⟩

lemma of_le (h : Twin k x e u v C) (hj : j ≤ k) : Twin j x e u v C :=
  ⟨h.cd.of_le (by exact_mod_cast hj), h.cd'.of_le (by exact_mod_cast hj),
    (jnorm_mono hj).trans h.norm, (jnorm_mono hj).trans h.diff⟩

lemma pair {a b : V 4 → G} (h : Twin k x e u v C) (g : Twin k x e a b C) :
    Twin k x e (fun x => (u x, a x)) (fun x => (v x, b x)) C :=
  ⟨h.cd.prodMk g.cd, h.cd'.prodMk g.cd',
    (jnorm_prodMk h.cd g.cd).trans_le (max_le h.norm g.norm),
    (jnorm_prodMk (h.cd'.sub h.cd) (g.cd'.sub g.cd)).trans_le (max_le h.diff g.diff)⟩

lemma partial_deriv (h : Twin (k+1) x e u v C) (i) :
    Twin k x e (pd i u) (pd i v) C := by
  have hu : ContDiffAt ℝ (k+1) u x := by simpa using h.cd
  have hv : ContDiffAt ℝ (k+1) v x := by simpa using h.cd'
  refine ⟨hu.pd i le_rfl, hv.pd i le_rfl, (jnorm_pd hu i).trans h.norm, ?_⟩
  have he : pd i (v-u) =ᶠ[𝓝 x] pd i v - pd i u := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with y hu hv
    exact pd_sub (hv.differentiableAt (by simp)) (hu.differentiableAt (by simp))
  rw [← jnorm_congr he]
  exact (jnorm_pd (hv.sub hu) i).trans h.diff

end Twin

/-- The filter of small nonnegative errors (including zero). -/
def small (e : α → ℝ) : Filter α := comap e (𝓝[≥] 0)

lemma eventually_small {e : α → ℝ} {P : α → Prop} :
    (∀ᶠ i in small e, P i) ↔ ∃ δ > 0, ∀ ⦃i⦄, e i ∈ Icc 0 δ → P i :=
  (nhdsGE_basis_Icc.comap e).eventually_iff

lemma small_mem (e : α → ℝ) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ i in small e, e i ∈ Icc 0 δ :=
  eventually_small.mpr ⟨_, h, fun _ => id⟩

lemma small_nonneg (e : α → ℝ) : ∀ᶠ i in small e, 0 ≤ e i :=
  (small_mem e zero_lt_one).mono fun _ h => h.1

lemma small_self {e : α → ℝ} {P : α → Prop} (h : ∀ᶠ i in small e, P i)
    (i) (hi : e i = 0) : P i :=
  let ⟨_, hd, h⟩ := eventually_small.mp h
  h ⟨hi.ge, hi.le.trans hd.le⟩

/-- Uniform bounds, stable under smooth compositions. -/
def Twins (k : ℕ) (x : α → V 4) (e : α → ℝ) (u v : α → V 4 → F) : Prop :=
  ∀ᶠ C in atTop, ∀ᶠ i in small e, Twin k (x i) (e i) (u i) (v i) C

namespace Twins

variable {x : α → V 4} {e : α → ℝ} {u v : α → V 4 → F}

lemma of {C} (h : ∀ᶠ i in small e, Twin k (x i) (e i) (u i) (v i) C) :
    Twins k x e u v :=
  (eventually_ge_atTop C).mono fun _ hC =>
    (h.and (small_nonneg e)).mono fun _ hi => hi.1.mono hi.2 hC

lemma exists_pos (h : Twins k x e u v) :
    ∃ C > 0, ∀ᶠ i in small e, Twin k (x i) (e i) (u i) (v i) C :=
  ((eventually_gt_atTop 0).and h).exists

lemma of_le (h : Twins k x e u v) (hj : j ≤ k) : Twins j x e u v :=
  Eventually.mono h fun _ h => h.mono fun _ hi => hi.of_le hj

lemma congr (h : Twins k x e u v) {u' v' : α → V 4 → F}
    (hu : ∀ᶠ i in small e, u' i =ᶠ[𝓝 (x i)] u i)
    (hv : ∀ᶠ i in small e, v' i =ᶠ[𝓝 (x i)] v i) :
    Twins k x e u' v' := by
  unfold Twins at *
  filter_upwards [h] with C h
  filter_upwards [h, hu, hv] with i hi hu hv
  exact hi.congr hu hv

lemma pair {a b : α → V 4 → G} (h : Twins k x e u v) (g : Twins k x e a b) :
    Twins k x e (fun i z => (u i z, a i z)) (fun i z => (v i z, b i z)) := by
  unfold Twins at *
  filter_upwards [h, g] with C h g
  exact (h.and g).mono fun _ hi => hi.1.pair hi.2

lemma partial_deriv (h : Twins (k+1) x e u v) (p) :
    Twins k x e (fun i => pd p (u i)) (fun i => pd p (v i)) :=
  Eventually.mono h fun _ h => h.mono fun _ hi => hi.partial_deriv p

lemma pi {ι : Type} [Fintype ι] {u v : ι → α → V 4 → F}
    (h : ∀ p, Twins k x e (u p) (v p)) :
    Twins k x e (fun i z p => u p i z) (fun i z p => v p i z) := by
  unfold Twins at *
  filter_upwards [eventually_all.mpr h, eventually_ge_atTop 0] with C h hC
  filter_upwards [eventually_all.mpr h, small_nonneg e] with i hi he
  have hc := contDiffAt_pi.mpr fun p => (hi p).cd
  have hc' := contDiffAt_pi.mpr fun p => (hi p).cd'
  exact ⟨hc, hc', (jnorm_pi_le_iff hc hC).mpr (fun p => (hi p).norm),
    (jnorm_pi_le_iff (hc'.sub hc) (mul_nonneg hC he)).mpr fun p => (hi p).diff⟩

lemma tight [FiniteDimensional ℝ F] (h : Twins k x e u v)
    {S U : Set F} (hs : IsClosed S) (hU : IsOpen U) (hsub : S ⊆ U)
    (hu : ∀ᶠ i in small e, u i (x i) ∈ S) :
    ∃ T, IsCompact T ∧ T ⊆ U ∧ ∀ᶠ i in small e, u i (x i) ∈ T ∧ v i (x i) ∈ T := by
  obtain ⟨C, hC, h⟩ := h.exists_pos
  have hc := (isCompact_closedBall (0 : F) C).inter_right hs
  obtain ⟨δ, hδ, hsub⟩ := hc.exists_cthickening_subset_open hU (inter_subset_right.trans hsub)
  refine ⟨_, hc.cthickening, hsub, ?_⟩
  filter_upwards [hu, h, small_mem e (div_pos hδ hC)] with i hu hi he
  have hm : u i (x i) ∈ Metric.closedBall 0 C ∩ S :=
    ⟨mem_closedBall_zero_iff.mpr ((norm_le_jnorm ..).trans hi.norm), hu⟩
  exact ⟨Metric.self_subset_cthickening _ hm, Metric.mem_cthickening_of_dist_le _ _ _ _ hm
    (hi.dist_le.trans ((le_div_iff₀' hC).mp he.2))⟩

lemma post_on [FiniteDimensional ℝ F] [CompleteSpace G]
    (h : Twins k x e u v) {g : F → G}
    {S : Set F} (hs : IsClosed S) (hg : ∀ z ∈ S, ContDiffAt ℝ (k+1) g z)
    (hu : ∀ᶠ i in small e, u i (x i) ∈ S) :
    Twins k x e (fun i => g ∘ u i) (fun i => g ∘ v i) := by
  have ho : IsOpen {z | ContDiffAt ℝ (k+1) g z} :=
    isOpen_iff_mem_nhds.mpr fun _ hi => ContDiffAt.eventually hi (by simp)
  obtain ⟨T, hT, hg, hu⟩ := h.tight hs ho (fun z => hg z) hu
  replace hg : ∀ z ∈ T, ContDiffAt ℝ (k+1) g z := fun _ h => hg h
  have hg' (z) (hz : z ∈ T) : ContDiffAt ℝ k g z := (hg z hz).of_le le_self_add
  obtain ⟨C, hC, h⟩ := h.exists_pos
  obtain ⟨M, -, hM⟩ := jnorm_comp_compact (E := V 4) hT hg' C
  obtain ⟨L, hL, hL'⟩ := jnorm_comp_sub (E := V 4) hT hg (C+C)
  refine of (C := max M (L*C)) ?_
  filter_upwards [hu, h, small_mem e zero_lt_one] with i hm hi he
  refine ⟨(hg' _ hm.1).comp _ hi.cd, (hg' _ hm.2).comp _ hi.cd',
    (hM hi.cd hm.1 hi.norm).trans (le_max_left ..), ?_⟩
  refine (hL' hi.cd' hi.cd hm.2 hm.1 (hi.norm' he.2)
    (hi.norm.trans (le_add_of_nonneg_right hC.le))).trans
      ((mul_le_mul_of_nonneg_left hi.diff hL.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) he.1

lemma post [FiniteDimensional ℝ F] [CompleteSpace G] (h : Twins k x e u v)
    {g : F → G} (hg : ContDiff ℝ (k+1) g) :
    Twins k x e (fun i => g ∘ u i) (fun i => g ∘ v i) :=
  h.post_on isClosed_univ (fun _ _ => hg.contDiffAt) (Eventually.of_forall fun _ => trivial)

end Twins

lemma twin_Y {x : α → V 4} (e : α → ℝ) (k : ℕ) {C : ℝ}
    (h : ∀ i, |x i 0| ≤ C) :
    Twins k x e (fun _ z => z 0) (fun _ z => z 0) := by
  let L : V 4 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine Twins.of (C := max C ‖L‖) <| (small_nonneg e).mono fun i he =>
    Twin.refl L.contDiff.contDiffAt ?_ he
  have hd : fderiv ℝ L = fun _ => L := funext fun _ => L.fderiv
  refine (jnorm_mono (Nat.le_succ k)).trans ?_
  change jnorm (k+1) L (x i) ≤ _
  rw [jnorm_succ', hd, jnorm_const]
  exact max_le_max (h i) le_rfl

/-! ## Segment integral -/

section

open MeasureTheory

variable {a : ℝ} {z : V 4} {u v : V 4 → F}

private lemma jnorm_seg {s : ℝ} (hs : s ∈ Icc 0 1)
    (h : ContDiffAt ℝ k u (segmentArg a z s)) :
    jnorm k (fun w => u (segmentArg a w s)) z ≤ jnorm k u (segmentArg a z s) := by
  let L : V 4 →L[ℝ] V 4 := .pi (Fin.cases (s • ContinuousLinearMap.proj 0)
    (fun i => ContinuousLinearMap.proj i.succ))
  let b : V 4 := tx (a-a*s) 0
  have h0 (w) : L w 0 = s * w 0 := rfl
  have hsuc (w) (i : Fin 3) : L w i.succ = w i.succ := by simp [L]
  have he (w) : segmentArg a w s = b + L w := by
    refine funext (Fin.cases ?_ fun i => ?_)
    · rw [segmentArg, tx_zero, Pi.add_apply, h0]
      dsimp [b]
      ring
    · simp [segmentArg, b, hsuc, sp_apply]
  have hn : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun w => ?_
    rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    refine Fin.cases ?_ fun i => ?_
    · rw [h0, norm_mul, Real.norm_eq_abs s, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans (norm_le_pi_norm ..)
    · rw [hsuc]; exact norm_le_pi_norm ..
  simp only [he] at h ⊢
  refine (jnorm_comp_clm (f := fun w => u (b+w)) L
    (h.comp (L z) (contDiffAt_const.add contDiffAt_id))).trans ?_
  rw [max_eq_left hn, one_pow, one_mul, jnorm_comp_add_left]

lemma jnorm_avgY {C : ℝ}
    (hu : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ k u (tx y (sp z)))
    (h : ∀ y ∈ uIcc a (z 0), jnorm k u (tx y (sp z)) ≤ C) :
    jnorm k (avgY a u) z ≤ C := by
  refine jnorm_le_iff.mpr ?_
  intro j hj
  unfold avgY
  rw [iteratedFDeriv_setIntegral_compact (m := j) (x := z)
    (f := fun w s => u (segmentArg a w s)) isCompact_Icc
    (fun s hs => (cd_avg_integrand hu s hs).of_le (by exact_mod_cast hj))]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (C := C) (fun s hs => ?_)).trans (by simp)
  exact (iteratedFDeriv_le_jnorm hj).trans
    ((jnorm_seg hs (hu _ (seg_mem _ _ hs))).trans (h _ (seg_mem _ _ hs)))

private lemma avg_integrable
    (hu : ∀ y ∈ uIcc a (z 0), ContDiffAt ℝ k u (tx y (sp z))) :
    ∀ᶠ w in 𝓝 z, IntegrableOn (fun s => u (segmentArg a w s)) (Icc (0 : ℝ) 1) := by
  let f (p : V 4 × ℝ) := u (segmentArg a p.1 p.2)
  have he : ∀ᶠ w in 𝓝 z, ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ k f (w, s) :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun s hs =>
      (cd_avg_integrand hu s hs).eventually (by simp)
  filter_upwards [he] with w hw
  exact ContinuousOn.integrableOn_compact isCompact_Icc fun s hs =>
    ((hw s hs).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

lemma Twin.avg {e C : ℝ}
    (h : ∀ y ∈ uIcc a (z 0), Twin k (tx y (sp z)) e u v C) :
    Twin k z e (avgY a u) (avgY a v) C := by
  have hu := fun y hy => (h y hy).cd
  have hv := fun y hy => (h y hy).cd'
  refine ⟨cd_avgY (by simp) hu, cd_avgY (by simp) hv,
    jnorm_avgY hu (fun y hy => (h y hy).norm), ?_⟩
  have he : avgY a v - avgY a u =ᶠ[𝓝 z] avgY a (v-u) := by
    filter_upwards [avg_integrable hu, avg_integrable hv] with w hu hv
    exact (integral_sub hv hu).symm
  rw [jnorm_congr he]
  exact jnorm_avgY (fun y hy => (hv y hy).sub (hu y hy)) fun y hy => (h y hy).diff

end

/-- Samples contain the full segment toward the anchor, with unchanged fields. -/
def SegStable {D : Type} (x : α → V 4) (e : α → ℝ) (a : ℝ) (p : α → D) :=
  ∀ i y, y ∈ uIcc a (x i 0) → ∃ j, x j = tx y (sp (x i)) ∧ e j = e i ∧ p j = p i

lemma Twins.avg {a : ℝ} {x : α → V 4} {e : α → ℝ} {u v : α → V 4 → F}
    (h : Twins k x e u v) (hs : SegStable x e a (fun i => (u i, v i))) :
    Twins k x e (fun i => avgY a (u i)) (fun i => avgY a (v i)) := by
  refine Eventually.mono h fun C h => ?_
  rw [eventually_small] at h ⊢
  obtain ⟨δ, hd, h⟩ := h
  refine ⟨δ, hd, fun i hi => Twin.avg fun y hy => ?_⟩
  obtain ⟨j, hx, he, hp⟩ := hs i y hy
  rw [← hx, ← he, ← (Prod.mk.inj hp).1, ← (Prod.mk.inj hp).2]
  exact h (he.symm ▸ hi)

lemma seg_constant {x : α → V 4} {a : ℝ} {D : Type}
    (h : ∀ i y, y ∈ uIcc a (x i 0) → ∃ j, x j = tx y (sp (x i))) (d : D) :
    SegStable x (fun _ => 0) a (fun _ => d) := by
  intro i y hy
  obtain ⟨j, hj⟩ := h i y hy
  exact ⟨j, hj, rfl, rfl⟩

lemma seg_fixed {x : α → V 4} {a : ℝ} {D : Type} (h : ∀ i, x i 0 = a)
    (e : α → ℝ) (p : α → D) : SegStable x e a p := by
  intro i y hy
  rw [← h i, uIcc_self, mem_singleton_iff] at hy
  exact ⟨i, by rw [hy, tx_sp], rfl, rfl⟩

lemma Twins.rotate {a : ℝ} {x : α → V 4} {e : α → ℝ} {C : ℝ}
    {K K' : α → V 4 → Mat 4 4} {E E' : α → V 4 → Mat 2 2}
    (hk : Twins k x e K K') (he : Twins (k+1) x e E E')
    (hc : ∀ i, |x i 0| ≤ C)
    (hs : SegStable x e a (fun i => (spin (K i) (E i), spin (K' i) (E' i)))) :
    Twins k x e (fun i => correct a (K i) (E i)) (fun i => correct a (K' i) (E' i)) := by
  have he' := he.of_le (Nat.le_succ _)
  have ht : Twins k x e (fun i => spin (K i) (E i)) (fun i => spin (K' i) (E' i)) :=
    (hk.pair (he'.pair (he.partial_deriv 0))).post cd_spinFn
  have hr : ContDiff ℝ (k+1) (fun q : ℝ × ℝ × Mat 2 2 => rot ((q.1 - a) * q.2.1) * q.2.2) :=
    (cd_rot.comp ((contDiff_fst.sub contDiff_const).mul contDiff_snd.fst)).matrix_mul
      contDiff_snd.snd
  exact ((twin_Y e k hc).pair ((ht.avg hs).pair he')).post hr

/-! ## A closed range condition for the reference -/

open _root_.Matrix

section

variable {m : Mat 4 4}

lemma shape_det {Y : ℝ} (h : Shape m Y) : m.det = -(f m)^2 * (σ m).det := by
  have hz (j) (hj : j ≠ 1) : m 0 j = 0 := by
    rw [← bil_single m 0 j, h.bil_Y, Pi.single_eq_of_ne hj.symm, mul_zero]
  let B : Mat 3 3 := m.submatrix Fin.succ (Fin.succAbove 1)
  have hb (i) : B i 0 = m 0 i.succ := h.isSymm.apply _ _
  have hb0 : B 0 0 = f m := hb _
  have he : B.submatrix (Fin.succAbove 0) Fin.succ = σ m := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hd : B.det = f m * (σ m).det := by
    rw [det_succ_column_zero, Finset.sum_eq_single 0]
    · rw [he, hb0]; simp
    · intro i _ hi
      have hn : i.succ ≠ 1 := fun h => hi (Fin.succ_injective _ h)
      rw [hb, hz _ hn, mul_zero, zero_mul]
    · simp
  rw [det_succ_row_zero, Finset.sum_eq_single 1]
  · change (-1) ^ 1 * f m * B.det = _
    rw [hd]
    ring
  · intro j _ hj
    rw [hz _ hj, mul_zero, zero_mul]
  · simp

private lemma pd_of_nonneg {s : Mat 2 2} (hd : s.det ≠ 0) (hs : s.IsSymm)
    (hn : ∀ v, 0 ≤ bil s v v) : s.PosDef := by
  refine posDef_iff_bil.mpr ⟨hs, fun v hv => (hn v).lt_of_ne' fun he => hv ?_⟩
  refine ext_bil_right hd fun w => ?_
  have h (t : ℝ) : 0 ≤ bil s w w + t * (2 * bil s w v) := by
    have h := hn (w + t • v)
    rw [bil_add_left, bil_add_right, bil_add_right, bil_smul_left,
      bil_smul_right, bil_smul_smul, he, hs.bil_comm v] at h
    linarith only [h]
  have he' : bil s w v = 0 := by
    by_contra hz
    have h := h ((-1 - bil s w w) / (2 * bil s w v))
    rw [div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hz)] at h
    linarith only [h]
  rw [he', bil_zero_right]

def safe (c : ℝ) : Set (Mat 4 4) :=
  {m | c ≤ f m ∧ c ≤ (σ m).det ∧ m.det = -(f m)^2 * (σ m).det ∧
    (σ m).IsSymm ∧ ∀ v, 0 ≤ bil (σ m) v v}

lemma isClosed_safe (c) : IsClosed (safe c) := by
  have hs := (cd_sigma (k := 0)).continuous
  have hf : Continuous f := (entryL 0 1).continuous
  unfold safe
  simp only [ofPred_and, ofPred_forall]
  exact (isClosed_le continuous_const hf).inter
    ((isClosed_le continuous_const hs.matrix_det).inter
    ((isClosed_eq continuous_id.matrix_det ((hf.pow 2).neg.mul hs.matrix_det)).inter
    ((isClosed_eq hs.matrix_transpose hs).inter
      (isClosed_iInter fun v => isClosed_le continuous_const
        (hs.bil continuous_const continuous_const)))))

variable {c : ℝ}

lemma safe_pos (hc : 0 < c) (h : m ∈ safe c) : 0 < f m := hc.trans_le h.1

lemma safe_pd (hc : 0 < c) (h : m ∈ safe c) : (σ m).PosDef :=
  pd_of_nonneg (hc.trans_le h.2.1).ne' h.2.2.2.1 h.2.2.2.2

lemma safe_det (hc : 0 < c) (h : m ∈ safe c) : m.det ≠ 0 := by
  rw [h.2.2.1]
  exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (safe_pos hc h).ne')) (safe_pd hc h).det_ne

end

/-! ## Applying to curvature -/

open Coord.CurvatureFn

private lemma curvature_germ {K : V 4 → Mat 4 4} {z : V 4} (h : ContDiffAt ℝ 2 K z)
    (hd : (K z).det ≠ 0) :
    Coord.weyl K =ᶠ[𝓝 z] weyl ∘ j2 K ∧
      Coord.schouten K =ᶠ[𝓝 z] schouten ∘ j2 K := by
  have he := (h.eventually (by decide)).and (h.matrix_det.continuousAt.eventually_ne hd)
  exact ⟨he.mono fun _ h => (weyl_j2 h.1 h.2).symm,
    he.mono fun _ h => (schouten_j2 h.1 h.2).symm⟩

lemma Twins.curvature {x : α → V 4} {e : α → ℝ} {c : ℝ} {K K' : α → V 4 → Mat 4 4}
    (h : Twins (k+2) x e K K') (hc : 0 < c) (hs : ∀ᶠ i in small e, K i (x i) ∈ safe c) :
    Twins k x e (fun i => Coord.christ (K i)) (fun i => Coord.christ (K' i)) ∧
    Twins k x e (fun i => Coord.weyl (K i)) (fun i => Coord.weyl (K' i)) ∧
    Twins k x e (fun i => Coord.schouten (K i)) (fun i => Coord.schouten (K' i)) := by
  have hd := fun i => h.partial_deriv i
  have h1 := Twins.pi fun i => (hd i).of_le (Nat.le_succ _)
  have h2 := Twins.pi fun i => Twins.pi fun j => (hd j).partial_deriv i
  have hm := h.of_le (show k ≤ k+2 by omega)
  have hj : Twins k x e (fun i => j1 (K i)) (fun i => j1 (K' i)) :=
    hm.pair h1
  have hj' : Twins k x e (fun i => j2 (K i)) (fun i => j2 (K' i)) :=
    hm.pair (h1.pair h2)
  refine ⟨hj.post_on (g := christ) ((isClosed_safe c).preimage continuous_fst)
    (fun p hp => cd_christ (safe_det hc hp)) hs, ?_⟩
  have ho : IsOpen {m : Mat 4 4 | m.det ≠ 0} :=
    isOpen_ne_fun continuous_id.matrix_det continuous_const
  obtain ⟨T, -, hT, hT'⟩ := h.tight (isClosed_safe c) ho (fun _ => safe_det hc) hs
  obtain ⟨_, _, he⟩ := (h.of_le (show 2 ≤ k+2 by omega)).exists_pos
  have hh := (he.and hT').mono fun i hi =>
    And.intro (curvature_germ hi.1.cd (hT hi.2.1)) (curvature_germ hi.1.cd' (hT hi.2.2))
  have hS : IsClosed {p : J2 4 | p.1 ∈ safe c} :=
    (isClosed_safe c).preimage continuous_fst
  exact ⟨(hj'.post_on (g := weyl) hS (fun _ hp => cd_weyl (safe_det hc hp)) hs).congr
      (hh.mono fun _ hi => hi.1.1) (hh.mono fun _ hi => hi.2.1),
    (hj'.post_on (g := schouten) hS (fun _ hp => cd_schouten (safe_det hc hp)) hs).congr
      (hh.mono fun _ hi => hi.1.2) (hh.mono fun _ hi => hi.2.2)⟩

/-! ## Reference domain -/

def box (Y T : ℝ) : Set (V 4) :=
  {z | z 0 ∈ Ico 0 Y ∧ z 1 < T ∧ ‖sp (sp z)‖ < 8}

lemma box_near {Y T : ℝ} {z} (hz : z ∈ box Y T) :
    ∀ᶠ w in 𝓝 z, 0 ≤ w 0 → w ∈ box Y T := by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (gt_mem_nhds hz.1.2),
    (continuous_apply 1).continuousAt.eventually (gt_mem_nhds hz.2.1),
    (continuous_sp.comp continuous_sp).norm.continuousAt.eventually (gt_mem_nhds hz.2.2)]
    with w hw ht ha hp
  exact ⟨⟨hp, hw⟩, ht, ha⟩

lemma box_interior {Y T : ℝ} {z} (hz : z ∈ box Y T) (hp : 0 < z 0) :
    ∀ᶠ w in 𝓝 z, 0 < w 0 ∧ w ∈ box Y T := by
  filter_upwards [box_near hz, (continuous_apply 0).continuousAt.eventually
    (lt_mem_nhds hp)] with w hw hp
  exact ⟨hp, hw hp.le⟩

lemma box_seg {Y T : ℝ} {z} (hz : z ∈ box Y T) {y} (hy : y ∈ uIcc 0 (z 0)) :
    tx y (sp z) ∈ box Y T := by
  rw [uIcc_of_le hz.1.1] at hy
  exact ⟨⟨hy.1, hy.2.trans_lt hz.1.2⟩, hz.2.1, by rw [sp_tx]; exact hz.2.2⟩

section

variable {Y T : ℝ} {K : V 4 → Mat 4 4} {B : ℝ} {z : V 4}

lemma ref_safe (h : RefPatch k K Y T)
    (hb : ∀ z ∈ box Y T, RefBoundsAt k K z B)
    (hz : z ∈ box Y T) : K z ∈ safe B⁻¹ := by
  have hs := h.shape _ hz.1 hz.2.1 hz.2.2
  exact ⟨(hb z hz).lapse, (hb z hz).det, shape_det hs,
    hs.posDef.isSymm, hs.posDef.bil_nonneg⟩

lemma ref_twins (h : RefPatch k K Y T)
    (hb : ∀ z ∈ box Y T, RefBoundsAt k K z B)
    {x : α → V 4} (e : α → ℝ) (hx : ∀ i, x i ∈ box Y T) :
    Twins k x e (fun _ => K) (fun _ => K) := by
  refine Twins.of (C := B) <| (small_nonneg e).mono fun i he => ?_
  have hz := hx i
  exact Twin.refl (h.cd _ hz.1 hz.2.1 hz.2.2) (hb _ hz).jet he

abbrev BoundedOnBox (k : ℕ) (Y T : ℝ) (a : V 4 → F) :=
  Twins k (Subtype.val : box Y T → V 4) (fun _ => 0) (fun _ => a) (fun _ => a)

lemma unweighted {v : V 4 → F} (hv : BoundedOnBox k Y T v) :
    ∀ᶠ C in atTop, ∀ z ∈ box Y T, 0 < z 0 →
      ContDiffAt ℝ k v z ∧ cnorm k v z ≤ C := by
  obtain ⟨D, -, h⟩ := hv.exists_pos
  filter_upwards [eventually_ge_atTop (zoomFee k Y * D)] with C hC z hz hp
  have hv := small_self h ⟨z, hz⟩ rfl
  exact ⟨hv.cd, (cnorm_le_jnorm hp hz.1.2.le hv.cd).trans
    ((mul_le_mul_of_nonneg_left hv.norm (zoomFee_pos ..).le).trans hC)⟩

lemma after_div [CompleteSpace F] {a b : V 4 → F} (ha : BoundedOnBox (k+1) Y T a)
    (h0 : ∀ z ∈ box Y T, z 0 = 0 → a z = 0) (r : ℕ)
    (he : ∀ z ∈ box Y T, 0 < z 0 → z 0 • b z = η (z 0)^r • a z) :
    ∀ᶠ C in atTop, ∀ z ∈ box Y T, 0 < z 0 →
      ContDiffAt ℝ k b z ∧ cnorm k b z ≤ C * η (z 0)^r := by
  let v := avgY 0 (pd 0 a)
  have hv : BoundedOnBox k Y T v :=
    (ha.partial_deriv 0).avg
      (seg_constant (fun p y hy => ⟨⟨_, box_seg p.prop hy⟩, rfl⟩) _)
  obtain ⟨D, hv⟩ := (unweighted hv).exists
  obtain ⟨_, -, ha⟩ := ha.exists_pos
  have he' (z) (hz : z ∈ box Y T) : z 0 • v z = a z := by
    have hc (y) (hy : y ∈ uIcc 0 (z 0)) : ContDiffAt ℝ 1 a (tx y (sp z)) :=
      (small_self ha ⟨_, box_seg hz hy⟩ rfl).cd.of_le
        (by exact_mod_cast (show 1 ≤ k+1 by omega))
    simpa only [integralY, sub_zero, h0 _ (box_seg hz left_mem_uIcc) rfl] using integralY_pd hc
  filter_upwards [eventually_ge_atTop (2 ^ k * etaFee k r * D)] with C hC z hz hp
  obtain ⟨hc, hv⟩ := hv z hz hp
  have h : b =ᶠ[𝓝 z] (fun w => η (w 0)^(r : ℤ) • v w) := by
    filter_upwards [box_interior hz hp] with w hw
    apply smul_right_injective F hw.1.ne'
    dsimp only
    rw [he w hw.2 hw.1, zpow_natCast, ← he' w hw.2, smul_comm]
  refine ⟨((cd_eta_zpow hp r).smul hc).congr_of_eventuallyEq h, ?_⟩
  have h := cnorm_shift hp hc (s := 0) (D := D) (by rwa [zpow_zero, mul_one]) r h
  rw [add_zero, zpow_natCast] at h
  exact h.trans (mul_le_mul_of_nonneg_right hC (pow_pos (η_pos _) _).le)

/-- Also used independently in assembling the far strip. -/
public lemma ref_shift (h : RefPatch (k+5) K Y T) :
    ∃ C > 0, ∀ z : V 4, z 0 ∈ Ioo 0 Y → z 1 < T → ‖sp (sp z)‖ < 8 →
      cnorm k (bsh ∘ K) z ≤ C * z 0 ∧ cnorm k (Saa K) z ≤ C := by
  obtain ⟨B, hB, hb⟩ := h.bounds
  have hb := fun z (hz : z ∈ box Y T) => hb z hz.1 hz.2.1 hz.2.2
  have ht : BoundedOnBox (k+5) Y T K := ref_twins h hb _ fun i => i.prop
  have hp := inv_pos.mpr hB
  have hs := fun i : box Y T => ref_safe h hb i.prop
  have haa : BoundedOnBox k Y T (Saa K) :=
    ((ht.of_le (show k+2 ≤ k+5 by omega)).curvature hp (.of_forall hs)).2.2.post cd_sigma
  have hv : BoundedOnBox (k+1) Y T (bsh ∘ K) := by
    refine (ht.of_le (show k+1 ≤ k+5 by omega)).post_on (isClosed_safe B⁻¹)
      (g := bsh) (fun m hm => ?_) (.of_forall hs)
    exact ((cd_sigma.contDiffAt.matrix_inv (safe_pd hp hm).det_ne).matrix_mulVec
      (contDiffAt_pi.mpr (fun i => (entryL 1 i.succ.succ).contDiff.contDiffAt))).neg
  have hg := after_div hv (fun z hz => (hb z hz).shift) 16
    (b := bsh ∘ K) (fun _ _ hz => by rw [η_pow hz])
  obtain ⟨C, hC, haa, hg⟩ := ((eventually_gt_atTop 0).and ((unweighted haa).and hg)).exists
  refine ⟨C, hC, fun z hz ht ha => ?_⟩
  have hb : z ∈ box Y T := ⟨⟨hz.1.le, hz.2⟩, ht, ha⟩
  exact ⟨by simpa only [η_pow hz.1] using (hg z hb hz.1).2, (haa z hb hz.1).2⟩

end

set_option genSizeOf false
set_option genInjectivity false

/-- Fixed parameters in a patch problem. -/
structure Job (k : ℕ) where
  G : ℝ
  Y : ℝ
  T : ℝ
  B : ℝ
  K : V 4 → Mat 4 4
  gpos : 0 < G
  gate : G < Y
  bpos : 0 < B
  ref : RefPatch (k+100) K Y T
  bound : ∀ z ∈ box Y T, RefBoundsAt (k+100) K z B

namespace Job

variable (J : Job k) {z : V 4}

def E : V 4 → Mat 2 2 := correct 0 J.K (canonical ∘ J.K)

theorem ipos : 0 < J.B⁻¹ := inv_pos.mpr J.bpos

theorem safe_metric (hz : z ∈ box J.Y J.T) : J.K z ∈ safe J.B⁻¹ :=
  ref_safe J.ref J.bound hz

theorem sigma_pd (hz : z ∈ box J.Y J.T) : (σ (J.K z)).PosDef :=
  safe_pd J.ipos (J.safe_metric hz)

lemma twin_K {x : α → V 4} (e : α → ℝ) (hx : ∀ i, x i ∈ box J.Y J.T) :
    Twins (k+100) x e (fun _ => J.K) (fun _ => J.K) :=
  ref_twins J.ref J.bound e hx

lemma ref_E_bound :
    ∃ C : ℝ, ∀ z ∈ box J.Y J.T, ContDiffAt ℝ (↑(k+99 : ℕ)) J.E z ∧
      jnorm (k+99) J.E z ≤ C := by
  let x : box J.Y J.T → V 4 := Subtype.val
  have hk := J.twin_K (x := x) (fun _ => 0) (fun i => i.prop)
  have he := hk.post_on (g := canonical) (isClosed_safe J.B⁻¹)
    (fun _ hp => cd_canonical (safe_pd J.ipos hp))
    (Eventually.of_forall fun i => J.safe_metric i.prop)
  have h : Twins (k+99) x (fun _ => 0) (fun _ => J.E) (fun _ => J.E) := by
    refine Twins.rotate (C := J.Y) (hk.of_le (Nat.le_succ _)) he (fun i => ?_) ?_
    · rw [abs_of_nonneg i.prop.1.1]
      exact i.prop.1.2.le
    · exact seg_constant (fun i y hy => ⟨⟨_, box_seg i.prop hy⟩, rfl⟩) _
  obtain ⟨C, -, h⟩ := h.exists_pos
  exact ⟨C, fun z hz => ⟨(small_self h ⟨z, hz⟩ rfl).cd, (small_self h ⟨z, hz⟩ rfl).norm⟩⟩

lemma twin_E {x : α → V 4} (e : α → ℝ) (hx : ∀ i, x i ∈ box J.Y J.T) :
    Twins (k+99) x e (fun _ => J.E) (fun _ => J.E) := by
  obtain ⟨C, h⟩ := J.ref_E_bound
  exact Twins.of (C := C) <| (small_nonneg e).mono fun i =>
    Twin.refl (h _ (hx i)).1 (h _ (hx i)).2

lemma cd6 (hz : z ∈ box J.Y J.T) : ContDiffAt ℝ 6 J.K z :=
  (J.ref.cd _ hz.1 hz.2.1 hz.2.2).of_le
    (by exact_mod_cast (show 6 ≤ k+100 by omega))

lemma cdE6 (hz : z ∈ box J.Y J.T) : ContDiffAt ℝ 6 J.E z :=
  (J.ref_E_bound.choose_spec z hz).1.of_le
    (by exact_mod_cast (show 6 ≤ k+99 by omega))

lemma framed (hz : z ∈ box J.Y J.T) (hp : 0 < z 0) : Framed 5 J.K J.E z := by
  refine ⟨⟨(J.cd6 hz).of_le (by decide), ?_, ?_⟩, (J.cdE6 hz).of_le (by decide), ?_, ?_⟩
  · exact (box_interior hz hp).mono fun w h =>
      J.ref.shape w h.2.1 h.2.2.1 h.2.2.2
  · exact (box_interior hz hp).mono fun w h =>
      J.ref.vacuum w ⟨h.1, h.2.1.2⟩ h.2.2.1 h.2.2.2
  · exact (box_interior hz hp).mono fun _ h =>
      ortho_correct _ (ortho_canonical (J.sigma_pd h.2))
  · filter_upwards [box_interior hz hp] with w hw
    exact parallel_correct
      (fun y hy => (J.cd6 (box_seg hw.2 hy)).of_le (by decide))
      (fun y hy => (cd_canonical (J.sigma_pd (box_seg hw.2 hy))).comp _
        ((J.cd6 (box_seg hw.2 hy)).of_le (by decide)))
      ((box_interior hw.2 hw.1).mono fun _ h => ortho_canonical (J.sigma_pd h.2))

/-! ## Behavior at the regular boundary -/

private lemma constant_along_t {u : V 4 → F} (hu : DifferentiableAt ℝ u z)
    (he : ∀ᶠ s in 𝓝 (0 : ℝ), u (z + s • Pi.single 1 1) = u z) :
    pd 1 u z = 0 := by
  have hf : HasDerivAt (fun s : ℝ => z + s • Pi.single 1 1) (Pi.single 1 1) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single 1 1 : V 4)).const_add z
  have h := hu.hasFDerivAt.comp_hasDerivAt_of_eq 0 hf (by simp)
  exact h.unique ((hasDerivAt_const ..).congr_of_eventuallyEq he)

lemma station (hz : z ∈ box J.Y J.T) (he : z 0 = 0) :
    pd 1 (σ ∘ J.K) z = 0 ∧ pd 1 J.E z = 0 := by
  have hc : Tendsto (fun s : ℝ => z + s • Pi.single 1 1) (𝓝 0) (𝓝 z) := by
    simpa using (tendsto_const_nhds (x := z)).add
      ((tendsto_id (α := ℝ) (x := 𝓝 0)).smul (tendsto_const_nhds (x := (Pi.single 1 1 : V 4))))
  have hi : ∀ᶠ s in 𝓝 (0 : ℝ), let w := z + s • Pi.single 1 1
      σ (J.K w) = σ (J.K z) ∧ J.E w = J.E z := by
    filter_upwards [hc.eventually (box_near hz)] with s hs
    let w := z + s • Pi.single 1 1
    have hw : w 0 = 0 := by simp [w, he]
    have ha : sp (sp w) = sp (sp z) := by
      funext i
      have hn : i.succ.succ ≠ 1 := by fin_cases i <;> decide
      simp [w, sp_apply, hn]
    have hσ : σ (J.K w) = σ (J.K z) := by
      rw [(J.bound w (hs hw.ge)).round hw, (J.bound z hz).round he, ha]
    refine ⟨hσ, show J.E w = J.E z from ?_⟩
    simp only [E, correct_self hw, correct_self he, Function.comp_apply, canonical, hσ]
  exact ⟨constant_along_t
      ((cd_sigma.contDiffAt.comp z (J.cd6 hz)).differentiableAt (by decide))
      (hi.mono fun _ h => h.1),
    constant_along_t ((J.cdE6 hz).differentiableAt (by decide))
      (hi.mono fun _ h => h.2)⟩

/-! ## Frame for gate data -/

def gateFrame (Kg : V 4 → Mat 4 4) : V 4 → Mat 2 2 :=
  correct J.G Kg (preframe J.K J.E Kg)

lemma gateFrame_self (hz : z ∈ box J.Y J.T) (he : z 0 = J.G) :
    J.gateFrame J.K =ᶠ[𝓝 z] J.E := by
  have hp : 0 < z 0 := he.symm ▸ J.gpos
  have hv := J.framed hz hp
  have heq : preframe J.K J.E J.K =ᶠ[𝓝 z] J.E :=
    hv.shape.mono fun _ h => preframe_self h.posDef rfl
  have hs : ∀ᶠ w in 𝓝 z, spin J.K (preframe J.K J.E J.K) w = 0 := by
    filter_upwards [hv.eventually, heq.eventuallyEq_nhds] with w hv heq
    rw [spin_congr rfl heq]
    exact spin_zero (hv.cd.differentiableAt (by decide)) (hv.cd_frame.differentiableAt (by decide))
      hv.ortho hv.parallel.self_of_nhds
  have ha := anchor_near hs
  rw [he] at ha
  filter_upwards [ha.self_of_nhds, heq] with w h heq
  exact (correct_of_zero h).trans heq

/-- Sample for the gate perturbation estimate. -/
structure GateSample where
  K' : V 4 → Mat 4 4
  z : V 4
  on_gate : z 0 = J.G
  in_box : z ∈ box J.Y J.T
  vac : LocalVac (k+100) K' z

def GateSample.error {J : Job k} (i : J.GateSample) :=
  jnorm (k+100) (i.K' - J.K) i.z

lemma gate_framed (i : J.GateSample) : Framed 5 i.K' (J.gateFrame i.K') i.z := by
  have hv := J.framed i.in_box (i.on_gate.symm ▸ J.gpos)
  have h := preframe_anchor (J.cd6 i.in_box) (J.cdE6 i.in_box) (i.vac.of_le (by omega))
    hv.shape hv.ortho
  rw [i.on_gate] at h
  exact h.self_of_nhds

lemma twin_K_g :
    Twins (k+100) (fun i : J.GateSample => i.z) GateSample.error (fun _ => J.K) GateSample.K' := by
  refine Twins.of (C := max J.B 1) <| Eventually.of_forall fun i => ?_
  have hz := i.in_box
  exact ⟨J.ref.cd _ hz.1 hz.2.1 hz.2.2, i.vac.cd, (J.bound _ hz).jet.trans (le_max_left ..),
    le_mul_of_one_le_left (jnorm_nonneg ..) (le_max_right ..)⟩

lemma twin_E_g :
    Twins (k+98) (fun i : J.GateSample => i.z) GateSample.error (fun _ => J.E)
      (fun i => J.gateFrame i.K') := by
  have hx := fun i : J.GateSample => i.in_box
  have hk := (J.twin_K GateSample.error hx).of_le (Nat.le_succ _)
  have h := hk.pair ((J.twin_E GateSample.error hx).pair (J.twin_K_g.of_le (Nat.le_succ _)))
  have hc := (isClosed_safe J.B⁻¹).prod
    ((isClosed_univ (X := Mat 2 2)).prod (isClosed_safe J.B⁻¹))
  have hp : Twins (k+99) (fun i : J.GateSample => i.z) GateSample.error
      (fun _ => preframe J.K J.E J.K) (fun i => preframe J.K J.E i.K') :=
    h.post_on (g := adjust) hc
      (fun p hp => cd_adjust (safe_pd J.ipos hp.1) (safe_pd J.ipos hp.2.2) p.2.1)
      (Eventually.of_forall fun i =>
        ⟨J.safe_metric i.in_box, trivial, J.safe_metric i.in_box⟩)
  have hY (i : J.GateSample) : |i.z 0| ≤ J.G := by rw [i.on_gate, abs_of_pos J.gpos]
  exact ((J.twin_K_g.of_le (show k+98 ≤ k+100 by omega)).rotate hp hY
    (seg_fixed GateSample.on_gate _ _)).congr
    (Eventually.of_forall fun i => (J.gateFrame_self i.in_box i.on_gate).symm)
    (Eventually.of_forall fun _ => EventuallyEq.rfl)

end Job

/-! ## Input estimates -/

/-- Regularity of a numerator on jets with nonsingular metric components. -/
def SmoothInput (u : Inputs → ℝ) :=
  ∀ a : Inputs, (σ a.2.1).det ≠ 0 → 0 < f a.2.1 → ContDiffAt ℝ ∞ u a

lemma Twins.input {x : α → V 4} {e : α → ℝ} {B c : ℝ}
    {K K' : α → V 4 → Mat 4 4} {E E' : α → V 4 → Mat 2 2} {u : Inputs → ℝ}
    (hy : ∀ i, |x i 0| ≤ B)
    (hk : Twins (k+2) x e K K') (he : Twins (k+1) x e E E')
    (hc : 0 < c) (hs : ∀ᶠ i in small e, K i (x i) ∈ safe c) (hu : SmoothInput u) :
    Twins k x e (fun i => u ∘ inputJet (K i) (E i)) (fun i => u ∘ inputJet (K' i) (E' i)) := by
  obtain ⟨hg, hw, hs'⟩ := hk.curvature hc hs
  have hk := hk.of_le (show k ≤ k+2 by omega)
  have hp := Twins.pi he.partial_deriv
  have he := he.of_le (Nat.le_succ _)
  have hi : Twins k x e (fun i => inputJet (K i) (E i)) (fun i => inputJet (K' i) (E' i)) :=
    (twin_Y e k hy).pair (hk.pair (he.pair (hg.pair (hp.pair (hw.pair hs')))))
  exact hi.post_on ((isClosed_safe c).preimage continuous_snd.fst)
    (fun a ha => (hu _ (safe_pd hc ha).det_ne (safe_pos hc ha)).of_le
      (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞)+1 ≤ ⊤))) hs

variable {ι : Type} {P : Profile ι} {pack : Packing ι} {d : Bool}

namespace Job

variable (J : Job k) {z : V 4}

lemma regular (hz : z ∈ box J.Y J.T) (he : z 0 = 0) :
    RegularBoundary J.K J.E z := by
  refine ⟨he, (J.cd6 hz).of_le (by decide), (J.cdE6 hz).of_le (by decide),
    ?_, (J.bound z hz).weyl he, (J.station hz he).1, (J.station hz he).2⟩
  filter_upwards [box_near hz] with w hw he
  have hw := hw he.ge
  exact ⟨J.ref.shape w hw.1 hw.2.1 hw.2.2, (J.bound w hw).shift he⟩

/-- Uniform conormal bound after dividing by Y. -/
lemma ref_i (hin : P.RegularInput pack) (i : ι) :
    ∀ᶠ C in atTop, ∀ z ∈ box J.Y J.T, 0 < z 0 →
      ContDiffAt ℝ (↑(k+17 : ℕ)) (fun w => pack J.K J.E w i) z ∧
      cnorm (k+17) (fun w => pack J.K J.E w i) z ≤ C * η (z 0) ^ P.r i := by
  obtain ⟨u, hu, hpack, hreg⟩ := hin i
  let a := u ∘ inputJet J.K J.E
  let x : box J.Y J.T → V 4 := Subtype.val
  let e : box J.Y J.T → ℝ := fun _ => 0
  have hy (p) : |x p 0| ≤ J.Y := by
    rw [abs_of_nonneg p.prop.1.1]
    exact p.prop.1.2.le
  have ha : Twins (k+17+1) x e (fun _ => a) (fun _ => a) :=
    Twins.input hy ((J.twin_K e (fun i => i.prop)).of_le (by omega))
      ((J.twin_E e (fun i => i.prop)).of_le (by omega)) J.ipos
      (.of_forall fun i => J.safe_metric i.prop) hu
  refine after_div ha (fun _ hz he => hreg _ _ _ (J.regular hz he)) _ (fun z hz hp => ?_)
  rw [hpack _ _ _ hp (J.framed hz hp), smul_eq_mul, mul_div_cancel₀ _ hp.ne']
  rfl

lemma start [Fintype ι] (hin : P.RegularInput pack) :
    ∃ C, ∀ z ∈ box J.Y J.T, 0 < z 0 → StartPoint P pack (k+17) J.K J.E z C := by
  obtain ⟨C, h⟩ := (eventually_all.mpr (J.ref_i hin)).exists
  exact ⟨C, fun z hz hp => ⟨J.framed hz hp,
    contDiffAt_pi.mpr (fun i => (h i z hz hp).1), fun i => (h i z hz hp).2⟩⟩

lemma gate_i (hin : P.RegularInput pack) (j : ι) :
    Twins (k+17) (fun i : J.GateSample => i.z) GateSample.error
      (fun _ w => pack J.K J.E w j)
      (fun i w => pack i.K' (J.gateFrame i.K') w j) := by
  obtain ⟨u, hu, hpack, -⟩ := hin j
  have hy (i : J.GateSample) : |i.z 0| ≤ J.G := by rw [i.on_gate, abs_of_pos J.gpos]
  have ht := Twins.input (k := k+17) hy
    (J.twin_K_g.of_le (by omega)) (J.twin_E_g.of_le (by omega)) J.ipos
    (.of_forall fun i => J.safe_metric i.in_box) hu
  let v (p : ℝ × ℝ) := η p.1 ^ P.r j * p.2 / p.1
  have hv (p) (he : p.1 = J.G) : ContDiffAt ℝ (↑(k+17 : ℕ) + 1) v p := by
    have hp : 0 < p.1 := he.symm ▸ J.gpos
    exact ((((contDiffAt_η hp).comp p contDiffAt_fst).pow _).mul contDiffAt_snd).div
      contDiffAt_fst hp.ne'
  have h := ((twin_Y _ _ hy).pair ht).post_on
    (isClosed_eq continuous_fst continuous_const) hv (.of_forall GateSample.on_gate)
  have he (i : J.GateSample) (K E) (hf : Framed 5 K E i.z) :
      ∀ᶠ w in 𝓝 i.z, pack K E w j = v (w 0, u (inputJet K E w)) := by
    have hp : 0 < i.z 0 := i.on_gate.symm ▸ J.gpos
    filter_upwards [eventually_pos hp, hf.eventually] with w hw hf
    exact hpack _ _ _ hw hf
  exact h.congr (.of_forall fun i => he i _ _
    (J.framed i.in_box (i.on_gate.symm ▸ J.gpos)))
    (.of_forall fun i => he i _ _ (J.gate_framed i))

end Job

/-- Shrink the perturbation parameter. -/
lemma shrink (d : Bool) (t : α → ℝ) {T : ℝ} (ht : ∀ i, t i < T)
    {ε : ℝ} (hε : 0 < ε) {e : α → ℝ} (he : ∀ i, 0 ≤ e i)
    (C : ℝ) (hC : 0 < C) {p : α → Prop} (hp : ∀ᶠ i in small e, p i) :
    ∃ δ > 0, ∀ i, e i ≤ δ * wt d (t i) → p i ∧ C * e i ≤ ε * wt d (t i) := by
  obtain ⟨r, hr, h⟩ := eventually_small.mp hp
  refine ⟨min (r / wt d T) (ε / C), lt_min (div_pos hr (wt_pos ..)) (div_pos hε hC),
    fun i hi => ⟨h ⟨he i, hi.trans ?_⟩, ?_⟩⟩
  · exact (mul_le_mul (min_le_left ..) (wt_mono d (ht i).le) (wt_pos ..).le
      (div_pos hr (wt_pos ..)).le).trans_eq (div_mul_cancel₀ _ (wt_pos ..).ne')
  · rw [← le_div_iff₀' hC, mul_div_right_comm]
    exact hi.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (wt_pos ..).le)

variable [Fintype ι]

lemma inputOK (hin : P.RegularInput pack) (d : Bool) : InputOK P pack d := by
  intro k G Y T _ hG hy K href
  obtain ⟨B, hB, h⟩ := href.bounds
  let J : Job k := ⟨G, Y, T, B, K, hG, hy, hB, href, fun z hz => h z hz.1 hz.2.1 hz.2.2⟩
  obtain ⟨C, hc⟩ := J.start hin
  refine ⟨J.E, C, (fun z hz ht ha => hc z ⟨⟨hz.1.le, hz.2⟩, ht, ha⟩ hz.1), ?_⟩
  intro ε hε
  obtain ⟨M, hM, h⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.mpr (J.gate_i hin))).exists
  obtain ⟨δ, hδ, hs⟩ := shrink d (fun i : J.GateSample => i.z 1) (fun i => i.in_box.2.1) hε
    (fun i => show 0 ≤ i.error from jnorm_nonneg ..)
    _ (mul_pos (zoomFee_pos (k+17) G) hM) (eventually_all.mpr h)
  refine ⟨δ, hδ, fun Kg hg => ⟨J.gateFrame Kg, fun z he ht ha => ?_⟩⟩
  have hp : 0 < z 0 := he.symm ▸ hG
  let i : J.GateSample :=
    ⟨Kg, z, he, ⟨⟨hp.le, he.trans_lt hy⟩, ht, ha⟩, hg.vac z he ht ha⟩
  obtain ⟨hi, hme⟩ := hs i (hg.error z he ht ha)
  refine ⟨J.gate_framed i, contDiffAt_pi.mpr (fun j => (hi j).cd'), fun j => ?_⟩
  have hj := hi j
  rw [mul_assoc] at hme
  exact (cnorm_le_jnorm hp he.le (hj.cd'.sub hj.cd)).trans
    ((mul_le_mul_of_nonneg_left hj.diff (zoomFee_pos ..).le).trans hme)

/-! ## Reading off the result -/

lemma FarError_mono {K K' : V 4 → Mat 4 4} {z} {e e'}
    (h : PatchError k d K K' z e) (he : e ≤ e') : PatchError k d K K' z e' :=
  ⟨⟨h.jet.trans he, h.normal.trans he, h.shift.trans he, h.normal_shift.trans he,
    h.yy.trans he, h.ya.trans he, h.aa.trans he⟩, fun hd => (h.strong hd).trans he⟩

/-- Conormal bounds, convenient for projecting slots. -/
structure Con (k : ℕ) (z : V 4) (u : V 4 → F) (C : ℝ) : Prop where
  cd : ContDiffAt ℝ k u z
  norm : cnorm k u z ≤ C

variable {z : V 4} {C : ℝ}

lemma Con.of_log {u : V 4 → F} (hp : 0 < z 0)
    (hc : ContDiffAt ℝ k (u ∘ fromLog) (toLog z)) (hn : cnorm k u z ≤ C) :
    Con k z u C :=
  ⟨cd_of_fromLog hp hc, hn⟩

lemma Con.congr {u v : V 4 → F} (h : Con k z u C) (hp : 0 < z 0)
    (he : v =ᶠ[𝓝 z] u) : Con k z v C :=
  ⟨h.cd.congr_of_eventuallyEq he, (cnorm_congr hp he).trans_le h.norm⟩

lemma Con.pair {u : V 4 → F × G} (h : Con k z u C) (hp : 0 < z 0) :
    Con k z (fun w => (u w).1) C ∧ Con k z (fun w => (u w).2) C :=
  ⟨⟨h.cd.fst, (cnorm_fst hp h.cd).trans h.norm⟩,
   ⟨h.cd.snd, (cnorm_snd hp h.cd).trans h.norm⟩⟩

def cost (k n : ℕ) : ℝ := 2^k * etaFee k (-(n : ℤ))

lemma Con.bill {a b : V 4 → F} (hp : 0 < z 0) (n : ℕ)
    (h : Con k z (fun w => η (w 0)^n • a w - η (w 0)^n • b w) C) :
    η (z 0)^n * cnorm k (a-b) z ≤ cost k n * C := by
  refine (cnorm_unweight hp h.cd n (.of_forall fun _ => (smul_sub ..).symm)).trans ?_
  exact mul_le_mul_of_nonneg_left h.norm
    (mul_nonneg (by positivity) (etaFee_pos ..).le)

lemma obs_error {K K' : V 4 → Mat 4 4} {R : ℝ}
    (hR : 1 ≤ R) (h8 : cost k 8 ≤ R) (h9 : cost k 9 ≤ R) (h24 : cost k 24 ≤ R)
    (hp : 0 < z 0) (h : Con k z (observables d K' - observables d K) C) :
    PatchError k d K K' z (R * C) := by
  have hn := (cnorm_nonneg ..).trans h.norm
  have hC := le_mul_of_one_le_left hn hR
  obtain ⟨jet, h⟩ := h.pair hp
  obtain ⟨normal, h⟩ := h.pair hp
  obtain ⟨shift, h⟩ := h.pair hp
  obtain ⟨nshift, h⟩ := h.pair hp
  obtain ⟨yy, h⟩ := h.pair hp
  obtain ⟨ya, h⟩ := h.pair hp
  obtain ⟨aa, strong⟩ := h.pair hp
  refine ⟨⟨jet.norm.trans hC, ?_, shift.norm.trans hC, nshift.norm.trans hC,
    ?_, ?_, aa.norm.trans hC⟩, ?_⟩
  · rw [← η_pow_eight hp]
    exact le_trans (Con.bill hp 8 normal) (mul_le_mul_of_nonneg_right h8 hn)
  · have he : η (z 0)^24 = z 0 * √(z 0) := by
      rw [show 24 = 16 + 8 by decide, pow_add, η_pow hp, η_pow_eight hp]
    rw [← he]
    exact le_trans (Con.bill hp 24 yy) (mul_le_mul_of_nonneg_right h24 hn)
  · exact le_trans (Con.bill hp 9 ya) (mul_le_mul_of_nonneg_right h9 hn)
  · intro hd
    subst d
    rw [← η_pow_eight hp, ← Pi.sub_apply]
    exact (mul_le_mul_of_nonneg_left (norm_le_cnorm k _ hp) (pow_pos (η_pos _) 8).le).trans
      (le_trans (Con.bill hp 8 strong) (mul_le_mul_of_nonneg_right h8 hn))

def Slot (X : V 4 → ι → ℝ) (j : ι) : V 4 → ℝ := fun z => X z j

lemma cd_sharp (P : Profile ι) {X : V 4 → ι → ℝ}
    (hp : 0 < z 0) (h : ContDiffAt ℝ k X z) : ContDiffAt ℝ k (P.sharp X) z :=
  contDiffAt_pi.mpr fun j => (contDiffAt_pi.mp h j).div ((cd_eta hp).pow (P.tier j))
    (pow_pos (η_pos _) _).ne'

lemma output_congr (P : Profile ι) {X X' : V 4 → ι → ℝ} (h : X =ᶠ[𝓝 z] X') :
    P.outputInput X =ᶠ[𝓝 z] P.outputInput X' := by
  have he : P.sharp X =ᶠ[𝓝 z] P.sharp X' :=
    h.mono fun w hw => by unfold Profile.sharp; rw [hw]
  filter_upwards [he, he.pd 0] with w hw he
  rw [Profile.outputInput, Profile.outputInput, hw, he]

structure Trial (k : ℕ) (P : Profile ι) (pack : Packing ι) (C B T : ℝ) where
  K : V 4 → Mat 4 4
  E : V 4 → Mat 2 2
  X : V 4 → ι → ℝ
  z : V 4
  e : ℝ
  pos : 0 < z 0
  unit : z 0 ≤ 1
  time : z 1 < T
  nonneg : 0 ≤ e
  norm : ‖K z‖ ≤ B
  start : StartPoint P pack (k+17) K E z C
  near : NearPoint P (k+5) (pack K E) X z e

namespace Trial

variable {B T : ℝ}

variable (i : Trial k P pack C B T)
local notation "I" => Trial k P pack C B T

def X₀ : V 4 → ι → ℝ := pack i.K i.E

def x : V 4 := toLog i.z

lemma damp : η (i.z 0) ≤ 1 := by
  refine (η_mono i.pos i.unit).trans ?_
  simp [η, Y2s]

lemma cd₀ : ContDiffAt ℝ (↑(k+5 : ℕ)) i.X₀ i.z :=
  i.start.cd.of_le (by exact_mod_cast (show k+5 ≤ k+17 by omega))

lemma slot₀ (hg : P.Good d) (j) :
    cnorm (k+5) (Slot i.X₀ j) i.z ≤ max C 1 * η (i.z 0) ^ P.tier j :=
  (cnorm_mono (show k+5 ≤ k+17 by omega)).trans ((i.start.bound j).trans
    (mul_le_mul (le_max_left ..) (pow_le_pow_of_le_one (η_pos _).le i.damp (hg.tier_r j))
      (pow_pos (η_pos _) _).le (zero_le_one.trans (le_max_right ..))))

lemma tw_X (hg : P.Good d) :
    Twins (k+5) (x : I → V 4) e (fun i => i.X₀ ∘ fromLog) (fun i => i.X ∘ fromLog) := by
  suffices ∀ j, Twins (k+5) (x : I → V 4) e
      (fun i => Slot i.X₀ j ∘ fromLog) (fun i => Slot i.X j ∘ fromLog) from Twins.pi this
  intro j
  refine Twins.of (C := max C 1) <| Eventually.of_forall fun i => ?_
  have hp : η (i.z 0) ^ P.tier j ≤ 1 := pow_le_one₀ (η_pos _).le i.damp
  exact ⟨cd_fromLog i.pos (contDiffAt_pi.mp i.cd₀ j),
    cd_fromLog i.pos (contDiffAt_pi.mp i.near.cd j),
    (i.slot₀ hg j).trans (mul_le_of_le_one_right (zero_le_one.trans (le_max_right ..)) hp),
    (i.near.bound j).trans ((mul_le_of_le_one_right i.nonneg hp).trans
      (le_mul_of_one_le_left i.nonneg (le_max_right ..)))⟩

end Trial

lemma unshift {u v : V 4 → ℝ} (hp : 0 < z 0) (hu : ContDiffAt ℝ k u z) (n : ℕ)
    (he : ∀ w, v w = u w / η (w 0)^n)
    (h : cnorm k u z ≤ C * η (z 0)^n) :
    cnorm k v z ≤ cost k n * C := by
  rw [← zpow_natCast] at h
  have g := cnorm_shift hp hu h (-(n : ℤ)) (v := v)
    (Eventually.of_forall fun w => by
      dsimp only
      rw [he, smul_eq_mul, _root_.zpow_neg, zpow_natCast, div_eq_inv_mul])
  rwa [neg_add_cancel, zpow_zero, mul_one] at g

namespace Trial

variable {B T : ℝ}
local notation "I" => Trial k P pack C B T

lemma tw_sharp (hg : P.Good d) :
    Twins (k+5) (x : I → V 4) e (fun i => P.sharp i.X₀ ∘ fromLog)
      (fun i => P.sharp i.X ∘ fromLog) := by
  suffices ∀ j, Twins (k+5) (x : I → V 4) e
      (fun i => Slot (P.sharp i.X₀) j ∘ fromLog)
      (fun i => Slot (P.sharp i.X) j ∘ fromLog) from Twins.pi this
  intro j
  let r := cost (k+5) (P.tier j)
  have hr : 0 ≤ r := mul_nonneg (by positivity) (etaFee_pos ..).le
  refine Twins.of (C := r * max C 1) <| Eventually.of_forall fun i => ?_
  have h₀ := contDiffAt_pi.mp i.cd₀ j
  have h := contDiffAt_pi.mp i.near.cd j
  refine ⟨cd_fromLog i.pos (contDiffAt_pi.mp (cd_sharp P i.pos i.cd₀) j),
    cd_fromLog i.pos (contDiffAt_pi.mp (cd_sharp P i.pos i.near.cd) j), ?_, ?_⟩
  · exact unshift (v := Slot (P.sharp i.X₀) j) i.pos h₀ _ (fun _ => rfl) (i.slot₀ hg j)
  · refine (unshift (v := Slot (P.sharp i.X) j - Slot (P.sharp i.X₀) j)
      i.pos (h.sub h₀) _ (fun _ => (sub_div ..).symm) (i.near.bound j)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hr (le_max_right ..)) i.nonneg

lemma tw_fixed {u : V 4 → F} {D : ℝ}
    (h : ∀ i : I, ContDiffAt ℝ j u i.z ∧ cnorm j u i.z ≤ D) :
    Twins j (x : I → V 4) e (fun _ => u ∘ fromLog) (fun _ => u ∘ fromLog) :=
  Twins.of <| .of_forall fun i => Twin.refl (cd_fromLog i.pos (h i).1) (h i).2 i.nonneg

lemma tw_Y :
    Twins j (x : I → V 4) e (fun _ w => fromLog w 0) (fun _ w => fromLog w 0) := by
  refine tw_fixed (u := fun w => w 0) (D := etaFee j 16) fun i =>
    ⟨(contDiff_apply ..).contDiffAt, (cnorm_Y j i.pos).trans_le ?_⟩
  exact mul_le_of_le_one_right (etaFee_pos ..).le i.unit

lemma tw_eta :
    Twins j (x : I → V 4) e (fun _ w => η (fromLog w 0)) (fun _ w => η (fromLog w 0)) := by
  refine tw_fixed (u := fun w => η (w 0)) (D := etaFee j 1) fun i =>
    ⟨cd_eta i.pos, (cnorm_eta j i.z).trans_le ?_⟩
  exact mul_le_of_le_one_right (etaFee_pos ..).le i.damp

lemma input_eq {X : V 4 → ι → ℝ} {i : I} (hc : ContDiffAt ℝ (↑(k+5 : ℕ)) X i.z) :
    ∀ᶠ w in 𝓝 i.x, P.outputInput X (fromLog w) =
      (η (fromLog w 0), P.sharp X (fromLog w),
        (-1/2 : ℝ) • pd 0 (P.sharp X ∘ fromLog) w) := by
  filter_upwards [(tendsto_fromLog i.pos).eventually
    ((cd_sharp P i.pos hc).eventually (by generalize k+5 = n; simp))] with w h
  rw [pd_zero_comp_fromLog (h.differentiableAt (by simp)), smul_smul, ← mul_assoc]
  norm_num
  rfl

lemma tw_output (hg : P.Good d) :
    Twins k (x : I → V 4) e (fun i => P.outputInput i.X₀ ∘ fromLog)
      (fun i => P.outputInput i.X ∘ fromLog) := by
  have h := (tw_sharp (k := k) (C := C) (B := B) (T := T) (pack := pack) hg).of_le
    (show k+1 ≤ k+5 by omega)
  have hp := (h.partial_deriv 0).post
    (g := fun v => (-1/2 : ℝ) • v) (contDiff_const.fun_smul contDiff_id)
  exact (tw_eta.pair ((h.of_le (Nat.le_succ _)).pair hp)).congr
    (.of_forall fun i => input_eq i.cd₀) (.of_forall fun i => input_eq i.near.cd)

lemma tw_observe (hg : P.Good d) (ho : P.RegularOutput d pack) :
    ∀ᶠ M in atTop, ∀ᶠ i : I in small e, valid P pack i.X i.z →
      Con k i.z (observables d (metric P i.X) - observables d i.K) (M * i.e) := by
  obtain ⟨u, hu, he⟩ := ho
  have hc : ContDiff ℝ (k+1) u :=
    hu.of_le (WithTop.coe_le_coe.mpr (le_top : (k : ℕ∞)+1 ≤ ⊤))
  have h := (tw_output (k := k) (C := C) (B := B) (T := T) (pack := pack) hg).post hc
  unfold Twins at h
  filter_upwards [h] with M h
  filter_upwards [h] with i hi hv
  have hc' : Con k i.z (u ∘ P.outputInput i.X - u ∘ P.outputInput i.X₀) (M*i.e) :=
    Con.of_log i.pos (hi.cd'.sub hi.cd) hi.diff
  refine hc'.congr i.pos ?_
  filter_upwards [eventually_pos i.pos, output_congr P hv.2,
    hv.1.eventually, i.start.vac.eventually] with w hw heq hv hv₀
  rw [Pi.sub_apply, Pi.sub_apply, Function.comp_apply, heq, he _ _ _ hw hv]
  exact congrArg (_ - ·) (he _ _ _ hw hv₀).symm

lemma patch_error (hg : P.Good d) (ho : P.RegularOutput d pack) :
    ∀ᶠ M in atTop, ∀ᶠ i : I in small e, valid P pack i.X i.z →
      PatchError k d i.K (metric P i.X) i.z (M * i.e) := by
  obtain ⟨R, h1, h8, h9, h24⟩ :=
    ((eventually_ge_atTop 1).and ((eventually_ge_atTop (cost k 8)).and
      ((eventually_ge_atTop (cost k 9)).and (eventually_ge_atTop (cost k 24))))).exists
  obtain ⟨D, h⟩ := (tw_observe (k := k) (C := C) (B := B) (T := T) hg ho).exists
  filter_upwards [eventually_ge_atTop (R*D)] with M hM
  filter_upwards [h] with i hi hv
  refine FarError_mono (obs_error h1 h8 h9 h24 i.pos (hi hv)) ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hM i.nonneg

lemma read_metric (hg : P.Good d) (hs : P.Supports pack) :
    ∀ᶠ M in atTop, ∀ᶠ i : I in small e,
      (frame P (i.X i.z)).det ≠ 0 ∧ ‖metric P i.X i.z - i.K i.z‖ ≤ M * i.e := by
  -- Include the initial metric value as an extra (constant) slot for
  -- convenience expressing the closed condition.
  let m (i : I) (_ : V 4) := i.K i.z
  have hm : Twins 0 x e m m := by
    refine Twins.of (C := B) <| .of_forall fun i => ?_
    refine Twin.refl (u := m i) (by exact contDiffAt_const) ?_ i.nonneg
    exact (jnorm_const ..).trans_le i.norm
  have h := hm.pair (tw_Y.pair ((tw_X hg).of_le (Nat.zero_le _)))
  let S : Set (Mat 4 4 × ℝ × (ι → ℝ)) := {p | Ortho p.1 (frame P p.2.2)}
  have hf := (frame_smooth (k := 0) P).continuous
  have hc : IsClosed S :=
    isClosed_eq (((hf.comp continuous_snd.snd).matrix_mul
      ((cd_sigma (k := 0)).continuous.comp continuous_fst)).matrix_mul
      (hf.comp continuous_snd.snd).matrix_transpose) continuous_const
  have hS (i : I) : (m i i.x, fromLog i.x 0, i.X₀ (fromLog i.x)) ∈ S := by
    rw [x, fromLog_toLog i.pos]
    change Ortho _ (frame P (pack i.K i.E i.z))
    rw [(pack_read hs i.pos i.start.vac).2]
    exact i.start.vac.ortho.self_of_nhds
  have hopen : IsOpen {p : Mat 4 4 × ℝ × (ι → ℝ) | (frame P p.2.2).det ≠ 0} :=
    isOpen_ne_fun (hf.comp continuous_snd.snd).matrix_det continuous_const
  obtain ⟨_, -, hT, hT'⟩ := h.tight hc hopen
    (fun _ hp => Ortho.det_ne hp) (.of_forall hS)
  have h' := h.post_on hc (g := fun p => decode P p.2)
    (fun p hp => (decode_smooth (Ortho.det_ne hp)).comp _ contDiffAt_snd) (.of_forall hS)
  unfold Twins at h'
  filter_upwards [h'] with M h'
  filter_upwards [h', hT'] with i hi hT'
  have hd : (frame P (i.X (fromLog i.x))).det ≠ 0 := by
    have hm := hT hT'.2
    exact hm
  have he : dist (metric P i.X (fromLog i.x)) (metric P i.X₀ (fromLog i.x)) ≤ M * i.e :=
    hi.dist_le
  rw [x, fromLog_toLog i.pos] at hd he
  rw [dist_eq_norm, X₀, (pack_read hs i.pos i.start.vac).1] at he
  exact ⟨hd, he⟩

lemma read_shift (hs : P.Supports pack) (i : I) (hd : (frame P (i.X i.z)).det ≠ 0) :
    ‖bsh (metric P i.X i.z) - bsh (i.K i.z)‖ ≤ i.e := by
  refine (pi_norm_le_iff_of_nonneg i.nonneg).mpr fun a => ?_
  rw [Pi.sub_apply, metric, ← (decoded P _ hd).2.2.shift a,
    ← (hs.physical i.pos i.start.vac).2.2.shift a]
  exact (norm_le_cnorm _ (fun z => i.X z (P.bIx a) - i.X₀ z (P.bIx a)) i.pos).trans
    ((i.near.bound _).trans (mul_le_of_le_one_right i.nonneg (pow_le_one₀ (η_pos _).le i.damp)))

end Trial

lemma outputOK (hg : P.Good d) (hs : P.Supports pack) (ho : P.RegularOutput d pack) :
    OutputOK P pack d := by
  intro k C B T ε hε
  obtain ⟨M, hM, h, h'⟩ := ((eventually_ge_atTop 1).and
    ((Trial.read_metric (k := k) (C := C) (B := B) (T := T) hg hs).and
      (Trial.patch_error hg ho))).exists
  obtain ⟨δ, hδ, h⟩ := shrink d (fun i => i.z 1) (fun (i : Trial k P pack C B T) => i.time) hε
    Trial.nonneg M (zero_lt_one.trans_le hM) (h.and h')
  refine ⟨δ, hδ, fun K E X z hz ht hn hstart hnear => ?_⟩
  let i : Trial k P pack C B T := ⟨K, E, X, z, δ * wt d (z 1), hz.1, hz.2, ht,
    (mul_pos hδ (wt_pos ..)).le, hn, hstart, hnear⟩
  obtain ⟨⟨⟨hd, he⟩, herr⟩, hm⟩ := h i le_rfl
  exact ⟨hd, he.trans hm, (i.read_shift hs hd).trans
    ((le_mul_of_one_le_left i.nonneg hM).trans hm), fun hv => FarError_mono (herr hv) hm⟩

/-! ## Assembly -/

public theorem makeOptical [Eikonal.API] : Optical where
  extend := Eikonal.API.extend_optical (k := 19) (by decide) (by decide)

public theorem makeRedev [PDE.Ein.Evolution] [PDE.Ein.Reduction] [PDE.FinitePropagation] :
    RedevAPI where
  redevelop := PDE.redevelop

public theorem makePatch [SystemAPI] [SolveAPI] [CurvatureAPI] [Optical] [RedevAPI] :
    PatchAPI := by
  refine patchAPI fun d => ?_
  obtain ⟨ι, inst, P, pack, hg, hs, hi, ho⟩ := SystemAPI.system d
  exact ⟨ι, inst, P, pack, hg, hs, inputOK hi d, outputOK hg hs ho⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Physical.makeOptical
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Physical.makeRedev
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Far.Physical.makePatch

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Far.Physical
