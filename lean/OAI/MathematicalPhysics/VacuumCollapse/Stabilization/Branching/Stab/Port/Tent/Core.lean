module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
public import Mathlib.Analysis.Normed.Module.Connected
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent

/-!
# Inside geometry, gauge algebra and prolongation

* Construct the prolongation coefficients by inverting the cyclic
  identity for a symmetric derivative.
* Use them to walk from the axis to the radial boundary, extending gauge
  vectors in the forward case.
* Check connectedness after removing tent balls, and presence of an
  anchor (an open set witnessing no infinitesimal homothety).
* Set up geometry for one-tent filling.
* Algebraic wave reduction.
-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Port

open _root_.Set _root_.Filter
open SmoothBranching.Distr SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg SmoothBranching.Stab.Port.Beat
open scoped Topology _root_.ContDiff _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "M" => V 4
local notation "G" => Ten ℝ

open _root_.Matrix

section Geometry

section
variable {D E F : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Like mathlib's `contDiffOn_clm_apply`; same proof idea (use coordinates). -/
theorem clm_cd [FiniteDimensional ℝ E] {q : D → E →L[ℝ] F} {z : D} {k : ℕ∞ω}
    (h : ∀ x : E, ContDiffAt ℝ k (fun y => q y x) z) : ContDiffAt ℝ k q z := by
  let A : E ≃L[ℝ] V (Module.finrank ℝ E) := .ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  let B := (A.arrowCongr (1 : F ≃L[ℝ] F)).trans (.piRing _)
  have hB : ContDiffAt ℝ k (B ∘ q) z := contDiffAt_pi.mpr fun _ => h _
  simpa [Function.comp_def] using B.symm.contDiff.comp_contDiffAt z hB

theorem dj {x : M} {f : M → F} (hf : ContDiffAt ℝ 2 f x) (i : Fin 4) :
    pd i (j1 f) x = ((j1 f x).2 i, (j2 f x).2 i) := by
  have h : DifferentiableAt ℝ (grad f) x :=
    (j1_cd (m := 1) hf le_rfl).snd.differentiableAt (by decide)
  refine (pd_prodMk (hf.differentiableAt (by decide)) h).trans (Prod.ext rfl ?_)
  exact funext fun j => (pd_apply h j).symm

end

def lieR (z : Jet1 G) : Jet1 M →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    { toFun := EAlg.lie z
      map_add' := lie_add z
      map_smul' := lie_smul z }

lemma lieR_eq (z : Jet1 G) (v) : lieR z v = EAlg.lie z v := rfl

def lieL : Jet1 G →L[ℝ] Jet1 M →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    { toFun := lieR
      map_add' := fun z w => ContinuousLinearMap.ext fun v => by
        refine ten_ext fun a b => ?_
        simp only [_root_.add_apply, Pi.add_apply, lieR_eq, lie_ix, Prod.fst_add,
          Prod.snd_add, mul_add, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by abel
      map_smul' := fun r z => ContinuousLinearMap.ext fun v => by
        refine ten_ext fun a b => ?_
        simp only [RingHom.id_apply, _root_.smul_apply, Pi.smul_apply, lieR_eq,
          lie_ix, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring }

namespace Prolong

/-- Invert principal coefficient of differentiated Lie operator. -/
def cycle (i j : Fin 4) : (Fin 4 → Ten ℝ) →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun d k => (d i (ix j k) + d j (ix i k) - d k (ix i j)) / 2
      map_add' := fun d e => funext fun k => by simp only [Pi.add_apply]; ring
      map_smul' := fun r d => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }

theorem cycle_lie (z : Jet1 G) (d : Fin 4 → Fin 4 → M) (hd : ∀ i j, d i j = d j i)
    (i j : Fin 4) :
    cycle i j (fun k => EAlg.lie z (0, d k)) = mat z.1 *ᵥ d i j := by
  funext k
  change (EAlg.lie z (0, d i) (ix j k) + EAlg.lie z (0, d j) (ix i k) -
    EAlg.lie z (0, d k) (ix i j)) / 2 = _
  simp only [lie_ix, Pi.zero_apply, zero_mul, zero_add, mulVec, dotProduct, mat_apply,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [hd j i, hd i k, hd j k]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- High-order part of differentiated equation. -/
def resid (z : Jet2 G) : (Jet1 M × (Fin 4 → G)) →L[ℝ] (Fin 4 → G) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u i => u.2 i - lieR (z.1.2 i, z.2 i) u.1 - lieR z.1 (u.1.2 i, 0)
      map_add' := fun u v => funext fun i => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
        rw [show ((u.1.2 i + v.1.2 i, 0) : Jet1 M) = (u.1.2 i, 0) + (v.1.2 i, 0) from
          Prod.ext rfl (add_zero _).symm, map_add]
        abel
      map_smul' := fun r u => funext fun i => by
        simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_sub,
          map_smul]
        rw [← map_smul (lieR z.1), Prod.smul_mk, smul_zero] }

def recipe (z : Jet2 G) (i : Fin 4) : Step :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (u.1.2 i, fun j => (mat z.1.1)⁻¹ *ᵥ cycle i j (resid z u))
      map_add' := fun u v => Prod.ext rfl (funext fun j => by
        simp only [map_add, Prod.snd_add, Pi.add_apply, mulVec_add])
      map_smul' := fun r u => Prod.ext rfl (funext fun j => by
        simp only [map_smul, RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, mulVec_smul]) }

lemma resid_cd (z : Jet2 G) (u) : ContDiffAt ℝ ∞ (fun y => resid y u) z :=
  contDiffAt_pi.mpr fun i =>
    (contDiffAt_const.sub (lie_cd ((contDiffAt_pi.mp contDiffAt_fst.snd i).prodMk
      (contDiffAt_pi.mp contDiffAt_snd i)) contDiffAt_const)).sub
      (lie_cd contDiffAt_fst contDiffAt_const)

lemma resid_eq {g : M → G} {X : M → M} {x} (hg : ContDiffAt ℝ 2 g x)
    (hX : ContDiffAt ℝ 2 X x) :
    resid (j2 g x) (j1 X x, grad (lieAt g X) x) =
      fun i => EAlg.lie (j1 g x) (0, (j2 X x).2 i) := by
  funext i
  change pd i (fun y => lieL (j1 g y) (j1 X y)) x -
    lieL ((j1 g x).2 i, (j2 g x).2 i) (j1 X x) - lieL (j1 g x) ((j1 X x).2 i, 0) =
    lieL (j1 g x) (0, (j2 X x).2 i)
  rw [pd_bilinear _ ((j1_cd (m := 1) hg le_rfl).differentiableAt (by decide))
    ((j1_cd (m := 1) hX le_rfl).differentiableAt (by decide)), dj hg, dj hX,
    add_sub_cancel_left, ← map_sub]
  simp

lemma recipe_ok : Prolongs recipe where
  cd {z} hz := contDiffAt_pi.mpr fun i => clm_cd fun u =>
    contDiffAt_const.prodMk (contDiffAt_pi.mpr fun j =>
      ((contDiffAt_matrix_inv hz).comp z
        (mat.contDiff.comp_contDiffAt z contDiffAt_fst.fst)).matrix_mulVec
        ((cycle i j).contDiff.comp_contDiffAt z (resid_cd z u)))
  eq {g X x} hg hn hX i := by
    rw [dj hX]
    refine Prod.ext rfl (funext fun j => ?_)
    change _ = (mat (g x))⁻¹ *ᵥ cycle i j (resid _ _)
    rw [resid_eq hg hX, cycle_lie _ (j2 X x).2 (pd_comm hX)]
    change _ = _ *ᵥ mat (g x) *ᵥ _
    rw [mulVec_mulVec, inv_mul_mat hn, one_mulVec]

end Prolong

theorem prolong_ok : Prolongs prolong :=
  Classical.epsilon_spec ⟨_, Prolong.recipe_ok⟩

section Linear

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluate at time one via linear transport with parameters. -/
theorem walk {K : Set D} {k : ℕ} (hk : 1 ≤ k) (a : D → E)
    (A : ℝ × D → E × F →L[ℝ] E) (b : ℝ × D → F)
    (ha : ∀ y ∈ K, ContDiffAt ℝ k a y)
    (hA : ∀ y ∈ K, ∀ t ∈ Icc 0 1, ContDiffAt ℝ k A (t, y))
    (hb : ∀ y ∈ K, ∀ t ∈ Icc 0 1, ContDiffAt ℝ k b (t, y)) :
    ∃ w : D → E, (∀ y ∈ K, ContDiffAt ℝ k w y) ∧
      ∀ y ∈ K, ∀ γ : ℝ → E, γ 0 = a y →
        (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (A (t, y) (γ t, b (t, y))) t) → w y = γ 1 := by
  let v (z : ℝ × D × E) : D × E :=
    (0, A (z.1, z.2.1) (z.2.2, b (z.1, z.2.1)))
  let P := odeC v
  have hP : P.Good := odeC_good v
  have hk' : (1 : ℕ∞ω) ≤ k := by exact_mod_cast hk
  have hv (y : D) (hy : y ∈ K) t (ht : t ∈ Icc (0 : ℝ) 1) x :
      ContDiffAt ℝ k v (t, y, x) := by
    let j (z : ℝ × D × E) := (z.1, z.2.1)
    have h : ContDiffAt ℝ k j (t, y, x) :=
      contDiffAt_fst.prodMk contDiffAt_snd.fst
    exact contDiffAt_const.prodMk (((hA y hy t ht).comp (f := j) (t, y, x) h).clm_apply
      (contDiffAt_snd.snd.prodMk ((hb y hy t ht).comp (f := j) (t, y, x) h)))
  have lift (y : D) (hy : y ∈ K) (γ : ℝ → E) (hi : γ 0 = a y)
      (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (A (t, y) (γ t, b (t, y))) (Icc 0 1) t) :
      P.Lives 0 (y, a y) 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, P.flow 0 (y, a y) t = (y, γ t) := by
    rw [← hi]
    have hsol : P.Sol (fun t => (y, γ t)) (Icc 0 1) := fun t ht =>
      ⟨(hv y hy t ht _).of_le hk', (hasDerivWithinAt_const ..).prodMk (hd t ht)⟩
    exact ⟨hP.lives_of_sol isPreconnected_Icc hsol (by simp) (by simp),
      fun _ ht => hP.eq_of_sol isPreconnected_Icc hsol (by simp) ht⟩
  refine ⟨fun y => (P.flow 0 (y, a y) 1).2, ?_, fun y hy γ hi hd =>
    congrArg Prod.snd ((lift y hy γ hi fun t ht => (hd t ht).hasDerivWithinAt).2 1 (by simp))⟩
  intro y hy
  let A' (t : ℝ) := (A (t, y)).comp (.inl ℝ E F)
  let b' (t : ℝ) := A (t, y) (0, b (t, y))
  have hAY : ContinuousOn (fun t => A (t, y)) (Icc 0 1) := fun t ht =>
    ((hA y hy t ht).continuousAt.comp (f := fun t => (t, y))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  have hbY : ContinuousOn (fun t => b (t, y)) (Icc 0 1) := fun t ht =>
    ((hb y hy t ht).continuousAt.comp (f := fun t => (t, y))
      (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  obtain ⟨γ, hi, hd⟩ := exists_linear_ode (A := A') (b := b') (s := 0) isPreconnected_Icc
    (hAY.clm_comp continuousOn_const)
    (hAY.clm_apply (continuousOn_const.prodMk hbY)) (by simp) (a y)
  have eq (t) : A' t (γ t) + b' t = A (t, y) (γ t, b (t, y)) := by
    change A (t, y) (γ t, 0) + A (t, y) (0, _) = _
    rw [← map_add]
    simp
  simp_rw [eq] at hd
  obtain ⟨hl, he⟩ := lift y hy γ hi hd
  have hv' : ∀ t ∈ uIcc (0 : ℝ) 1, ContDiffAt ℝ k v (t, P.flow 0 (y, a y) t) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    rw [he t ht]
    exact hv y hy t ht _
  exact ((hP.contDiffAt_flowMap hl hk' (by simp) hv').comp y
    (contDiffAt_const.prodMk ((contDiffAt_id.prodMk (ha y hy)).prodMk contDiffAt_const))).snd

end Linear

/-! ## Inside geometry -/

def center (t : ℝ) : M := tx t 0

def spoke (z : ℝ × M) : M := tx (z.2 0) (z.1 • sp z.2)

def endDir (x : M) : M := tx 0 (sp x)

lemma center_cd {k : ℕ∞ω} : ContDiff ℝ k center :=
  contDiff_id.tx contDiff_const

lemma spoke_cd {k : ℕ∞ω} : ContDiff ℝ k spoke :=
  (contDiff_pi.mp contDiff_snd 0).tx (contDiff_fst.smul (contDiff_sp.comp contDiff_snd))

lemma endDir_cd {k : ℕ∞ω} : ContDiff ℝ k endDir :=
  contDiff_const.tx contDiff_sp

lemma spoke_zero (x) : spoke (0, x) = center (x 0) := by simp [spoke, center]

lemma spoke_one (x) : spoke (1, x) = x := by simp [spoke]

lemma spoke_deriv (x t) : HasDerivAt (fun s => spoke (s, x)) (endDir x) t :=
  (hasDerivAt_const t _).tx (by simpa using (hasDerivAt_id' t).smul_const (sp x))

section
variable [Cal.SiteCore] {e : Cal.Env} {n : ℕ} {b : Scope e n}

omit [Cal.SiteCore] in
lemma sub_closed : b.inside ⊆ b.closedInside := fun _ hx => (show b.sheet.gap _ < 0 from hx).le

namespace Roof

variable [Cal.HeaderFace] (r : Roof b)
include r

lemma valid : b.sheet.Valid b.g := r.header.setting.valid

lemma open_inside : IsOpen b.inside := isOpen_iff_mem_nhds.mpr fun _ hx =>
  r.valid.radGraph_reg.eventually_neg (mem_univ _) hx

lemma closed : IsClosed b.closedInside := isOpen_compl_iff.mp <|
  isOpen_iff_mem_nhds.mpr fun _ hx =>
    (r.valid.radGraph_reg.eventually_pos (mem_univ _) (lt_of_not_ge hx)).mono
      (fun _ h => not_le.mpr h)

lemma sub_heart : b.inside ⊆ b.heart := by
  intro x hx
  refine ⟨sub_closed hx, fun h => (show b.sheet.gap x < 0 from hx).ne ?_⟩
  have : b.sheet.pt (x 0) (b.shell.src (x 0)) = x :=
    (congrArg (tx (x 0)) h.symm).trans (tx_sp x)
  exact this ▸ r.valid.gap_pt _ _

lemma center_in (t) : center t ∈ b.inside := by
  change b.sheet.radGraph.gap (tx t 0) < 0
  rw [RadGraph.gap_tx, rad_zero, sub_neg]
  exact r.valid.pos _ _

lemma spoke_in {x} (hx : x ∈ b.closedInside) {t} (ht : t ∈ Ico 0 1) :
    spoke (t, x) ∈ b.inside := by
  rcases ht.1.eq_or_lt with h | h
  · rw [← h, spoke_zero]; exact r.center_in _
  change b.sheet.radGraph.gap (tx _ _) < 0
  rw [RadGraph.gap_tx, rad_smul, angle_smul h, abs_of_pos h, sub_neg]
  exact (mul_le_mul_of_nonneg_left (sub_nonpos.mp hx) h.le).trans_lt
    (mul_lt_of_lt_one_left (r.valid.pos _ _) ht.2)

lemma spoke_mem {K : Set M} (hK : b.inside ⊆ K) (hK' : K ⊆ b.closedInside)
    {x} (hx : x ∈ K) {t} (ht : t ∈ Icc 0 1) : spoke (t, x) ∈ K := by
  rcases ht.2.eq_or_lt with rfl | ht'
  · rwa [spoke_one]
  exact hK (r.spoke_in (hK' hx) ⟨ht.1, ht'⟩)

lemma pc {K : Set M} (hK : b.inside ⊆ K) (hK' : K ⊆ b.closedInside) :
    IsPreconnected K := by
  refine isPreconnected_of_forall (center 0) fun x hx =>
    ⟨range center ∪ (fun t => spoke (t, x)) '' Icc 0 1,
     union_subset (range_subset_iff.mpr fun t => hK (r.center_in t))
       (image_subset_iff.mpr fun _ ht => r.spoke_mem hK hK' hx ht),
     .inl (mem_range_self _), .inr ⟨1, by simp, spoke_one x⟩, ?_⟩
  exact IsPreconnected.union (center (x 0)) (mem_range_self _) ⟨0, by simp, spoke_zero x⟩
    (isPreconnected_range (center_cd (k := ∞)).continuous)
    (isPreconnected_Icc.image _
      ((spoke_cd (k := ∞)).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn)

lemma boundary : ∃ x ∈ b.heart, x ∈ closure (b.closedInsideᶜ) := by
  let y := angle (b.shell.src 0)
  let x := b.sheet.pt 0 (-y)
  have hx : b.sheet.gap x = 0 := r.valid.gap_pt _ _
  refine ⟨x, ⟨hx.le, ?_⟩, ?_⟩
  · change sp (b.sheet.pt 0 (-y)) ≠ (b.shell.red ((b.sheet.pt 0 (-y)) 0)).1
    rw [Geometry.Sheet.pt_zero, Geometry.Sheet.sp_pt]
    change _ ≠ (b.sheet.phase 0 (b.shell.src 0)).1
    intro h
    have := congrArg angle h
    have hy : rad y = 1 := rad_angle _
    rw [r.valid.angle_phase, r.valid.angle_phase, angle_eq ((rad_neg y).trans hy)] at this
    exact neg_ne_self.mpr (fun h => by simp [h] at hy) this
  · have h : Tendsto (fun t => spoke (t, x)) (𝓝[>] 1) (𝓝 x) := by
      nth_rw 2 [← spoke_one x]
      exact (spoke_deriv x 1).continuousAt.continuousWithinAt
    refine mem_closure_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 1 < t)
    change ¬ b.sheet.radGraph.gap (tx _ _) ≤ 0
    have hp := zero_lt_one.trans ht
    have he : rad (sp x) = b.sheet.radGraph.r (x 0, angle (sp x)) := sub_eq_zero.mp hx
    rw [RadGraph.gap_tx, rad_smul, angle_smul hp, abs_of_pos hp, not_le, sub_pos, he]
    exact lt_mul_of_one_lt_left (r.valid.pos _ _) ht

lemma periodic : b.sheet.Periodic b.g b.P :=
  r.period.symm ▸ r.header.setting.periodic

lemma g_period (x) : b.g (x + tx b.P 0) = b.g x := congrFun r.periodic.metric x

lemma gap_period (x : M) : b.sheet.gap (x + tx b.P 0) = b.sheet.gap x := by
  change rad _ - b.sheet.r ((x + tx b.P 0 : M) 0) (angle (sp (x + tx b.P 0))) = _
  rw [sp_add, sp_tx, add_zero, Pi.add_apply, tx_zero]
  change rad _ - (b.sheet.shift b.P).r (x 0) _ = _
  rw [r.periodic.sheet]
  rfl

lemma inside_period (x : M) : x + tx b.P 0 ∈ b.inside ↔ x ∈ b.inside := by
  change b.sheet.gap _ < 0 ↔ _
  rw [r.gap_period]; rfl

lemma closed_period (x : M) : x + tx b.P 0 ∈ b.closedInside ↔ x ∈ b.closedInside := by
  change b.sheet.gap _ ≤ 0 ↔ _
  rw [r.gap_period]; rfl

lemma red_period (t) : b.shell.red (t + b.P) = b.shell.red t := by
  have hs : b.shell.src (t + b.P) = b.shell.src t := by
    rw [r.period]
    exact r.header.periodic_src t
  change (b.sheet.shift b.P).phase t (b.shell.src (t + b.P)) = _
  rw [hs, r.periodic.sheet]
  rfl

lemma punctured_period (x : M) : x + tx b.P 0 ∈ b.punctured ↔ x ∈ b.punctured := by
  change sp _ ≠ (b.shell.red _).1 ↔ _
  rw [Pi.add_apply, tx_zero, sp_add, sp_tx, add_zero, r.red_period]; rfl

lemma heart_period (x : M) : x + tx b.P 0 ∈ b.heart ↔ x ∈ b.heart :=
  and_congr (r.closed_period _) (r.punctured_period _)

end Roof

end

/-! ## Scaling and algebra of the gauge operator -/

lemma scale_pos (x : M) : 0 < scale x := Real.exp_pos _

lemma scale_cd {k : ℕ∞ω} : ContDiff ℝ k scale :=
  (contDiff_const.mul (contDiff_pi.mp contDiff_id 0)).exp

lemma scaled_cd {k : ℕ∞ω} {x : M} {w : M → G} (h : ContDiffAt ℝ k w x) :
    ContDiffAt ℝ k (scaled w) x :=
  scale_cd.contDiffAt.smul h

lemma phys_cd {k : ℕ∞ω} {g : Bichar.Met} {x} (h : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (phys g) x :=
  scaled_cd (ten.contDiff.comp_contDiffAt x h)

lemma mat_phys {g : Bichar.Met} {x} (hs : Sliced (g x)) :
    mat (phys g x) = scale x • g x := by
  unfold phys scaled
  rw [map_smul, mat_ten_of_isSymm hs.isSymm]

lemma phys_slice {g : Bichar.Met} {x} (hs : Sliced (g x)) : Sliced (mat (phys g x)) :=
  (mat_phys hs).symm ▸ hs.smul (scale_pos x)

lemma scaled_gauge (g : Bichar.Met) (X : M → M) :
    scaled (gauge g X) = lieAt (phys g) X :=
  funext fun x => smul_inv_smul₀ (scale_pos x).ne' _

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma j1_add' {f g : M → E} {x} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    j1 (f + g) x = j1 f x + j1 g x :=
  Prod.ext rfl (funext fun _ => pd_add hf hg)

lemma j1_smul' (c : ℝ) (f : M → E) (x) : j1 (c • f) x = c • j1 f x :=
  Prod.ext rfl (funext fun _ => pd_const_smul c)

lemma j1_trans (f : M → E) (x a : M) :
    j1 (fun y => f (y + a)) x = j1 f (x + a) :=
  Prod.ext rfl (funext fun i =>
    congrArg (fun L : M →L[ℝ] E => L (Pi.single i 1)) (fderiv_comp_add_right a))

end

lemma gauge_add (g : Bichar.Met) {X Y : M → M} {x} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) :
    gauge g (X + Y) x = gauge g X x + gauge g Y x := by
  unfold Beat.gauge
  rw [j1_add' hX hY, lie_add, smul_add]

lemma gauge_smul (g : Bichar.Met) (X : M → M) (c : ℝ) (x) :
    gauge g (c • X) x = c • gauge g X x := by
  unfold Beat.gauge
  rw [j1_smul', lie_smul, smul_comm]

lemma gauge_shift {g : Bichar.Met} {a : M} (hg : ∀ x : M, g (x + a) = g x)
    (X : M → M) (x : M) :
    gauge g X (x + a) = gauge g (fun y => X (y + a)) x := by
  have hs (y) : scale (y + a) = scale y * scale a := by
    simp only [scale, Pi.add_apply, mul_add, Real.exp_add]
  have e : (fun y => phys g (y + a)) = scale a • phys g := by
    funext y
    simp only [phys, scaled, hs, hg, Pi.smul_apply]
    rw [mul_comm, mul_smul]
  unfold Beat.gauge
  rw [j1_trans, ← j1_trans (phys g), e, j1_smul', hs]
  change _ • lieL (_ • _) _ = _ • lieL _ _
  rw [map_smul, _root_.smul_apply, mul_inv, mul_smul, inv_smul_smul₀ (scale_pos a).ne']

variable {e : Cal.Env} {n : ℕ} {b : Scope e n}

namespace Front

variable {w v : M → G} {X Y : M → M} {c d : ℝ} (h : Front b w X c)
include h

lemma cd {x} (hx : x ∈ b.inside) : ContDiffAt ℝ ∞ X x := (h.sm x hx).self_of_nhds

lemma diff {x} (hx : x ∈ b.inside) : DifferentiableAt ℝ X x :=
  (h.cd hx).differentiableAt (by simp)

lemma add (h' : Front b v Y d) : Front b (w + v) (X + Y) (c + d) where
  sm x hx := ((h.sm x hx).and (h'.sm x hx)).mono fun _ hy => hy.1.add hy.2
  eq x hx := by
    rw [Pi.add_apply, h.eq x hx, h'.eq x hx, gauge_add _ (h.diff hx) (h'.diff hx), add_smul]
    abel

lemma smul (t : ℝ) : Front b (t • w) (t • X) (t * c) where
  sm x hx := (h.sm x hx).mono fun _ hy => contDiffAt_const.smul hy
  eq x hx := by
    rw [Pi.smul_apply, h.eq x hx, smul_add, gauge_smul, mul_smul]

lemma physical {x} (hx : x ∈ b.inside) :
    scaled w x = lieAt (phys b.g) X x + c • phys b.g x := by
  rw [← scaled_gauge, scaled, h.eq x hx, smul_add, smul_comm _ c]
  rfl

variable [Cal.SiteCore] [Cal.HeaderFace] (r : Roof b)
include r

lemma shift : Front b (fun x => w (x + tx b.P 0)) (fun x => X (x + tx b.P 0)) c where
  sm x hx := (r.open_inside.eventually_mem hx).mono fun y hy =>
    (h.cd ((r.inside_period y).mpr hy)).comp y (contDiffAt_id.add contDiffAt_const)
  eq x hx := by
    rw [h.eq _ ((r.inside_period x).mpr hx), r.g_period, gauge_shift r.g_period]

lemma congr (he : EqOn X Y b.inside) : Front b w Y c := by
  have e {x} (hx : x ∈ b.inside) : X =ᶠ[𝓝 x] Y := he.eventuallyEq_of_mem (r.open_inside.mem_nhds hx)
  refine ⟨fun x hx => (r.open_inside.eventually_mem hx).mono fun y hy =>
    (h.cd hy).congr_of_eventuallyEq (e hy).symm, fun x hx => ?_⟩
  rw [h.eq x hx]
  unfold Beat.gauge
  rw [j1_congr (e hx)]

end Front

namespace Roof

variable [Cal.SiteCore] [Cal.HeaderFace] (r : Roof b)
include r

/-- If derivative of Z given by affine-linear systems in the interior,
and coefficients continue through the radial closure, extend Z. -/
theorem radial {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} (hk : 1 ≤ k)
    (Z : M → E) (A : M → Fin 4 → E × F →L[ℝ] E) (B : M → F)
    (hZ : ∀ x ∈ b.inside, ContDiffAt ℝ k Z x)
    (hA : ∀ x ∈ b.closedInside, ContDiffAt ℝ k A x)
    (hB : ∀ x ∈ b.closedInside, ContDiffAt ℝ k B x)
    (hd : ∀ x ∈ b.inside, ∀ i, pd i Z x = A x i (Z x, B x)) :
    ∃ W, EqOn Z W b.inside ∧ ∀ x ∈ b.closedInside, ContDiffAt ℝ k W x := by
  let L (z : ℝ × M) := ∑ i, endDir z.2 i • A (spoke z) i
  have hL (x) (hx : x ∈ b.closedInside) (t) (ht : t ∈ Icc 0 1) :
      ContDiffAt ℝ k L (t, x) :=
    ContDiffAt.sum fun i _ =>
      (contDiffAt_pi.mp (endDir_cd.comp_contDiffAt _ contDiffAt_snd) i).smul
        (contDiffAt_pi.mp
          ((hA _ (r.spoke_mem sub_closed Subset.rfl hx ht)).comp _ spoke_cd.contDiffAt) i)
  have ha (x) : ContDiffAt ℝ k (fun y : M => Z (center (y 0))) x :=
    (hZ _ (r.center_in (x 0))).comp (f := fun y : M => center (y 0)) x
      (center_cd.comp_contDiffAt (f := fun y : M => y 0) x
        (contDiffAt_pi.mp (contDiffAt_id (x := x)) 0))
  obtain ⟨W, hW, he⟩ := walk hk _ L (B ∘ spoke) (fun x _ => ha x) hL
    (fun x hx t ht => (hB _ (r.spoke_mem sub_closed Subset.rfl hx ht)).comp _ spoke_cd.contDiffAt)
  refine ⟨W, fun x hx => ?_, hW⟩
  have sol (t : ℝ) (ht : t ∈ Icc 0 1) :
      HasDerivAt (fun s => Z (spoke (s, x))) (L (t, x) (Z (spoke (t, x)), B (spoke (t, x)))) t := by
    have hm := r.spoke_mem Subset.rfl sub_closed hx ht
    have hz := (hZ _ hm).differentiableAt (by exact_mod_cast (show k ≠ 0 by omega))
    have g := hz.hasFDerivAt.comp_hasDerivAt (f := fun s => spoke (s, x)) t (spoke_deriv x t)
    rw [fderiv_apply_eq_sum_pd] at g
    simp_rw [hd _ hm] at g
    simp only [L, _root_.sum_apply, _root_.smul_apply]
    exact g
  simpa only [spoke_one] using
    (he x (sub_closed hx) _ (congrArg Z (spoke_zero x)) sol).symm

omit [Cal.HeaderFace] in
lemma det {x} (hx : x ∈ b.closedInside) : (mat (phys b.g x)).det ≠ 0 :=
  (phys_slice (r.sliced x hx).self_of_nhds).det_ne

lemma extend {k : ℕ} (hk : 1 ≤ k) {w X c} (h : Front b w X c)
    (hg : ∀ x ∈ b.closedInside, ContDiffAt ℝ (k+2) b.g x)
    (hw : ∀ x ∈ b.closedInside, ContDiffAt ℝ (k+1) w x) :
    ∃ Y, Front b w Y c ∧ ∀ x ∈ b.closedInside, ContDiffAt ℝ k Y x := by
  let g := phys b.g
  let S := scaled w - c • g
  have hs {x} (hx : x ∈ b.closedInside) : ContDiffAt ℝ (k+1) S x :=
    (scaled_cd (hw x hx)).sub
      (contDiffAt_const.smul ((phys_cd (hg x hx)).of_le (by gcongr; decide)))
  have hA (x) (hx : x ∈ b.closedInside) :
      ContDiffAt ℝ k (prolong ∘ j2 g) x :=
    ((prolong_ok.cd (q := j2 g x) (r.det hx)).of_le
      (by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤))).comp x
      (j2_cd (phys_cd (hg x hx)) le_rfl)
  have hd (x) (hx : x ∈ b.inside) (i) :
      pd i (j1 X) x = (prolong ∘ j2 g) x i (j1 X x, grad S x) := by
    have he : S =ᶠ[𝓝 x] lieAt g X :=
      (r.open_inside.eventually_mem hx).mono fun y hy => sub_eq_iff_eq_add.mpr (h.physical hy)
    have ge : grad S x = grad (lieAt g X) x := congrArg Prod.snd (j1_congr he)
    rw [ge]
    exact prolong_ok.eq ((phys_cd (hg x (sub_closed hx))).of_le le_add_self)
      (r.det (sub_closed hx)) ((h.cd hx).of_le (by decide)) i
  obtain ⟨W, he, hc⟩ := r.radial hk (j1 X) _ (grad S)
    (fun x hx => j1_cd (h.cd hx) (by exact_mod_cast (le_top : (k : ℕ∞) + 1 ≤ ⊤))) hA
    (fun x hx => (j1_cd (hs hx) le_rfl).snd) hd
  exact ⟨fun y => (W y).1, h.congr r (fun _ hx => congrArg Prod.fst (he hx)),
    fun x hx => (hc x hx).fst⟩

end Roof

/-! ## Anchor and connectedness around tents -/

def Anchor (g : M → G) (K : Set M) : Prop :=
  ∃ U ⊆ K, U.Nonempty ∧ IsOpen U ∧ Coord.NoHomothety (mat ∘ g) U

lemma Anchor.mono {g} {K K' : Set M} (h : Anchor g K) (hs : K ⊆ K') :
    Anchor g K' := by
  obtain ⟨U, hU, more⟩ := h
  exact ⟨U, hU.trans hs, more⟩

lemma chamber_phys (b : Scope e n) :
    mat ∘ phys b.g = Coord.pullback Cyl.ofI (Cyl.met b.shell.g) := by
  funext x
  have hs : (b.g x).IsSymm := Cyl.back_symm ..
  change mat (scale x • ten (b.g x)) = _
  rw [map_smul, mat_ten_of_isSymm hs, scale,
    show -2 * x 0 = 2 * Cyl.scaleLog .i x from (by change _ = 2 * (-1 * _); ring)]
  exact Cyl.exp_back ..

open Metric

namespace Roof

variable [Cal.SiteCore] [Cal.HeaderFace] (r : Roof b)
include r

lemma inner {x : M} (hx : rad (sp x) ≤ 0.0995) : x ∈ b.inside :=
  sub_neg.mpr (hx.trans_lt (r.header.front.band _ _).1)

lemma tube {x : M} (hx : rad (sp x) ≤ e.farm.rho) : x ∈ b.inside :=
  r.inner (hx.trans (r.header.farm.rho_lt.le.trans (by norm_num)))

lemma tent_sub : e.safety.tent ⊆ b.inside :=
  fun _ hx => r.tube (r.safety.tube_tent _ hx).le

lemma boundary_free : ∃ x ∈ b.heart \ e.safety.tent, x ∈ closure b.closedInsideᶜ := by
  obtain ⟨x, hx, he⟩ := r.boundary
  have hn : closure b.closedInsideᶜ ⊆ b.insideᶜ :=
    closure_minimal (compl_subset_compl.mpr sub_closed) r.open_inside.isClosed_compl
  exact ⟨x, ⟨hx, fun h => hn he (r.tent_sub h)⟩, he⟩

lemma anchor : Anchor (phys b.g) (b.inside \ e.safety.tent) := by
  let y := (0.099 : ℝ) • angle 0
  have hy : rad y = 0.099 := by norm_num [y, rad_smul]
  obtain ⟨d, hd, hd', hw⟩ := r.innerWard y hy
  refine ⟨ball (tx 0 y) d, ?_, nonempty_ball.mpr hd, isOpen_ball, chamber_phys b ▸ hw⟩
  intro x hx
  have hn : ‖sp x - y‖ ≤ 0.00001 := by
    have h := (dist_sp_le x (tx 0 y)).trans (mem_ball.mp hx).le
    rw [sp_tx, dist_eq_norm] at h
    exact h.trans hd'
  have hl : |rad (sp x) - 0.099| ≤ 2 * 0.00001 := by
    rw [← hy]
    exact (abs_rad_sub_rad_le _ _).trans ((rad_le _).trans
      (mul_le_mul (by rw [Real.sqrt_le_iff]; norm_num) hn (norm_nonneg _) (by norm_num)))
  obtain ⟨h₁, h₂⟩ := abs_le.mp hl
  exact ⟨r.inner (by linarith), fun ht =>
    not_lt.mpr (by linarith) ((r.safety.tube_tent _ ht).trans r.header.farm.rho_lt)⟩

end Roof

lemma ring_conn (q : M) {r R : ℝ} (hr : 0 ≤ r) (hR : r < R) :
    IsConnected (ball q R \ closedBall q r) := by
  have hrank : 1 < Module.rank ℝ M := by
    rw [← Module.finrank_eq_rank, Module.finrank_fin_fun]
    norm_num
  have hs := (isConnected_Ioo hR).prod (isConnected_sphere hrank 0 zero_le_one)
  let f (z : ℝ × M) := z.1 • z.2 + q
  have hf : Continuous f := (continuous_fst.smul continuous_snd).add continuous_const
  convert hs.image f hf.continuousOn using 1
  ext x
  simp only [Set.mem_sdiff, mem_ball, mem_closedBall, not_le, dist_eq_norm]
  constructor
  · rintro ⟨h, h'⟩
    have hp := hr.trans_lt h'
    refine ⟨(‖x-q‖, ‖x-q‖⁻¹ • (x-q)), ⟨⟨h', h⟩, ?_⟩, ?_⟩
    · simp [norm_smul, hp.ne']
    · simp [f, smul_inv_smul₀ hp.ne']
  · rintro ⟨⟨t, y⟩, ⟨⟨ht, ht'⟩, hy⟩, rfl⟩
    have hy' : ‖y‖ = 1 := by simpa using hy
    have ht₀ : 0 < t := hr.trans_lt ht
    have : ‖f (t, y) - q‖ = t := by simp [f, norm_smul, hy', abs_of_pos ht₀]
    rw [this]; exact ⟨ht', ht⟩

lemma excise {D ι : Type*} [TopologicalSpace D] {K T : Set D}
    (hk : IsPreconnected K) (ht : IsClosed T) (B : ι → Set D)
    (cover : ∀ x ∈ T, ∃ i, x ∈ B i)
    (sub : ∀ i, B i ⊆ K) (op : ∀ i, IsOpen (B i))
    (sep : ∀ i j x, x ∈ B i → x ∈ B j → i = j)
    (rim : ∀ i, IsConnected (B i \ T)) : IsPreconnected (K \ T) := by
  intro u v hu hv huv hU hV
  let E (s : Set D) : Set D := (s \ T) ∪ ⋃ i, ⋃ (_ : ((B i \ T) ∩ s).Nonempty), B i
  have openE {s} (hs : IsOpen s) : IsOpen (E s) :=
    (hs.sdiff ht).union (isOpen_iUnion fun i => isOpen_iUnion fun _ => op i)
  have hits {s} (hs : ((K \ T) ∩ s).Nonempty) : (K ∩ E s).Nonempty := by
    obtain ⟨x, ⟨hx, hxt⟩, hxs⟩ := hs
    exact ⟨x, hx, .inl ⟨hxs, hxt⟩⟩
  have cov : K ⊆ E u ∪ E v := by
    intro x hx
    by_cases h : x ∈ T
    · obtain ⟨i, hi⟩ := cover x h
      obtain ⟨y, hy⟩ := (rim i).nonempty
      rcases huv ⟨sub i hy.1, hy.2⟩ with h' | h'
      · exact .inl (.inr (mem_iUnion₂.mpr ⟨i, ⟨y, hy, h'⟩, hi⟩))
      · exact .inr (.inr (mem_iUnion₂.mpr ⟨i, ⟨y, hy, h'⟩, hi⟩))
    · exact (huv ⟨hx, h⟩).imp (fun h' => .inl ⟨h', h⟩) (fun h' => .inl ⟨h', h⟩)
  obtain ⟨x, hx, h₁, h₂⟩ := hk _ _ (openE hu) (openE hv) cov (hits hU) (hits hV)
  by_cases h : ∃ i, x ∈ B i
  · obtain ⟨i, hi⟩ := h
    have meet {s} (hs : x ∈ E s) : ((B i \ T) ∩ s).Nonempty := by
      rcases hs with hs | hs
      · exact ⟨x, ⟨hi, hs.2⟩, hs.1⟩
      obtain ⟨j, hne, hj⟩ := mem_iUnion₂.mp hs
      exact sep j i x hj hi ▸ hne
    have hb : B i \ T ⊆ K \ T := sdiff_subset_sdiff (sub i) Subset.rfl
    obtain ⟨z, hz, hz'⟩ := (rim i).isPreconnected _ _ hu hv (hb.trans huv) (meet h₁) (meet h₂)
    exact ⟨z, hb hz, hz'⟩
  · have self {s} (hs : x ∈ E s) : x ∈ s \ T := hs.resolve_right (fun hs => by
      obtain ⟨i, -, hi⟩ := mem_iUnion₂.mp hs
      exact h ⟨i, hi⟩)
    exact ⟨x, ⟨hx, (self h₁).2⟩, (self h₁).1, (self h₂).1⟩

/-- Simultaneous choice of tent dimensions. -/
structure Layout (b : Scope e n) where
  K : ℝ
  r : ℝ
  C : Set M
  shape : e.safety.Shape e.farm b.shell K r C

lemma Roof.layout [Cal.SiteCore] (r : Roof b) : Nonempty (Layout b) := by
  obtain ⟨K, r, C, h⟩ := r.safety.shape
  exact ⟨⟨K, r, C, h⟩⟩

namespace Layout

variable (l : Layout b)

def radius : ℝ := l.r * l.K^2

lemma lt_radius : l.r < l.radius :=
  lt_mul_of_one_lt_right l.shape.pos (one_lt_pow₀ (by linarith [l.shape.large]) (by decide))

def room (q : l.C) : Set M := ball q.val l.radius

lemma open_room (q) : IsOpen (l.room q) := isOpen_ball

lemma tube {q : l.C} {x} (hx : x ∈ l.room q) : rad (sp x) < e.farm.rho :=
  l.shape.tube _ q.2 _ (ball_subset_closedBall hx)

lemma sub [Cal.SiteCore] [Cal.HeaderFace] (r : Roof b) (q : l.C) :
    l.room q ⊆ b.inside := fun _ hx => r.tube (l.tube hx).le

lemma tents (x) : x ∈ e.safety.tent ↔ ∃ q : l.C, x ∈ closedBall q.val l.r := by
  rw [l.shape.balls, mem_iUnion₂]
  simp

lemma sep (p q : l.C) (x) (hp : x ∈ l.room p) (hq : x ∈ l.room q) : p = q := by
  refine Subtype.ext (of_not_not fun h => ?_)
  have small : dist p.val q.val < l.radius + l.radius :=
    (dist_triangle _ x _).trans_lt (add_lt_add (mem_ball'.mp hp) (mem_ball.mp hq))
  have lt := (l.shape.sep _ p.2 _ q.2 h).trans small
  apply not_le.mpr lt
  rw [← mul_two, pow_succ, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith [l.shape.large])
    (l.shape.pos.trans l.lt_radius).le

lemma room_mem {q : l.C} {x} (hx : x ∈ closedBall q.val l.r) : x ∈ l.room q :=
  closedBall_subset_ball l.lt_radius hx

lemma single {q : l.C} {x} (hx : x ∈ l.room q) :
    x ∈ e.safety.tent ↔ x ∈ closedBall q.val l.r := by
  rw [l.tents]
  refine ⟨?_, fun h => ⟨q, h⟩⟩
  rintro ⟨p, hp⟩
  exact (l.sep p q x (l.room_mem hp) hx) ▸ hp

lemma rim (q : l.C) : IsConnected (l.room q \ e.safety.tent) := by
  have : l.room q \ e.safety.tent = l.room q \ closedBall q.val l.r :=
    Set.ext fun _ => and_congr_right fun hx => not_congr (l.single hx)
  rw [this]
  exact ring_conn _ l.shape.pos.le l.lt_radius

end Layout

lemma Roof.pc_free [Cal.SiteCore] [Cal.HeaderFace] (r : Roof b)
    {K : Set M} (hK : b.inside ⊆ K) (hK' : K ⊆ b.closedInside) :
    IsPreconnected (K \ e.safety.tent) := by
  obtain ⟨l⟩ := r.layout
  refine excise (r.pc hK hK') r.safety.closed_tent l.room ?_ (fun q => (l.sub r q).trans hK)
    l.open_room l.sep l.rim
  intro x hx
  obtain ⟨q, hq⟩ := (l.tents x).mp hx
  exact ⟨q, l.room_mem hq⟩

open SmoothBranching.Bichar in
/-- Convert safety bound (ray velocities) to a blunt finite-propagation bound. -/
lemma Layout.speed [Cal.SiteCore] [Cal.HeaderFace] (l : Layout b) (r : Roof b)
    {q : l.C} {x} (hx : x ∈ l.room q)
    (v : M) (hv : 0 < v 0) (ht : bil (mat (phys b.g x)) v v < 0) :
    ‖sp v‖ ≤ l.K * v 0 := by
  have hs := (r.sliced x (sub_closed (l.sub r _ hx))).self_of_nhds
  rw [mat_phys hs, smul_bil] at ht
  have hc := hs.causal_iff.mpr
    ⟨(neg_of_mul_neg_right ht (scale_pos x).le).le, hv.le⟩
  have h (p : V 3) (hp : p ≠ 0) : (p ⬝ᵥ Bichar.vel (b.g x) p) * v 0 ≤ p ⬝ᵥ sp v := by
    rw [dot_vel hs hp, dotProduct_comm p, ← dot_tx_zero, dotProduct_comm v]
    exact hs.minSpeed_le _ hc
  have hk : 0 ≤ l.K := le_trans (by norm_num) l.shape.large
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hk hv.le)).mpr fun i => ?_
  have hn (p : V 3) (hp : p ≠ 0) : |Bichar.vel (b.g x) p i| ≤ l.K :=
    (pi_norm_le_iff_of_nonneg hk).mp (l.shape.speed x (l.tube hx).le p hp) i
  have hi : (Pi.single i 1 : V 3) ≠ 0 := fun e => by simpa using congrFun e i
  rw [Real.norm_eq_abs, abs_le, ← neg_mul]
  constructor
  · have a := h _ hi
    rw [single_one_dotProduct, single_one_dotProduct] at a
    exact le_trans (mul_le_mul_of_nonneg_right (abs_le.mp (hn _ hi)).1 hv.le) a
  · have a := h _ (neg_ne_zero.mpr hi)
    simp only [neg_dotProduct, single_one_dotProduct, neg_mul, neg_le_neg_iff] at a
    exact a.trans (mul_le_mul_of_nonneg_right (abs_le.mp (hn _ (neg_ne_zero.mpr hi))).2 hv.le)

end Geometry

/-!
# Wave reduction algebra

We write K for twice the symmetrized covariant derivative on covectors;
C is a first order gauge condition. By symbol tests we exhibit two wave
operators in the following combinations:

* –C K;
* Dewitt⁻¹ E' − K C.

These pointwise jet calculations will be used on distribution representatives.
-/

namespace Symbols

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def sym (z : M) (v : E) : Jet1 E := (0, fun i => z i • v)
def wave (z : M) (v : E) : Jet2 E := (0, fun i j => (z i * z j) • v)

/-- Polarization. -/
lemma by_wave (L L' : Jet2 E →ₗ[ℝ] F)
    (hl : ∀ j, L (j, 0) = L' (j, 0))
    (hq : ∀ z v, L (wave z v) = L' (wave z v))
    (j : Jet2 E) (hs : ∀ i k, j.2 i k = j.2 k i) :
    L j = L' j := by
  let cross (a b : M) (v : E) := wave (a + b) v - wave a v - wave b v
  have fst (a b v) : (cross a b v).1 = 0 := by simp [cross, wave]
  have snd (a b v i k) :
      (cross a b v).2 i k = (a i * b k) • v + (b i * a k) • v := by
    simp only [cross, wave, Prod.snd_sub, Pi.sub_apply, Pi.add_apply,
      add_mul, mul_add, add_smul]
    abel
  let e (i : Fin 4) : M := Pi.single i 1
  have he : j + j = (j.1 + j.1, 0) + ∑ i, ∑ k, cross (e i) (e k) (j.2 i k) := by
    refine Prod.ext ?_ (funext fun i => funext fun k => ?_)
    · simp [Prod.fst_sum, fst]
    · simp [Prod.snd_sum, Finset.sum_apply, snd, Finset.sum_add_distrib, e, Pi.single_apply]
      rw [hs i k]
  apply (smul_right_injective F (two_ne_zero : (2 : ℝ) ≠ 0))
  dsimp only
  rw [two_smul ℝ, two_smul ℝ, ← map_add, ← map_add, he]
  simp only [cross, map_add, map_sum, map_sub, hl, hq]

/-- Formal first jet of an order-one operation. -/
def step (A : M → Jet1 E →L[ℝ] F) (x : M) : Jet2 E →ₗ[ℝ] Jet1 F where
  toFun j := (A x j.1, fun i => pd i A x j.1 + A x (j.1.2 i, j.2 i))
  map_add' := by
    intro j k
    refine Prod.ext (map_add ..) (funext fun i => ?_)
    simp only [Prod.snd_add, Prod.fst_add, map_add, Pi.add_apply, ← Prod.mk_add_mk]
    exact add_add_add_comm ..
  map_smul' := by
    intro c j
    refine Prod.ext (map_smul ..) (funext fun i => ?_)
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
      ← Prod.smul_mk, map_smul, smul_add]

variable {A : V 4 → Jet1 E →L[ℝ] F} {x : V 4}

lemma step_apply (h : DifferentiableAt ℝ A x) {f} (hf : ContDiffAt ℝ 2 f x) :
    step A x (j2 f x) = j1 (fun y => A y (j1 f y)) x := by
  refine Prod.ext rfl (funext fun i => ?_)
  symm
  change pd i (fun y => A y (j1 f y)) x = _
  rw [pd_clm_apply h ((j1_cd (m := 1) hf le_rfl).differentiableAt one_ne_zero), dj hf]
  rfl

lemma step_cd (h : ContDiffAt ℝ ∞ A x) (j) :
    ContDiffAt ℝ ∞ (fun y => step A y j) x :=
  (h.clm_apply contDiffAt_const).prodMk (contDiffAt_pi.mpr fun i =>
    ((h.pd i (by simp)).clm_apply contDiffAt_const).add (h.clm_apply contDiffAt_const))

lemma step_wave (z v) :
    step A x (wave z v) = sym z (A x (sym z v)) := by
  refine Prod.ext (map_zero _) (funext fun i => ?_)
  change pd i A x 0 + A x (0, fun j => _ • v) = z i • A x (sym z v)
  rw [← map_smul, map_zero, zero_add]
  exact congrArg (A x) (Prod.ext (smul_zero _).symm (funext fun j => mul_smul ..))

variable {I : Type} [Fintype I]

open LinearMap

local notation "H" => (I → ℝ)

open Classical in
/-- Read off lower order coefficients of a would-be wave operator. -/
def reduce (a : Mat 4 4) (L : Jet2 H →ₗ[ℝ] H) : LC I ℝ :=
  (a, fun i => toMatrix' ((-L) ∘ₗ inl .. ∘ₗ inr .. ∘ₗ LinearMap.single ℝ (fun _ => H) i),
    toMatrix' ((-L) ∘ₗ inl .. ∘ₗ inl ..))

open Classical in
lemma reduce_cd {a : M → Mat 4 4} {L : M → Jet2 H →ₗ[ℝ] H}
    (ha : ContDiffAt ℝ ∞ a x) (h : ∀ j, ContDiffAt ℝ ∞ (fun y => L y j) x) :
    ContDiffAt ℝ ∞ (fun y => reduce (a y) (L y)) x := by
  unfold reduce
  refine ha.prodMk (ContDiffAt.prodMk
    (contDiffAt_pi.mpr fun i => contDiffAt_matrix.mpr fun r s => ?_)
    (contDiffAt_matrix.mpr fun r s => ?_))
  all_goals
    simp only [toMatrix'_apply, LinearMap.comp_apply]
    exact contDiffAt_pi.mp (h _).neg r

lemma reduce_lower (a : Mat 4 4) (L : Jet2 H →ₗ[ℝ] H) (j : Jet1 H) :
    (reduce a L).lower j = -L (j, 0) := by
  let inj := (-L) ∘ₗ inl ..
  simp only [LC.lower, reduce, LC.b, LC.c, toMatrix'_mulVec]
  change (∑ i, inj (0, Pi.single i (j.2 i))) + inj (j.1, 0) = inj j
  rw [← map_sum, ← map_add]
  exact congrArg inj
    (Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, Finset.univ_sum_single]))

lemma reduce_eval (a : Mat 4 4) (L : Jet2 H →ₗ[ℝ] H)
    (hq : ∀ z v, L (wave z v) = -((z ⬝ᵥ a *ᵥ z) • v)) {f} (hf : ContDiffAt ℝ 2 f x) :
    (reduce a L).resid (j2 f x) = L (j2 f x) := by
  refine by_wave (LC.residL I ℝ (reduce a L)).toLinearMap L ?_ ?_ _ (pd_comm hf)
  · intro j
    change -(boxJet a 0 + (reduce a L).lower j) = _
    rw [reduce_lower]
    simp [boxJet]
  · intro z v
    change -(boxJet a (fun i k => (z i * z k) • v) + (reduce a L).lower 0) = _
    rw [hq, reduce_lower, show ((0, 0) : Jet2 H) = 0 from rfl, map_zero, neg_zero, add_zero]
    simp only [boxJet, mulVec, dotProduct, Finset.mul_sum, Finset.sum_smul]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [smul_smul, mul_left_comm])

end Symbols

open Symbols

/-! ## Order-one operators -/

def kJet (g : M → G) (x : M) : Jet1 M →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    { toFun := fun j => (-2 : ℝ) • killing (j1 g x) j
      map_add' := fun j k => by
        simp only [killing, Prod.fst_add, Prod.snd_add, Pi.add_apply, mulVec_add,
          Finset.sum_add_distrib, add_sub_add_comm, smul_add]
      map_smul' := fun c j => by
        simp only [RingHom.id_apply, killing, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          mulVec_smul, ← Finset.smul_sum, ← smul_sub]
        rw [smul_comm] }

def cJet (g : M → G) (x : M) : Jet1 G →L[ℝ] M :=
  LinearMap.toContinuousLinearMap
    { toFun := fun j => ∑ i, lorenz (g x) (Pi.single i 1) *ᵥ j.2 i
      map_add' := fun j k => by
        simp only [Prod.snd_add, Pi.add_apply, mulVec_add, Finset.sum_add_distrib]
      map_smul' := fun c j => by
        simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, mulVec_smul, Finset.smul_sum] }

def kill (g : M → G) (Y : M → M) (x : M) : G := kJet g x (j1 Y x)

def condition (g : M → G) (S : M → G) (x : M) : M := cJet g x (j1 S x)

variable {g h : M → G} {x : M}

/-- Point regularity of a nondegenerate tensor. -/
structure Regular (g : M → G) (x : M) : Prop where
  cd : ContDiffAt ℝ ∞ g x
  det : (mat (g x)).det ≠ 0

lemma Regular.k_cd (hg : Regular g x) : ContDiffAt ℝ ∞ (kJet g) x :=
  clm_cd fun _ => contDiffAt_const.smul (killing_cd (j1_cd hg.cd (by simp))
    contDiffAt_const hg.det)

lemma Regular.c_cd (hg : Regular g x) : ContDiffAt ℝ ∞ (cJet g) x :=
  clm_cd fun j => by
    change ContDiffAt ℝ ∞ (fun y => ∑ i, lorenz (g y) (Pi.single i 1) *ᵥ j.2 i) x
    exact ContDiffAt.sum fun _ _ =>
      (lorenz_cd hg.cd contDiffAt_const hg.det).matrix_mulVec contDiffAt_const

lemma k_sym (z v) : kJet g x (sym z v) = symGauge z *ᵥ v := by
  change (-2 : ℝ) • killing _ (0, _) = _
  refine ten_ext fun i j => ?_
  simp only [Pi.smul_apply, killing_ix, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, smul_eq_mul, symGauge_ix]
  ring

lemma c_sym (z v) : cJet g x (sym z v) = lorenz (g x) z *ᵥ v := by
  conv_rhs => rw [← sum_lorenz (g x) z]
  change ∑ i, lorenz _ (Pi.single i 1) *ᵥ (z i • v) = _
  rw [sum_mulVec]
  simp only [mulVec_smul, smul_mulVec]

/-! ## Wave on covectors -/

def covOp (g h : M → G) (x : M) : Jet2 M →ₗ[ℝ] M :=
  -((cJet h x).toLinearMap ∘ₗ step (kJet g) x)

def covWave (g h : M → G) (x : M) : LC (Fin 4) ℝ :=
  reduce (mat (h x))⁻¹ (covOp g h x)

lemma Regular.inv_cd (hg : Regular g x) :
    ContDiffAt ℝ ∞ (fun y => (mat (g y))⁻¹) x :=
  (contDiffAt_matrix_inv hg.det).comp x (mat.contDiff.comp_contDiffAt x hg.cd)

lemma covWave_cd (hg : Regular g x) (hh : Regular h x) :
    ContDiffAt ℝ ∞ (covWave g h) x :=
  reduce_cd hh.inv_cd fun j => (hh.c_cd.clm_apply (step_cd hg.k_cd j)).neg

lemma covWave_eq (hg : Regular g x) (hh : Regular h x) {Y} (hY : ContDiffAt ℝ 2 Y x) :
    (covWave g h x).resid (j2 Y x) = -condition h (kill g Y) x := by
  unfold covWave
  rw [reduce_eval _ _ _ hY]
  · change -cJet h x (step _ x _) = _
    rw [step_apply (hg.k_cd.differentiableAt (by simp)) hY]
    rfl
  · intro z v
    change -cJet h x (step _ x _) = _
    rw [step_wave, k_sym, c_sym, mulVec_mulVec, lorenz_symGauge hh.det, smul_mulVec,
      one_mulVec]
    rfl

/-! ## Wave on symmetric two-tensors -/

def eJet (g : M → G) (x : M) : Jet2 G →L[ℝ] G :=
  fderiv ℝ (ein 0) (j2 g x)

def linear (g : M → G) (S : M → G) (x : M) : G :=
  eJet g x (j2 S x)

lemma Regular.e_cd (hg : Regular g x) : ContDiffAt ℝ ∞ (eJet g) x :=
  ((ein_cd (n := ∞) contDiffAt_const contDiffAt_id
    (x := j2 g x) hg.det).fderiv_right (by simp)).comp x (j2_cd hg.cd (by decide))

lemma Regular.e_wave (hg : Regular g x) (z v) :
    eJet g x (wave z v) = -(einSymbol (g x) z *ᵥ v) := by
  rw [eJet, wave, fderiv_ein_hess _ (j2 g x) hg.det]
  simp only [einSymbol_eq, sum_mulVec, mulVec_smul, smul_mulVec]
  rfl

lemma Regular.dw_cd (hg : Regular g x) :
    ContDiffAt ℝ ∞ (fun y => (dewitt (g y))⁻¹) x :=
  (contDiffAt_matrix_inv (dewitt_det hg.det)).comp x (dewitt_cd hg.cd hg.det)

def tenOp (g : M → G) (x : M) : Jet2 G →ₗ[ℝ] G :=
  ((dewitt (g x))⁻¹).mulVecLin ∘ₗ (eJet g x).toLinearMap -
    (kJet g x).toLinearMap ∘ₗ step (cJet g) x

def tenWave (g : M → G) (x : M) : LC (Fin 10) ℝ :=
  reduce (mat (g x))⁻¹ (tenOp g x)

lemma tenWave_cd (hg : Regular g x) : ContDiffAt ℝ ∞ (tenWave g) x :=
  reduce_cd hg.inv_cd fun j =>
    (hg.dw_cd.matrix_mulVec (hg.e_cd.clm_apply contDiffAt_const)).sub
      (hg.k_cd.clm_apply (step_cd hg.c_cd j))

lemma tenWave_eq (hg : Regular g x) {S} (hS : ContDiffAt ℝ 2 S x) :
    (tenWave g x).resid (j2 S x) =
      ((dewitt (g x))⁻¹ *ᵥ linear g S x) - kill g (condition g S) x := by
  unfold tenWave
  rw [reduce_eval _ _ _ hS]
  · change (_ *ᵥ eJet g x _) - kJet g x (step _ x _) = _
    rw [step_apply (hg.c_cd.differentiableAt (by simp)) hS]
    rfl
  · intro z v
    change (_ *ᵥ eJet g x _) - kJet g x (step _ x _) = _
    rw [step_wave, c_sym, k_sym, hg.e_wave, mulVec_neg, mulVec_mulVec, mulVec_mulVec,
      inv_dewitt_einSymbol hg.det, sub_mulVec, smul_mulVec, one_mulVec, neg_sub,
      sub_right_comm, sub_self, zero_sub]
    rfl

/-! ## Euclidean choice -/

def eu : M → G := fun _ => ten 1

lemma mat_eu (x) : mat (eu x) = 1 := mat_ten_of_isSymm (by simp)

lemma regular_eu (x) : Regular eu x := ⟨contDiffAt_const, by simp [mat_eu]⟩

lemma covWave_eu (g x) : (covWave g eu x).a = 1 := by
  change (mat (eu x))⁻¹ = 1
  rw [mat_eu, inv_one]

lemma spacelike (z : M) (hz : z ≠ 0) : z ⬝ᵥ ((1 : Mat 4 4) *ᵥ z) ≠ 0 := by
  simpa using hz

/-- Embedding to test regularity from scalar gradient. -/
def gradCell (e : M) : M →L[ℝ] G :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => symGauge z *ᵥ e
      map_add' := by intros; rw [symGauge_add, add_mulVec]
      map_smul' := by intros; rw [symGauge_smul, smul_mulVec, RingHom.id_apply] }

lemma kill_eu (v : M) {f : M → ℝ} (hf : DifferentiableAt ℝ f x) :
    kill eu (fun y => f y • v) x = gradCell v (grad f x) := by
  have h0 (i : Fin 4) : (j1 eu x).2 i = 0 := pd_const _
  have gz (i j k : Fin 4) : chr (j1 eu x) k (ix i j) = 0 := by
    simp [chr_ix, h0]
  have hd (i) : (j1 (fun y => f y • v) x).2 i = grad f x i • v := pd_smul_const hf _
  change (-2 : ℝ) • killing _ _ = symGauge _ *ᵥ v
  refine ten_ext fun i j => ?_
  simp only [Pi.smul_apply, killing_ix, gz, zero_mul, Finset.sum_const_zero, hd,
    smul_eq_mul, symGauge_ix]
  ring

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Port.Tent
