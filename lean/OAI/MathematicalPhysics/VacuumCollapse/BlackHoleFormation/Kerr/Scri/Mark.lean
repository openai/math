module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Fly
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Power
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManAscoli
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri.Vacuum
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEEvolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth

/-!
# Asymptotic labels and round propagation

Main results: `Breeze.fly_bound` (bounds for angle flow),
`Calm.label_lim` (Ascoli construction), `Markable.round`
(propagate roundness).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri

set_option autoImplicit false

noncomputable section
open SmoothBranching SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

/-!
## Small integrated angular jets

Bootstrap uniform angular regularity of the flow, and extract
late limiting label maps (and their inverses).

-/

section

open _root_.Filter MeasureTheory
open scoped Topology

def allowance : ℝ := (jetFactor 4 4)⁻¹

lemma allowance_pos : 0 < allowance := inv_pos.mpr (jetFactor_pos ..)

/-- Used separately on negative and positive half-lines. -/
def Breeze (g : V 4 → Mat 4 4) (J : Set ℝ) : Prop :=
  ∃ β : ℝ → ℝ, ContinuousOn β J ∧
    (∀ t ∈ J, ∀ n, rad n = 1 → JBound 4 (fun m => wind g (t, m)) n (β t)) ∧
    ∀ a ∈ J, ∀ b ∈ J, (∫ t in uIcc a b, β t) ≤ allowance

variable {g : V 4 → Mat 4 4} {n : V 3} {s t : ℝ}

namespace Air

variable (h : Air 6 100 g univ)
include h

lemma fly_fixed (s : ℝ) (hn : n ≠ 0) :
    ContDiffAt ℝ 6 (fun p : ℝ × V 3 => fly g s p.1 p.2) (t, n) :=
  (h.fly_c (mem_univ s) (mem_univ t) hn).comp (t, n)
    (contDiffAt_const.prodMk contDiffAt_id)

private lemma integrand (s t : ℝ) (hn : n ≠ 0) :
    ContDiffAt ℝ 4 (fun p : V 3 × ℝ => wind g (p.2, fly g s p.2 p.1)) (n, t) :=
  ((h.wind_c (mem_univ t) (fly_ne (g := g) (s := s) (t := t) hn)).comp
    (f := fun p : V 3 × ℝ => (p.2, fly g s p.2 p.1)) (n, t) (contDiffAt_snd.prodMk
      ((h.fly_fixed (t := t) s hn).comp (f := Prod.swap) (n, t)
        (contDiffAt_snd.prodMk contDiffAt_fst)))).of_le (by decide)

private lemma integral (s t : ℝ) (hn : n ≠ 0) :
    fly g s t n = n + ∫ u in s..t, wind g (u, fly g s u n) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => h.hasDerivAt_fly (mem_univ s) (mem_univ u) hn), fly_self, add_sub_cancel]
  exact ContinuousOn.intervalIntegrable fun u _ =>
    ((h.integrand s u hn).comp u
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt.continuousWithinAt

end Air

lemma Breeze.fly_bound {J : Set ℝ} (h : Breeze g J) (ha : Air 6 100 g univ)
    (hc : J.OrdConnected) (hs : s ∈ J) (ht : t ∈ J) (hn : rad n = 1) :
    JBound 4 (fly g s t) n 4 := by
  obtain ⟨β, hβ, hw, hi⟩ := h
  have hn' := ne_of_unit hn
  have hlim (t : ℝ) : TendsCAt 6 (𝓝 t) (fly g s) (fly g s t) n :=
    ((tendsCAt_const tendsto_id).prodMk (tendsCAt_id (x := n))).andThen
      (ha.fly_fixed (t := t) s hn').tendsCAt
  have hd (t : ℝ) : ContDiffAt ℝ 4 (fly g s t) n :=
    (hlim t).contDiffAt.of_le (by decide)
  let q (t : ℝ) := jnorm 4 (fly g s t) n
  have hq (t : ℝ) : Tendsto q (𝓝[J] t) (𝓝 (q t)) :=
    (((hlim t).tendsto_jnorm (k := 4) (by decide)).comp
      (tendsto_id.prodMk tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
  have hid : JBound 4 id n 2 := by
    have h := JBound.subtract (k := 4) (x := n) |>.add
      ((JBound.const n).mono ((norm_le_rad n).trans_eq hn))
    simp only [sub_add_cancel, one_add_one_eq_two] at h
    exact h
  refine ⟨hd _, Evolution.bootstrap hc.isPreconnected hs (fun t => q t ≤ 4) ?_ ?_ ?_ t ht⟩
  -- Initially ≤2.
  · rw [show q s = jnorm 4 id n by unfold q; rw [funext (fly_self g s)]; rfl]
    exact hid.bound.trans (by norm_num)
  · intro t ht hp
    -- Along the bootstrap interval the integral adds at most one to the
    -- jet norm, thus the bound persists on a neighborhood of t.
    have hsub := hc.uIcc_subset hs ht
    have hj : JBound 4 (fun m => ∫ u in s..t, wind g (u, fly g s u m)) n 1 := by
      refine (jb_interval (M := fun u => jetFactor 4 4 * β u)
        (fun u _ => ha.integrand s u hn') ?_ ?_).mono ?_
      · intro u hu
        have hf : JBound 4 (fly g s u) n 4 := ⟨hd _, hp u hu⟩
        exact ((hw u (hsub hu) _ (fly_unit hn)).comp hf).bound
      · exact (continuousOn_const.mul (hβ.mono hsub)).integrableOn_compact isCompact_uIcc
      · rw [integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hi s hs t ht) (jetFactor_pos ..).le).trans_eq
          (mul_inv_cancel₀ (jetFactor_pos ..).ne')
    have hfly : JBound 4 (fly g s t) n (2+1) :=
      (hid.add hj).congr ((eventually_ne_nhds hn').mono fun _ => ha.integral s t)
    exact (hq t).eventually (ge_mem_nhds (hfly.bound.trans_lt (by norm_num)))
  · exact fun t _ hf => le_of_tendsto_of_frequently (hq t)
      (hf.mono fun _ hv => hv _ right_mem_uIcc)

structure Calm (g : V 4 → Mat 4 4) : Prop extends Air 6 100 g univ where
  early : Breeze g (Iic 0)
  late : Breeze g (Ici 0)

def costFly (n : V 3) : ℝ := rad n * (max 1 (rad n)⁻¹ ^ 4 * 4)

lemma cont_costFly (hn : n ≠ 0) : ContinuousAt costFly n :=
  continuous_rad.continuousAt.mul (((continuousAt_const.max
    (continuous_rad.continuousAt.inv₀ (rad_pos_iff.mpr hn).ne')).pow 4).mul continuousAt_const)

namespace Calm

variable (h : Calm g)
include h

lemma both (t : ℝ) (hn : rad n = 1) :
    JBound 4 (fly g 0 t) n 4 ∧ JBound 4 (fly g t 0) n 4 := by
  rcases le_total t 0 with ht|ht
  · exact ⟨h.early.fly_bound h.toAir ordConnected_Iic self_mem_Iic ht hn,
      h.early.fly_bound h.toAir ordConnected_Iic ht self_mem_Iic hn⟩
  · exact ⟨h.late.fly_bound h.toAir ordConnected_Ici self_mem_Ici ht hn,
      h.late.fly_bound h.toAir ordConnected_Ici ht self_mem_Ici hn⟩

private lemma rescale (hn : n ≠ 0) (hb : JBound 4 (fly g s t) (dir n) 4) :
    JBound 4 (fly g s t) n (costFly n) := by
  have hr := rad_pos_iff.mpr hn
  let L := (rad n)⁻¹ • ContinuousLinearMap.id ℝ (V 3)
  have hl (z : V 3) : ‖L z‖ ≤ max 1 (rad n)⁻¹ * ‖z‖ := by
    change ‖(rad n)⁻¹ • z‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg z)
  refine ((jb_linear (x := n) L hb (le_max_left ..) hl).scale hr.le).congr (.of_forall fun m => ?_)
  change fly g s t m = rad n • fly g s t ((rad n)⁻¹ • m)
  rw [h.fly_smul (mem_univ s) (mem_univ t) (inv_pos.mpr hr), smul_inv_smul₀ hr.ne']

lemma bound (t : ℝ) (hn : n ≠ 0) : JBound 4 (fly g 0 t) n (costFly n) :=
  h.rescale hn (h.both t (rad_dir hn)).1

lemma bound_back (t : ℝ) (hn : n ≠ 0) : JBound 4 (fly g t 0) n (costFly n) :=
  h.rescale hn (h.both t (rad_dir hn)).2

end Calm

def futureFilter : Filter ℝ := Ultrafilter.of (atTop : Filter ℝ)

instance : futureFilter.NeBot := by unfold futureFilter; infer_instance

lemma future_le : futureFilter ≤ atTop := Ultrafilter.of_le (atTop : Filter ℝ)

/-- Angle at time zero, labeled by a limiting angle. -/
def label (g : V 4 → Mat 4 4) (n : V 3) : V 3 :=
  limUnder futureFilter fun t => fly g t 0 n

def unlabel (g : V 4 → Mat 4 4) (n : V 3) : V 3 :=
  limUnder atTop fun t => fly g 0 t n

private lemma extract_bound (l : Filter ℝ) (f : ℝ → V 3 → V 3) (hn : n ≠ 0)
    (h : ∀ t m, m ≠ 0 → JBound 4 (f t) m (costFly m)) :
    ∀ᶠ p in l ×ˢ 𝓝 n, ContDiffAt ℝ 4 (f p.1) p.2 ∧ jnorm 4 (f p.1) p.2 ≤ costFly n + 1 := by
  filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hn),
    tendsto_snd.eventually ((cont_costFly hn).eventually (ge_mem_nhds (lt_add_one _)))]
    with q hne hc
  exact ⟨(h q.1 q.2 hne).cd, (h q.1 q.2 hne).bound.trans hc⟩

namespace Calm

variable (h : Calm g)
include h

lemma label_lim (hn : n ≠ 0) :
    TendsCAt 3 futureFilter (fun t => fly g t 0) (label g) n :=
  TendsCAt.ascoli (k := 3) (p := Ultrafilter.of (atTop : Filter ℝ))
    (extract_bound _ _ hn fun t _ => h.bound_back t)

private lemma fly_limit (hn : rad n = 1) : ∃ a, Tendsto (fun t => fly g 0 t n) atTop (𝓝 a) := by
  obtain ⟨β, hb, hw, hi⟩ := h.late
  have hn' := ne_of_unit hn
  let f (t : ℝ) := wind g (t, fly g 0 t n)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
    ((h.toAir.integrand 0 t hn').comp t
      (contDiffAt_const.prodMk contDiffAt_id)).continuousAt
  have hi : IntegrableOn f (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded allowance _
      (fun _ => hc.integrableOn_Ioc) tendsto_id ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    have hb' := hb.mono (show Icc 0 t ⊆ Ici 0 from Icc_subset_Ici_self)
    have hi := hi 0 self_mem_Ici t ht
    rw [uIcc_of_le ht] at hi
    rw [id_eq, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc]
    exact (setIntegral_mono_on hc.norm.integrableOn_Icc hb'.integrableOn_Icc measurableSet_Icc
      (fun s hs => (hw s hs.1 _ (fly_unit hn)).val)).trans hi
  exact ⟨_, ((intervalIntegral_tendsto_integral_Ioi _ hi tendsto_id).const_add n).congr
    (fun t => (h.toAir.integral 0 t hn').symm)⟩

private lemma unlabel_target (hn : n ≠ 0) :
    Tendsto (fun t => fly g 0 t n) atTop (𝓝 (unlabel g n)) := by
  obtain ⟨a, ha⟩ := h.fly_limit (rad_dir hn)
  have hu : Tendsto (fun t => fly g 0 t n) atTop (𝓝 (rad n • a)) := by
    refine (ha.const_smul (rad n)).congr fun t => ?_
    rw [← h.fly_smul (mem_univ 0) (mem_univ t) (rad_pos_iff.mpr hn), rad_smul_dir]
  rwa [unlabel, hu.limUnder_eq]

lemma unlabel_full (hn : n ≠ 0) : TendsCAt 3 atTop (fly g 0) (unlabel g) n :=
  TendsCAt.ascoli_of_pointwise (k := 3) (extract_bound _ _ hn fun t _ => h.bound t)
    ((eventually_ne_nhds hn).mono fun _ => h.unlabel_target)

lemma unlabel_lim (hn : n ≠ 0) :
    TendsCAt 3 futureFilter (fly g 0) (unlabel g) n :=
  (h.unlabel_full hn).filter_mono future_le

lemma label_rad (hn : n ≠ 0) : rad (label g n) = rad n :=
  tendsto_nhds_unique_of_eventuallyEq
    ((continuous_rad.tendsto _).comp ((h.label_lim hn).tendsto_apply tendsto_const_nhds))
    tendsto_const_nhds (.of_forall fun _ => rad_fly ..)

lemma unlabel_rad (hn : n ≠ 0) : rad (unlabel g n) = rad n :=
  tendsto_nhds_unique_of_eventuallyEq
    ((continuous_rad.tendsto _).comp ((h.unlabel_lim hn).tendsto_apply tendsto_const_nhds))
    tendsto_const_nhds (.of_forall fun _ => rad_fly ..)

lemma label_ne (hn : n ≠ 0) : label g n ≠ 0 := by
  rwa [← rad_pos_iff, h.label_rad hn, rad_pos_iff]

lemma unlabel_ne (hn : n ≠ 0) : unlabel g n ≠ 0 := by
  rwa [← rad_pos_iff, h.unlabel_rad hn, rad_pos_iff]

lemma unlabel_label (hn : n ≠ 0) : unlabel g (label g n) = n :=
  tendsto_nhds_unique_of_eventuallyEq
    ((h.unlabel_lim (h.label_ne hn)).tendsto_apply
      ((h.label_lim hn).tendsto_apply tendsto_const_nhds))
    tendsto_const_nhds (.of_forall fun t => h.fly_back (mem_univ t) (mem_univ 0) n)

lemma label_unlabel (hn : n ≠ 0) : label g (unlabel g n) = n :=
  tendsto_nhds_unique_of_eventuallyEq
    ((h.label_lim (h.unlabel_ne hn)).tendsto_apply
      ((h.unlabel_lim hn).tendsto_apply tendsto_const_nhds))
    tendsto_const_nhds (.of_forall fun t => h.fly_back (mem_univ 0) (mem_univ t) n)

end Calm

end

/-!
## Round propagation

Mark generators by their asymptotic angles. Shear transport then forces
the induced metric to be conformally round on the entire face. We obtain
a positive C² change of scale; along each generator its infimum is
positive.
-/

section

open _root_.Filter SmoothBranching.Coord
open scoped Topology

abbrev Param := ℝ × V 3

/-- Metric on each cut, pulled back via normalization of ambient angles. -/
def cut (g : V 4 → Mat 4 4) (t : ℝ) (n v w : V 3) : ℝ :=
  induced g (fun m => face (t, m)) v w n

/-- Target round angular metric, likewise pulled back. -/
def target (n v w : V 3) : ℝ :=
  fderiv ℝ dir n v ⬝ᵥ fderiv ℝ dir n w

def CutBound (g : V 4 → Mat 4 4) (J : Set ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ B : ℝ, ∃ C, ∀ t ∈ J, ∀ n v, rad n = r → ‖v‖ ≤ B → cut g t n v v ≤ C

def CutLimit (g : V 4 → Mat 4 4) : Prop :=
  ∀ {ι : Type} {l : Filter ι} {t : ι → ℝ} {n : ι → V 3} {n₀}, n₀ ≠ 0 →
    Tendsto t l atTop → Tendsto n l (𝓝 n₀) →
    Tendsto (fun i => normal g (face (t i, n i)) 0) l (𝓝 1) ∧
    ∀ {v w : ι → V 3} {v₀ w₀}, Tendsto v l (𝓝 v₀) → Tendsto w l (𝓝 w₀) →
      Tendsto (fun i => cut g (t i) (n i) (v i) (w i)) l (𝓝 (target n₀ v₀ w₀))

structure Markable (g : V 4 → Mat 4 4) : Prop extends Calm g where
  metric {z} : x z = 0 → IsMetricAt 1 g z
  pure {z} : x z = 0 → Pure g z
  upper {z} : x z = 0 → normal g z 0 ≤ 2
  cut_bound : CutBound g univ
  cut_limit : CutLimit g

/-- From labels to cut angles at time t. -/
def relabel (g : V 4 → Mat 4 4) (t : ℝ) : V 3 → V 3 :=
  fly g 0 t ∘ label g

def mark (g : V 4 → Mat 4 4) (p : Param) : V 4 :=
  toFace g 0 p.1 (label g p.2)

variable {g : V 4 → Mat 4 4} {n : V 3} {p : Param}

lemma target_positive (hn : n ≠ 0) : ∃ v, 0 < target n v v := by
  let L : V 3 →ₗ[ℝ] ℝ := ⟨⟨fun v => dir n ⬝ᵥ v, dotProduct_add _⟩,
    fun c v => dotProduct_smul c (dir n) v⟩
  have h : ¬ Function.Injective L := by
    intro h
    have := LinearMap.finrank_le_finrank_of_injective h
    simp [V] at this
  rw [injective_iff_map_eq_zero] at h
  push Not at h
  obtain ⟨v, hv, hne⟩ := h
  change dir n ⬝ᵥ v = 0 at hv
  refine ⟨v, ?_⟩
  rw [target, ← rad_sq, fderiv_dir hn, hv, zero_smul, sub_zero]
  exact pow_pos (rad_pos_iff.mpr (smul_ne_zero (inv_ne_zero (rad_pos_iff.mpr hn).ne') hne)) _

lemma target_cd (hn : n ≠ 0) (v w : V 3) : ContDiffAt ℝ 2 (fun m => target m v w) n := by
  have h := (contDiffAt_dir hn).fderiv_right (m := 2) le_rfl
  exact (h.clm_apply contDiffAt_const).dotProduct (h.clm_apply contDiffAt_const)

namespace Markable

variable (h : Markable g)
include h

lemma turn_rad (hn : n ≠ 0) (t : ℝ) : rad (relabel g t n) = rad n :=
  (rad_fly ..).trans (h.label_rad hn)

lemma turn_ne (hn : n ≠ 0) (t : ℝ) : relabel g t n ≠ 0 := fly_ne (h.label_ne hn)

lemma mark_eq (p : Param) : mark g p = face (p.1, relabel g p.1 p.2) := by
  rw [mark, toFace, h.fly_dir (mem_univ _) (mem_univ _)]
  rfl

lemma turn_cd (hp : p.2 ≠ 0) :
    ContDiffAt ℝ 3 (fun q : Param => relabel g q.1 q.2) p :=
  let hf := (h.fly_fixed (t := p.1) 0 (h.label_ne hp)).of_le (by decide : (3 : WithTop ℕ∞) ≤ 6)
  hf.comp (f := fun p : Param => (p.1, label g p.2)) p
    (contDiffAt_fst.prodMk ((h.label_lim hp).contDiffAt.comp p contDiffAt_snd))

lemma mark_cd (hp : p.2 ≠ 0) : ContDiffAt ℝ 3 (mark g) p := by
  rw [funext h.mark_eq]
  exact (contDiffAt_face (p := (p.1, relabel g p.1 p.2)) (h.turn_ne hp _)).comp p
    (contDiffAt_fst.prodMk (h.turn_cd hp))

lemma mark_face (hp : p.2 ≠ 0) : x (mark g p) = 0 := x_toFace (h.label_ne hp)

lemma mark_metric_cd (hp : p.2 ≠ 0) : ContDiffAt ℝ 3 (g ∘ mark g) p := by
  rw [funext h.mark_eq]
  have hc := (h.face_c (p := (p.1, relabel g p.1 p.2)) (mem_univ _) (h.turn_ne hp _)).fst
  exact (hc.of_le (by decide : (3 : WithTop ℕ∞) ≤ 6)).comp
    (f := fun p : Param => (p.1, relabel g p.1 p.2)) p (contDiffAt_fst.prodMk (h.turn_cd hp))

lemma mark_normal_cd (hp : p.2 ≠ 0) :
    ContDiffAt ℝ 3 (fun q => normal g (mark g q)) p :=
  (contDiffAt_normalMap ((h.mark_face hp).trans_lt zero_lt_two)
    (h.metric (h.mark_face hp)).det_ne).comp
      (f := fun p => (mark g p, g (mark g p))) p ((h.mark_cd hp).prodMk (h.mark_metric_cd hp))

lemma mark_follows (hp : p.2 ≠ 0) : Follows g (mark g) (1, 0) p where
  metric := h.metric (h.mark_face hp)
  pure := h.pure (h.mark_face hp)
  cd := (h.mark_cd hp).of_le (by decide)
  face := (continuous_snd.continuousAt.eventually (eventually_ne_nhds hp)).mono
    fun _ hq => h.mark_face hq
  velocity := by
    apply (((h.mark_cd hp).differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
      (f := fun t => (t, p.2)) p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const _ p.2))).unique
    rw [show mark g p = toFace g 0 p.1 (label g p.2) from rfl]
    exact h.hasDerivAt_toFace (n := label g p.2) (mem_univ 0) (mem_univ p.1) (h.label_ne hp)

lemma turn_lim (hn : n ≠ 0) : TendsCAt 3 atTop (relabel g) id n := by
  have hu := h.unlabel_full (h.label_ne hn)
  exact ((h.label_lim hn).contDiffAt.tendsCAt.andThen hu).congr
    (.of_forall (fun _ => rfl)) ((eventually_ne_nhds hn).mono fun _ hm => h.unlabel_label hm)

lemma turn_df_bound (hn : n ≠ 0) (v : V 3) :
    ∃ C, ∀ t, ‖fderiv ℝ (relabel g t) n v‖ ≤ C := by
  refine ⟨costFly (label g n) * ‖fderiv ℝ (label g) n v‖, fun t => ?_⟩
  have hl := (h.label_lim hn).contDiffAt.differentiableAt (by decide)
  have hf := h.bound t (h.label_ne hn)
  rw [relabel, fderiv_comp n (hf.cd.differentiableAt (by decide)) hl,
    ContinuousLinearMap.comp_apply]
  exact (ContinuousLinearMap.le_opNorm ..).trans
    (mul_le_mul_of_nonneg_right hf.der.val (norm_nonneg _))

end Markable

def marked (g : V 4 → Mat 4 4) (p : Param) (v w : V 3) :=
  induced g (mark g) (0, v) (0, w) p

namespace Markable

variable (h : Markable g)
include h

lemma marked_cut (hn : n ≠ 0) (t : ℝ) (v w : V 3) :
    marked g (t, n) v w =
      cut g t (relabel g t n) (fderiv ℝ (relabel g t) n v) (fderiv ℝ (relabel g t) n w) := by
  have hl : HasFDerivAt (Prod.mk t) (ContinuousLinearMap.inr ℝ ℝ (V 3)) n :=
    (hasFDerivAt_const t n).prodMk (hasFDerivAt_id n)
  have ht : DifferentiableAt ℝ (relabel g t) n :=
    ((h.turn_cd (p := (t, n)) hn).differentiableAt (by decide)).comp n hl.differentiableAt
  let f := face ∘ Prod.mk t
  have hf : DifferentiableAt ℝ f (relabel g t n) :=
    ((contDiffAt_face (j := 1) (p := (t, relabel g t n)) (h.turn_ne hn t)).differentiableAt
      one_ne_zero).comp _ ((differentiableAt_const t).prodMk differentiableAt_id)
  have he (v : V 3) : fderiv ℝ (mark g) (t, n) (0, v) =
      fderiv ℝ f (relabel g t n) (fderiv ℝ (relabel g t) n v) := by
    have hm : DifferentiableAt ℝ (mark g) ((Prod.mk t) n) :=
      (h.mark_cd hn).differentiableAt (by decide)
    have hc := (hm.hasFDerivAt.comp n hl).fderiv
    rw [show mark g ∘ Prod.mk t = f ∘ relabel g t from funext fun m => h.mark_eq (t, m),
      fderiv_comp n hf ht] at hc
    exact DFunLike.congr_fun hc.symm v
  rw [marked, induced, he v, he w, h.mark_eq]
  rfl

lemma marked_lim (hn : n ≠ 0) (v w : V 3) :
    Tendsto (fun p => marked g p v w) (atTop ×ˢ 𝓝 n) (𝓝 (target n v w)) := by
  have hj := h.turn_lim hn
  have hd (u : V 3) : Tendsto (fun p => fderiv ℝ (relabel g p.1) p.2 u)
      (atTop ×ˢ 𝓝 n) (𝓝 u) := by
    have ht := (hj.fderiv_right (m := 2) le_rfl).tendsto
    change Tendsto _ _ (𝓝 (fderiv ℝ id n)) at ht
    rw [fderiv_id] at ht
    have hc : Continuous (fun l : V 3 →L[ℝ] V 3 => l u) := continuous_id.clm_apply continuous_const
    exact (hc.tendsto _).comp ht
  refine ((h.cut_limit hn tendsto_fst hj.tendsto).2 (hd v) (hd w)).congr' ?_
  exact (tendsto_snd.eventually (eventually_ne_nhds hn)).mono fun _ hn => (h.marked_cut hn _ v w).symm

lemma marked_bound (hn : n ≠ 0) (v : V 3) : ∃ C, ∀ t, marked g (t, n) v v ≤ C := by
  obtain ⟨B, hB⟩ := h.turn_df_bound hn v
  obtain ⟨C, hC⟩ := h.cut_bound _ (rad_pos_iff.mpr hn) B
  exact ⟨C, fun t => (h.marked_cut hn t v v).trans_le
    (hC t (mem_univ _) _ _ (h.turn_rad hn t) (hB t))⟩

lemma marked_cd (hp : p.2 ≠ 0) (v w : V 3) :
    ContDiffAt ℝ 2 (fun q => marked g q v w) p := by
  have hd := (h.mark_cd hp).fderiv_right (m := 2) le_rfl
  exact ((h.mark_metric_cd hp).of_le (by decide : (2 : WithTop ℕ∞) ≤ 3)).bil
    (hd.clm_apply (contDiffAt_const (c := (0, v))))
    (hd.clm_apply (contDiffAt_const (c := (0, w))))

lemma marked_round (hp : p.2 ≠ 0) :
    ∃ a : ℝ, 0 < a ∧ ∀ v w, marked g p v w = a * target p.2 v w := by
  let P (t : ℝ) := (t, p.2)
  let q (t : ℝ) (i : V 3 × V 3) := marked g (P t) i.1 i.2
  let r (t : ℝ) := 2 * halfRate g (mark g (P t))
  have hd (t : ℝ) : HasDerivAt P (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t p.2)
  have hr : Continuous r := by
    refine continuous_iff_continuousAt.mpr fun t => continuousAt_const.mul ?_
    have hx := h.mark_face (p := P t) hp
    exact (continuousAt_halfRate (h.metric hx) (hx.trans_lt zero_lt_two)
      (h.forward (mem_univ _) hx).ne').comp (f := mark g ∘ P)
        ((h.mark_cd (p := P t) hp).continuousAt.comp (hd t).continuousAt)
  have hq (t i) : HasDerivAt (fun u => q u i) (r t * q t i) t := by
    have he : ∀ᶠ p in 𝓝 (P t), Follows g (mark g) (1, 0) p :=
      ((continuous_snd.tendsto (P t)).eventually (eventually_ne_nhds hp)).mono
        fun _ hp => h.mark_follows hp
    have ht := (he.self_of_nhds.differentiable (0, i.1) (0, i.2)).hasFDerivAt.comp_hasDerivAt t (hd t)
    rw [induced_transport he] at ht
    exact ht
  obtain ⟨v, hv⟩ := target_positive hp
  obtain ⟨a, ha, he⟩ := transport_limit (q := q) (b := fun i => target p.2 i.1 i.2) hr hq
    (fun i => (h.marked_lim hp i.1 i.2).comp (tendsto_id.prodMk tendsto_const_nhds)) ⟨(v, v), hv⟩ p.1
  exact ⟨a, ha, fun v w => he (v, w)⟩

end Markable

/-- Length-squared coefficient. -/
def factorSq (g : V 4 → Mat 4 4) (p : Param) :=
  Classical.epsilon fun a : ℝ => 0 < a ∧ ∀ v w, marked g p v w = a * target p.2 v w

def scale (g : V 4 → Mat 4 4) (p : Param) := (Real.sqrt (factorSq g p))⁻¹

namespace Markable

variable (h : Markable g)
include h

lemma factor_spec (hp : p.2 ≠ 0) :
    0 < factorSq g p ∧ ∀ v w, marked g p v w = factorSq g p * target p.2 v w :=
  Classical.epsilon_spec (h.marked_round hp)

lemma factor_div (hp : p.2 ≠ 0) (v : V 3) (hv : 0 < target p.2 v v) :
    factorSq g p = marked g p v v / target p.2 v v :=
  (eq_div_iff hv.ne').mpr ((h.factor_spec hp).2 v v).symm

lemma scale_pos (hp : p.2 ≠ 0) : 0 < scale g p :=
  inv_pos.mpr (Real.sqrt_pos.mpr (h.factor_spec hp).1)

lemma normal_time_lim (hn : n ≠ 0) :
    Tendsto (fun p => normal g (mark g p) 0) (atTop ×ˢ 𝓝 n) (𝓝 1) := by
  rw [funext h.mark_eq]
  exact (h.cut_limit hn tendsto_fst (h.turn_lim hn).tendsto).1

lemma scale_lim (hn : n ≠ 0) :
    Tendsto (scale g) (atTop ×ˢ 𝓝 n) (𝓝 1) := by
  obtain ⟨v, hv⟩ := target_positive hn
  have hf : Tendsto (factorSq g) (atTop ×ˢ 𝓝 n) (𝓝 1) := by
    have ht := (target_cd hn v v).continuousAt
    have hl := (h.marked_lim hn v v).div (ht.tendsto.comp tendsto_snd) hv.ne'
    rw [div_self hv.ne'] at hl
    refine hl.congr' ?_
    filter_upwards [tendsto_snd.eventually (eventually_ne_nhds hn),
      tendsto_snd.eventually (ht.eventually (lt_mem_nhds hv))] with p hp hv
    exact (h.factor_div hp v hv).symm
  have hl := hf.sqrt
  rw [Real.sqrt_one] at hl
  simpa only [inv_one] using! hl.inv₀ one_ne_zero

lemma scale_cd (hp : p.2 ≠ 0) : ContDiffAt ℝ 2 (scale g) p := by
  obtain ⟨v, hv⟩ := target_positive hp
  have ht := (target_cd hp v v).comp p contDiffAt_snd
  have hf : ContDiffAt ℝ 2 (factorSq g) p := by
    refine ((h.marked_cd hp v v).div ht hv.ne').congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds hp),
      ht.continuousAt.eventually (lt_mem_nhds hv)] with q hq hv
    exact h.factor_div hq v hv
  have hp := (h.factor_spec hp).1
  exact (hf.sqrt hp.ne').inv (Real.sqrt_pos.mpr hp).ne'

lemma scale_lower (hn : n ≠ 0) : ∃ c > 0, ∀ t, c ≤ scale g (t, n) := by
  obtain ⟨v, hv⟩ := target_positive hn
  obtain ⟨C, hC⟩ := h.marked_bound hn v
  have hb (t) : factorSq g (t, n) ≤ C / target n v v :=
    (h.factor_div (p := (t, n)) hn v hv).trans_le (div_le_div_of_nonneg_right (hC t) hv.le)
  have hp (t) := Real.sqrt_pos.mpr (h.factor_spec (p := (t, n)) hn).1
  have hb' (t) := Real.sqrt_le_sqrt (hb t)
  exact ⟨_, inv_pos.mpr ((hp 0).trans_le (hb' 0)),
    fun t => inv_anti₀ (hp t) (hb' t)⟩

lemma round (hp : p.2 ≠ 0) (v w : Param) :
    scale g p ^ 2 * induced g (mark g) v w p = target p.2 v.2 w.2 := by
  have he (v w : Param) :
      induced g (mark g) v w p = induced g (mark g) v (0, w.2) p := by
    calc
      _ = induced g (mark g) v ((0, w.2) + w.1 • (1, 0)) p := by
        rw [show (0, w.2) + w.1 • (1, 0) = w by simp]
      _ = _ := by
        have hz := (h.mark_follows hp).perp v
        unfold induced at *
        rw [map_add, map_smul, bil_add_right, bil_smul_right, hz, mul_zero, add_zero]
  have hs := (h.mark_follows hp).metric.isSymm
  have hf := h.factor_spec hp
  rw [he v w, induced_symm hs, he _ v, induced_symm hs, ← marked, hf.2,
    scale, inv_pow, Real.sq_sqrt hf.1.le, inv_mul_cancel_left₀ hf.1.ne']

end Markable

end

end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Kerr.Scri
