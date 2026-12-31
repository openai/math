module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.KID
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.WaveAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wiring.ConstraintWiring
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchSliceDataAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.SmoothAt
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDESlabAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricLocal
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.ScopedNS

/-!
# From an adjoint solution to a spacetime Killing field

For the local KID fact used in Zd1. We use a spacetime wiring argument
with two linear wave equations and flux testing. The current for testing
is developed in `Wiring`. In particular the region of Killing extension
can be chosen using only the speed and the size of the initial region
therefore enabling fixed Killing witnesses to be used for adjoint exclusion.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wiring

set_option autoImplicit false

noncomputable section

section
open scoped VacuumCollapse.Extensions.Matrix SmoothAt

open Matrix WJ EAlg Filter
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

local notation "X" => V 4
local notation "G" => Ten ℝ

open MeasureTheory Coord PDE Set
open scoped FastInstances.Normed

local notation "Y" => V 3

/-! ### Linear wave on a ball -/

section
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']

private theorem small {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {m : ℕ} {U : Set Z} {f : Z → E'} (h : ∃ r, CBall m U f r) :
    OK (CBall m U) (𝓝[>] (0 : ℝ)) (fun a => a • f) id := by
  obtain ⟨r, h⟩ := h
  refine ⟨max r 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  apply (h.smul a).mono
  rw [abs_of_pos ha, mul_comm]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) ha.le

private theorem small_data {m : ℕ} {d : Y → E'} (dp : IsPeriodic d)
    (hc : ContDiff ℝ m d) :
    OK (HBall m) (𝓝[>] (0 : ℝ)) (fun a => a • d) id :=
  (small (dp.exists_cBall hc)).c_hBall (.of_forall fun _ => dp.comp _)

private abbrev Par (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z] :=
  G × (Jet1 Z →L[ℝ] Z)

private def wave : Wave (Par E') E' where
  dom := {p | (mat p.1.1).IsSymm → Sliced (mat p.1.1)}
  g p := mat p.1.1
  F p := -(p.1.1.2 (p.1.2, p.2))
  open_dom := isOpen_sliced.preimage (mat.continuous.comp continuous_fst.fst)
  smooth_g := (mat.contDiff.comp contDiff_fst.fst).contDiffOn
  smooth_F :=
    (contDiff_fst.fst.snd.clm_apply (contDiff_fst.snd.prodMk contDiff_snd)).neg.contDiffOn
  sliced _ hp := hp (isSymm_mat _)

private theorem resid (p : X → Par E') (u : X → E') (x) :
    wave.resid p u x =
      wavePrincipal (mat (p x).1)⁻¹ u x + (p x).2 (j1 u x) :=
  sub_neg_eq_add _ _

private theorem scale (p : X → Par E') (u : X → E') (x) (s : ℝ) :
    wave.resid p (s • u) x = s • wave.resid p u x := by
  rw [resid, resid, j1_smul, map_smul, smul_add]
  rw [← wavePrincipal_const_smul]; rfl

private theorem solve_global [WaveAPI] [FiniteDimensional ℝ E']
    {p : X → Par E'} {f : X → E'} {d e : Y → E'} {a b s : ℝ}
    {K : Set (Par E')}
    (hs : s ∈ Ioo a b)
    (hK : IsCompact K) (hKs : ∀ w ∈ K, Sliced (mat w.1)) (hk : ∀ x, p x ∈ K)
    (pp : PerOn (Ioo a b) p) (pc : ContDiff ℝ 11 p)
    (fp : PerOn (Ioo a b) f) (fc : ContDiff ℝ 10 f)
    (dp : IsPeriodic d) (dc : ContDiff ℝ 11 d)
    (ep : IsPeriodic e) (ec : ContDiff ℝ 10 e) :
    ∃ u, (∀ x ∈ slab (Ioo a b), ContDiffAt ℝ 4 u x ∧ wave.resid p u x = f x) ∧
     ∀ z, u (tx s z) = d z ∧ pd 0 u (tx s z) = e z := by
  let l := 𝓝[>] (0 : ℝ)
  have hp : Good (HFull 11 (Ioo a b)) l (fun _ => p) := by
    obtain ⟨_, h⟩ := pp.exists_hFull (m := 11) isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self
      (fun _ _ => pc.contDiffAt)
    exact OK.of_bound (.of_forall fun _ => h)
  have hv : Good (HFull 12 (Ioo a b)) l (fun _ => (0 : X → E')) :=
    (OK.of_bound (.of_forall fun _ => CBall.zero)).c_hFull isOpen_Ioo
      (.of_forall fun _ => PerOn.const 0)
  have hf : OK (HFull 10 (Ioo a b)) l (fun t => t • f) id :=
    (small (fp.exists_cBall isOpen_Ioo isCompact_Icc Ioo_subset_Icc_self
      (fun _ _ => fc.contDiffAt))).c_hFull isOpen_Ioo (.of_forall fun _ => fp.comp _)
  have rz : wave.resid p 0 = 0 := by
    funext x
    simpa using scale p f x 0
  have sz : slice (0 : X → E') s = 0 := rfl
  obtain ⟨u, hu, h⟩ := WaveAPI.solve wave (m := 10) le_rfl hs
    (d := fun t => t • d) (e := fun t => t • e) (r := fun t => t • f)
    (hK.prod isCompact_singleton) (fun _ w _ => hKs _ w.1) hp hv
    (.of_forall fun _ x _ => ⟨hk x, rfl⟩) (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (by simpa only [sz, sub_zero] using small_data dp dc)
    (by
      rw [show pd 0 (0 : X → E') = 0 from funext fun _ => pd_zero]
      simpa only [sz, sub_zero] using small_data ep ec)
    (by simpa only [rz, sub_zero] using hf)
  simp only [sub_zero] at hu
  obtain ⟨_, _, hc⟩ := hu.f_cBall (k := 4) isOpen_Ioo (by decide)
  have pos : ∀ᶠ t in l, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hc, _, hd, he, hf⟩ := (pos.and (hc.and h)).exists
  refine ⟨t⁻¹ • u t, fun x hx => ⟨?_, ?_⟩, fun z => ?_⟩
  · have := hc.contDiffAt _ hx
    smooth_at
  · rw [scale, hf hx, Pi.smul_apply, inv_smul_smul₀ ht.ne']
  · rw [pd_const_smul, Pi.smul_apply]
    exact ⟨(congrArg _ (congrFun hd z)).trans (inv_smul_smul₀ ht.ne' _),
      (congrArg _ (congrFun he z)).trans (inv_smul_smul₀ ht.ne' _)⟩

open Metric

private theorem solve [WaveAPI] [FiniteDimensional ℝ E']
    {r t : ℝ} {z : Y} (hr : r ∈ Ioo 0 (1/4)) (s : ℝ)
    {g : X → G} {a : X → Jet1 E' →L[ℝ] E'} {f : X → E'} {d e : Y → E'}
    (hs : ∀ x ∈ ball (tx t z) r, Sliced (mat (g x)))
    (hg : ∀ x ∈ ball (tx t z) r, ContDiffAt ℝ 11 g x)
    (ha : ∀ x ∈ ball (tx t z) r, ContDiffAt ℝ 11 a x)
    (hf : ContDiff ℝ 10 f)
    (hd : ∀ x ∈ ball z r, ContDiffAt ℝ 11 d x)
    (he : ∀ x ∈ ball z r, ContDiffAt ℝ 10 e x) :
    ∃ u,
      (∀ x ∈ ball (tx t z) (4 * r / 5), ContDiffAt ℝ 4 u x ∧
        op (fun y => mat (g y)) a u x = f x) ∧
      (∀ y ∈ ball z (4 * r / 5), u (tx s y) = d y ∧ pd 0 u (tx s y) = e y) := by
  obtain ⟨r0, r1⟩ := hr
  let R := (4 * r / 5 + r) / 2
  have h : 4 * r / 5 < 1/2 := by linarith
  obtain ⟨b, bp, bc, bs, be⟩ := exists_contDiff_periodic_local_id_ball4 (tx t z) h
    (show 0 < R by dsimp [R]; linarith) (by dsimp [R]; linarith)
  obtain ⟨c, cp, cc, cs, ce⟩ := exists_contDiff_periodic_local_id_ball z h r0 (by linarith)
  let K := closedBall (tx t z) R
  have k : K ⊆ ball (tx t z) r := closedBall_subset_ball (by dsimp [R]; linarith)
  have k' (x) : b x ∈ K := ball_subset_closedBall (bs x)
  let p (x) := (g x, a x)
  have pc x (hx : x ∈ K) := (hg x (k hx)).prodMk (ha x (k hx))
  have ic : IsCompact (p '' K) := (isCompact_closedBall ..).image_of_continuousOn
    fun x hx => (pc x hx).continuousAt.continuousWithinAt
  have i : s ∈ Ioo (min s t - r) (max s t + r) :=
    ⟨(sub_lt_self _ r0).trans_le (min_le_left ..),
      (le_max_left ..).trans_lt (lt_add_of_pos_right _ r0)⟩
  obtain ⟨u, hu, initial⟩ := solve_global (p := p ∘ b) i ic
    (by rintro _ ⟨x, hx, rfl⟩; exact hs x (k hx))
    (fun x => mem_image_of_mem _ (k' x)) ((bp.mono (subset_univ _)).comp p)
    (contDiff_iff_contDiffAt.mpr fun x => (pc _ (k' x)).comp x
      (bc.contDiffAt.of_le (by decide)))
    ((bp.mono (subset_univ _)).comp f)
    (hf.comp (bc.of_le (by decide)))
    (cp.comp d) (contDiff_iff_contDiffAt.mpr fun x => (hd _ (cs x)).comp x
      (cc.contDiffAt.of_le (by decide)))
    (cp.comp e) (contDiff_iff_contDiffAt.mpr fun x => (he _ (cs x)).comp x
      (cc.contDiffAt.of_le (by decide)))
  refine ⟨u, fun x hx => ?_, fun y hy => ?_⟩
  · have j : |x 0 - t| < 4 * r / 5 := by
      rw [mem_ball, ← tx_sp x, dist_tx, max_lt_iff, Real.dist_eq] at hx
      exact hx.1
    obtain ⟨uc, eq⟩ := hu x ⟨by linarith [(abs_lt.mp j).1, min_le_right s t],
      by linarith [(abs_lt.mp j).2, le_max_right s t]⟩
    rw [resid, Function.comp_apply, be (ball_subset_closedBall hx)] at eq
    exact ⟨uc, eq⟩
  · simpa only [ce (ball_subset_closedBall hy), id_eq] using initial y

end

/-! ### Test on a box -/

open Metric

private def divergence (j : Ix → X → ℝ) (x : X) := ∑ i, pd i (j i) x

private theorem test {t s r : ℝ} (hne : t ≠ s) (hr : 0 < r) {z : Y} {j : Ix → X → ℝ}
    (ht : ∫ y in ball z r, j 0 (tx t y) = 0)
    (hs : ∫ y in ball z r, j 0 (tx s y) = 0)
    (side : ∀ x : X, x 0 ∈ uIcc t s → dist (sp x) z = r → ∀ i, j i x = 0)
    (hj : ∀ x : X, x 0 ∈ uIcc t s → dist (sp x) z ≤ r →
      (∀ i, ContDiffAt ℝ 1 (j i) x) ∧ 0 ≤ divergence j x) :
    ∀ x : X, x 0 ∈ uIcc t s → dist (sp x) z ≤ r → divergence j x = 0 := by
  let lo : Y := fun i => z i - r
  let hi : Y := fun i => z i + r
  let a := tx (min t s) lo
  let b := tx (max t s) hi
  have k : closedBall z r = Icc lo hi := by
    simp only [closedBall_pi z hr.le, Real.closedBall_eq_Icc]
    exact pi_univ_Icc lo hi
  have h0 : min t s < max t s := by
    rcases hne.lt_or_gt with h|h
    · rwa [min_eq_left h.le, max_eq_right h.le]
    · rwa [min_eq_right h.le, max_eq_left h.le]
  have lt (i) : a i < b i := by
    cases i using Fin.cases
    · exact h0
    · rename_i i
      change z i - r < z i + r
      linarith
  have le : a ≤ b := fun i => (lt i).le
  have mem (x : X) : x ∈ Icc a b ↔ x 0 ∈ uIcc t s ∧ dist (sp x) z ≤ r := by
    rw [← mem_closedBall, k]
    exact ⟨fun h => ⟨⟨h.1 0, h.2 0⟩, ⟨fun i => h.1 i.succ, fun i => h.2 i.succ⟩⟩,
      fun h => ⟨fun i => Fin.cases h.1.1 h.2.1 i, fun i => Fin.cases h.1.2 h.2.2 i⟩⟩
  have h x (hx : x ∈ Icc a b) := hj x ((mem x).mp hx).1 ((mem x).mp hx).2
  have con : ContinuousOn (divergence j) (Icc a b) := by
    intro x hx
    have := (h x hx).1
    apply ContinuousAt.continuousWithinAt
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    unfold divergence
    smooth_at
  have int := con.integrableOn_compact (μ := volume) isCompact_Icc
  let F (i : Ix) (v : ℝ) :=
    ∫ y in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), j i (i.insertNth v y)
  have key (i : Ix) (v : ℝ) (hv : v = a i ∨ v = b i) : F i v = 0 := by
    have vi : v ∈ Icc (a i) (b i) := by
      rcases hv with rfl|rfl; exact left_mem_Icc.mpr (le i)
      exact right_mem_Icc.mpr (le i)
    unfold F
    cases i using Fin.cases
    · simp only [Fin.succAbove_zero, Fin.insertNth_zero]
      change ∫ y in Icc lo hi, j 0 (tx v y) = 0
      rw [← k, setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        measurableSet_closedBall ball_subset_closedBall]
      · change v = min t s ∨ v = max t s at hv
        rcases hv with rfl|rfl
        · rcases min_choice t s with h|h <;> rwa [h]
        · rcases max_choice t s with h|h <;> rwa [h]
      · intro y hy
        apply side (tx v y) vi
        rw [sp_tx]
        exact le_antisymm hy.1 (not_lt.mp hy.2)
    · rename_i i
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro y hy
      let x : X := i.succ.insertNth v y
      have clip (l : Ix) : x l ∈ Icc (a l) (b l) := by
        unfold x
        refine Fin.succAboveCases i.succ ?_ (fun k => ?_) l
        · rwa [Fin.insertNth_apply_same]
        rw [Fin.insertNth_apply_succAbove]
        exact ⟨hy.1 k, hy.2 k⟩
      have hx := (mem x).mp ⟨fun l => (clip l).1, fun l => (clip l).2⟩
      refine side x hx.1 (le_antisymm hx.2 ?_) _
      apply le_trans _ (dist_le_pi_dist _ _ i)
      change r ≤ dist (x i.succ) (z i)
      unfold x
      rw [Fin.insertNth_apply_same, Real.dist_eq]
      change v = z i - r ∨ v = z i + r at hv
      rcases hv with h'|h'
      · linarith [neg_le_abs (v - z i)]
      · linarith [le_abs_self (v - z i)]
  have zero : ∫ x in Icc a b, divergence j x = 0 := by
    refine (integral_divergence_of_hasFDerivAt_off_countable' a b le j
      (fun i => fderiv ℝ (j i)) ∅ countable_empty
      (fun i x hx => ((h x hx).1 i).continuousAt.continuousWithinAt)
      (fun x hx i => ?_) int).trans ?_
    · have hx' : x ∈ Icc a b := ⟨fun i => (hx.1 i trivial).1.le, fun i => (hx.1 i trivial).2.le⟩
      exact (((h x hx').1 i).differentiableAt (by decide)).hasFDerivAt
    refine Finset.sum_eq_zero fun i _ => ?_
    change F i (b i) - F i (a i) = 0
    rw [key i _ (.inr rfl), key i _ (.inl rfl), sub_self]
  have ae := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx => (h x hx).2) int).mp zero
  have sub : Icc a b ⊆ closure (interior (Icc a b)) := by
    rw [← pi_univ_Icc, interior_pi_set (toFinite _), closure_pi_set]
    exact fun _ hx i hi => (closure_interior_Icc (lt i).ne).symm.subset (hx i hi)
  exact fun x hx hx' =>
    Measure.eqOn_of_ae_eq ae con continuousOn_const sub ((mem x).mpr ⟨hx, hx'⟩)

/-! ### Finite propagation from a slice -/

private theorem cone {m : X → Mat 4 4} {c R s : ℝ} {x : X} (hc : 0 ≤ c)
    (speed : ∀ y, dist y x ≤ R → ∀ v, bil (m y) v v ≤ 0 → ‖v‖ ≤ c * |v 0|) :
    Depends m {y | dist y x + c * |y 0 - s| ≤ R} {y | y 0 = s} := by
  let K := {y | dist y x + c * |y 0 - s| ≤ R}
  have bound : K ⊆ closedBall x R := fun y hy =>
    (le_add_of_nonneg_right (mul_nonneg hc (abs_nonneg _))).trans hy
  have closed : IsClosed K := isClosed_le (by fun_prop) continuous_const
  refine Depends.compact ((isCompact_closedBall ..).of_isClosed_subset closed bound) s ?_
  intro y hy
  have step (v : X) (hv : 0 < v 0) (h : bil (m y) v v < 0) (d : ℝ) (hd : 0 < d)
      (z : X) (hz : dist z y = ‖d • v‖)
      (he : |z 0 - s| = |y 0 - s| - d * v 0) : z ∈ K := by
    have h := speed y (bound hy) _ h.le
    rw [abs_of_pos hv] at h
    rw [norm_smul, Real.norm_of_nonneg hd.le] at hz
    apply le_trans _ (show dist y x + c * |y 0 - s| ≤ R from hy)
    rw [he]
    linarith [mul_le_mul_of_nonneg_left h hd.le, dist_triangle z y x]
  have lt (v : X) {a : ℝ} (ha : 0 < a) :
      ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ d * v 0 < a :=
    Eventually.and self_mem_nhdsWithin
      ((tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.mul_const _)).eventually
        (gt_mem_nhds (by simpa)))
  rcases lt_trichotomy s (y 0) with h|h|h
  · refine .inl (.inl ⟨h, fun v hv hb => ?_⟩)
    filter_upwards [lt v (sub_pos.mpr h)] with d ⟨hd, hd'⟩
    refine step v hv hb d hd _ (by simp) ?_
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, abs_of_pos (by linarith),
      abs_of_pos (sub_pos.mpr h)]
    ring
  · exact .inr h.symm
  · refine .inl (.inr ⟨h, fun v hv hb => ?_⟩)
    filter_upwards [lt v (sub_pos.mpr h)] with d ⟨hd, hd'⟩
    refine step v hv hb d hd _ (by simp [dist_eq_norm_sub]) ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, abs_of_neg (by linarith),
      abs_of_neg (sub_neg.mpr h)]
    ring

/-! ### Wiring over the vacuum ball -/

variable {g : X → G} {Λ t s r c : ℝ} {z : Y}

private structure Site (g : X → G) (Λ t : ℝ) (z : Y) (r c : ℝ) : Prop where
  hr : r ∈ Ioo 0 (1/4)
  hc : 1 < c
  cd (x) : x ∈ ball (tx t z) r → ContDiffAt ℝ 40 g x
  sliced (x) : x ∈ ball (tx t z) r → Sliced (mat (g x))
  speed (x) : x ∈ ball (tx t z) r → ∀ v, bil (mat (g x)) v v ≤ 0 → ‖v‖ ≤ c * |v 0|
  vac (x) : x ∈ ball (tx t z) r → ein Λ (j2 g x) = 0

private def δ (r c : ℝ) := r / (16 * c)

open Constraint

variable {y : Source}

namespace Site
variable (D : Site g Λ t z r c)
include D

private theorem sub : ball (tx t z) (4 * r / 5) ⊆ ball (tx t z) r :=
  ball_subset_ball (by linarith [D.hr.1])

private theorem size : 0 < δ r c ∧ δ r c ≤ r / 16 ∧ c * δ r c = r / 16 := by
  have hc : 0 < c := by linarith [D.hc]
  have := D.hr.1
  unfold δ
  exact ⟨by positivity, div_le_div_of_nonneg_left this.le (by norm_num)
    (by linarith [D.hc]), by field_simp⟩

private theorem Bc {x} (hx : x ∈ ball (tx t z) r) :
    ContDiffAt ℝ 11 (B Λ g) x :=
  B_cd (D.sliced x hx).det_ne ((D.cd x hx).of_le (by decide))

private theorem reverse [WaveAPI] [FinitePropagation] (s : ℝ) {f : X → G}
    (hf : ContDiff ℝ 10 f) (fs : ∀ x, δ r c < dist x (tx t z) → f x = 0) :
    ∃ h,
      (∀ x ∈ ball (tx t z) (4 * r / 5), ContDiffAt ℝ 4 h x ∧
        op (fun y => mat (g y)) (B Λ g) h x = f x) ∧
      (∀ x, c * |x 0 - s| + dist x (tx t z) < 4 * r / 5 →
        c * |x 0 - s| + δ r c < dist x (tx t z) → h =ᶠ[𝓝 x] 0) := by
  have c0 : 0 ≤ c := by linarith [D.hc]
  obtain ⟨h, good, init⟩ := solve D.hr s D.sliced
    (fun x hx => (D.cd x hx).of_le (by decide)) (fun _ => D.Bc)
    hf (d := 0) (e := 0) (fun _ _ => contDiffAt_const) (fun _ _ => contDiffAt_const)
  refine ⟨h, good, fun p hp hp' => ?_⟩
  let U := {x : X | c * |x 0 - s| + dist x (tx t z) < 4 * r / 5} ∩
    {x | c * |x 0 - s| + δ r c < dist x (tx t z)}
  have hu : IsOpen U := (isOpen_lt (by fun_prop) continuous_const).inter
    (isOpen_lt (by fun_prop) (by fun_prop))
  filter_upwards [hu.mem_nhds (show p ∈ U from ⟨hp, hp'⟩)] with x hx
  let R := c * |x 0 - s|
  let K := {y | dist y x + c * |y 0 - s| ≤ R}
  have dist_le y (hy : y ∈ K) : dist y x ≤ R :=
    (le_add_of_nonneg_right (mul_nonneg c0 (abs_nonneg _))).trans hy
  have b y (hy : dist y x ≤ R) : y ∈ ball (tx t z) (4 * r / 5) :=
    ((dist_triangle y x _).trans (add_le_add_left hy _)).trans_lt hx.1
  have b' y (hy : y ∈ K) := b y (dist_le y hy)
  have zf y (hy : y ∈ K) : f y = 0 := by
    apply fs
    have a : R + δ r c < dist x (tx t z) := hx.2
    linarith [dist_triangle x y (tx t z), dist_comm x y, dist_le y hy]
  have dep : Depends (fun y => mat (g y)) K {y | y 0 = s} :=
    cone c0 (fun y hy => D.speed y (D.sub (b y hy)))
  refine (dep.zero (u := h) (c := fun y => ‖B Λ g y‖) ?_ ?_ ?_ ?_ ?_ ?_
    x (by simp [K, R])).1
  · exact fun y hy => mat.contDiff.contDiffAt.comp y
      ((D.cd y (D.sub (b' y hy))).of_le (by decide))
  · exact fun y hy => D.sliced y (D.sub (b' y hy))
  · exact fun y hy => (good y (b' y hy)).1.of_le (by decide)
  · exact fun y hy => (D.Bc (D.sub (b' y hy))).continuousAt.norm.continuousWithinAt
  · intro y hy
    have e := (good y (b' y hy)).2
    rw [op, zf y hy] at e
    rw [eq_neg_of_add_eq_zero_left e, norm_neg]
    exact (B Λ g y).le_opNorm _
  · rintro y ⟨hy, hs⟩
    change y 0 = s at hs
    have m : sp y ∈ ball z (4 * r / 5) := by
      have := b' y hy
      rw [mem_ball, ← tx_sp y, dist_tx] at this
      exact (le_max_right ..).trans_lt this
    have gz : grad (0 : X → G) y = 0 := funext fun _ => pd_zero
    rw [← gz]
    apply eq_jet_of_slice (v := 0) ((good y (b' y hy)).1.differentiableAt (by decide))
      (differentiableAt_const _)
    · rw [hs]
      filter_upwards [isOpen_ball.mem_nhds m] with w hw
      exact (init w hw).1
    · rw [pd_zero, ← tx_sp y, hs]
      exact (init _ m).2

omit D in
private theorem current_zero {x : X} {h : X → G} (hz : h =ᶠ[𝓝 x] 0)
    (g : X → G) (Λ : ℝ) (v : X → X) (i : Ix) :
    current Λ g v h i x = 0 := by
  have h₂ : j2 h x = 0 := by
    rw [j2_congr hz]
    simpa using j2_smul 0 h x
  have h₁ : j1 h x = 0 := congrArg Prod.fst h₂
  simp only [current, E, h₂, h₁, map_zero, mulVec_zero, dotProduct_zero, add_zero]

private structure Wire (g : X → G) (t : ℝ) (z : Y) (r : ℝ) (y : Source)
    (v : X → X) : Prop where
  cd (x) : x ∈ ball (tx t z) (4 * r / 5) → ContDiffAt ℝ 2 v x
  wave (x) : x ∈ ball (tx t z) (4 * r / 5) → op (fun p => mat (g p)) (A g) v x = 0
  initial (w) : w ∈ ball z (4 * r / 5) →
    v (tx t w) = initial (g (tx t w)) (y w) ∧ P g 0 (tx t w) (j1 v (tx t w)) = 0

private def output (g : X → G) (v : X → X) (x : X) (w : G) :=
  killing (j1 g x) (j1 v x) ⬝ᵥ (dewitt (g x) *ᵥ w)

variable [WaveAPI] [FinitePropagation] [GeometryAPI] [SecondAPI] [CurvatureAPI] [Change.API]

variable {v : X → X}
    (hy : AdjKernel Λ (data g t) y (ball z r))
include hy

private theorem read (hv : Wire g t z r y v)
    {f : X → G} (hf : ContDiff ℝ 10 f)
    (fs : ∀ x, δ r c < dist x (tx t z) → f x = 0)
    (hn : ∀ x, 0 ≤ output g v x (f x))
    {p} (hp : p ∈ ball (tx t z) (δ r c)) :
    output g v p (f p) = 0 := by
  have r0 := D.hr.1
  obtain ⟨hd, hdr, hdc⟩ := D.size
  have pm := hp
  rw [mem_ball, ← tx_sp p, dist_tx, max_lt_iff, Real.dist_eq, abs_lt] at pm
  obtain ⟨⟨pl, pu⟩, pz⟩ := pm
  obtain ⟨s, ds, ps⟩ : ∃ s : ℝ, |s - t| = 2 * δ r c ∧ p 0 ∈ uIcc t s := by
    rcases le_total t (p 0) with h|h
    · exact ⟨t + 2 * δ r c, by rw [abs_of_pos (by linarith)]; ring,
        Icc_subset_uIcc ⟨h, by linarith⟩⟩
    · exact ⟨t - 2 * δ r c, by rw [abs_of_neg (by linarith)]; ring,
        by rw [uIcc_comm]; exact Icc_subset_uIcc ⟨by linarith, h⟩⟩
  have ne : t ≠ s := by rintro rfl; rw [sub_self, abs_zero] at ds; linarith
  obtain ⟨h, eq, supp⟩ := D.reverse s hf fs
  let j := current Λ g v h
  have time (u) (hu : u ∈ uIcc t s) :
      c * |u - s| ≤ r / 8 ∧ dist u t ≤ r / 2 := by
    have a := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hu (right_mem_uIcc))
    have b := abs_sub_le_of_uIcc_subset_uIcc (uIcc_subset_uIcc hu (left_mem_uIcc))
    rw [ds, abs_sub_comm] at a b
    refine ⟨(mul_le_mul_of_nonneg_left a (by linarith [D.hc])).trans ?_,
      b.trans (by linarith)⟩
    linarith
  have small (x : X) (hx : x 0 ∈ uIcc t s) (hw : dist (sp x) z ≤ r / 2) : dist x (tx t z) ≤ r / 2 := by
    rw [← tx_sp x, dist_tx]
    exact max_le (time (x 0) hx).2 hw
  have inside (x : X) (hx : x 0 ∈ uIcc t s) (hw : dist (sp x) z ≤ r / 2) : x ∈ ball (tx t z) (4 * r / 5) :=
    (small x hx hw).trans_lt (by linarith)
  have inside₀ w (hw : w ∈ ball z (r / 2)) := inside (tx t w)
    (by rw [tx_zero]; exact left_mem_uIcc) (by rw [sp_tx]; exact le_of_lt hw)
  have outer (x : X) (hx : x 0 ∈ uIcc t s) (hw : dist (sp x) z ≤ r / 2) (hq : r / 4 < dist (sp x) z) :
      h =ᶠ[𝓝 x] 0 := by
    have m : dist (sp x) z ≤ dist x (tx t z) := by
      simpa only [sp_tx] using dist_sp_le x (tx t z)
    exact supp x (by linarith [small x hx hw, (time _ hx).1])
      (by linarith [(time _ hx).1])
  have current_eq x (hx : x ∈ ball (tx t z) (4 * r / 5)) :
      (∀ i, ContDiffAt ℝ 1 (j i) x) ∧ divergence j x = output g v x (f x) := by
    rw [← (eq x hx).2]
    have h' := D.sub hx
    exact div_current (D.sliced x h').det_ne ((D.cd x h').of_le (by decide)) (hv.cd x hx)
      ((eq x hx).1.of_le (by decide)) (D.vac x h') (hv.wave x hx)
  rw [← (current_eq p ((mem_ball.mp hp).trans (by linarith))).2]
  refine test (z := z) ne (show 0 < r / 2 by linarith) ?_ ?_ ?_ ?_ p ps (by linarith)
  · exact initial_integral isOpen_ball (hy.mono (ball_subset_ball (by linarith)))
      (fun w hw => (D.cd _ (D.sub (inside₀ w hw))).of_le (by decide))
      (fun w hw => D.sliced _ (D.sub (inside₀ w hw)))
      (fun w hw => D.vac _ (D.sub (inside₀ w hw)))
      (fun w hw => hv.initial w (ball_subset_ball (by linarith) hw))
      (fun w hw => (eq _ (inside₀ w hw)).1)
      ⟨closedBall z (r / 4), closedBall_subset_ball (by linarith), isCompact_closedBall ..,
       fun w hw hk => outer _
        (by rw [tx_zero]; exact left_mem_uIcc)
        (by rw [sp_tx]; exact le_of_lt hw)
        (by rw [sp_tx]; exact lt_of_not_ge hk)⟩
  · refine setIntegral_eq_zero_of_forall_eq_zero fun w hw => current_zero (supp _ ?_ ?_) ..
    · rw [tx_zero, sub_self, abs_zero, mul_zero, zero_add]
      exact inside _ (by rw [tx_zero]; exact right_mem_uIcc) (by rw [sp_tx]; exact le_of_lt hw)
    · rw [tx_zero, sub_self, abs_zero, mul_zero, zero_add, dist_tx, Real.dist_eq, ds]
      exact (show _ < 2 * δ r c by linarith).trans_le (le_max_left ..)
  · exact fun x hx h _ => current_zero (outer x hx h.le (by linarith)) ..
  · intro x hx h
    obtain ⟨a, e⟩ := current_eq x (inside _ hx h)
    exact ⟨a, e.symm ▸ hn x⟩

private theorem kill (hv : Wire g t z r y v) {p} (hp : p ∈ ball (tx t z) (δ r c)) :
    killing (j1 g p) (j1 v p) = 0 := by
  have hs : p ∈ ball (tx t z) (4 * r / 5) :=
    ball_subset_ball (by linarith [D.size.2.1, D.hr.1]) hp
  have hg := D.cd p (D.sub hs)
  have hc := hv.cd p hs
  have hd := (D.sliced p (D.sub hs)).det_ne
  by_contra h
  let w := (dewitt (g p))⁻¹ *ᵥ killing (j1 g p) (j1 v p)
  have pos : 0 < output g v p w := by
    unfold w
    rw [output, mv_inv (dewitt_det hd)]
    simpa using dotProduct_star_self_pos_iff.mpr h
  have cont : ContinuousAt (fun x => output g v x w) p := by
    have := j1_cd (m := 0) hg (by decide)
    have := j1_cd (m := 0) hc (by decide)
    apply ContDiffAt.continuousAt (𝕜 := ℝ) (n := 0)
    unfold output
    smooth_at [killing_cd, dewitt_cd] <;> first | exact hd | decide
  obtain ⟨U, sub, ho, pu⟩ := _root_.mem_nhds_iff.mp (inter_mem (isOpen_ball.mem_nhds hp)
    (cont.eventually (lt_mem_nhds pos)))
  obtain ⟨f, supp, fc, fr⟩ := ho.exists_contDiff_support_eq (n := 10)
  have ident (x) : output g v x (f x • w) = f x * output g v x w := by
    rw [output, output, mulVec_smul, dotProduct_smul, smul_eq_mul]
  have fp : f p ≠ 0 := supp.symm.subset pu
  apply mul_ne_zero fp pos.ne'
  rw [← ident]
  refine D.read hy hv (f := fun x => f x • w) (fc.smul contDiff_const) ?_ ?_ hp
  · intro x hx
    have : f x = 0 := by
      by_contra h
      exact hx.asymm (sub (supp ▸ h)).1
    rw [this, zero_smul]
  · intro x
    rw [ident]
    by_cases hx : f x = 0
    · simp [hx]
    exact mul_nonneg (fr (mem_range_self x)).1 (le_of_lt (sub (supp ▸ hx)).2)

private theorem vanish (w : NoKilling (fun x => mat (g x)) (ball (tx t z) (δ r c))) :
    EqOn y 0 (ball z r) := by
  have i (u) (hu : u ∈ ball z r) : tx t u ∈ ball (tx t z) r := by
    simpa only [mem_ball, dist_tx, dist_self, max_lt_iff] using And.intro D.hr.1 hu
  have hs u hu := D.sliced _ (i u hu)
  have cd u hu : ContDiffAt ℝ 11 (data g t) u :=
    contDiffAt_sliceData (mat_isMetricAt ((D.cd _ (i u hu)).of_le (by decide))
      (hs u hu).det_ne) (hs u hu)
  have hd u hu : 0 < (data g t u).1.det := (hs u hu).sliceMetric_posDef.det_pos
  let d := fun u => initial (g (tx t u)) (y u)
  have dc u hu : ContDiffAt ℝ 11 d u :=
    initial_cd (((D.cd _ (i u hu)).of_le (by decide)).comp u (by smooth_at))
      (Adj.boot (k := 10) hy isOpen_ball hu (cd u hu) (hd u hu)) (hs u hu)
  obtain ⟨v, eq, init⟩ := solve D.hr t D.sliced
    (fun x hx => (D.cd x hx).of_le (by decide))
    (fun x hx => A_cd (D.sliced x hx).det_ne ((D.cd x hx).of_le (by decide)))
    (f := 0) contDiff_const dc (fun u hu => velocity_cd (hs u hu)
      ((D.cd _ (i u hu)).of_le (by decide)) (dc u hu))
  have wire : Wire g t z r y v := by
    refine ⟨fun x hx => (eq x hx).1.of_le (by decide), fun x hx => (eq x hx).2, ?_⟩
    intro u hu
    have hx : tx t u ∈ ball (tx t z) (4 * r / 5) := by
      simp [dist_tx, mem_ball.mp hu]
    exact ⟨(init u hu).1, velocity_good (D.sliced _ (D.sub hx))
      ((eq _ hx).1.differentiableAt (by decide))
      (mem_of_superset (isOpen_ball.mem_nhds hu) (fun _ h => (init _ h).1))
      (init u hu).2⟩
  have sub : ball (tx t z) (δ r c) ⊆ ball (tx t z) (4 * r / 5) :=
    ball_subset_ball (by linarith [D.hr.1, D.size.2.1])
  have hz : EqOn v 0 (ball (tx t z) (δ r c)) := by
    refine noKilling_iff.mp w v (fun _ hp => wire.cd _ (sub hp)) (fun p hp => ?_)
    have h := killing_j1 ((D.cd _ (D.sub (sub hp))).differentiableAt (by decide)) v
    rw [D.kill hy wire hp, map_zero] at h
    exact (smul_eq_zero.mp h.symm).resolve_left (by norm_num)
  refine Adj.vanish_local hy isOpen_ball (fun u hu => Adj.cd_coef (k := 1)
    ((cd u hu).of_le (by decide)) (hd u hu)) (convex_ball ..).isPreconnected Subset.rfl
    (mem_ball_self D.hr.1) ?_
  filter_upwards [ball_mem_nhds z D.size.1] with u hu
  have hx : tx t u ∈ ball (tx t z) (δ r c) := by simp [dist_tx, mem_ball.mp hu]
  apply initial_zero (D.sliced _ (D.sub (sub hx)))
  exact (wire.initial u (ball_subset_ball (by linarith [D.hr.1, D.size.2.1]) hu)).1.symm.trans (hz hx)

end Site

public theorem makeAPI [WaveAPI] [FinitePropagation] [GeometryAPI] [SecondAPI]
    [CurvatureAPI] [Change.API] : KID_API where
  stable ho hc hw ho' hne hs h ht hv he :=
    Adj.kernel_stable ho hc (fun u hu => (hw u hu).2.det_pos) ho' hne hs h ht hv
      (he.mono fun _ e u hu => ⟨(e u hu).1, (e u hu).2.det_pos⟩)
  witness {m Λ t z r c} hr hc hg hs hv speed w y hy := by
    let g := fun x => ten (m x)
    have e x (hx : x ∈ ball (tx t z) r) : mat (g x) = m x := mat_ten_of_isSymm (hs x hx).isSymm
    have loc x (hx : x ∈ ball (tx t z) r) : (fun u => mat (g u)) =ᶠ[𝓝 x] m :=
      mem_of_superset (isOpen_ball.mem_nhds hx) fun _ => e _
    have dc x (hx : x ∈ ball (tx t z) r) : ContDiffAt ℝ 40 g x :=
      ten.contDiff.contDiffAt.comp x (hg x hx).1
    have D : Site g Λ t z r c := by
      refine ⟨hr, hc, dc, fun x hx => by rw [e x hx]; exact hs x hx,
        fun x hx => by rw [e x hx]; exact speed x hx, fun x hx => ?_⟩
      rw [ein_zero ((dc x hx).of_le (by decide)) (by rw [e x hx]; exact (hs x hx).det_ne),
        ricci_congr (loc x hx), e x hx, hv x hx]
    apply D.vanish
    · exact hy.congr isOpen_ball (fun u hu => sliceData_congr
        (loc _ (by simp [dist_tx, mem_ball.mp hu])).symm)
    · rw [noKilling_iff]
      refine fun v h h' => noKilling_iff.mp w v h (fun p hp => ?_)
      have hh := h' hp
      change p ∈ ball (tx t z) (δ r c) at hp
      have he := loc p (ball_subset_ball (by linarith [hr.1, D.size.2.1]) hp)
      unfold symgrad at hh
      rw [christ_congr he] at hh
      exact hh

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Wiring.makeAPI

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Wiring
