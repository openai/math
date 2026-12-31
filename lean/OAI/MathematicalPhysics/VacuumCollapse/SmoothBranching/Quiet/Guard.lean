module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet.Supplement
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStep
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorBilinearSmooth
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.PropagateStepDomain
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Propagation.PropagateGeometry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEBanach
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Causal boundary geometry of quiet caps

* Strict step condition on the compact footprint.
  The pole case uses just the second derivative test along each timelike
  direction.
* Robust outer guard, a specialization of `PDE.Propagation.stable`.
* Running generators all the way between boundary cuts (`FlowAPI`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet

set_option autoImplicit false

noncomputable section
section
open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open Cartan _root_.Filter _root_.Set PDE _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise

variable {c : Cap} {f : V 4 → ℝ} {g : V 4 → Mat 4 4}
    {p : V 4} {K : Set (V 4)}

sb_fix_matrix

public section

/-! ### Outflow and strict dependence -/

lemma df (hs : Sliced (g p)) (f : V 4 → ℝ) (v : V 4) :
    fderiv ℝ f p v = bil (g p) v (Coord.gradUp g f p) := by
  rw [← grad_dot, bil, Coord.gradUp, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs.det_ne), one_mulVec]
  exact dotProduct_comm _ _

lemma Outflow.ne_zero (h : Outflow c f p) : Coord.gradUp c.g f p ≠ 0 := by
  intro hz
  exact h.1.ne (congrFun hz 0).symm

lemma Outflow.neg (h : Outflow c f p) (hs : Sliced (c.g p)) {v : V 4}
    (ht : 0 < v 0) (hv : bil (c.g p) v v < 0) : fderiv ℝ f p v < 0 := by
  rw [df hs]
  exact hs.good.bil_time_causal ⟨hv,ht⟩ (hs.causal_iff.mpr ⟨h.2.le,h.1.le⟩) h.ne_zero

lemma pastStep_ge (hs : Sliced (c.g p)) (hf : DifferentiableAt ℝ f p) (a : ℝ)
    (hp : a ≤ f p) (out : f p = a → Outflow c f p) :
    PastStep c.g {q | a ≤ f q} p := by
  have step : PastStep c.g {q | -f q ≤ -a} p := by
    apply PastStep.sublevel (neg_le_neg hp) hf.continuousAt.neg
    intro he
    refine ⟨hf.neg, fun v ht hv => ?_⟩
    rw [fderiv_neg]
    exact neg_pos.mpr ((out (neg_inj.mp he)).neg hs ht hv)
  simpa only [neg_le_neg_iff] using step

lemma pastStep_of_local {L : Set (V 4)} (h : PastStep g K p)
    (he : ∀ᶠ q in 𝓝 p, q ∈ K → q ∈ L) : PastStep g L p :=
  (h.inter (.of_mem_nhds (K := {q | q ∈ K → q ∈ L}) he)).mono
    (fun _ hx => hx.2 hx.1)

lemma grad_cd {k : ℕ∞ω} (hs : Sliced (g p)) (hg : ContDiffAt ℝ k g p)
    (hf : ContDiffAt ℝ (k+1) f p) :
    ContDiffAt ℝ k (Coord.gradUp g f) p :=
  (hg.matrix_inv hs.det_ne).matrix_mulVec (hf.grad le_rfl)

lemma grad_zero (hf : fderiv ℝ f p = 0) : grad f p = 0 := by
  ext
  simp [grad, pd, hf]

lemma deriv_grad_crit (hs : Sliced (g p)) (hf : ContDiffAt ℝ 2 f p)
    (hz : fderiv ℝ f p = 0) (b : ℝ)
    (hh : Coord.hessian g f p = b • g p) (v : V 4) :
    fderiv ℝ (grad f) p v = b • (g p *ᵥ v) := by
  have hdf := (hf.grad (k := 1) le_rfl).differentiableAt one_ne_zero
  ext j
  rw [fderiv_apply_eq_sum_pd]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hz' (i) : pd i f p = 0 := congrFun (grad_zero hz) i
  have he : pd i (pd j f) p = b * g p i j := by
    simpa [Coord.hessian, hz'] using congrFun (congrFun hh i) j
  change v i * _ = b * (g p j i * v i)
  rw [← pd_apply hdf j]
  change v i * pd i (pd j f) p = _
  rw [he, hs.isSymm.apply j i]
  ring

private lemma right {F : ℝ → ℝ} {a} (h : HasDerivAt F a 0)
    (ha : 0 < a) (hz : F 0 = 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ F t := by
  filter_upwards [h.tendsto_slope_zero_right.eventually (le_mem_nhds ha), self_mem_nhdsWithin]
    with t ht ht'
  rw [zero_add, hz, sub_zero, smul_eq_mul] at ht
  exact nonneg_of_mul_nonneg_right ht (inv_pos.mpr ht')

lemma crit_step (hs : Sliced (g p)) (hg : ContDiffAt ℝ 1 g p)
    (hf : ContDiffAt ℝ 2 f p) (hz : fderiv ℝ f p = 0) {b : ℝ} (hb : b < 0)
    (hh : Coord.hessian g f p = b • g p) {v : V 4}
    (ht : v 0 < 0) (hv : bil (g p) v v < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f p ≤ f (p + t • v) ∧ 0 ≤ Coord.gradUp g f (p + t • v) 0 := by
  let r := fun t : ℝ => p + t • v
  have r0 : r 0 = p := by simp [r]
  have dr (t) : HasDerivAt r v t :=
    hasDerivAt_id' t |>.smul_const v |>.const_add p |> (one_smul ℝ v ▸ ·)
  have dg : HasDerivAt (fun t => grad f (r t)) (b • (g p *ᵥ v)) 0 := by
    rw [← deriv_grad_crit hs hf hz b hh]
    exact HasFDerivAt.comp_hasDerivAt 0 (by
      rw [r0]; exact ((hf.grad (k := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt) (dr 0)
  have dh := dg.dotProduct (hasDerivAt_const (0:ℝ) v)
  rw [dotProduct_zero, add_zero, smul_dotProduct, smul_eq_mul,
    dotProduct_comm _ v] at dh
  have hpos := right dh (mul_pos_of_neg_of_neg hb hv) (by rw [r0, grad_zero hz, zero_dotProduct])
  have hinv : DifferentiableAt ℝ ((fun x => (g x)⁻¹) ∘ r) 0 :=
    DifferentiableAt.comp _ (by
      rw [r0]; exact (hg.matrix_inv hs.det_ne).differentiableAt one_ne_zero) (dr 0).differentiableAt
  simp only [Function.comp_def] at hinv
  have dm := hinv.hasDerivAt.matrix_mulVec dg
  rw [r0, grad_zero hz, mulVec_zero, mulVec_smul, mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs.det_ne), one_mulVec, zero_add] at dm
  have df : ∀ᶠ t in 𝓝 0, HasDerivAt (fun s => f (r s)) (grad f (r t) ⬝ᵥ v) t := by
    have ht' := (dr 0).continuousAt.tendsto
    rw [r0] at ht'
    filter_upwards [ht'.eventually (hf.eventually (by decide))] with t h
    rw [grad_dot]
    exact (h.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt _ (dr t)
  have hm := right (hasDerivAt_pi.mp dm 0) (mul_pos_of_neg_of_neg hb ht)
    (by rw [r0, grad_zero hz, mulVec_zero]; rfl)
  obtain ⟨a,ha,hall⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hpos.and (df.filter_mono nhdsWithin_le_nhds))
  filter_upwards [hm, Ioc_mem_nhdsGT ha] with t hm' ht'
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) :
      HasDerivAt (fun s => f (r s)) (grad f (r x) ⬝ᵥ v) x := by
    rcases hx.1.eq_or_lt with rfl|hx'
    · exact df.self_of_nhds
    · exact (hall ⟨hx',hx.2.trans ht'.2⟩).2
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope _ _ ht'.1
    (fun _ hy => (hd _ hy).continuousAt.continuousWithinAt)
    (fun _ hy => hd _ (Ioo_subset_Icc_self hy))
  rw [r0, sub_zero] at he
  have h := (le_div_iff₀ ht'.1).mp ((hall ⟨hx.1,hx.2.le.trans ht'.2⟩).1.trans_eq he)
  rw [zero_mul, sub_nonneg] at h
  exact ⟨h, hm'⟩

lemma PastShape.nonneg {v} (cap : PastShape c K v) (hp : p ∈ K) :
    0 ≤ p 0 ∧ 0 ≤ c.Ω p := by
  rcases eq_or_ne p v with rfl|hne
  · exact ⟨cap.time_pos.le, cap.Ω_zero.ge⟩
  · exact (cap.local_iff hp hne).self_of_nhds.mp hp

lemma PastShape.step {v} (cap : PastShape c K v) (hp : p ∈ K) (ht : 0 < p 0)
    (hs : Sliced (c.g p)) (hg : ContDiffAt ℝ 1 c.g p) (ho : ContDiffAt ℝ 2 c.Ω p) :
    PastStep c.g K p := by
  rcases eq_or_ne p v with rfl|hne
  · refine pastStep_of_local (K := {q | 0 ≤ c.Ω q ∧ 0 ≤ Coord.gradUp c.g c.Ω q 0}) ?_
      (cap.cone_iff.mono fun _ => Iff.mpr)
    obtain ⟨b,hb,hh⟩ := cap.hess
    intro w hw hv
    simpa [sub_eq_add_neg, cap.Ω_zero] using
      crit_step (v := -w) hs hg ho cap.crit hb hh (by simpa) (by simpa [bil, mulVec_neg] using hv)
  · apply pastStep_of_local (pastStep_ge hs (ho.differentiableAt (by decide)) 0 (cap.nonneg hp).2
      (cap.scri hp hne))
    filter_upwards [cap.local_iff hp hne, ((continuous_apply 0).tendsto p).eventually
      (le_mem_nhds ht)] with q hq ht' ho'
    exact hq.mpr ⟨ht',ho'⟩

lemma FutureShape.values {k h a} (cap : FutureShape k c K h a) (hp : p ∈ K) :
    0 ≤ p 0 ∧ 0 ≤ c.Ω p ∧ 0 ≤ h p :=
  (cap.local_iff hp).self_of_nhds.mp hp

lemma FutureShape.step {k h a} (cap : FutureShape k c K h a) (hk : 1 ≤ k)
    (hp : p ∈ K) (ht : 0 < p 0) (hs : Sliced (c.g p)) (ho : DifferentiableAt ℝ c.Ω p) :
    PastStep c.g K p := by
  have s1 := pastStep_ge hs ho 0 (cap.values hp).2.1 (cap.scri hp)
  have s2 : PastStep c.g {q | 0 ≤ h q} p := by
    rcases le_or_gt (h p) a with hh|hh
    · obtain ⟨hd,hf⟩ := (cap.optical hp hh).self_of_nhds
      exact pastStep_ge hs ((hd.of_le hk).differentiableAt one_ne_zero) 0
        (cap.values hp).2.2 fun _ => hf
    · exact .of_mem_nhds ((cap.outside hp hh).mono fun _ hx => cap.nonneg.trans hx.le)
  apply pastStep_of_local (s1.inter s2)
  filter_upwards [cap.local_iff hp, ((continuous_apply 0).tendsto p).eventually
    (le_mem_nhds ht)] with q hq ht' hh
  exact hq.mpr ⟨ht',hh⟩

/-- Relative outer guard for evolving from time zero. The step condition holds
for close metrics too; the closeness test at a point uses only metric values there. -/
lemma guard (hc : IsCompact K)
    (hg : ∀ p ∈ K, ContDiffAt ℝ 1 g p ∧ Sliced (g p))
    (step : ∀ p ∈ K, 0 < p 0 → PastStep g K p)
    {U} (hU : U ∈ 𝓝ˢ K) :
    ∃ L, IsCompact L ∧ L ⊆ U ∧ (∀ p ∈ L, 0 ≤ p 0) ∧
      (∀ p ∈ K, ∀ᶠ q in 𝓝 p, 0 ≤ q 0 → q ∈ L) ∧
      ∃ δ > 0, ∀ g', ∀ p ∈ L, 0 < p 0 → dist (g' p) (g p) ≤ δ → PastStep g' L p := by
  obtain ⟨ε,hε,hu⟩ := hc.exists_cthickening_subset_open isOpen_interior
    (show K ⊆ interior U from fun p hp =>
      mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hU p hp))
  obtain ⟨L,hc',hv,hclose,δ,hδ,hs⟩ := Propagation.stable hc (s := -1) (by norm_num)
    (fun p hp => (hg p hp).1) (fun p hp => (hg p hp).2) hε
  refine ⟨L ∩ {p | 0 ≤ p 0}, hc'.inter_right (isClosed_le continuous_const (continuous_apply _)),
    ?_, fun _ hp => hp.2, ?_, δ,hδ,?_⟩
  · intro p hp
    obtain ⟨x,hx,hd⟩ := hclose p hp.1
    exact interior_subset (hu (Metric.mem_cthickening_of_dist_le _ _ _ _ hx hd))
  · intro p hp
    filter_upwards [hv p hp] with q hq ht using ⟨hq,ht⟩
  · intro g' p hp ht hd
    rcases hs g' p hp.1 hd with h|⟨x,hx,_,ht',h⟩
    · exact (Propagation.step_neg.mp h).inter
        (.of_mem_nhds (((continuous_apply 0).tendsto p) (le_mem_nhds ht)))
    · exact False.elim (h (Propagation.step_neg.mpr (step x hx (by linarith only [ht, ht']))))

end

/-! ### Flow along a null strip -/

-- Off the strip, project to a tangent to the f-levels.

def corrected (c : Cap) (f : V 4 → ℝ) (p : V 4) : V 4 :=
  let v := Coord.gradUp c.g f p
  let n := grad f p
  v - ((n ⬝ᵥ v) / (n ⬝ᵥ n)) • n

def field (c : Cap) (f : V 4 → ℝ) (p : V 4) : V 4 :=
  (corrected c f p 0)⁻¹ • corrected c f p

lemma corrected_eq (hs : Sliced (c.g p)) (hf : Outflow c f p) :
    corrected c f p = Coord.gradUp c.g f p := by
  unfold corrected
  simp only [grad_dot, df hs, hf.2, zero_div, zero_smul, sub_zero]

lemma field_tangent (c : Cap) (f : V 4 → ℝ) (p : V 4) :
    fderiv ℝ f p (field c f p) = 0 := by
  rw [← grad_dot]
  by_cases hz : grad f p = 0
  · rw [hz, zero_dotProduct]
  have hd := mt dotProduct_self_eq_zero.mp hz
  simp [field, corrected, dotProduct_sub, dotProduct_smul, div_mul_cancel₀ _ hd]

structure Strip (c : Cap) (K : Set (V 4)) (f : V 4 → ℝ) (a : ℝ)
    (b : V 4 → ℝ) (r : ℝ) : Prop where
  compact : IsCompact K
  local_iff {p : V 4} : p ∈ K → ∀ᶠ q in 𝓝 p, q ∈ K ↔ 0 ≤ q 0 ∧ f q = a ∧ r ≤ b q
  sliced {p : V 4} : p ∈ K → Sliced (c.g p)
  cg {p : V 4} : p ∈ K → ContDiffAt ℝ 1 c.g p
  cf {p : V 4} : p ∈ K → ContDiffAt ℝ 2 f p
  out {p : V 4} : p ∈ K → Outflow c f p
  high {p : V 4} : p ∈ K → r < b p → ∀ᶠ q in 𝓝 p, r < b q
  cut {p : V 4} : p ∈ K → b p = r → DifferentiableAt ℝ b p ∧
    bil (c.g p) (Coord.gradUp c.g f p) (Coord.gradUp c.g b p) < 0

namespace Strip
variable {a r : ℝ} {b : V 4 → ℝ} (s : Strip c K f a b r)
include s

lemma values (hp : p ∈ K) : 0 ≤ p 0 ∧ f p = a ∧ r ≤ b p :=
  (s.local_iff hp).self_of_nhds.mp hp

lemma cd_cor (hp : p ∈ K) : ContDiffAt ℝ 1 (corrected c f) p := by
  have hv := grad_cd (s.sliced hp) (s.cg hp) (s.cf hp)
  have hn := (s.cf hp).grad (k := 1) le_rfl
  have hne : grad f p ≠ 0 := by
    intro hz
    apply (s.out hp).ne_zero
    change (c.g p)⁻¹ *ᵥ grad f p = 0
    rw [hz, mulVec_zero]
  exact hv.sub (((hn.dotProduct hv).div (hn.dotProduct hn)
    (mt dotProduct_self_eq_zero.mp hne)).smul hn)

lemma cor_ne (hp : p ∈ K) : corrected c f p 0 ≠ 0 := by
  rw [corrected_eq (s.sliced hp) (s.out hp)]
  exact (s.out hp).1.ne'

lemma cd (hp : p ∈ K) : ContDiffAt ℝ 1 (field c f) p :=
  (((contDiffAt_pi.mp (s.cd_cor hp)) 0).inv (s.cor_ne hp)).smul (s.cd_cor hp)

lemma field_eq (hp : p ∈ K) : field c f p = ray c f p := by
  rw [field, ray, corrected_eq (s.sliced hp) (s.out hp)]

lemma cut_deriv (hp : p ∈ K) (hc : b p = r) :
    fderiv ℝ b p (field c f p) < 0 := by
  rw [s.field_eq hp, ray, map_smul, df (s.sliced hp)]
  exact mul_neg_of_pos_of_neg (inv_pos.mpr (s.out hp).1) (s.cut hp hc).2

omit s in
lemma locally_const {F : ℝ → ℝ} {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, HasDerivAt F 0 y) :
    ∀ᶠ y in 𝓝 x, F y = F x := by
  obtain ⟨a,b,hx,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hf
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ hz => (h hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (h hz).deriv) hy hx

lemma local_run {γ : ℝ → V 4} {t : ℝ}
    (hγ : ∀ᶠ y in 𝓝 t, HasDerivAt γ (field c f (γ y)) y)
    (hp : γ t ∈ K) (ht : γ t 0 = t) :
    ∀ᶠ y in 𝓝 t, γ y 0 = y ∧ (γ y ∈ K ↔ 0 ≤ y ∧ r ≤ b (γ y)) := by
  have hc := hγ.self_of_nhds.continuousAt
  have time : ∀ᶠ y in 𝓝 t, γ y 0 - y = γ t 0 - t := by
    apply locally_const (F := fun y => γ y 0 - y)
    have hn := ((contDiffAt_pi.mp (s.cd_cor hp)) 0).continuousAt.eventually_ne (s.cor_ne hp)
    filter_upwards [hγ, hc.eventually hn] with y hd hne
    have he := hasDerivAt_pi.mp hd 0
    rw [field, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne] at he
    simpa only [sub_self] using! he.sub (hasDerivAt_id' y)
  have level : ∀ᶠ y in 𝓝 t, f (γ y) = f (γ t) := by
    apply locally_const (F := f ∘ γ)
    filter_upwards [hγ, hc.eventually ((s.cf hp).eventually (by decide))] with y hd hf
    simpa only [field_tangent] using
      (hf.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt y hd
  rw [ht, sub_self] at time
  filter_upwards [time, level, hc.eventually (s.local_iff hp)] with y ht' hf hm
  refine ⟨sub_eq_zero.mp ht', ?_⟩
  rwa [sub_eq_zero.mp ht', hf, and_iff_right (s.values hp).2.1] at hm

lemma local_cut {γ : ℝ → V 4} {t : ℝ} (hγ : HasDerivAt γ (field c f (γ t)) t)
    (hp : γ t ∈ K) :
    ∀ᶠ y in 𝓝 t, r ≤ b (γ y) ↔ y ≤ t ∨ b (γ t) ≠ r := by
  rcases (s.values hp).2.2.lt_or_eq with h|h
  · filter_upwards [hγ.continuousAt.eventually (s.high hp h)] with y hy
    exact iff_of_true hy.le (Or.inr h.ne')
  · have hd := (s.cut hp h.symm).1.hasFDerivAt.comp_hasDerivAt t hγ
    have hslope := hd.tendsto_slope.eventually (gt_mem_nhds (s.cut_deriv hp h.symm))
    filter_upwards [eventually_nhdsWithin_iff.mp hslope] with y hy
    by_cases he : y = t
    · rw [he]
      exact iff_of_true h.le (Or.inl le_rfl)
    rw [or_iff_left (not_not_intro h.symm)]
    specialize hy he
    rw [slope_def_field, Function.comp_apply, Function.comp_apply, ← h] at hy
    rcases lt_or_gt_of_ne he with h'|h'
    · have hh := (div_lt_iff_of_neg (sub_neg.mpr h')).mp hy
      exact iff_of_true (by linarith only [hh]) h'.le
    · have hh := (div_lt_iff₀ (sub_pos.mpr h')).mp hy
      exact iff_of_false (by linarith only [hh]) h'.not_ge

omit s in
lemma interval {S : Set ℝ} (hc : IsCompact S) (hne : S.Nonempty)
    (R : ℝ → Prop)
    (hl : ∀ t ∈ S, ∀ᶠ y in 𝓝 t, y ∈ S ↔ 0 ≤ y ∧ (y ≤ t ∨ R t)) :
    ∃ T ∈ S, S = Icc 0 T ∧ ¬ R T ∧ ∀ t ∈ Ico 0 T, R t := by
  obtain ⟨T,hT,hm⟩ := hc.exists_isMaxOn hne continuousOn_id
  have hm' {x} (hx : x ∈ S) : x ≤ T := hm hx
  have h0 {t} (ht : t ∈ S) := ((hl t ht).self_of_nhds.mp ht).1
  have hsub : Icc 0 T ⊆ S := by
    apply (hc.isClosed.inter isClosed_Icc).Icc_subset_of_forall_exists_lt hT
    intro x hx y hy
    have h : ∀ᶠ z in 𝓝[<] x, z ∈ S ∧ z ∈ Ico y x := by
      filter_upwards [(hl x hx.1).filter_mono nhdsWithin_le_nhds, Ico_mem_nhdsLT hy,
        Ico_mem_nhdsLT hx.2.1] with z hz hy' hx'
      exact ⟨hz.mpr ⟨hx'.1, .inl hx'.2.le⟩,hy'⟩
    exact h.exists
  refine ⟨T,hT,Subset.antisymm (fun x hx => ⟨h0 hx,hm' hx⟩) hsub, fun h => ?_, ?_⟩
  · obtain ⟨y,hy,(hy' : T < y)⟩ :=
      (((hl T hT).filter_mono nhdsWithin_le_nhds).and
        (show ∀ᶠ y in 𝓝[>] T, T < y from self_mem_nhdsWithin)).exists
    exact hy'.not_ge (hm' (hy.mpr ⟨(h0 hT).trans hy'.le,.inr h⟩))
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := (((hl x (hsub ⟨hx.1,hx.2.le⟩)).filter_mono nhdsWithin_le_nhds).and
      (Ioc_mem_nhdsGT hx.2)).exists
    exact (hy.mp (hsub ⟨hx.1.trans hy'.1.le,hy'.2⟩)).2.resolve_left hy'.1.not_ge

lemma run {U : Set (V 4)} (hku : K ⊆ U) (hp : p ∈ K) :
    ∃ T γ, Generator c U f p T γ ∧ b (γ T) = r ∧ ∀ t ∈ Ico 0 T, r < b (γ t) := by
  let P := odeC (fun z => field c f z.2)
  have hP : P.Good := odeC_good _
  have dom (t : ℝ) (q) (hq : q ∈ K) : (t,q) ∈ P.domain :=
    show ContDiffAt ℝ 1 (field c f ∘ Prod.snd) (t,q) from (s.cd hq).comp (t,q) contDiffAt_snd
  let γ := P.flow (p 0) p
  have hit : γ (p 0) = p := P.flow_self ..
  let I := P.life (p 0) p
  have op {t} (ht : t ∈ I) : ∀ᶠ x in 𝓝 t, x ∈ I :=
    (hP.isOpen_life _ _).mem_nhds ht
  have hd {t} (ht : t ∈ I) : HasDerivAt γ (field c f (γ t)) t :=
    ((hP.sol_flow (p 0) p) t ht).2.hasDerivAt (op ht)
  let S := {t | t ∈ I ∧ γ t ∈ K ∧ γ t 0 = t}
  have hp' : p 0 ∈ S := ⟨hP.lives_refl (dom _ _ hp), by rw [hit]; exact ⟨hp,rfl⟩⟩
  have hc : IsCompact S := by
    refine (s.compact.image (continuous_apply 0)).of_isClosed_subset ?_
      (fun t ht => ⟨γ t, ht.2.1, ht.2.2⟩)
    apply isClosed_of_closure_subset
    intro t ht
    have := mem_closure_iff_nhdsWithin_neBot.mp ht
    have he : ∀ᶠ y in 𝓝[S] t, y ∈ S := self_mem_nhdsWithin
    have hm : ∀ᶠ y in 𝓝[S] t, γ y ∈ K := he.mono fun _ hy => hy.2.1
    have hi : t ∈ I := hP.lives_of_frequently_isCompact (a := id)
      (he.mono fun _ hy => hy.1) continuousWithinAt_id s.compact (dom t) hm.frequently
    have hγ := (hd hi).continuousAt.continuousWithinAt (s := S)
    exact ⟨hi, s.compact.isClosed.mem_of_tendsto hγ hm, tendsto_nhds_unique_of_eventuallyEq
      (tendsto_pi_nhds.mp hγ 0) continuousWithinAt_id (he.mono fun _ hy => hy.2.2)⟩
  obtain ⟨T,_,hs,hT,hlt⟩ := interval hc ⟨_,hp'⟩ (fun t => b (γ t) ≠ r) (by
    intro t ht
    have hi := op ht.1
    filter_upwards [hi, s.local_run (hi.mono fun _ => hd) ht.2.1 ht.2.2,
      s.local_cut (hd ht.1) ht.2.1] with y hy hq hc'
    rw [show y ∈ S ↔ γ y ∈ K by
      exact ⟨fun h => h.2.1, fun h => ⟨hy,h,hq.1⟩⟩, hq.2,hc'])
  have m {t} (ht : t ∈ Icc 0 T) : t ∈ S := hs.symm ▸ ht
  refine ⟨T,γ,?_,not_not.mp hT,fun t ht => ?_⟩
  · exact {
      hit
      span := hs ▸ hp'
      stays := fun _ ht => hku (m ht).2.1
      time := fun _ ht => (m ht).2.2
      level := fun _ ht => (s.values (m ht).2.1).2.1.trans (s.values hp).2.1.symm
      deriv := fun _ ht => by rw [← s.field_eq (m ht).2.1]; exact hd (m ht).1 }
  · exact lt_of_le_of_ne (s.values (m ⟨ht.1,ht.2.le⟩).2.1).2.2 (hlt t ht).symm

end Strip

public theorem makeFlowAPI : FlowAPI where
  band {k c K h a p} hk cap cd hp hh := by
    let L := K ∩ {q | h q = h p}
    have opt {q} (hq : q ∈ L) := cap.optical hq.1 (hq.2.trans_le hh)
    have s : Strip c L h (h p) c.Ω 0 := {
      compact := by
        have hc := (cap.compact_le hh).inter_right (cap.compact_ge hh).isClosed
        convert hc using 1
        ext q
        simp only [L, mem_inter_iff, mem_ofPred]
        rw [le_antisymm_iff]
        tauto
      sliced := fun hq => (cd _ hq.1).2.2
      cg := fun hq => (cd _ hq.1).1
      cf := fun hq => (opt hq).self_of_nhds.1.of_le hk
      out := fun hq => (opt hq).self_of_nhds.2
      high := fun hq hr => (cd _ hq.1).2.1.continuousAt.eventually (lt_mem_nhds hr)
      local_iff := fun hq => by
        filter_upwards [cap.local_iff hq.1] with y hy
        rw [mem_inter_iff, mem_ofPred, hy]
        exact ⟨fun ⟨⟨ht,ho,_⟩,he⟩ => ⟨ht,he,ho⟩,
          fun ⟨ht,he,ho⟩ => ⟨⟨ht,ho,he.symm ▸ (cap.values hp).2.2⟩,he⟩⟩
      cut := fun hq he => by
        refine ⟨(cd _ hq.1).2.1.differentiableAt one_ne_zero, ?_⟩
        rw [bil_comm (cd _ hq.1).2.2.isSymm]
        exact (cap.transverse hq.1 (hq.2.trans_le hh) he).2 }
    exact s.run inter_subset_left ⟨hp,rfl⟩
  scri {k c K h a p b} hk cap cd hp hΩ hb hh := by
    let L := (K ∩ {q | b ≤ h q}) ∩ {q | c.Ω q = 0}
    have s : Strip c L c.Ω 0 h b := {
      compact := by
        have hc := cap.compact_ge hb.2
        have ho : ContinuousOn c.Ω (K ∩ {q | b ≤ h q}) :=
          fun _ hq => (cd _ hq.1).2.1.continuousAt.continuousWithinAt
        exact hc.of_isClosed_subset
          (ho.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton) inter_subset_left
      sliced := fun hq => (cd _ hq.1.1).2.2
      cg := fun hq => (cd _ hq.1.1).1
      cf := fun hq => (cd _ hq.1.1).2.1
      out := fun hq => cap.scri hq.1.1 hq.2
      high := fun hq => cap.high hq.1.1 hb.2
      local_iff := fun hq => by
        filter_upwards [cap.local_iff hq.1.1] with y hy
        simp only [L, mem_inter_iff, mem_ofPred, hy]
        exact ⟨fun ⟨⟨⟨ht,_,_⟩,hr⟩,he⟩ => ⟨ht,he,hr⟩,
          fun ⟨ht,he,hr⟩ => ⟨⟨⟨ht,he.ge,hb.1.trans hr⟩,hr⟩,he⟩⟩
      cut := fun hq he =>
        ⟨((cap.optical hq.1.1 (he.trans_le hb.2)).self_of_nhds.1.of_le hk).differentiableAt (by decide),
          (cap.transverse hq.1.1 (he.trans_le hb.2) hq.2).2⟩ }
    exact s.run (fun _ hq => hq.1.1) ⟨⟨hp,hh⟩,hΩ⟩

end

public section
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Quiet.makeFlowAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Quiet
