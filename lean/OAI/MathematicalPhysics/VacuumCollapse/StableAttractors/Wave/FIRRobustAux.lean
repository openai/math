module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustGain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRDomainAux
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.IsStable
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.WaveSpectralFloquetDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.EnergyBack
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.TransportPath
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighDomain
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRRobustDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportWeak
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.StrongStarAt.WaveSpectralStrongStar
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Spectral.Tools
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.WaveEvolutionAsCLM
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.HScale.SobScaleTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHigh
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.HF.TransportHighOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.LinearEq.EvolutionStability
public import Mathlib.Analysis.InnerProductSpace.Dual
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Robust convergence and decay

Implementation for `Robust`. First, continuous dependence on the torus.

Induct in the finite Picard formula: on weakly convergent inputs, readings
converge, so trajectories minus free propagation converge strongly.
Then, passing to long products, we propagate high frequency through the
whole product (erasing intermediate domain projections) and apply the
ray decay hypothesis. Thus modulo a compact operator (the contribution
via finitely many input modes) the product has small norm.

* `run_sub` → `run_cv` (strong-*), `run_small` (HF error).
* `RobustCv`: add HF propagation for free evolution, available under
  jet convergence and regularity.
* `Push`: carry the HF relation through compressed returns and their products.
* `Loop.split`: Ray decay gives contraction modulo compact.
  Hence robust quasi-compactness (`quasi`) or, in the stable case,
  smallness also at low frequency and hence contraction (`contract`).
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave

set_option autoImplicit false
open scoped Accelerate FastAdditive

noncomputable section
open StableAttractors.Extensions

open Set _root_.Filter Torus MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

namespace FIR

/-! ## Convergence helpers -/

section
variable {α β : Type*}

variable [TopologicalSpace α] [PseudoMetricSpace β] {K : Set α}
  {f : ℋ (α → β)} {g : α → β}

theorem cv_cont [FirstCountableTopology α]
    (h : ∀ (x : ℋ α) (y : α), Ev (x ∈ K) → Cv x y → Cv (f x) (g y)) :
    ContinuousOn g K := by
  intro y _
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have : ∀ᶠ x in 𝓝[K] y, Ev (dist (f x) (g y) ≤ ε / 2) := by
    apply Spillover.standard
    intro x hx
    obtain ⟨hx, hk⟩ := tendsto_nhdsWithin_iff.mp hx
    exact (h x y hk hx).ev (Metric.closedBall_mem_nhds _ (half_pos hε))
  filter_upwards [this, self_mem_nhdsWithin] with x hx hk
  exact (le_of_tendsto ((h x x (Ev.all hk) cv_const).dist tendsto_const_nhds) hx).trans_lt
    (half_lt_self hε)

theorem cv_uniform [FirstCountableTopology α] (hK : IsCompact K)
    (h : ∀ (x : ℋ α) (y : α), Ev (x ∈ K) → Cv x y → Cv (f x) (g y)) :
    TendstoUniformlyOn @f g curU K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨y, hy, hc⟩ := exists_cv_mem hK hx
  exact (((cv_cont h y hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hc, hx⟩)).dist
    (h x y hx hc)).eventually (gt_mem_nhds (by rwa [dist_self]))

end

variable {t u s : ℝ} {r : ℋ ℝ} {p : ℝ}

theorem cv_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℋ (ℝ → E)} {g : ℝ → E}
    (hf : Ev (IntervalIntegrable f volume t u)) (hg : IntervalIntegrable g volume t u)
    (hc : ∀ (q : ℋ ℝ) (a : ℝ), Ev (q ∈ Icc t u) → Cv q a → Cv (f q) (g a))
    (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    Cv (∫ x in t..r, f x) (∫ x in t..p, g x) := by
  have hi := hp.mem_closed isClosed_Icc hr
  have htu := hi.1.trans hi.2
  have hh := intervalIntegral.continuousOn_primitive_interval' hg left_mem_uIcc
  rw [uIcc_of_le htu] at hh
  apply ((hh p hi).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hp, hr⟩)).congr_dist
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (u - t + 1)
  have hpos : 0 < u - t + 1 := by linarith only [htu]
  have hδ : 0 < δ := div_pos hε hpos
  have he := Metric.tendstoUniformlyOn_iff.mp (cv_uniform isCompact_Icc hc) δ hδ
  evt [hr, hf, he]
  have hs : uIcc t r ⊆ uIcc t u := by
    rw [uIcc_of_le hr.1, uIcc_of_le htu]
    exact Icc_subset_Icc le_rfl hr.2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, Function.comp_apply, dist_eq_norm,
    ← intervalIntegral.integral_sub (hg.mono_set hs) (hf.mono_set hs)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := δ) ?_).trans_lt
  · rw [abs_of_nonneg (sub_nonneg.mpr hr.1)]
    apply (mul_lt_mul_of_pos_left (show r - t < u - t + 1 by linarith only [hr.2]) hδ).trans_eq
    exact div_mul_cancel₀ _ hpos.ne'
  · intro x hx
    rw [← dist_eq_norm]
    exact (he x (uIcc_of_le htu ▸ hs (uIoc_subset_uIcc hx))).le

variable {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E}

abbrev HCv (S : HScale E) (s : ℝ) (x : ℋ E) (y : E) := S.Lim s (@x) curU y

theorem cv_intv {f : ℋ (ℝ → E)} {g : ℝ → E}
    (hf : Ev (S.Intble s f (volume.restrict (Icc t u))))
    (hg : S.Intble s g (volume.restrict (Icc t u)))
    (hc : ∀ (q : ℋ ℝ) (a : ℝ), Ev (q ∈ Icc t u) → Cv q a → HCv S s (f q) (g a))
    (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    HCv S s (S.intv t r f) (S.intv t p g) := by
  have hi := hp.mem_closed isClosed_Icc hr
  have hs {p} (hp : p ∈ Icc t u) : uIcc t p ⊆ Icc t u :=
    uIcc_of_le hp.1 ▸ Icc_subset_Icc le_rfl hp.2
  have hu := hs (right_mem_Icc.mpr (hi.1.trans hi.2))
  have hh := cv_integral (E := S.Space s)
    (hf.mono fun h => (h.subset hu).intervalIntegrable) (hg.subset hu).intervalIntegrable
    (fun _ _ hq ha => (hc _ _ hq ha).pack) hr hp
  exact (HScale.lim_val_iff.mpr hh).congr' ((hf.and hr).mono fun h =>
    (h.1.subset (hs h.2)).val_intervalIntegral_pack)
    (hg.subset (hs hi)).val_intervalIntegral_pack

/-- Weak convergence tested against norm-convergent functionals. -/
structure WCv (S : HScale E) (s : ℝ) (x : ℋ E) (y : E) : Prop where
  has : S.Has s y
  ev : Ev (S.Has s x)
  dual {f : ℋ (S.Space s →L[ℂ] ℂ)} {g : S.Space s →L[ℂ] ℂ} :
    Cv f g → Cv (f (S.pack s x)) (g (S.pack s y))

variable {x z : ℋ E} {y w : E}

theorem HCv.weak (h : HCv S s x y) : WCv S s x y where
  has := h.has
  ev := h.ev
  dual := by
    intro f g hc
    exact (StrongStarAt.of_tendsto hc).clm_apply h.pack

namespace WCv

theorem congr (h : WCv S s x y) (he : Ev (x = z)) : WCv S s z y :=
  ⟨h.has, (h.ev.and he).mono fun hp => hp.2 ▸ hp.1, fun hc =>
    (h.dual hc).congr_ev (he.mono fun hh => by rw [hh])⟩

theorem add (h : WCv S s x y) (k : WCv S s z w) : WCv S s (x + z) (y + w) := by
  refine ⟨h.has.add k.has, (h.ev.and k.ev).mono fun hp => hp.1.add hp.2, ?_⟩
  have he {a b} (ha : S.Has s a) (hb : S.Has s b) :
      S.pack s (a + b) = S.pack s a + S.pack s b :=
    HScale.Space.ext (by simp [ha.pack_val, hb.pack_val, (ha.add hb).pack_val])
  intro f g hc
  rw [he h.has k.has, map_add]
  exact ((h.dual hc).add (k.dual hc)).congr'
    ((h.ev.and k.ev).mono fun hp => by beta_reduce; rw [he hp.1 hp.2, map_add])

theorem of_read {C : ℝ} (hb : Ev (S.Bd s x C)) (hy : S.Has s y)
    (hc : ∀ i, Cv (S.read x i) (S.read y i)) : WCv S s x y := by
  have hb' := hb.mono fun h => h.has.pack_norm.trans_le h.norm_le
  refine ⟨hy, hb.mono fun h => h.has, ?_⟩
  intro f g hf
  have hfix : Cv (g (S.pack s x)) (g (S.pack s y)) := by
    refine HScale.Space.tendsto_dual hb' ?_ g
    intro i
    rw [hy.pack_val]
    exact (hc i).congr_ev (hb.mono fun h => by rw [h.has.pack_val])
  have hz := tendsto_sub_nhds_zero_iff.mpr hf
  have herr := Spectral.Bound.zero_clm ⟨_, hb'⟩ hz
  simpa only [sub_apply, sub_add_cancel, zero_add] using herr.add hfix

theorem cluster {C : ℝ} (hb : Ev (S.Bd s x C)) :
    ∃ y, S.Bd s y C ∧ WCv S s x y := by
  obtain ⟨y, hy, h⟩ := HScale.exists_bd_ultra curU hb
  exact ⟨y, hy, of_read hb hy.has h⟩

theorem of_weak (h : HF.Weak S s x) : WCv S s x 0 := by
  obtain ⟨C, hb⟩ := h.bd
  exact of_read hb (S.has_zero s) fun i => by rw [S.read_zero]; exact h.read i

end WCv

abbrev clm (S : HScale E) (s : ℝ) := S.asCLM s S s

def BOp (S : HScale E) (s : ℝ) (f : E → E) := ∃ C, S.Op s S s f C

namespace BOp

variable {f : E → E} (hf : BOp S s f)
include hf

theorem val (x : S.Space s) : (clm S s f x).val = f x.val :=
  hf.choose_spec.asCLM_val x

theorem has (hy : S.Has s y) : S.Has s (f y) :=
  hf.choose_spec.has hy

theorem pack (hy : S.Has s y) :
    clm S s f (S.pack s y) = S.pack s (f y) :=
  HScale.Space.ext (by rw [hf.val, hy.pack_val, (hf.has hy).pack_val])

theorem bound {C : ℝ} (h : ‖clm S s f‖ ≤ C) : S.Op s S s f C where
  add := hf.choose_spec.add
  smul := hf.choose_spec.smul
  bd {x r} hx := by
    rw [← show _ = f x from hf.val ⟨x, hx.has⟩]
    exact (clm S s f _).bd.mono ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h hx.norm_le (norm_nonneg _) ((norm_nonneg _).trans h)))

end BOp

/-- Convergence of bounded operators on one scale level, in the bounded
strong-* sense (`StrongStarAt`). -/
structure OpCv (S : HScale E) (s : ℝ) (f : ℋ (E → E)) (g : E → E) : Prop where
  ev : Ev (BOp S s f)
  val : BOp S s g
  ss : StrongStarAt (fun i => clm S s (@f i)) curU (clm S s g)

namespace OpCv

variable {f : ℋ (E → E)} {g : E → E}

section
variable (h : OpCv S s f g)
include h

theorem bound : ∃ C : ℝ, Ev (S.Op s S s f C) := by
  obtain ⟨C, hC⟩ := h.ss.bound
  exact ⟨C, (h.ev.and hC).mono fun hc => hc.1.bound hc.2⟩

theorem weak (hx : WCv S s x y) : WCv S s (f x) (g y) := by
  refine ⟨h.val.has hx.has, (h.ev.and hx.ev).mono fun hc => hc.1.has hc.2, ?_⟩
  intro k l hk
  rw [← h.val.pack hx.has]
  exact (hx.dual (h.ss.dual_comp hk)).congr_ev
    ((h.ev.and hx.ev).mono fun hc => by
      rw [ContinuousLinearMap.comp_apply, hc.1.pack hc.2])

theorem strong (hx : HCv S s x y) : HCv S s (f x) (g y) := by
  refine HScale.lim_of_pack ((h.ev.and hx.ev).mono fun hc => hc.1.has hc.2)
    (h.val.has hx.has) ?_
  rw [← h.val.pack hx.has]
  exact (h.ss.clm_apply hx.pack).congr' ((h.ev.and hx.ev).mono fun hc => hc.1.pack hc.2)

end

/-- Criterion: test weak convergence on weakly converging input, plus
strong convergence on constant input. For dual operator convergence in norm,
test against varying bounded vectors and use weak compactness. -/
theorem of_apply {C : ℝ} (hf : Ev (S.Op s S s f C)) (hg : BOp S s g)
    (hw : ∀ (x : ℋ E) (y : E), WCv S s x y → WCv S s (f x) (g y))
    (hs : ∀ y, S.Has s y → HCv S s (f y) (g y)) :
    OpCv S s f g := by
  have he : Ev (BOp S s f) := hf.mono fun hi => ⟨_, hi⟩
  refine ⟨he, hg, ⟨C, hf.mono fun hi => hi.norm_asCLM_le⟩, fun x => ?_, fun k => ?_⟩
  · exact HScale.lim_val_iff.mp ((hs _ x.2).congr' (he.mono fun hi => (hi.val x).symm)
      (hg.val x).symm)
  refine Spectral.norm_lim fun u hu => ?_
  obtain rfl := Ultrafilter.coe_le_coe.mp hu
  rintro x ⟨B, hx⟩
  obtain ⟨y, hy, hc⟩ := WCv.cluster (hx.mono fun i hi => (x i).bd.mono hi)
  have h₁ := (hw _ _ hc).dual (g := k) cv_const
  rw [← hg.pack hy.has] at h₁
  have h₂ := hc.dual (g := k.comp (clm S s g)) cv_const
  rw [← sub_self (k (clm S s g (S.pack s y)))]
  exact (h₁.sub h₂).congr' (he.mono fun [i : Cur] hi => by
    dsimp
    rw [← hi.pack (x i).2, show S.pack s (x i).val = x i from
      HScale.Space.ext (x i).2.pack_val])

end OpCv
end FIR

/-! ## Channel convergence -/

open FIR
variable {ι : Type} [Fintype ι]
  {s t u : ℝ} {r : ℋ ℝ} {p : ℝ}

namespace LF.TorCv

variable {f : ℋ (LF ι)} {g : LF ι} (h : LF.TorCv s t u f g)
  (hf : Ev (f.TorValid t u s)) (hg : g.TorValid t u s)
include h hf hg

theorem load_cv (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    HCv (Y ι) s (LF.load f.act r) (LF.load g.act p) := by
  have hi := hp.mem_closed isClosed_Icc hr
  refine ⟨(bd_loadV (hg.actSlices.choose_spec p hi)).has, (hf.and hr).mono
    fun hx => (bd_loadV (hx.1.actSlices.choose_spec r hx.2)).has, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (2 * (Fintype.card ι : ℝ))
  evt [hf, hr, h.act r p hr hp δ hδ] with hf hr hd
  have hh := bd_loadV hd
  rw [loadV_sub (slice_cont hf.actCont hr) (slice_cont hg.actCont hi)] at hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ((Y ι).norm_nonneg _ _)]
  exact hh.norm_le.trans_lt hδε

theorem listen_cv (hs : 1 ≤ s) (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    Cv (listen s (slice f.sensor r)) (listen s (slice g.sensor p)) := by
  have hc : TendstoUniformlyOn (fun i => slice (@f i).sensor (@r i)) (slice g.sensor p)
      curU (closure (cube 3)) := by
    apply cv_uniform (isBounded_cube 3).isCompact_closure
    intro x y _ hx
    exact h.sensor _ _ (hr.mono fun h => by simpa) (hp.xcons hx)
  rw [Cv, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt hε (sensorCost ι)
  have hi := hp.mem_closed isClosed_Icc hr
  evt [hf, hr, Metric.tendstoUniformlyOn_iff.mp hc δ hδ] with hf hr hd
  rw [dist_comm]
  exact (dist_listen (slice_cont hg.sensorCont hi) (slice_cont hf.sensorCont hr) hs hδ.le
    (fun x hx => by rw [← dist_eq_norm]; exact (hd x (subset_closure hx)).le)).trans_lt hδε

theorem sense_cv (hs : 1 ≤ s) (hr : Ev (r ∈ Icc t u)) (hp : Cv r p)
    {x : ℋ (State ι)} {y : State ι} (hx : WCv (Y ι) s x y) :
    Cv (sense f.sensor r x) (sense g.sensor p y) := by
  have hi := hp.mem_closed isClosed_Icc hr
  have hc := hx.dual (h.listen_cv hf hg hs hr hp)
  rw [listen_apply (slice_cont hg.sensorCont hi) hs, hx.has.pack_val] at hc
  apply hc.congr_ev
  evt [hf, hr, hx.ev] with hf hr hx
  rw [listen_apply (slice_cont hf.sensorCont hr) hs, hx.pack_val]
  rfl

end LF.TorCv

structure FIR.WPath (s t u : ℝ) (x : ℋ (ℝ → State ι)) (y : ℝ → State ι) : Prop where
  ev : Ev ((Y ι).ContOn s x (Icc t u))
  cont : (Y ι).ContOn s y (Icc t u)
  weak {r : ℋ ℝ} {p : ℝ} : Ev (r ∈ Icc t u) → Cv r p → WCv (Y ι) s (x r) (y p)

theorem LF.TorCv.reading_cv {f : ℋ (LF ι)} {g : LF ι} (h : LF.TorCv s t u f g)
    (hf : Ev (f.TorValid t u s)) (hg : g.TorValid t u s)
    (hs : 1 ≤ s) (htu : t ≤ u) {x : ℋ (ℝ → State ι)} {y : ℝ → State ι}
    (hx : WPath s t u x y) :
    Cv (f.reading t u x) (g.reading t u y) := by
  simp only [reading, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le htu]
  apply cv_integral (u := u) _ _ _ (Ev.all (right_mem_Icc.mpr htu)) cv_const
  · evt [hf, hx.ev] with hf hx
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le htu).mpr (hf.integrable_sense hs hx)
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le htu).mpr
      (hg.integrable_sense hs hx.cont)
  · exact fun r p hr hp => h.sense_cv hf hg hs hr hp (hx.weak hr hp)

theorem FIR.path_sum {l : ℋ (List (ℝ → State ι))} {m : List (ℝ → State ι)}
    (h : CvList (fun (x : ℋ (ℝ → State ι)) y => HCv (Y ι) s (x r) (y p)) @l m) :
    HCv (Y ι) s (l.sum r) (m.sum p) := by
  induction h with
  | nil' he =>
    exact ((Y ι).has_zero s).lim_const.congr (he.mono fun h => by beta_reduce; rw [h]; rfl)
  | cons' h _ he ih =>
    rw [List.sum_cons]
    exact (h.add ih).congr (he.mono fun h => by beta_reduce; rw [h, List.sum_cons]; rfl)

namespace LinearBlock.TorCv

variable {a : ℋ (LinearBlock ι)} {b : LinearBlock ι}
  (h : TorCv s t u a b) (ha : Ev (a.TorValid t u s)) (hb : b.TorValid t u s)
  {v : ℋ (ℝ → State ι)} {w : ℝ → State ι}
include h ha hb

theorem feed_cv (hv : WPath s t u v w) (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    HCv (Y ι) s (a.feed t u v r) (b.feed t u w p) := by
  unfold feed
  apply path_sum
  refine h.channels.map_mem _ _ (fun f g hc hf hg => ?_)
  have hf := (ha.and hf).mono fun hh => hh.1.channels f hh.2
  have hg := hb.channels g hg
  exact (hc.load_cv hf hg hr hp).smul (hc.reading_cv hf hg hb.level hb.le hv)

theorem free_cv {q : ℋ ℝ} {z : ℝ} (hr : Ev (r ∈ Icc t u)) (hp : Cv r p)
    (hq : Ev (q ∈ Icc t u)) (hz : Cv q z) :
    OpCv (Y ι) s (a.eqn.U .raw r q) (b.eqn.U .raw p z) := by
  refine ⟨?_, hb.eqn.op_U.imp fun _ he =>
    he p (hp.mem_closed isClosed_Icc hr) z (hz.mem_closed isClosed_Icc hq),
    h.free _ _ _ _ (hr.and hq) hp hz⟩
  evt [ha, hr, hq]
  exact ha.eqn.op_U.imp fun _ he => he r hr q hq

theorem correction (hv : WPath s t u v w) (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    HCv (Y ι) s
      ((Y ι).intv t r (fun q => a.eqn.U .raw r q (a.feed t u v q)))
      ((Y ι).intv t p (fun q => b.eqn.U .raw p q (b.feed t u w q))) := by
  refine cv_intv ?_ (hb.eqn.intble_U (hp.mem_closed isClosed_Icc hr) (hb.feed_int w)) ?_ hr hp
  · evt [ha, hr]
    exact ha.eqn.intble_U hr (ha.feed_int v)
  · intro q z hq hz
    exact (h.free_cv ha hb hr hp hq hz).strong (h.feed_cv ha hb hv hq hz)

variable {x : ℋ (State ι)} {y : State ι} (hx : WCv (Y ι) s x y)
include hx

theorem iterate (n : ℕ) :
    WPath s t u ((a.step t u x 0)^[n] 0) ((b.step t u y 0)^[n] 0) := by
  induction n with
  | zero =>
    have h0 := (Y ι).has_zero s
    exact ⟨Ev.all (fun _ _ => h0.lim_const), fun _ _ => h0.lim_const,
      fun _ _ => HCv.weak h0.lim_const⟩
  | succ n ih =>
    suffices ∀ (v : ℋ (ℝ → State ι)) (w : ℝ → State ι), WPath s t u v w →
        WPath s t u (a.step t u x 0 v) (b.step t u y 0 w) by
      simp only [Function.iterate_succ_apply']
      exact this _ _ ih
    intro v w hv
    simp only [step, zero_add]
    refine ⟨?_, hb.eqn.cont_run hb.left hx.has (hb.feed_int w), ?_⟩
    · evt [ha, hx.ev] with ha hx'
      exact ha.eqn.cont_run ha.left hx' (ha.feed_int v)
    · intro r p hr hp
      exact ((h.free_cv ha hb hr hp (Ev.all hb.left) cv_const).weak hx).add
        (h.correction ha hb hv hr hp).weak

theorem run_path :
    WPath s t u (a.run t u x 0) (b.run t u y 0) := by
  have hw := h.iterate ha hb hx (b.channels.length + 1)
  have he := h.channels.length
  refine ⟨?_, hw.cont, ?_⟩
  · evt [hw.ev, he] with hc he
    rwa [← he] at hc
  · intro r p hr hp
    apply (hw.weak hr hp).congr
    evt [he]
    rw [← he]
    rfl

omit h ha hb hx in
private theorem run_sub_eq {b : LinearBlock ι} (hb : b.TorValid t u s) (y : State ι)
    (hp : p ∈ Icc t u) :
    (Y ι).intv t p (fun q => b.eqn.U .raw p q (b.feed t u (b.run t u y 0) q)) =
      b.run t u y 0 p - b.eqn.U .raw p t y := by
  rw [hb.fixed y 0 hp, step, zero_add, LinearEq.run, add_sub_cancel_left]

/-- Strong convergence after subtracting free propagation,
on weakly convergent input. -/
theorem run_sub (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    HCv (Y ι) s (a.run t u x 0 r - a.eqn.U .raw r t x)
      (b.run t u y 0 p - b.eqn.U .raw p t y) :=
  (h.correction ha hb (h.run_path ha hb hx) hr hp).congr'
    ((ha.and hr).mono fun hc => run_sub_eq hc.1 x hc.2)
    (run_sub_eq hb y (hp.mem_closed isClosed_Icc hr))

omit hx

theorem run_strong (hx : HCv (Y ι) s x y) (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    HCv (Y ι) s (a.run t u x 0 r) (b.run t u y 0 p) := by
  simpa only [sub_add_cancel] using (h.run_sub ha hb hx.weak hr hp).add
    ((h.free_cv ha hb hr hp (Ev.all hb.left) cv_const).strong hx)

/-- Uniform estimates (needed in particular for classical synthesis).
Check free propagator, sensor, actuator; then apply finite Picard estimates. -/
theorem tor_bounds : ∀ᶠ C in atTop, Ev (a.TorBounds t u s C) := by
  have hop : ∀ᶠ C in atTop, Ev (∀ r ∈ Icc t u, ∀ q ∈ Icc t u,
      (Y ι).Op s (Y ι) s (a.eqn.U .raw r q) C) := by
    apply Spillover.standard
    intro C hC
    refine Ev.forall_imp.mpr fun r hr =>
      Ev.forall_imp.mpr fun q hq => ?_
    obtain ⟨p, -, hp⟩ := exists_cv_mem isCompact_Icc hr
    obtain ⟨z, -, hz⟩ := exists_cv_mem isCompact_Icc hq
    obtain ⟨B, hB⟩ := (h.free_cv ha hb hr hp hq hz).bound
    exact (hB.and (hC.ev (eventually_ge_atTop B))).mono fun hc => hc.1.mono hc.2
  have hse : ∀ᶠ C in atTop, Ev (∀ f ∈ a.channels, ∀ x : X 4,
      x 0 ∈ Icc t u → ‖f.sensor x‖ ≤ C) := by
    apply list_ev h.channels
    intro f hf g _ hc
    apply Spillover.standard
    intro C hC
    refine Ev.forall_imp.mpr fun x hx => ?_
    by_cases he : Ev (f.sensor x = 0)
    · evt [he, hC.ev (eventually_ge_atTop 0)] with he hC
      rwa [he, norm_zero]
    have htail : Ev (x.tail ∈ closure (cube 3)) := by
      evt [ha, hf, hx, Ev.not_iff.mpr he] with ha hf hx he
      exact subset_closure (interior_subset ((ha.channels f hf).sensorSupp x hx he))
    obtain ⟨p, -, hp⟩ := exists_cv_mem isCompact_Icc hx
    obtain ⟨y, -, hy⟩ := exists_cv_mem (isBounded_cube 3).isCompact_closure htail
    have hz : Cv x (X.cons p y) := by
      simpa only [X.cons_tail] using hp.xcons hy
    obtain ⟨B, hB⟩ := Spectral.bound_lim (hc.sensor x _ hx hz)
    evt [hB, hC.ev (eventually_ge_atTop B)] with hB hC
    exact hB.trans hC
  have hac : ∀ᶠ C in atTop, Ev (∀ f ∈ a.channels, ∀ r ∈ Icc t u,
      hnorm (s - 1) (slice f.act r) ≤ C) := by
    apply list_ev h.channels
    intro f _ g hg hc
    obtain ⟨B, hB⟩ := (hb.channels g hg).actSlices
    filter_upwards [eventually_ge_atTop (1 + B)] with C hC
    refine Ev.forall_imp.mpr fun r hr => ?_
    obtain ⟨p, hi, hp⟩ := exists_cv_mem isCompact_Icc hr
    evt [hc.act r p hr hp 1 one_pos] with hd
    have hh := hd.add (hB p hi)
    rw [sub_add_cancel] at hh
    exact hh.le.trans hC
  filter_upwards [eventually_ge_atTop (u - t), hop, eventually_ge_atTop (b.channels.length : ℝ),
    hse, hac] with C hd hop hl hse hac
  evt [ha, hop, h.channels.length, hse, hac] with ha hop he hse hac
  exact ⟨ha, hd, fun r hr q hq => hop r hr q ⟨hq.1, hq.2.trans hr.2⟩, by rwa [he], hse, hac⟩

theorem run_cv (hr : Ev (r ∈ Icc t u)) (hp : Cv r p) :
    OpCv (Y ι) s (fun x => a.run t u x 0 r) (fun y => b.run t u y 0 p) := by
  obtain ⟨_, ha'⟩ := (h.tor_bounds ha hb).exists
  obtain ⟨_, hb'⟩ := hb.eventually_bounds.exists
  exact OpCv.of_apply ((ha'.and hr).mono fun he => he.1.op_run he.2)
    ⟨_, hb'.op_run (hp.mem_closed isClosed_Icc hr)⟩
    (fun _ _ hx => (h.run_path ha hb hx).weak hr hp)
    (fun _ hx => h.run_strong ha hb hx.lim_const hr hp)

theorem run_small (hx : HF.Weak (Y ι) s x) :
    HF.Small (Y ι) s (a.run t u x 0 u - a.eqn.U .raw u t x) := by
  rw [HF.Small.iff_lim]
  have hc := h.run_sub ha hb (WCv.of_weak hx) (Ev.all hb.right) cv_const
  have hf := (h.free_cv ha hb (Ev.all hb.right) cv_const (Ev.all hb.left) cv_const).val
  have hg := (h.run_cv ha hb (Ev.all hb.right) cv_const).val
  have he : b.run t u 0 0 u = 0 := hg.choose_spec.zero
  rwa [he, hf.choose_spec.zero, sub_self] at hc

end LinearBlock.TorCv

/-! ## From jets to robust convergence -/

theorem LF.TorValid.per_act {f : LF ι} (h : f.TorValid t u s) : SPer (Icc t u) f.act :=
  fun r hr => (h.actSlices.choose_spec r hr).1.per

theorem LinearEq.Valid.sper {b : LinearEq ι} {m} (h : b.Valid m (Icc t u) s) : SPer (Icc t u) b :=
  fun r hr => (h.low.choose_spec.bd r hr).1.per

/-- Smooth convergence hypotheses, also useful in para mode. -/
structure FIR.FreeJets (m : Mode) (s t u : ℝ) (a : ℋ (LinearEq ι)) (b : LinearEq ι) : Prop where
  lt : t < u
  level : m = .raw → 0 ≤ s
  ev : Ev (a.Valid m (Icc t u) s)
  val : b.Valid m (Icc t u) (s + 1)
  jets : JetsCv 100 (strip t u) a b
  high : m = .raw → ∀ ε : ℝ, 0 < ε → Ev (∀ r ∈ Icc t u, Bd (s - 1) (slice a r - slice b r) ε)

namespace FIR.FreeJets

variable {a : ℋ (LinearEq ι)} {b L : LinearEq ι} {m : Mode}
  (h : FreeJets m s t u a b)
include h

theorem valid : b.Valid m (Icc t u) s :=
  h.val.lower (by linarith only) (fun he => by linarith only [h.level he])

theorem bounds : ∃ M N, Ev (a.Bounds m (Icc t u) s M N) := by
  obtain ⟨_, N, hb⟩ := h.valid
  obtain ⟨M, hM⟩ := (h.jets.lower (by decide : (5 : ℕ∞) ≤ 100)).uniform_low h.lt
    (h.ev.mono fun he => he.low) hb.low.good
  have hh := (Ev.imp_iff (p := m = .raw)).mpr (fun he => h.high (Ev.const_iff.mp he) 1 one_pos)
  refine ⟨M, 1 + N, ?_⟩
  evt [hM, hh]
  refine ⟨hb.interval, hb.compact, hM, add_nonneg zero_le_one hb.nonneg, hb.level, ?_⟩
  intro he r hr
  simpa only [sub_add_cancel] using (hh he r hr).add (hb.high he r hr)

theorem cv {q : ℋ ℝ} {z : ℝ} (hr : Ev (r ∈ Icc t u)) (hp : Cv r p)
    (hq : Ev (q ∈ Icc t u)) (hz : Cv q z) :
    OpCv (Y ι) s (a.U m r q) (b.U m p z) := by
  have hi := hp.mem_closed isClosed_Icc hr
  have hj := hz.mem_closed isClosed_Icc hq
  refine ⟨?_, h.valid.op_U.imp fun _ hh => hh _ hi _ hj, ?_⟩
  · evt [h.ev, hr, hq] with he hr hq
    exact he.op_U.imp fun _ hh => hh _ hr _ hq
  obtain ⟨_, _, hb⟩ := h.bounds
  have hd : ∃ d : ℝ, 4 ≤ d ∧ (m = .raw → s - 1 ≤ d) ∧
      ∀ ε : ℝ, 0 < ε → Ev (∀ r ∈ Icc t u, Bd d (slice a r - slice b r) ε) := by
    by_cases he : m = .raw → s - 1 ≤ 4
    · refine ⟨4, le_rfl, he, fun ε hε => ?_⟩
      exact (h.jets.lower (by decide : (4 : ℕ∞) ≤ 100)).slice_same (n := 4)
        (h.ev.mono fun hv => hv.sper) h.val.sper hε
    · push Not at he
      exact ⟨_, he.2.le, fun _ => le_rfl, h.high he.1⟩
  obtain ⟨d, hd, hl, hc⟩ := hd
  exact LinearEq.strongStarAt_U hb h.val h.level d hd hl hc hi hj
    (tendsto_nhdsWithin_iff.mpr ⟨hp, hr⟩) (tendsto_nhdsWithin_iff.mpr ⟨hz, hq⟩)

theorem approx (hL : HF.Ready L (Icc t u)) (hm : EqOn b L (strip t u)) :
    HF.Approx a t u L t u := by
  refine ⟨cv_const, cv_const, ?_⟩
  intro x y hc hx
  rw [uIcc_of_le h.lt.le] at hx
  have hy := hc.mem_closed (strip_closed _ _) hx
  have hj := h.jets x hx y hy hc
  obtain ⟨_, _, hs, hback⟩ := hL
  have hL := hback.reg.lower (by decide : (1 : ℕ∞) ≤ 25) y (hs hy)
  refine ⟨hj.uc 100 (by decide), fun w hw => (hj.cv w (by exact_mod_cast hw)).dom,
    (hj.lower (by decide)).uc, hL, ?_⟩
  intro w hw
  rw [← (jets_strip h.lt hy (hj.lower (by decide)).reg hL
    hm.eventuallyEq_nhdsWithin).jets w hw]
  exact hj.cv w (hw.trans (by decide))

theorem hf [DecidableEq ι] (hL : HF.Ready L (Icc t u)) (hm : EqOn b L (strip t u))
    {x : ℋ (State ι)} (hx : HF.Weak (Y ι) s x) :
    HF L s t u x (a.U m u t x) := by
  obtain ⟨M, N, hb⟩ := h.bounds
  apply HF.evolve (M := M) (N := N) _ (h.approx hL hm) _
    (fun _ => cv_const.dom) (Ev.all h.level) hx
  · rwa [uIcc_of_le h.lt.le]
  · rwa [uIcc_of_le h.lt.le]

end FIR.FreeJets

namespace LinearBlock

variable {a : ℋ (LinearBlock ι)} {b : LinearBlock ι} {k : ℕ}

theorem channels_of_jets (hs : s - 1 ≤ k)
    (ha : Ev (a.TorValid t u s)) (hb : b.TorValid t u s)
    (hc : CvList (fun (f : ℋ (LF ι)) (g : LF ι) =>
      JetsCv k (strip t u) f.sensor g.sensor ∧ JetsCv k (strip t u) f.act g.act)
      a.channels b.channels) :
    CvList (LF.TorCv s t u) a.channels b.channels := by
  refine hc.mono_mem fun f g hj hf hg => ⟨?_, ?_⟩
  · exact fun x y hx hxy => (hj.1 x hx y (hxy.mem_closed (strip_closed _ _) hx) hxy).val
  · intro r p hr hp ε hε
    exact (hj.2.slice_var ((ha.and hf).mono fun h => (h.1.channels f h.2).per_act)
      (hb.channels g hg).per_act hr (Ev.all (hp.mem_closed isClosed_Icc hr))
      hp cv_const hε).mono fun h => h.lower hs

theorem TorCv.of_free (hf : FreeJets .raw s t u a.eqn b.eqn)
    (hc : CvList (LF.TorCv s t u) a.channels b.channels) :
    TorCv s t u a b :=
  ⟨hc, fun _ _ _ _ he hr hp =>
    (hf.cv (Ev.and_iff.mp he).1 hr (Ev.and_iff.mp he).2 hp).ss⟩

section

variable (ha : Ev (a.TorValid t u s)) (hb : b.TorValid t u s)
  (hlt : t < u) (hk : 200 ≤ k) (hs' : s + 10 ≤ k)
  (hc : BlockCv k (strip t u) a b)
include ha hb hlt hk hs' hc

theorem free_of_block : FreeJets .raw s t u a.eqn b.eqn := by
  have hs := hb.level
  refine ⟨hlt, fun _ => by linarith only [hs], ha.mono fun h => h.eqn, ?_,
    hc.eqn.lower (by exact_mod_cast show 100 ≤ k by omega), ?_⟩
  · exact LinearEq.valid_of_COn ordConnected_Icc isCompact_Icc (Icc_nontrivial hlt)
      (by omega) hc.eqn.smooth hb.eqn.sper hb.eqn.low.choose_spec.good
      (by linarith only [hs, hs']) (by linarith only [hs, hs'])
  · intro _ ε hε
    exact (hc.eqn.slice_same (ha.mono fun h => h.eqn.sper) hb.eqn.sper hε).mono
      fun he r hr => (he r hr).lower (by linarith only [hs'])

theorem TorCv.of_block : TorCv s t u a b :=
  of_free (free_of_block ha hb hlt hk hs' hc)
    (channels_of_jets (by linarith only [hs']) ha hb hc.channels)

theorem robust_of_block [DecidableEq ι] {L : LinearEq ι}
    (hL : HF.Ready L (Icc t u)) (hm : EqOn b.eqn L (strip t u)) :
    RobustCv L s t u a b :=
  ⟨TorCv.of_block ha hb hlt hk hs' hc,
    fun _ => (free_of_block ha hb hlt hk hs' hc).hf hL hm⟩

end

theorem RobustCv.full [DecidableEq ι] {L : LinearEq ι} (h : RobustCv L s t u a b)
    (ha : Ev (a.TorValid t u s)) (hb : b.TorValid t u s)
    {x : ℋ (State ι)} (hx : HF.Weak (Y ι) s x) :
    HF L s t u x (a.run t u x 0 u) :=
  HF.upgrade (h.hf x hx) (by simpa using HF.Small.zero (Y ι) s)
    (h.toTorCv.run_small ha hb hx)

end LinearBlock

/-! ## Ray decay for the periodic extension

A global trajectory staying in the closed periodic cell lies in a single
copy of the cylinder. Translate it back; since coefficients and their first
derivatives agree there, trajectories and transport agree.
-/

namespace FIR

variable {D : Set (X 3)}

theorem base_time (hlt : t < u) (q : ℝ) : ∃ i : ℤ, q + i * (u - t) ∈ Icc t u := by
  obtain ⟨i, hi, _⟩ := existsUnique_add_zsmul_mem_Ico (sub_pos.mpr hlt) q t
  rw [add_sub_cancel, zsmul_eq_mul] at hi
  exact ⟨i, Ico_subset_Icc_self hi⟩

theorem orbit_back (hd : CylDomain D) {S : Set (X 3)} (hs : IsPreconnected S)
    (ho : S ⊆ orbit D) (hn : (S ∩ D).Nonempty) : S ⊆ D := by
  intro x hx
  by_contra he
  obtain ⟨y, hy, hi⟩ := hn
  obtain ⟨z, hz, hc, hout⟩ := hs _ _ isOpen_interior hd.compact.isClosed.isOpen_compl
    (fun _ _ => or_iff_not_imp_left.mpr fun h' h => h' (hd.cube h))
    ⟨y, hy, hd.cube hi⟩ ⟨x, hx, he⟩
  apply hout
  rw [← orbit_inter_cube (hd.cube.trans interior_subset)]
  exact ⟨ho hz, interior_subset hc⟩

variable [DecidableEq ι] {L M : LinearEq ι}

theorem ray_transfer (hd : CylDomain D) (hL : L.Backdrop 25 univ)
    (hM : COn 100 M {x | x.tail ∈ D}) (he : EqOn M L {x | x.tail ∈ D})
    (htu : t ≤ u) {e : Bool} {z : Ray.Phase 3}
    (h : RayStays L.prin (closure (cell D)) t u e z) :
    ∃ w, RayStays M.prin D t u e w ∧
      weightedTransport M e s t u w = weightedTransport L e s t u z := by
  have ho : closure (cell D) ⊆ orbit D :=
    closure_minimal (orbit_mono interior_subset) (isClosed_orbit hd.compact)
  have ht := left_mem_Icc.mpr htu
  obtain ⟨k, hk⟩ := ho (h.2.2 t ht)
  let w : Ray.Phase 3 := (z.1 + step k, z.2)
  have hw := hL.track (by decide) (subset_univ (uIcc t u)) (z := w) h.1 e
  let Z (r : ℝ) := (traj L.prin e t r w).1
  have him : Z '' uIcc t u ⊆ D := by
    apply orbit_back hd
    · exact isPreconnected_uIcc.image _ (fun r hr =>
        (hw.toRayPath.mono hr).deriv.continuousAt.fst.continuousWithinAt)
    · rintro _ ⟨r, hr, rfl⟩
      unfold Z w
      rw [(hL.periodic (by decide) (subset_univ _) h.1 e k).1]
      exact (per_orbit D _ k).mpr (ho (h.2.2 r (uIcc_of_le htu ▸ hr)))
    · refine ⟨_, ⟨t, left_mem_uIcc, rfl⟩, ?_⟩
      unfold Z
      rw [traj_self] at hk ⊢
      exact hk
  obtain ⟨htrack, hm⟩ := hw.congr (M := M) (by
    intro r hr
    let p := Ray.event r (traj L.prin e t r w)
    have hp : p.tail ∈ D := by
      simpa [p, Ray.event, Z] using him (mem_image_of_mem Z hr)
    have hc : CAt 2 M.prin p := ContDiffAt.fst ((hM p hp).lower (by decide))
    refine ⟨(hM p hp).lower (by decide), hc, congrArg Prod.fst (he hp), ?_,
      congrArg Coeff.b (he hp)⟩
    change fderiv ℝ M.prin p = fderiv ℝ L.prin p
    have huniq := hd.uniqueDiffOn_cyl (show p 0 < p 0 + 1 by linarith only) p
      ⟨left_mem_Icc.mpr (by linarith only), hp⟩
    refine huniq.eq (hc.diff (by decide)).hasFDerivAt.hasFDerivWithinAt ?_
    exact ((hw.c2 r hr).diff (by decide)).hasFDerivAt.hasFDerivWithinAt.congr
      (fun _ hx => congrArg Prod.fst (he hx.2)) (congrArg Prod.fst (he hp)))
  refine ⟨w, ⟨h.1, htrack.flows, ?_⟩, ?_⟩
  · intro r hr
    have hr' := Icc_subset_uIcc hr
    rw [(hm _ hr').1]
    exact him (mem_image_of_mem Z hr')
  · exact ((hm u right_mem_uIcc).2.2 s).trans
      ((hL.periodic (by decide) (subset_univ _) h.1 e k).2.2 s)

end FIR

namespace LinearBlock

variable [DecidableEq ι] {L : LinearEq ι} {b c : LinearBlock ι} {D : Set (X 3)}

theorem tor_decay (hd : CylDomain D) (hlt : t < u)
    (hL : HF.Ready L univ) (hp : Function.Periodic L (X.cons (u - t) 0))
    (hc : EqOn c.eqn L (strip t u))
    (hb : EqOn b.eqn c.eqn (cyl D t u))
    (h : b.CylDecay 100 D t u s) : c.TorDecay L s D t u := by
  obtain ⟨M, hM, hper, hm, hdec⟩ := h
  have he : EqOn M L {x | x.tail ∈ D} := by
    intro x hx
    rw [← X.cons_tail x]
    change slice M (x 0) _ = slice L (x 0) _
    obtain ⟨i, hi⟩ := base_time hlt (x 0)
    rw [← period_slice hper i, ← period_slice hp i]
    exact ((hm.symm.trans hb).trans (hc.mono fun _ hy => hy.1))
      ⟨slab_cons hi _, by simpa using (show x.tail ∈ D from hx)⟩
  refine ⟨hlt, hL, hp, hc, fun ε hε => ?_⟩
  filter_upwards [hdec ε hε] with n hn
  intro e z hz
  have ht : t ≤ t + n * (u - t) := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr hlt.le))
  obtain ⟨w, hw, hww⟩ := ray_transfer (s := s) hd hL.backdrop hM he ht hz
  rw [← hww]
  exact hn e w hw

theorem Lift.decay {k : ℕ} {bc : Boundary} (h : Lift k bc D t u b c)
    (hd : b.CylDecay 100 D t u s) :
    ∃ L : LinearEq ι, c.TorDecay L s D t u ∧ COn 100 L univ := by
  have hlt := h.problem.lt
  have hk : (100 : ℕ∞) ≤ k := by exact_mod_cast ((by decide : 100 ≤ 200).trans h.high)
  have hs : JetsSeam 100 D t u b.eqn := by
    obtain ⟨M, hM, hp, he, _⟩ := hd
    intro w hw x hx
    have hm := h.problem.domain.pds_cyl hlt (h.problem.eqnCD.lower hk)
      (fun x hy => hM x hy.2) he hw
    rw [hm ⟨slab_cons (left_mem_Icc.mpr hlt.le) _, by simpa⟩,
      hm ⟨slab_cons (right_mem_Icc.mpr hlt.le) _, by simpa⟩]
    simpa only [funext hp, ← X.cons_add, add_zero, add_sub_cancel] using
      congrFun (pds_comp_add_right w M (X.cons (u - t) 0)) (X.cons t x)
  obtain ⟨L, hL, he, hp⟩ := periodic_of_seam hlt (h.valid.eqnCD.lower hk) (h.seam_eqn _ hk hs)
  have hr : COn 100 L (slab univ) := fun _ _ => hL.contDiffAt
  have agree (r : ℝ) : ∃ q ∈ Icc t u, slice L r = slice c.eqn q := by
    obtain ⟨i, hi⟩ := base_time hlt r
    exact ⟨_, hi, (period_slice hp i r).symm.trans (funext fun _ => he (slab_cons hi _))⟩
  refine ⟨L, tor_decay h.problem.domain hlt ?_ hp he.symm h.agree.eqn hd, hr⟩
  refine ⟨univ, isOpen_univ, Subset.rfl, hr.lower (by decide), ?_, ?_⟩
  · intro r _
    obtain ⟨q, _, hq⟩ := agree r
    rw [hq]
    exact h.per_eqn q
  · intro x _
    obtain ⟨q, hi, hq⟩ := agree (x 0)
    rw [← X.cons_tail x]
    change (slice L (x 0) _).p.Good
    rw [hq]
    exact h.valid.good _ (slab_cons hi _)

end LinearBlock

/-! ## Splitting off a compact operator -/

namespace FIR

section
variable {E : Type} [AddCommGroup E] [Module ℂ E] {S : HScale E}

/-- The estimate on weak inputs yields, by saturation, an estimate after a
*fixed* cutoff (project onto the span representing finitely many
readings on the Hilbert space). Thus we can split off a compact operator, fixed
as well (by strong convergence on the low modes). -/
theorem split_compact (hp : S.Proper)
    {A : ℋ (S.Space s →L[ℂ] S.Space s)} {B : S.Space s →L[ℂ] S.Space s}
    (hc : StrongStarAt @A curU B) {q : ℝ} (hq : 0 < q)
    (h : ∀ x : ℋ (S.Space s), Ev (‖x‖ ≤ 1) → HF.Weak S s x.val → Ev (‖A x‖ ≤ q / 2)) :
    ∃ K : S.Space s →L[ℂ] S.Space s, IsCompactOperator K ∧ ‖K‖ ≤ ‖B‖ ∧
      ‖B - K‖ ≤ q ∧ Ev (‖A - K‖ ≤ q) := by
  have hh : ∀ᶠ J : Finset S.Idx in atTop, Ev (∀ x : S.Space s, ‖x‖ ≤ 1 →
      (∀ j ∈ J, S.read x.val j = 0) → ‖A x‖ ≤ q / 2) := by
    apply Spillover.standard
    intro J hJ
    refine Ev.forall_imp.mpr fun x hx => Ev.imp_iff.mpr fun he =>
      h x hx (HF.Weak.of_read hp ⟨1, hx.mono fun h => x.bd.mono h⟩ fun j => ?_)
    apply cv_const.congr_ev
    evt [he, hJ.ev (eventually_ge_atTop {j})] with he hj
    exact (he j (hj (Finset.mem_singleton_self _))).symm
  obtain ⟨J, hJ⟩ := hh.exists
  let vec (j : S.Idx) := (InnerProductSpace.toDual ℂ _).symm (S.coord s j)
  let W := Submodule.span ℂ (vec '' J)
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (J.finite_toSet.image vec)
  have hm : IsCompactOperator W.starProjection :=
    (isCompactOperator_of_locallyCompactSpace_rng W.subtypeL).comp_clm W.orthogonalProjectionOnto
  let K := B.comp W.starProjection
  have hK : Cv (A.comp W.starProjection) K := hc.tendsto_comp_compact cv_const hm
  have he : Ev (‖A - K‖ ≤ q) := by
    evt [hJ, hK.ev (Metric.closedBall_mem_nhds _ (half_pos hq))] with hJ hd
    rw [dist_eq_norm] at hd
    apply (norm_sub_le_norm_sub_add_norm_sub A (A.comp W.starProjection) K).trans
    apply (add_le_add ?_ hd).trans_eq (add_halves q)
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (half_pos hq).le
    intro x hx
    rw [sub_apply, ContinuousLinearMap.comp_apply, ← map_sub,
      ← Submodule.starProjection_orthogonal_val]
    apply hJ
    · apply (ContinuousLinearMap.le_opNorm _ _).trans
      rw [hx, mul_one]
      exact Submodule.starProjection_norm_le _
    · intro j hj
      change S.coord s j _ = 0
      rw [← InnerProductSpace.toDual_symm_apply]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (show vec j ∈ vec '' J from mem_image_of_mem vec hj))
        (Submodule.starProjection_apply_mem _ _)
  refine ⟨K, hm.clm_comp B, ?_, ?_, he⟩
  · exact (B.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _)
      W.starProjection_norm_le)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hq.le
  intro x hx
  exact le_of_tendsto ((hc.sub (StrongStarAt.const K)).strong x).norm (he.mono fun hi =>
    (ContinuousLinearMap.le_opNorm _ _).trans (by rwa [hx, mul_one]))

end

/-! ## The HF argument for decay on a cylinder

`Push` encodes propagation by an operator on compressed data. It gives
a full-torus HF relation on *any* weakly null input representing the
domain datum. Thus it composes exactly, without costing intermediate
projections. We also use this framework for para-wave gates.
-/

variable [DecidableEq ι] {L : LinearEq ι}
  {bc : Boundary} {D : Set (X 3)} {c : ConeCover 3}
  {A B : ℋ (SeamOp ι s)}

def Push (bc : Boundary) (D : Set (X 3)) (c : ConeCover 3)
    (L : LinearEq ι) (s t u : ℝ) (A : ℋ (SeamOp ι s)) : Prop :=
  ∀ (x : ℋ ((Y ι).Space s)) (y : ℋ (State ι)), HF.Weak (Y ι) s y →
    Ev (bc.proj c D x.val = bc.proj c D y ∧ (bc = .supp → bc.proj c D y = y)) →
    ∃ z : ℋ (State ι), HF L s t u y z ∧
      Ev ((A x).val = bc.proj c D z ∧ (bc = .supp → bc.proj c D z = z))

namespace Push

theorem mul {v : ℝ} (hc : c.Valid D)
    (hb : Push bc D c L s u v B) (ha : Push bc D c L s t u A) :
    Push bc D c L s t v (B * A) := by
  intro x y hy hx
  obtain ⟨z, hz, he⟩ := ha x y hy hx
  obtain ⟨w, hw, hh⟩ := hb (A x) z hz.right (by
    evt [he, hz.right.has] with he hr
    rw [he.1]
    exact ⟨(bc.isProj ι hc).fixed hr.reg, he.2⟩)
  exact ⟨w, HF.trans hz hw, hh⟩

theorem translate {p : ℝ} (h : Push bc D c L s t u A)
    (hr : HF.Ready L univ) (hp : ∀ r, slice L (r + p) = slice L r) :
    Push bc D c L s (t + p) (u + p) A := by
  intro x y hy hx
  obtain ⟨z, hz, he⟩ := h x y hy hx
  exact ⟨z, HF.translate hz p (hr.mono (subset_univ _)) (fun r _ => hp r), he⟩

end Push

/-- A period with periodic limiting equation and decay (the `TorDecay`
part), plus outflow; only `lt`, ray control, outflow and projection data matter
here, not channels. In the para-wave application, use a dummy label `b` (no
channels). -/
structure Loop (bc : Boundary) (D : Set (X 3)) (c : ConeCover 3)
    (b : LinearBlock ι) (L : LinearEq ι) (s t u : ℝ) : Prop extends
    LinearBlock.TorDecay b L s D t u where
  cover : c.Valid D
  out : Outflow L.prin (Icc t u) (fun _ => bc.side D)

namespace Loop

variable {b : LinearBlock ι} (h : Loop bc D c b L s t u)
include h

theorem succ {n : ℕ} (hb : Push bc D c L s t u B)
    (ha : Push bc D c L s t (t + n * (u - t)) A) :
    Push bc D c L s t (t + (n + 1 : ℕ) * (u - t)) (B * A) := by
  rw [show t + (n + 1 : ℕ) * (u - t) = u + n * (u - t) by push_cast; ring]
  exact Push.mul h.cover (hb.translate h.ready (h.slice_n n)) ha

theorem pow {n : ℕ} (hn : 0 < n) (ha : Push bc D c L s t u A) :
    Push bc D c L s t (t + n * (u - t)) (A ^ n) := by
  induction n, hn using Nat.le_induction with
  | base => simpa using ha
  | succ n _ ih =>
    simpa only [pow_succ'] using h.succ ha ih

theorem split {q : ℝ} (hq : 0 < q) :
    ∀ᶠ n : ℕ in atTop, ∀ (A : ℋ (SeamOp ι s)) (B : SeamOp ι s),
      Push bc D c L s t (t + n * (u - t)) A → StrongStarAt @A curU B →
        ∃ K : SeamOp ι s, IsCompactOperator K ∧ ‖K‖ ≤ ‖B‖ ∧
          ‖B - K‖ ≤ q ∧ Ev (‖A - K‖ ≤ q) := by
  have ho := h.out.periodic h.lt (h.periodic.comp Prod.fst) (fun _ => rfl)
  have hP := bc.isProj ι h.cover
  obtain ⟨C, hC⟩ := hP.bounded s
  obtain ⟨_, hl⟩ := hP.bounded (s - 1)
  obtain ⟨ε, hε, hεq⟩ := exists_pos_mul_lt (half_pos hq) (C * C)
  filter_upwards [h.gain hε] with n hn
  intro A B ha hb
  apply split_compact (Y.proper _) hb hq
  intro x hx hw
  -- Pay for projection only at initial and terminal slices.
  let y : ℋ (State ι) := bc.proj c D x.val
  have hy : HF.Weak (Y ι) s y := hw.op (Ev.all hC) (Ev.all hl)
  have hyC : HF.std ((Y ι).norm s y) ≤ C := by
    apply le_of_tendsto hy.cv_norm
    evt [hx]
    exact (hC.norm_le x.2).trans (mul_le_of_le_one_right hC.nonneg hx)
  obtain ⟨z, hz, he⟩ := ha x y hy (Ev.all
    ⟨(hP.fixed x.2.reg).symm, fun _ => hP.fixed x.2.reg⟩)
  have hle : t ≤ t + n * (u - t) := le_add_of_nonneg_right
    (mul_nonneg (by positivity) (sub_nonneg.mpr h.lt.le))
  have hc := (HF.cluster_const D).subset
  have hlb : HF.std ((Y ι).norm s (bc.proj c D z)) < q / 2 := calc
    _ ≤ C * ε * HF.std ((Y ι).norm s y) := HF.proj (D := fun _ => D) hz hle
      (ho.mono (subset_univ _)) hε.le hn hc hc
      (fun e => by subst bc; exact Ev.all (Boundary.supp_supp h.cover x.2.reg))
      (Ev.all h.cover) hC.nonneg (Ev.all hC)
    _ ≤ C * ε * C := mul_le_mul_of_nonneg_left hyC (mul_nonneg hC.nonneg hε.le)
    _ < q / 2 := by rwa [mul_right_comm]
  have hb' := (hz.right.op (Ev.all hC) (Ev.all hl)).cv_norm.eventually (ge_mem_nhds hlb)
  evt [he, hb']
  exact show (Y ι).norm s (A x).val ≤ _ from he.1.symm ▸ hb'

theorem quasi {B : SeamOp ι s} (ha : Push bc D c L s t u A) (hc : StrongStarAt @A curU B) :
    QuasiCompactAt @A curU B 1 := by
  obtain ⟨n, hn, hq⟩ := ((eventually_gt_atTop 0).and (h.split (half_pos one_pos))).exists
  obtain ⟨K, hK, _, hh, he⟩ := hq _ _ (h.pow hn ha) (hc.pow n)
  exact ⟨one_pos, hc, n, K, 1 / 2, hn, hK, by rw [one_pow]; norm_num, hh, he⟩

end Loop
end FIR

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {α : Type} {l : Filter α}
  {A A' : α → E →L[ℂ] E} {B : E →L[ℂ] E} {q : ℝ}

theorem FIR.ss_congr (h : StrongStarAt A l B) (he : A =ᶠ[l] A') : StrongStarAt A' l B where
  bound := h.bound.imp fun _ hC => by filter_upwards [he, hC] with i hi hc; rwa [← hi]
  strong x := (h.strong x).congr' (he.mono fun _ e => by rw [e])
  dual f := (h.dual f).congr' (he.mono fun _ e => by rw [e])

theorem FIR.quasi_congr (h : QuasiCompactAt A l B q) (he : A =ᶠ[l] A') :
    QuasiCompactAt A' l B q := by
  obtain ⟨n, K, c, h1, h2, h3, h4, h5⟩ := h.split
  refine ⟨h.pos, ss_congr h.strongStar he, n, K, c, h1, h2, h3, h4, ?_⟩
  filter_upwards [he, h5] with i hi hc
  rwa [← hi]

end

/-! ## Compressed FIR -/

namespace LinearBlock

variable {a : ℋ (LinearBlock ι)} {b : LinearBlock ι} {bc : Boundary} {D : Set (X 3)}

theorem DomValid.as_comp (hb : b.DomValid s bc D t u) :
    b.compressed s bc D t u = (bc.cutOp ι s D).comp
      ((clm (Y ι) s (fun x => b.run t u x 0 u)).comp (bc.cutOp ι s D)) := by
  obtain ⟨_, ho⟩ := hb.op_run
  refine ContinuousLinearMap.ext fun x => HScale.Space.ext ?_
  simp only [hb.comp_val, ContinuousLinearMap.comp_apply, hb.domain.cut_val, clm,
    (ho u hb.right).asCLM_val]

theorem TorCv.comp_ss (h : TorCv s t u a b)
    (ha : Ev (a.DomValid s bc D t u)) (hb : b.DomValid s bc D t u) :
    StrongStarAt (fun i => (@a i).compressed s bc D t u) curU (b.compressed s bc D t u) := by
  rw [hb.as_comp]
  have hc := (h.run_cv (ha.mono fun h => h.toTorValid) hb.toTorValid
    (Ev.all hb.right) cv_const).ss
  exact ss_congr ((StrongStarAt.const _).comp (hc.comp (StrongStarAt.const _)))
    (ha.mono fun h => h.as_comp.symm)

variable [DecidableEq ι] {L : LinearEq ι}

theorem RobustCv.push (h : RobustCv L s t u a b)
    (ha : Ev (a.DomValid s bc D t u)) (hb : b.DomValid s bc D t u) :
    Push bc D (cylCover D) L s t u (a.compressed s bc D t u) := by
  intro x y hy he
  refine ⟨_, h.full (ha.mono fun h => h.toTorValid) hb.toTorValid hy, ?_⟩
  evt [ha, he, hy.has] with ha he hy'
  have hid := (ha.domain.isProj bc ι).fixed x.2.reg
  have hpair : PairIn bc D s (bc.cut D x.val) y :=
    ⟨ha.domain.cut_has bc x.2, hy', hid.trans he.1, fun e => ⟨hid, he.2 e⟩⟩
  have hout := ha.run_pair ha (.refl _) hpair (HScale.intble_zero ..) (HScale.intble_zero ..)
    (Eventually.of_forall fun _ => PairIn.zero ha.domain) ha.right
  exact ⟨(ha.comp_val x).trans hout.cut, fun e => (hout.fixed e).2⟩

namespace TorDecay
variable (hd : b.TorDecay L s D t u) (hb : b.DomValid s bc D t u)
include hd hb

theorem loop : Loop bc D (cylCover D) b L s t u where
  toTorDecay := hd
  cover := hb.domain.cover_ok
  out := hb.outflow.congr_closure (fun _ hx => congrArg Prod.fst (hd.agree hx.1))

theorem quasi (ha : Ev (a.DomValid s bc D t u)) (h : RobustCv L s t u a b) :
    QuasiCompactAt (fun i => (@a i).compressed s bc D t u) curU
      (b.compressed s bc D t u) 1 :=
  (hd.loop hb).quasi (h.push ha hb) (h.toTorCv.comp_ss ha hb)

private theorem product_cv (a : ℋ (ℕ → LinearBlock ι)) {n : ℕ} (hn : 0 < n)
    (ha : ∀ j < n, Ev ((a j).DomValid s bc D t u))
    (h : ∀ j < n, RobustCv L s t u (a j) b) :
    Push bc D (cylCover D) L s t (t + n * (u - t)) (product s bc D t u a n) ∧
      StrongStarAt (fun i => product s bc D t u (@a i) n) curU
        (b.compressed s bc D t u ^ n) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simpa [product] using And.intro ((h 0 one_pos).push (ha 0 one_pos) hb)
      ((h 0 one_pos).toTorCv.comp_ss (ha 0 one_pos) hb)
  | succ n _ ih =>
    obtain ⟨hp, hc⟩ := ih (fun j hj => ha j (Nat.lt_succ_of_lt hj))
      (fun j hj => h j (Nat.lt_succ_of_lt hj))
    specialize ha n (Nat.lt_succ_self n)
    specialize h n (Nat.lt_succ_self n)
    rw [pow_succ']
    exact ⟨(hd.loop hb).succ (h.push ha hb) hp, (h.toTorCv.comp_ss ha hb).comp hc⟩

theorem contract (hs : IsStable (b.compressed s bc D t u)) :
    ∀ q : ℝ, 0 < q → ∀ᶠ n : ℕ in atTop, ∀ a : ℋ (ℕ → LinearBlock ι),
      (∀ j < n, Ev ((a j).DomValid s bc D t u)) →
      (∀ j < n, RobustCv L s t u (a j) b) →
      Ev (‖product s bc D t u a n‖ ≤ q) := by
  intro q hq
  have he := hs.tendsto.norm.eventually (ge_mem_nhds (by rw [norm_zero]; exact half_pos hq))
  filter_upwards [eventually_gt_atTop 0, (hd.loop hb).split (half_pos hq), he] with n hn hq' he
  intro a ha h
  obtain ⟨hp, hc⟩ := hd.product_cv hb a hn ha h
  obtain ⟨K, _, hK, _, hh⟩ := hq' _ _ hp hc
  evt [hh]
  exact (norm_le_norm_sub_add _ K).trans ((add_le_add hh (hK.trans he)).trans_eq (add_halves q))

end LinearBlock.TorDecay

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave
