module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoConvergence
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorGeoSegment
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.NormalProof
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpace
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManMetricEval
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsMetricBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTangentBasic
import Mathlib.Analysis.Calculus.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManVel
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Evolution.ManODEModePath

/-!
# Geodesic flow theory

Implementation of `GeoAPI`, `GeoConvergenceAPI`, `GeoSegmentAPI`.
Realize `geoEvolution` as the evolution
for a manifold ODE on the tangent bundle with RHS given by horizontal lift (geodesic spray).
In preferred bundle charts the RHS takes its classical Christoffel form, so regularity of
the metric implies regularity of the flow. Likewise convergence.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor

set_option autoImplicit false

open Set Filter
open scoped Topology Matrix ContDiff Matrix.Norms.Elementwise

section
namespace GeoProof

attribute [local irreducible] CdWithinAt HasJacWithinAt UniqueJacWithinAt

variable {M N : Mfd 4} {g : Lor M} {U S : Set M} {k : ℕ∞ω}
variable {p : Tangent M} {γ : ℝ → Tangent M} {I J : Set ℝ} {t : ℝ}

/-! ## Local properties -/

lemma continuousOn (h : g.GeoOn γ I) : ContinuousOn γ I := by
  intro t ht
  apply (Tangent.tendsto_iff _ (M.mem (γ t).base)).mpr
  exact ⟨(h t ht).hasVel.continuousWithinAt, (h t ht).2.continuousWithinAt⟩

lemma metric (hg : g.Regular 2 U) {x : M} (hx : x ∈ U) : M.IsMetricAt 1 g.mat x :=
  (hg.of_le (by decide)).isMetricAt hx

section
variable [ConnectAPI]

lemma affine (h : g.GeoOn γ I) {a b : ℝ} (hm : MapsTo (fun t => a + b * t) J I) :
    g.GeoOn (fun t => b • γ (a + b * t)) J := by
  intro t ht
  have hd : HasDerivWithinAt (fun t => a + b * t) b J t := by
    simpa only [mul_one] using! ((hasDerivWithinAt_id t J).const_mul b).const_add a
  simpa only [smul_zero] using! ((h _ (hm ht)).comp (f := fun t => a + b * t) hd hm).const_smul b

lemma geoOn_const (g : Lor M) (x : M) (I : Set ℝ) : g.GeoOn (fun _ => ⟨x, 0⟩) I :=
  fun _ _ => ConnectAPI.hasCov_zero g.mat (hasVelAt_const.mono (subset_univ _))

lemma congr {δ} (h : g.GeoOn γ I) (he : EqOn δ γ I) : g.GeoOn δ I := by
  intro t ht
  rw [he ht]
  exact (h t ht).congr (fun _ hs => congrArg _ (he hs)) (fun _ hs => congrArg _ (he hs)) ht

lemma geoOn {h : Lor N} {W : Set N} {f : M → N}
    (he : g.LocalIso h 1 U W f) (hh : h.Regular 2 W)
    (hγ : g.GeoOn γ I) (hU : MapsTo (fun t => (γ t).base) I U) :
    h.GeoOn (fun t => tangentMap M N f (γ t)) I := by
  intro t ht
  have hx := hU ht
  simpa only [Matrix.mulVec_zero] using!
    (hγ t ht).map (he.cdAt hx) (he.det _ hx)
      (metric hh (he.mapsTo hx)) (he.eventuallyEq_mat hx).symm

end

/-! ## Spray coefficients -/

open NormalProof (accel)

def dom (U : Set M) : Set (ℝ × Tangent M) := {p | p.2.base ∈ U}

def spray (g : Lor M) (z : ℝ × Tangent M) := M.horizontal g.mat z.2 z.2.vec

/-- Coordinate formula in the chart preferred at `q`. -/
def coord (g : Lor M) (q : Tangent M) (y : ℝ × V (4 + 4)) :=
  let z := (vprod 4 4).symm y.2
  vprod 4 4 (z.2, accel g q.base z.1 z.2)

lemma coord_eq [ConnectAPI] (hg : g.Regular 2 U) {q : Tangent M} {y : ℝ × V (4 + 4)}
    (hy : y.2 ∈ ((M.TM hg.reg₂).chart q).target)
    (hU : (((M.TM hg.reg₂).chart q).symm y.2).base ∈ U) :
    coord g q y = modeField (M.TM hg.reg₂) (spray g) ((M.TM hg.reg₂).chart q) y := by
  have h := (metric hg hU).jac_chart_horizontal (((M.TM hg.reg₂).chart q).map_target hy)
  rw [OpenPartialHomeomorph.right_inv _ hy] at h
  exact h.symm

variable {ι : Type} {l : Filter ι} {G : ι → Lor M} {W : ι → Set M}

/-- Metric convergence with eventual domain membership, at positive regularity order
(at least 2) in the limit. -/
structure Approximates (k : ℕ∞ω) (l : Filter ι) (G : ι → Lor M) (W : ι → Set M)
    (g : Lor M) (U S : Set M) : Prop where
  sub : S ⊆ U
  hk : 1 ≤ k
  regular : g.Regular (k + 1) U
  eventually : ∀ᶠ i in l, (G i).Regular 2 (W i)
  domains : ∀ x ∈ S, ∀ᶠ z in l ×ˢ 𝓝 x, z.2 ∈ W z.1
  tends : ∀ x ∈ S, ∀ a, x ∈ (M.chart a).source →
    TendsCAt (k + 1) l (fun i => M.inChart (G i).mat (M.chart a))
      (M.inChart g.mat (M.chart a)) (M.chart a x)

namespace Approximates
open SmoothBranching.Extensions

lemma fixed (hg : g.Regular (k + 1) U) (hk : 1 ≤ k) :
    Approximates k (⊤ : Filter Unit) (fun _ => g) (fun _ => U) g U U :=
  ⟨subset_rfl, hk, hg, .of_forall fun _ => hg.of_le (add_le_add_left hk 1),
    fun _ hx => tendsto_snd (hg.isOpen.mem_nhds hx),
    fun _ hx _ hs => (hg.smooth _ hx _ hs).tendsCAt⟩

variable (h : Approximates k l G W g U S)
include h

lemma two : g.Regular 2 U := h.regular.of_le (add_le_add_left h.hk 1)

lemma tends_accel {x a : M} (hx : x ∈ S) (hs : x ∈ (M.chart a).source) (v : V 4) :
    TendsCAt k l (fun i => Function.uncurry (accel (G i) a))
      (Function.uncurry (accel g a)) (M.chart a x, v) := by
  have hg := inChart_good (M.reg_one.isChart a) hs (h.regular.good _ (h.sub hx))
  have hf : ContDiffAt ℝ k (fun z => (z.1, z.2, z.2)) (M.chart a x, v) :=
    contDiffAt_fst.prodMk (contDiffAt_snd.prodMk contDiffAt_snd)
  exact (hf.tendsCAt.andThen ((h.tends x hx a hs).christApply le_rfl hg.det_ne v v)).neg

lemma tends_coord (hp : p.base ∈ S) (t : ℝ) (q : Tangent M)
    (hs : p ∈ ((M.TM h.regular.reg₂).chart q).source) :
    TendsCAt k l (fun i => coord (G i) q) (coord g q)
      (t, (M.TM h.regular.reg₂).chart q p) := by
  let y := (t, (M.TM h.regular.reg₂).chart q p)
  let z := (vprod 4 4).symm y.2
  have he : z.1 = M.chart q.base p.base :=
    congrArg Prod.fst ((vprod 4 4).symm_apply_apply _)
  have ha := h.tends_accel (a := q.base) hp hs z.2
  rw [← he] at ha
  have hz : ContDiffAt ℝ k (fun u => (vprod 4 4).symm u.2) y :=
    (vprod 4 4).symm.contDiff.contDiffAt.comp _ contDiffAt_snd
  exact (hz.snd.tendsCAt.prodMk (hz.tendsCAt.andThen ha)).andThen
    (vprod 4 4).contDiff.contDiffAt.tendsCAt

lemma tends_field [ConnectAPI] (hp : p.base ∈ S) (t : ℝ) (q : Tangent M)
    (hs : p ∈ ((M.TM h.regular.reg₂).chart q).source) :
    let N := M.TM h.regular.reg₂
    let e := N.chart q
    TendsCAt k l (fun i => modeField N (spray (G i)) e)
      (modeField N (spray g) e) (t, e p) := by
  intro N e
  have ht : ∀ᶠ y in 𝓝 (t, e p), y.2 ∈ e.target :=
    continuousAt_snd (e.open_target.mem_nhds (e.map_source hs))
  have hb : Tendsto (fun y => (e.symm y.2).base) (𝓝 (t, e p)) (𝓝 p.base) :=
    Tangent.continuous_base.continuousAt.tendsto.comp
      ((e.tendsto_symm hs).comp continuousAt_snd)
  apply (h.tends_coord hp t q hs).congr
  · filter_upwards [tendsto_fst.eventually h.eventually, tendsto_snd.eventually ht,
      (tendsto_id.prodMap hb).eventually (h.domains _ hp)] with _ hg hy hb
    exact coord_eq hg hy hb
  · filter_upwards [ht, hb.eventually (h.regular.isOpen.eventually_mem (h.sub hp))] with _ hy hb
    exact coord_eq h.two hy hb

end Approximates

/-! ## Flow theory -/

lemma regTM (hg : g.Regular (k + 1) U) (hp : p.base ∈ U) :
    CdAt (M.TM hg.reg₂) (M.TM hg.reg₂) k id p :=
  ((hg.regAt hp).of_le le_self_add).id_TM _

variable [ConnectAPI]

lemma evolution (g : Lor M) (U : Set M) (hr : Reg M 2) :
    g.geoEvolution U = mode (M.TM hr) (dom U) (spray g) := by
  unfold geoEvolution mode
  refine congrArg (Evolution.mk _) ?_
  funext γ I
  apply propext
  simp only [GeoOn, ConnectAPI.hasCov_iff_hasVel hr]
  exact ⟨fun ⟨hv, hu⟩ t ht => ⟨hu ht, hv t ht⟩,
    fun h => ⟨fun t ht => (h t ht).2, fun _ ht => (h _ ht).1⟩⟩

lemma mode_good (hg : g.Regular 2 U) : (mode (M.TM hg.reg₂) (dom U) (spray g)).Good := by
  apply mode_good_of_contDiffAt
  · exact hg.isOpen.preimage (Tangent.continuous_base.comp continuous_snd)
  · intro z hz
    exact ((Approximates.fixed hg le_rfl).tends_field hz _ _
      ((M.TM hg.reg₂).mem z.2)).contDiffAt

lemma good (hg : g.Regular 2 U) : (g.geoEvolution U).Good := by
  rw [evolution _ _ hg.reg₂]
  exact mode_good hg

lemma Approximates.flow_limit (h : Approximates k l G W g U S) (hk : k ≤ ∞)
    (ht : g.Lives U p t) (hS : ∀ s ∈ uIcc 0 t, (g.flow U p s).base ∈ S) :
    (∀ᶠ z in l ×ˢ 𝓝 (p, t), (G z.1).Lives (W z.1) z.2.1 z.2.2) ∧
      TendsMCAt (M.TM h.regular.reg₂ ×ᵐ line) (M.TM h.regular.reg₂) k l
        (fun i => Function.uncurry ((G i).flow (W i))) (Function.uncurry (g.flow U)) (p, t) := by
  let P := M.TM h.regular.reg₂
  let E := mode P (dom U) (spray g)
  have he : g.geoEvolution U = E := evolution ..
  have hl : E.Lives 0 p t := he ▸ ht
  have hm {s} (hs : s ∈ uIcc 0 t) : (E.flow 0 p s).base ∈ S := by
    rw [← he]
    exact hS _ hs
  have hi : ∀ᶠ i in l, (mode P (dom (W i)) (spray (G i))).Good :=
    h.eventually.mono fun _ hg => mode_good hg
  have hd (s) (hs : s ∈ uIcc 0 t) :
      ∀ᶠ z in l ×ˢ 𝓝 (s, E.flow 0 p s), z.2 ∈ dom (W z.1) :=
    (tendsto_id.prodMap ((Tangent.continuous_base.comp continuous_snd).tendsto
      (s, E.flow 0 p s))).eventually (h.domains _ (hm hs))
  obtain ⟨hf, hevent⟩ := (mode_good h.two).tendsMCAt_flowMap hl hi h.hk
    (hk.trans_lt (by decide)).ne hd (fun _ hs => h.tends_field (hm hs) _)
    (fun _ hs => regTM h.regular (h.sub (hm hs)))
  have ha : CdAt (P ×ᵐ line) (line ×ᵐ P ×ᵐ line) k (fun z => (0, z)) (p, t) :=
    cdAt_const.prodMk ((CdAt.comp_fst _ (regTM h.regular ht.base_mem)).prodMk
      (CdAt.comp_snd _ (reg_line _)))
  unfold Lives flow
  simp only [evolution _ _ h.regular.reg₂]
  exact ⟨(tendsto_id.prodMap ha.continuousAt.tendsto).eventually hevent, ha.tendsMCAt.andThen hf⟩

lemma cdAt_flow (ht : g.Lives U p t) (hg : g.Regular (k + 1) U)
    (hk : 1 ≤ k) (hk' : k ≤ ∞) :
    CdAt (M.TM hg.reg₂ ×ᵐ line) (M.TM hg.reg₂) k (Function.uncurry (g.flow U)) (p, t) :=
  ((Approximates.fixed hg hk).flow_limit hk' ht
    (fun _ hs => (ht.of_mem hs).pos_mem)).2.cdAt

lemma cdAt_pos (ht : g.Lives U p t) (hg : g.Regular (k + 1) U)
    (hk : 1 ≤ k) (hk' : k ≤ ∞) :
    CdAt (M.TM hg.reg₂ ×ᵐ line) M k (Function.uncurry (g.pos U)) (p, t) :=
  (cdAt_flow ht hg hk hk').tangentBase

lemma core : GeoCore where
  good_geoEvolution := good
  continuousOn := continuousOn
  congr := congr
  congr_metric h he t ht := (h t ht).congr_metric (he t ht)
  affine := affine
  geoOn_const := geoOn_const
  geoOn_flat_iff _ _ _ := by simp only [GeoOn, ConnectAPI.hasCov_flat_iff, zero_sub]
  geoOn he _ hh _ _ := geoOn he hh
  cdAt_flow ht := fun hg => cdAt_flow ht hg
  cdAt_pos ht := fun hg => cdAt_pos ht hg
  cdAt_exp {M g U p} ht k hg hk hk' := by
    have h : CdAt (M.TM hg.reg₂) (M.TM hg.reg₂ ×ᵐ line) k (fun q => (q, (1 : ℝ))) p :=
      (regTM hg ht.base_mem).prodMk cdAt_const
    exact CdAt.comp _ (cdAt_pos ht hg hk hk') h
  cdAt_path {M g U p t} ht k hg hk hk' := by
    have h : CdAt line (M.TM hg.reg₂ ×ᵐ line) k (fun s => (p, s)) t :=
      cdAt_const.prodMk (reg_line _)
    exact CdAt.comp _ (cdAt_pos ht hg hk hk') h

/-! ## Causal character -/

attribute [local instance] core

lemma normSq_flow (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    g.normSq (g.flow U p t) = g.normSq p := by
  have ho := hg.isOpen_life p
  have hd (s) (hs : s ∈ g.life U p) :
      HasDerivAt (fun r => g.normSq (g.flow U p r)) 0 s := by
    have h := hg.geoOn_flow p s hs
    apply HasDerivWithinAt.hasDerivAt _ (ho.mem_nhds hs)
    simpa only [bil_zero_left, bil_zero_right, add_zero] using!
      h.hasDeriv_bil h (metric hg (Lives.pos_mem hs))
  simpa only [flow_zero] using ho.is_const_of_deriv_eq_zero
    (g.life_ordConnected U p).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht ht.zero

lemma flow_causal_iff (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    g.IsCausal (g.flow U p t) ↔ g.IsCausal p := by
  by_cases hv : p.vec = 0
  · obtain ⟨x, v⟩ := p
    change v = 0 at hv
    subst v
    rw [hg.flow_zero_vec ht.base_mem]
  by_cases hn : ¬ g.normSq p ≤ 0
  · have hn' : ¬ g.normSq (g.flow U p t) ≤ 0 := by rwa [normSq_flow ht hg]
    exact iff_of_false (fun hc => hn' hc.1) (fun hc => hn hc.1)
  replace hn := not_not.mp hn
  let I := g.life U p
  let f (s : I) := g.flow U p s
  have hf : Continuous f := (hg.geoOn_flow p).continuousOn.domRestrict
  have hfU (s : I) : (f s).base ∈ U := Lives.pos_mem s.property
  let S := {s | g.IsCausal (f s)}
  let O := {q : Tangent M | q.base ∈ U ∧ ¬g.IsCausal q}
  have ho : IsOpen O := hg.isOpen_not_causal hg.isOpen
  have hcl : IsClopen S := by
    constructor
    · have he : Sᶜ = f ⁻¹' O := Set.ext fun s => (and_iff_right (hfU s)).symm
      rw [← isOpen_compl_iff, he]
      exact ho.preimage hf
    · have he : S = (fun s => -f s) ⁻¹' O := by
        ext s
        have hs : g.Lives U p s := s.property
        have hn' : g.normSq (f s) ≤ 0 := (normSq_flow hs hg).trans_le hn
        have hc := hg.good _ (hfU s)
        exact ⟨fun h => ⟨hfU s, fun h' => hs.flow_vec_ne_zero hg hv (hc.eq_zero h h')⟩,
          fun h => (hc.causal_or_neg hn').resolve_right h.2⟩
      rw [he]
      exact ho.preimage hf.neg
  have : PreconnectedSpace I := Subtype.preconnectedSpace (g.life_ordConnected U p).isPreconnected
  suffices (⟨t, ht⟩ : I) ∈ S ↔ (⟨0, ht.zero⟩ : I) ∈ S by
    simpa only [S, mem_ofPred, f, flow_zero] using this
  rcases S.eq_empty_or_nonempty with he | he
  · simp [he]
  · simp [hcl.eq_univ he]

lemma flow_time_iff (ht : g.Lives U p t) (hg : g.Regular 2 U) :
    g.Time (g.flow U p t) ↔ g.Time p := by
  have h {q : Tangent M} (hq : q.base ∈ U) : g.Time q ↔ g.IsCausal q ∧ g.normSq q < 0 :=
    (hg.good _ hq).time_iff_causal
  rw [h ht.base_mem, h ht.pos_mem, flow_causal_iff ht hg, normSq_flow ht hg]

/-! ## Assembly -/

lemma api : GeoAPI where
  toGeoCore := core
  normSq_flow := normSq_flow
  flow_causal_iff := flow_causal_iff
  flow_time_iff := flow_time_iff
  jac_exp_zero hg _ hx := NormalProof.jac_exp_zero hg hx
  cdAt_log_of_regular := NormalProof.cdAt_log_of_regular
  exists_normal {M g U} hg x hx _ hW := by
    apply NormalProof.exists_normal hg hx hW (fun _ hy => metric hg hy)
    · intro y v r
      rw [accel, accel, Coord.christApply_smul_left, Coord.christApply_smul_right, sq, mul_smul,
        smul_neg, smul_neg]
    · intro v
      exact ((Approximates.fixed hg le_rfl).tends_accel hx (M.mem x) v).contDiffAt.continuousAt

end GeoProof

public theorem makeGeoAPI [ConnectAPI] : GeoAPI :=
  GeoProof.api

public theorem makeGeoConvergenceAPI [ConnectAPI] : GeoConvergenceAPI where
  flow_limit ht _ hg hk hk' _ _ _ _ hG hW hT :=
    GeoProof.Approximates.flow_limit ⟨subset_rfl, hk, hg, hG, hW, hT⟩ hk' ht
      (fun _ hs => (ht.of_mem hs).pos_mem)

public theorem makeGeoSegmentAPI [ConnectAPI] : GeoSegmentAPI where
  flow_limit_segment ht _ hs hm _ hg hk hk' _ _ _ _ hG hW hT :=
    GeoProof.Approximates.flow_limit ⟨hs, hk, hg, hG, hW, hT⟩ hk' ht hm

public theorem provideGeoCore [GeoAPI] : GeoCore :=
  inferInstance

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.makeGeoAPI SmoothBranching.Lor.makeGeoConvergenceAPI SmoothBranching.Lor.makeGeoSegmentAPI
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Lor.provideGeoCore

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor
