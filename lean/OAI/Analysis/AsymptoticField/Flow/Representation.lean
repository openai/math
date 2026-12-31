module

public import OAI.Analysis.AsymptoticField.Flow.Param
public import OAI.Analysis.AsymptoticField.SmoothRepresentative.Definition
public import OAI.Analysis.ODE.CompleteFlow.Definition
import OAI.Analysis.AsymptoticField.SmoothRepresentative.Descent
import OAI.Analysis.ODE.CompleteFlow.DerivativeBounds

/-!
# Representation by actual flows

Along a good Col solution, actual flows stay moderate and shadow it; see
`HyperArc.of_flow` and `HyperArc.shadows`. For a smooth representative,
stability bounds on the Col linearized equation ensure that *all* actual
jets are moderate. See `SMRepOn.cflow`.
-/

open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.Calculus.JetBounds
open OAI.Analysis.NormEstimates OAI.Analysis.ODE.CompleteFlow

namespace OAI.Analysis.AsymptoticField

noncomputable section
namespace Flow

open Set Function
open scoped ContDiff FastNormed

variable [Scale] {X : Type} {E : ℕ → Type} [Model X E]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {v : 𝓡 → X → X} {V : ∀ i, ℝ → E i → E i}
  {a b : 𝓡} {x : X} {A B : RepresentativeSequence ℝ} {z : ∀ i, E i}

public theorem HyperArc.of_flow [∀ i, CompleteSpace (E i)] {k : ℕ∞ω}
    (vc : Ev i, CompleteVelocity k (V i) univ)
    (rep : RepOn (fun i => uncurry (V i)) (uncurry v) (uIcc a b ×ˢ univ))
    (ha : Represents A a) (hb : Represents B b) (hx : Represents z x) :
    HyperArc v a b x A B (fun i r => flow (V i) (A i) r (z i)) := by
  refine ⟨ha, hb, by simpa, V, 0, Represents.zero, vc.mono ?_, fun _ ht _ _ _ rt ry =>
    rep ⟨HyperArc.mem ha hb ht rt, trivial⟩ (rt.prod ry)⟩
  intro i hv
  refine eulerArc_of_deriv
    (fun _ _ => (hv.flow_deriv trivial trivial _).mono (subset_univ _)) ?_
  exact hv.cont.comp (continuousOn_id.prodMk
    ((hv.solves trivial _).continuousOn.mono (subset_univ _))) (fun _ _ => ⟨trivial, trivial⟩)

variable [NormedAddCommGroup X] [NormedSpace 𝓡 X]

structure ActualOrbit (v : 𝓡 → X → X) (V : ∀ i, ℝ → E i → E i)
    (a b : 𝓡) (x : X) (A B : RepresentativeSequence ℝ) (z : ∀ i, E i) (M : ℝ) : Prop where
  vc : Ev i, CompleteVelocity ∞ (V i) univ
  smooth : Ev i, ContDiff ℝ ∞ (uncurry (V i))
  rep : SMRepOn (fun i => uncurry (V i)) (uncurry v) (uIcc a b ×ˢ univ)
  start : Represents A a
  stop : Represents B b
  init : Represents z x
  good : GoodFlow v a b x
  lin : LinStable (clin v (fun t => cflow v a t x)) a b M

namespace ActualOrbit

omit [Scale] in
private theorem jacobian_arc {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {v : ℝ → F → F} (hv : CompleteVelocity ∞ v univ)
    (a : ℝ) (x : F) (s t : ℝ) (d : F) :
    EulerArc (fun r => ⇑(fderiv ℝ (v r) (flow v a r x))) s t 0
      (fun r => fderiv ℝ (flow v s r) (flow v a s x) d) := by
  refine eulerArc_of_deriv ?_ ?_
  · intro r _
    have e := hv.flow_fderiv_deriv (mem_univ s) (mem_univ r) (flow v a s x)
    rw [hv.flow_comp trivial trivial trivial] at e
    have dd := e.clm_apply (hasDerivWithinAt_const _ _ d)
    simpa using dd.mono (subset_univ (uIcc s t))
  · have c : ContinuousOn (fun r => fderiv ℝ (flow v s r) (flow v a s x)) univ :=
      fun _ _ => (hv.flow_fderiv_deriv trivial trivial _).continuousWithinAt
    exact ((hv.lin_cont (hv.solves trivial x).continuousOn).clm_apply
      (c.clm_apply continuousOn_const)).mono (subset_univ _)

variable [∀ i, CompleteSpace (E i)] [ModelNorm X E] {M : ℝ}
variable (g : ActualOrbit v V a b x A B z M)
include g

theorem shadows :
    HyperArc.Shadows A B (fun i t => flow (V i) (A i) t (z i))
      (fun t => cflow v a t x) :=
  (HyperArc.of_flow g.vc g.rep.repOn g.start g.stop g.init).shadows g.good

theorem endpoint :
    Represents (fun i => flow (V i) (A i) (B i) (z i)) (cflow v a b x) :=
  g.shadows (holds_of_all fun _ => right_mem_uIcc) g.stop

private theorem jacobian_hyper {s t : 𝓡} {S T : RepresentativeSequence ℝ}
    (hS : Ev i, S i ∈ uIcc (A i) (B i)) (hT : Ev i, T i ∈ uIcc (A i) (B i))
    (rs : Represents S s) (rt : Represents T t) {d : X} {D : ∀ i, E i} (rd : Represents D d) :
    HyperArc (clin v (fun t => cflow v a t x)) s t d S T
      (fun i r => fderiv ℝ (flow (V i) (S i) r)
        (flow (V i) (A i) (S i) (z i)) (D i)) := by
  refine ⟨rs, rt, by simpa using rd, _, 0, Represents.zero,
    g.vc.mono (fun i hv => jacobian_arc hv (A i) (z i) (S i) (T i) (D i)), ?_⟩
  intro R hR r Y y rr ry
  have h : Ev i, R i ∈ uIcc (A i) (B i) := by
    internal i [hS, hT, hR]
    exact uIcc_subset_uIcc hS hT hR
  have rep : SMRep (fun i => V i (R i)) (v r) :=
    g.rep.comp ((SMRepOn.const rr).prodMk .id)
      (fun _ _ => ⟨HyperArc.mem g.start g.stop h rr, trivial⟩)
  simpa only [clin, fderivWithin_univ] using
    (rep.fderiv_apply trivial (g.shadows h rr) uniqueDiffWithinAt_univ ry)

/-- Linearization along the actual flow has polynomial bounds on the whole
interval, uniformly in the intermediate times. -/
theorem jacobian_bound {K : ℝ} (hK : M < Real.exp K) :
    Ev i, ∀ t ∈ uIcc (A i) (B i), ∀ s ∈ uIcc (A i) t,
      ‖fderiv ℝ (flow (V i) s t) (flow (V i) (A i) s (z i))‖ ≤ scalePower K i := by
  nonstandard
  intro T hT S hS
  suffices w : Ev i, ∀ d, ‖d‖ = 1 →
      ‖fderiv ℝ (flow (V i) (S i) (T i)) (flow (V i) (A i) (S i) (z i)) d‖ ≤ scalePower K i from
    w.mono fun _ => ContinuousLinearMap.opNorm_le_of_unit_norm (scalePower_pos ..).le
  nonstandard
  intro D hD
  obtain ⟨t, ht, rt⟩ := HyperArc.represent g.start g.stop hT
  obtain ⟨s, hs, rs⟩ := HyperArc.represent g.start rt hS
  obtain ⟨d, rd⟩ : ∃ d : X, Represents D d :=
    poly_iff_represents.mp (polyGrowth_iff_le_scalePower.mpr ⟨0, hD.mono fun _ h => by simp [h]⟩)
  have hd : ‖d‖ ≤ 1 := by
    rw [← Real.exp_zero, rd.norm_le_exp_iff]
    exact .of_le (hD.mono fun _ h => by simp [h])
  have l := (g.lin.left ht).right hs
  have r := (g.jacobian_hyper ((hT.and hS).mono fun _ h => uIcc_subset_uIcc_left h.1 h.2)
    hT rs rt rd).endpoint (l.good d)
  exact (r.eventually_lt (((l.cflow_bound d).trans
    (mul_le_of_le_one_right l.nonneg hd)).trans_lt hK)).mono fun _ h => h.le

/-- Field jets also have polynomial bounds there by tameness, applied at
a time realizing the maximum. -/
private theorem field_bounds (k : ℕ) :
    ∃ P : RepresentativeSequence ℝ, PolyGrowth P ∧
      (Ev i, ∀ t ∈ uIcc (A i) (B i),
        JetBoundAt k 1 1 (uncurry (V i)) (t, flow (V i) (A i) t (z i)) (P i)) := by
  let J i t := jetNorm k 1 1 (uncurry (V i)) (t, flow (V i) (A i) t (z i))
  have c : Ev i, ContDiff ℝ k (uncurry (V i)) :=
    g.smooth.mono (fun _ h => h.of_le (WithTop.coe_le_coe.mpr le_top))
  have m : Ev i, ∃ t ∈ uIcc (A i) (B i), IsMaxOn (J i) (uIcc (A i) (B i)) t := by
    have d := g.vc
    internal i [c, d]
    exact isCompact_uIcc.exists_isMaxOn nonempty_uIcc (fun _ _ =>
      (continuousAt_jetNorm_of_contDiffAt c.contDiffAt).comp_continuousWithinAt
        (continuousWithinAt_id.prodMk ((d.flow_deriv trivial trivial _).continuousWithinAt.mono
          (subset_univ _))))
  nonstandard at m
  obtain ⟨T, hT, h⟩ := m
  obtain ⟨t, ht, rt⟩ := HyperArc.represent g.start g.stop hT
  exact ⟨fun i => J i (T i), TameAt.jetNorm
      (g.rep.tameOn ⟨ht, trivial⟩ (rt.prod (g.shadows hT rt))) k,
    (c.and h).mono fun _ hi _ hs => ⟨hi.1.contDiffAt, hi.2 hs⟩⟩

-- Thus flow jets are polynomially bounded as well, by the real joint flow estimate.
private theorem disp (k : ℕ) :
    ∃ P : RepresentativeSequence ℝ, PolyGrowth P ∧
      (Ev i, JetBoundAt k 1 1 (fun q : ℝ × ℝ × E i =>
        flow (V i) q.1 q.2.1 q.2.2 - q.2.2) (A i, B i, z i) (P i)) := by
  obtain ⟨R, hR, h⟩ := g.field_bounds k
  have j := g.jacobian_bound ((lt_add_one M).trans_le (Real.add_one_le_exp M))
  let P i := max (max 2 (R i)) (max (scalePower M i) ‖B i - A i‖)
  have hp : PolyGrowth P :=
    PolyGrowth.max (PolyGrowth.max (PolyGrowth.const _) hR)
      (PolyGrowth.max (represents_cpowN M).poly (g.stop.sub g.start).poly.mag)
  refine ⟨_, (PolyGrowth.pow (PolyGrowth.pow hp 27) k).mul (PolyGrowth.pow hp 6), ?_⟩
  have v₁ := g.vc
  have v₂ := g.smooth
  internal i [h, j, v₁, v₂]
  have hp2 : 2 ≤ P i := le_max_of_le_left (le_max_left ..)
  have hp1 : 1 ≤ P i := hp2.trans' (by norm_num)
  have e := v₁.jetNorm_disp_joint v₂ (x := z i)
    (WithTop.coe_le_coe.mpr le_top) hp2
    (le_max_of_le_right (le_max_right ..))
    (fun t ht => ((h t ht).shrink (inv_le_one_of_one_le₀ hp1)).weaken
      (le_max_of_le_left (le_max_right ..)))
    (fun t ht s hs => (j t ht s hs).trans (le_max_of_le_right (le_max_left ..)))
  have ge : 1 ≤ P i ^ 27 := one_le_pow₀ hp1
  have d := e.scale ge
  rw [mul_inv_cancel₀ (ne_of_gt (zero_lt_one.trans_le ge))] at d
  exact d

theorem tame : TameAt (fun i (q : ℝ × ℝ × E i) => flow (V i) q.1 q.2.1 q.2.2)
    (fun i => (A i, B i, z i)) := by
  suffices h : TameAt (fun i (q : ℝ × ℝ × E i) => flow (V i) q.1 q.2.1 q.2.2 - q.2.2)
      (fun i => (A i, B i, z i)) by
    simpa using h.add (TameAt.id (g.start.prod (g.stop.prod g.init)).poly).snd.snd
  exact tameAt_iff_jetAt.mpr g.disp

end ActualOrbit

variable [∀ i, CompleteSpace (E i)] [ModelNorm X E]

/-- Given a smooth representative with complete components, its flows provide a
smooth representative of the Col flow on the domain of stability. -/
public theorem SMRepOn.cflow {I : Set 𝓡}
    (h : SMRepOn (fun i => uncurry (V i)) (uncurry v) (I ×ˢ univ))
    (hi : I.OrdConnected)
    (hv : Ev i, CompleteVelocity ∞ (V i) univ ∧ ContDiff ℝ ∞ (uncurry (V i))) :
    SMRepOn (fun i (p : ℝ × ℝ × E i) => flow (V i) p.1 p.2.1 p.2.2)
      (fun p => cflow v p.1 p.2.1 p.2.2) (stableDom v I) := by
  have orbit {p : 𝓡 × 𝓡 × X} {q : ∀ i, ℝ × ℝ × E i}
      (hp : p ∈ stableDom v I) (r : Represents q p) :
      ∃ M, ActualOrbit v V p.1 p.2.1 p.2.2 (fun i => (q i).1)
        (fun i => (q i).2.1) (fun i => (q i).2.2) M := by
    have rep := h.mono (prod_mono (hi.uIcc_subset hp.1 hp.2.1) Subset.rfl)
    have good := hp.2.2.good rep.regOn
    obtain ⟨M, lin⟩ := hp.2.2.canonical good
    exact ⟨M, hv.mono (fun _ e => e.1), hv.mono (fun _ e => e.2),
      rep, r.fst, r.snd.fst, r.snd.snd, good, lin⟩
  exact ⟨fun _ _ hp r => (orbit hp r).choose_spec.tame,
    fun _ _ hp r => (orbit hp r).choose_spec.endpoint⟩

end Flow

end

end OAI.Analysis.AsymptoticField
