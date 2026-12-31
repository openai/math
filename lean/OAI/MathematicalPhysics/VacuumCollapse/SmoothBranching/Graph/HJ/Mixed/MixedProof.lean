module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Mixed.Mixed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODESlow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManTendsCompact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManSlowC

/-!
# Stability of mixed endpoint maps

Proof of `Mixed.Contract`. We use ODE continuous dependence (`TendsCAt`)
and the implicit function theorem to construct a branch of mixed maps
and get uniqueness locally. The base variable freezes outside a ball,
so any other solution must also start in a bounded set; a compactness
argument then upgrades uniqueness to global (for all sufficiently
late fields, locally in the mixed endpoint data).

High-order control near a distinguished trajectory, where we have
additional `SlowCAt` input on the coefficients, follows likewise from
the ODE and implicit function theory. This part only needs local
estimates now we have uniqueness.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Mixed

set_option autoImplicit false

noncomputable section

section
open Extensions

open Set _root_.Filter ContinuousLinearMap
open scoped Topology _root_.ContDiff

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

local notation "Q" => (ℝ × X × Y)
local notation "VF" => (Q → X × Y)

def endpoint (v : VF) (p : Q × X) :=
  (odeC v).flow 0 (p.2, p.1.2.2) p.1.1

def residual (v : VF) (p : Q × X) :=
  (endpoint v p).1 - p.1.2.1

variable {v : ℝ × X × Y → X × Y} {q : ℝ × X × Y}

lemma residual_zero_iff (h : Model v) (r : Q) (a : X) :
    residual v (r, a) = 0 ↔ a = mixX v r := by
  rw [residual, sub_eq_zero]
  exact ⟨(h.valid r).uniq (h.complete ..), fun e => e ▸ (h.valid r).root.2⟩

lemma residual_regular [FiniteDimensional ℝ X] (h : Model v)
    (hd : DifferentiableAt ℝ (residual v) (q, mixX v q)) :
    (fderiv ℝ (fun a => residual v (q, a)) (mixX v q)).IsInvertible := by
  let a := mixX v q
  let L := (fderiv ℝ (residual v) (q, a)).comp (inr ℝ Q X)
  have ha : HasFDerivAt (fun x => residual v (q, x)) L a :=
    hd.hasFDerivAt.comp a ((hasFDerivAt_const q a).prodMk (hasFDerivAt_id a))
  rw [ha.fderiv]
  -- A right inverse of the partial derivative comes from the model mixed map.
  let g (b : X) := mixX v (q.1, b, q.2.2)
  have hg : DifferentiableAt ℝ g q.2.1 :=
    (h.smooth.differentiable one_ne_zero _).comp _
      ((differentiableAt_const q.1).prodMk (differentiableAt_id.prodMk (differentiableAt_const _)))
  have e : (fun x => residual v (q, x)) ∘ g = fun x => x - q.2.1 := by
    funext x
    exact congrArg (· - q.2.1) (h.valid (q.1, x, q.2.2)).root.2
  have he := ha.comp q.2.1 hg.hasFDerivAt
  rw [e] at he
  have id := he.unique ((hasFDerivAt_id q.2.1).sub_const q.2.1)
  apply IsInvertible.of_inverse id
  have id' : L.toLinearMap * (fderiv ℝ g q.2.1).toLinearMap = 1 :=
    congrArg ContinuousLinearMap.toLinearMap id
  exact coe_injective (mul_eq_one_symm id')

variable {ι : Type} {l : Filter ι} {w : ι → ℝ × X × Y → X × Y}

/-- Given a branch solving the residual equation uniquely near the
model solution, bound any other solution by freezing; on a compact
ball uniqueness persists by considering each possible limit point. -/
lemma upgrade_unique [FiniteDimensional ℝ X] (h : Model v)
    (hf : ∀ᶠ i in l, Frozen (w i))
    (hc : ∀ a, Tendsto (fun p => residual (w p.1) p.2) (l ×ˢ 𝓝 (q, a)) (𝓝 (residual v (q, a))))
    (b : ι → Q → X)
    (hu : ∀ᶠ p in l ×ˢ 𝓝 (q, mixX v q), residual (w p.1) p.2 = 0 → p.2.2 = b p.1 p.2.1) :
    ∀ᶠ p in l ×ˢ 𝓝 q, ∀ a, Root (w p.1) p.2 a → a = b p.1 p.2 := by
  obtain ⟨R, h8, hx⟩ : ∃ R : ℝ, 8 < R ∧ ‖q.2.1‖ < R := by
    obtain ⟨R, hR⟩ := exists_gt (max 8 ‖q.2.1‖)
    exact ⟨R, max_lt_iff.mp hR⟩
  let K := Metric.closedBall (0 : X) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have ev : ∀ᶠ z in l ×ˢ 𝓝 q, ∀ a ∈ K,
      residual (w z.1) (z.2, a) = 0 → a = b z.1 z.2 := by
    refine hK.eventually_all fun a _ => ?_
    have ht : Tendsto (fun z => (z.1.1, z.1.2, z.2)) ((l ×ˢ 𝓝 q) ×ˢ 𝓝 a)
        (l ×ˢ 𝓝 (q, a)) :=
      (tendsto_fst.comp tendsto_fst).prodMk
        ((tendsto_snd.comp tendsto_fst).prodMk_nhds tendsto_snd)
    rcases eq_or_ne a (mixX v q) with e | e
    · subst a; exact ht.eventually hu
    have ne := mt (residual_zero_iff h q a).mp e
    exact (((hc a).comp ht).eventually (eventually_ne_nhds ne)).mono
      fun z hn he => False.elim (hn he)
  have ht : Tendsto Prod.snd (l ×ˢ 𝓝 q) (𝓝 q) := tendsto_snd
  filter_upwards [tendsto_fst.eventually hf, ev,
    ht.snd_nhds.fst_nhds.norm.eventually (gt_mem_nhds hx)] with p hp hev hx'
  intro a ha
  have hlt : ‖a‖ < R := by
    apply (hp.flow_norm_lt ha.1 h8).mpr
    rwa [ha.2]
  exact hev a (mem_closedBall_zero_iff.mpr hlt.le) (sub_eq_zero.mpr ha.2)

def arg (p : Q × X) : ℝ × (X × Y) × ℝ :=
  (0, (p.2, p.1.2.2), p.1.1)

lemma arg_cd (J : ℕ∞ω) : ContDiff ℝ J (arg (X := X) (Y := Y)) :=
  contDiff_const.prodMk ((contDiff_snd.prodMk contDiff_fst.snd.snd).prodMk contDiff_fst.fst)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {J : ℕ∞ω}

lemma tends_endpoint (h : Model v) (hJ : 1 ≤ J) (hJ' : J ≤ ∞)
    (hc : ∀ r, TendsCAt J l w v r) (q : Q) (a : X) :
    TendsCAt J l (fun i => endpoint (w i)) (endpoint v) (q, a) ∧
      ∀ᶠ p in l ×ˢ 𝓝 (q, a), arg p.2 ∈ (odeC (w p.1)).flowSet := by
  obtain ⟨hc', hl⟩ := Evolution.Good.tendsCAt_flowMap
    (D' := fun i => {p | ContDiffAt ℝ 1 (w i) p})
    (odeC_good v)
    (h.complete q.1 (a, q.2.2))
    (Eventually.of_forall fun i => odeC_good (w i))
    hJ (hJ'.trans_lt (by simp)).ne
    (fun _ _ => (hc _).eventually_contDiffAt hJ (by decide))
    (fun _ _ => hc _)
  have ha : TendsCAt J l (fun _ => arg) arg (q, a) :=
    (arg_cd J).contDiffAt.tendsCAt
  exact ⟨ha.andThen hc', (tendsto_fst.prodMk ha.tendsto).eventually hl⟩

public theorem makeContract : Contract := by
  constructor
  intro X Y ι _ _ _ _ _ _ v w l J h hJ hJ' hc hf q
  have he := tends_endpoint h hJ hJ' hc q
  have hr (a : X) : TendsCAt J l (fun i => residual (w i)) (residual v) (q, a) :=
    (he a).1.fst.sub tendsCAt_fst.snd.fst
  have hi := residual_regular h (((hr _).contDiffAt.of_le hJ).differentiableAt_one)
  obtain ⟨b, b₀, hb, hbq, hbz, hb₀, hu, -⟩ := (hr _).exists_implicit hJ
    ((residual_zero_iff h ..).mpr rfl) hi
  have hu' := upgrade_unique h hf (fun a => (hr a).tendsto) b hu
  have ht := hb.tendsto
  rw [hbq] at ht
  have hbroot : ∀ᶠ p in l ×ˢ 𝓝 q, Root (w p.1) p.2 (b p.1 p.2) := by
    filter_upwards [hbz,
      (tendsto_fst.prodMk (tendsto_snd.prodMk_nhds ht)).eventually (he _).2]
      with p hz hl
    exact ⟨hl, sub_eq_zero.mp hz⟩
  have valid : ∀ᶠ p in l ×ˢ 𝓝 q, Valid (w p.1) p.2 := by
    filter_upwards [hbroot, hu'] with p hp hp'
    exact valid_of_single _ hp hp'
  have hx : TendsCAt J l (fun i => mixX (w i)) (mixX v) q :=
    hb.congr ((valid.and hbroot).mono fun _ hp => hp.1.unique hp.2)
      (hb₀.mono fun p hp => (residual_zero_iff h ..).mp hp)
  have hc₁ := tendsCAt_id.prodMk hx
  refine ⟨hx, (hc₁.andThen (he _).1).snd, valid, fun τ hs' => ?_⟩
  have hs : SlowCAt l τ (fun i => endpoint (w i)) (q, mixX v q) := by
    have hd := arg_cd (X := X) (Y := Y) ∞
    exact hd.slowCAt.andThen hd.contDiffAt.tendsCAt.tendsto
      (slowCAt_odeC (h.complete ..) (fun _ _ => (hc _).of_le hJ) hs')
  have hrs : SlowCAt l τ (fun i => residual (w i)) (q, mixX v q) :=
    hs.fst.sub slowCAt_id.fst.snd.fst
  have hxs : SlowCAt l τ (fun i => mixX (w i)) q :=
    hrs.implicit ((hr _).of_le hJ) hi hx.tendsto hx.eventually_continuousAt
      (valid.mono fun _ hp => sub_eq_zero.mpr hp.root.2)
  exact ⟨hxs, ((slowCAt_id.prodMk hxs).andThen hc₁.tendsto hs).snd⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Graph.HJ.Mixed.makeContract

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Graph.HJ.Mixed
