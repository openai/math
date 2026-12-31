module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.AsymptoticSynthesis.Statement
public import OAI.Analysis.AsymptoticField.Flow.Quantitative
public import OAI.Analysis.AsymptoticField.Offset
public import OAI.Analysis.AsymptoticField.Length
public import OAI.Analysis.AsymptoticField.Matrix
import OAI.Analysis.AsymptoticField.Flow.Chart

/-!
# Producing synthesis requests from Lagrangian maps

A motion given via a regular diffeomorphism isotopy (and inverse) has an
associated Eulerian velocity. If volume preserving, this velocity is
solenoidal. In particular `Draft.request` gives a zero-cost `Request` under
compact-support, time-rest and unit jet hypotheses.
-/

open OAI.Analysis.AsymptoticField.Flow
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.AsymptoticSynthesis
open Analysis.AsymptoticField Set Filter Topology
open Function (uncurry)
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

/-- Travel prescription from forward and backward Lagrangian maps. The velocity
is the time derivative of `f`, carried to Eulerian positions using `b`. -/
def plan (f b : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Travel where
  f := f
  b := b
  v t x := dirDerivWithin univ (1, 0) (uncurry f) (t, b t x)

variable {f b : 𝓡 → AsymptoticVector3 → AsymptoticVector3}

lemma plan_regular_v (hf : Regular (uncurry f)) (hb : Regular (uncurry b)) :
    Regular (uncurry (plan f b).v) :=
  (hf.cd uniqueDiffOn_univ (1, 0)).after (RegularOn.id.fst.prod hb)

lemma plan_ode (hf : Regular (uncurry f)) (left : ∀ t x, b t (f t x) = x) (t x) :
    HasDerivAt (fun s => f s x) ((plan f b).v t (f t x)) t := by
  simp only [plan, left]
  exact hasDerivAt_dirDerivWithin_left (hf.regAt (x := (t, x)) univ_mem).diff

lemma plan_chart (hf : Regular (uncurry f)) (hb : Regular (uncurry b))
    (left : ∀ t x, b t (f t x) = x) :
    CFlowChart (plan f b).v f univ univ :=
  RegOn.chart ((plan_regular_v hf hb).mono (subset_univ _)) (hf.mono (subset_univ _)) isOpen_univ
    fun x _ t _ => (plan_ode hf left t x).hasDerivWithinAt

/-- The prescribed velocity has zero divergence, by differentiating the
volume preservation (`det`) relation at the material point `b t x`. -/
lemma plan_sol (hf : Regular (uncurry f)) (hb : Regular (uncurry b))
    (left : ∀ t x, b t (f t x) = x) (right : ∀ t x, f t (b t x) = x)
    (det : ∀ t x, (jacobianWithin univ (f t) x).det = 1) (t x) :
    cdiv univ ((plan f b).v t) x = 0 := by
  have m := det_rate ((plan_chart hf hb left).jacobianWithin_deriv ordConnected_univ
    (mem_univ (b t x)) (mem_univ t))
  simp only [det, trace_jacobianWithin, right, one_mul, hasDerivWithinAt_univ] at m
  exact m.unique (hasDerivAt_const _ _)

/-! ## Zero-cost requests -/

local notation "box" => (Set.ofPred fun v => ‖v‖ ≤ 1)

/-- Compact volume-preserving motion with unit jets. -/
structure Draft (r : 𝓡) (f b : 𝓡 → AsymptoticVector3 → AsymptoticVector3) : Prop where
  small : ‖r‖ ≤ 1
  regular_f : Regular (uncurry f)
  regular_b : Regular (uncurry b)
  left (t x) : b t (f t x) = x
  right (t x) : f t (b t x) = x
  det (t x) : (jacobianWithin univ (f t) x).det = 1
  supp (t) {x} : r < clen x → f t x = x
  before {t} : t ≤ 1 / 10 → f t = id
  after_time {t} : 9 / 10 ≤ t → f t = f 1
  local_f {p} : ‖p‖ ≤ 1 → PositiveOrderJetBound box (uncurry f) p box
  local_b {p} : ‖p‖ ≤ 1 → PositiveOrderJetBound box (uncurry b) p box

namespace Draft

variable {r : 𝓡} (h : Draft r f b)
include h

lemma symm : Draft r b f := by
  refine ⟨h.small, h.regular_b, h.regular_f, h.right, h.left, ?_, ?_, ?_, ?_,
    h.local_b, h.local_f⟩
  · intro t x
    have rb : Regular (b t) := h.regular_b.after ((RegularOn.const t).prod .id)
    rw [← det_jacobianWithin_comp_left (h.det t _) (rb.regAt univ_mem).diff,
      show f t ∘ b t = id from funext (h.right t), jacobianWithin_id, Matrix.det_one]
  · intro t x hx
    simpa only [h.supp t hx] using h.left t x
  · intro t ht
    funext x
    simpa only [h.before ht, id_eq] using h.left t x
  · intro t ht
    funext x
    simpa only [h.after_time ht, h.right] using h.left t (b 1 x)

lemma outside (t) {x} (hx : 1 < ‖x‖) : f t x = x := by
  apply h.supp
  by_contra! hz
  exact hx.not_ge (by
    rw [← norm_clen]
    exact (norm_mono (clen_nonneg x) hz).trans h.small)

lemma unit (t) {x} (hx : ‖x‖ ≤ 1) : ‖f t x‖ ≤ 1 := by
  by_contra! hz
  rw [← h.symm.outside t hz, h.left] at hz
  exact hz.not_ge hx

private lemma rest {t} (ht : t ∉ Ioo 0 1) : ∃ u, ‖u‖ ≤ 1 ∧ ∀ᶠ s in 𝓝 t, f s = f u := by
  simp only [Set.mem_Ioo, not_and_or, not_lt] at ht
  rcases ht with l | l
  · exact ⟨0, by simp, (eventually_lt_nhds (l.trans_lt (by norm_num : (0 : 𝓡) < 1 / 10))).mono
      fun _ hl => (h.before hl.le).trans (h.before (by norm_num)).symm⟩
  · have e : 9 / 10 < t := lt_of_lt_of_le (by norm_num) l
    exact ⟨1, by simp, (eventually_gt_nhds e).mono fun _ hl => h.after_time hl.le⟩

/-- Extend the jet bound from local space-time to global space-time using
support and rest. -/
lemma joint (p) : CJetOffset box (uncurry f) p 1 := by
  rcases lt_or_ge 1 ‖p.2‖ with hx | hx
  · refine (varJet p).snd.congr ?_
    filter_upwards [(isOpen_lt continuous_const continuous_snd.norm).mem_nhds hx] with q hq
    exact h.outside _ hq
  by_cases ht : p.1 ∈ Ioo 0 1
  · have hn : ‖p.1‖ ≤ 1 := by simpa using norm_mono ht.1.le ht.2.le
    exact (h.local_f (max_le hn hx)).toOffset zero_le_one
  obtain ⟨u, hu, rest⟩ := h.rest ht
  have j := (h.local_f (p := (u, p.2)) (max_le hu hx)).toOffset zero_le_one
  refine (((CJetOffset.const_unit u).prod_same (varJet p).snd).feedOffset j).congr ?_
  exact (continuous_fst.continuousAt.eventually rest).mono fun _ hq => congrFun hq _

lemma slice (t x) : CJetOffset box (f t) x 1 :=
  (h.joint _).comp_ball ((CJetOffset.const_unit t).prod_same (varJet x))

lemma displacement (t x) : JetBound box (fun y => f t y - y) x 1 := by
  refine ((h.slice t x).sub_same (varJet x)).cjet ?_
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · exact um_sub (h.unit t hx) hx
  · simp [h.outside _ hx]

lemma norm_jac (t x) : ‖jacobianWithin univ (f t) x‖ ≤ 1 := by
  refine (Matrix.norm_le_iff zero_le_one).mpr fun i j => ?_
  rw [jacobianWithin_apply]
  exact (((h.slice t x).toMap.cjet_dirDerivWithin (norm_asymptoticUnitVec j).le).apply i).norm

lemma jet_v (p) : JetBound box (uncurry (plan f b).v) p 1 :=
  ((h.joint _).toMap.cjet_dirDerivWithin (v := (1, 0)) (by simp [Prod.norm_def])).comp_offset
    ((varJet p).fst.prod_same (h.symm.joint p))

private lemma silent_aux (t x) (ht : ∀ᶠ s in 𝓝 t, f s (b t x) = x) :
    (plan f b).v t x = 0 := by
  have d := plan_ode h.regular_f h.left t (b t x)
  rw [h.right] at d
  exact d.unique ((hasDerivAt_const t x).congr_of_eventuallyEq ht)

/-- Every draft gives a zero-cost travel request. -/
lemma request : Request 0 r (plan f b) where
  regular_f := h.regular_f
  regular_b := h.regular_b
  regular_v := plan_regular_v h.regular_f h.regular_b
  start := h.before (by norm_num)
  left_inv := h.left
  right_inv := h.right
  ode := plan_ode h.regular_f h.left
  sol := plan_sol h.regular_f h.regular_b h.left h.right h.det
  supp t x hx := h.silent_aux t x (Eventually.of_forall fun s => by
    rw [h.symm.supp t hx, h.supp s hx])
  silent {t} ht := by
    obtain ⟨u, -, rest⟩ := h.rest ht
    funext x
    exact h.silent_aux t x (rest.mono fun s hs => by rw [hs, ← rest.self_of_nhds, h.right])
  rate_v p := by simpa [Rate] using h.jet_v p
  jac_f t x := (h.norm_jac t x).trans_eq Real.exp_zero.symm
  jac_b t x := (h.symm.norm_jac t x).trans_eq Real.exp_zero.symm

variable {I : Type} {I₀ : ℕ → Type} [Model I I₀]
variable {F B : I → 𝓡 → AsymptoticVector3 → AsymptoticVector3} {S : Set I}

omit h in
/-- The velocity is also nearly internal jointly in any parameter for which the
draft maps are jointly nearly internal, by uniform jet control. -/
lemma family_ni_v (hf : ∀ i ∈ S, Draft r (F i) (B i))
    (nf : NearlyInternalOn (fun p => uncurry (F p.1) p.2) (S ×ˢ univ))
    (nb : NearlyInternalOn (fun p => uncurry (B p.1) p.2) (S ×ˢ univ)) :
    NearlyInternalOn (fun p => uncurry (plan (F p.1) (B p.1)).v p.2) (S ×ˢ univ) :=
  (nf.dirDerivWithin_of_map_ball (fun i hi => (hf i hi).regular_f)
    (fun i hi p => ((hf i hi).joint p).toMap) zero_lt_one (1, 0)).comp
    (NearlyInternalOn.id.fst.prod (NearlyInternalOn.id.snd.fst.prod nb)) fun _ h => ⟨h.1, trivial⟩

end Draft
end VorticityPreparation.AsymptoticSynthesis

end

end OAI.MathematicalPhysics.NavierStokes
