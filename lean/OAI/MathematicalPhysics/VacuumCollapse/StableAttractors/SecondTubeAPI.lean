module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTube
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import Mathlib.Analysis.Calculus.Deriv.Shift -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMVT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcMoves -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParamInv -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSphereBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CAt -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondAxisAPI

-- internal

/-!
# Diamond, decoder, and beam API

See Tube for coordinate conventions. This file works locally around the
moving vertex, and on *given* beams.

For local inverse germs of fire (on labels × lab time), a useful trick is
`Axis.spare`: allow sky labels of norm near 1, feeding the **normalized**
label to the physical map and tracking the norm as an extra output. The
decoder extends inversely, so by ordinary IFT a differentiable one-sided
decoder already yields a smooth two-sided one. The derivative of its
time-of-emission component then follows from contact transport.

Through the vertex we of course do not expect such an inverse. Here we
construct the Heart maps. The spatial chord divided by flight duration
extends smoothly and at zero duration is precisely the sky label's
direction by the frame construction. Thus its norm is near 1; we use
the normalized vector for the polar angle in axis coordinates. This gives
a forward change of polar variables fixing the zero-radius section and
having radial slope 1 there. Again extend using spare norms, now with
the **whole** zero-radius section fixed. Ordinary IFT and compactness
produce the inverse heart map, yielding (off the axis) a smooth decoder.
The slope lower bound also ensures that the diamond-height function
strictly decreases on rays going toward the vertex.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

open scoped Accelerate FastAdditive
set_option autoImplicit false

open StageRay -- internal

open Set Filter Topology Ray Veil
variable {G : Pt → Mat 4} {a : Axis} {x y p o : Pt} {t u w v R : ℝ}

public section
/-! ## Labels, diamonds and branches -/

namespace Veil

lemma Label.ne (hx : Label x) : X.tail x ≠ 0 := /-impl-/
  ne_zero_of_mem_shell hx

lemma Label.center (hx : Label x) (hw : 0 ≤ w) : x ∈ Labels x w := /-impl-/
  ⟨hx, by simpa⟩

lemma labels_compact (o : Pt) (w : ℝ) : IsCompact (Labels o w) := /-impl-/ by
  have h : IsClosed {x | Label x} := (isClosed_shell _).preimage X.continuous_tail
  exact (isCompact_closedBall o w).inter_left h

lemma labels_mono (h : v ≤ w) : Labels o v ⊆ Labels o w := /-impl-/
  fun _ hx => ⟨hx.1, hx.2.trans h⟩

lemma labels_near (h : v < w) (hx : x ∈ Labels o v) :
    ∀ᶠ y in 𝓝 x, Label y → y ∈ Labels o w := /-impl-/
  ((continuousAt_id.dist continuousAt_const).eventually_lt continuousAt_const
    (hx.2.trans_lt h)).mono fun _ hy hy' => ⟨hy', hy.le⟩

lemma dist_pt (x y : Pt) : dist x y = max |x 0 - y 0| ‖X.tail x - X.tail y‖ := /-impl-/ by
  have h := X.norm_cons ((x - y) 0) (X.tail (x - y))
  rw [X.cons_tail] at h
  simpa [dist_eq_norm] using h

lemma labels_iff : x ∈ Labels o w ↔
    Label x ∧ |x 0 - o 0| ≤ w ∧ ‖X.tail x - X.tail o‖ ≤ w := /-impl-/ by
  simp [Labels, dist_pt]

lemma labels_time (hx : x ∈ Labels o w) : |x 0 - o 0| ≤ w := /-impl-/
  (labels_iff.mp hx).2.1

lemma labels_times (ho : Label o) (ht : |t - o 0| ≤ w) :
    ∃ x ∈ Labels o w, x 0 = t := /-impl-/ by
  refine ⟨X.cons t (X.tail o), labels_iff.mpr ?_, rfl⟩
  have hw := (abs_nonneg _).trans ht
  simpa [Label, ht, hw] using ho

lemma radius_nonneg (x : Pt) : 0 ≤ radius x := /-impl-/ len_nonneg _

lemma radius_pos : 0 < radius x ↔ X.tail x ≠ 0 := /-impl-/ len_pos

lemma radius_continuous : Continuous radius := /-impl-/
  continuous_len.comp X.continuous_tail

lemma radius_reg (hx : 0 < radius x) : CAt ⊤ radius x := /-impl-/
  (contDiffAt_len (radius_pos.mp hx)).comp _ X.contDiff_tail.contDiffAt

private lemma diamond_cont (t : ℝ) :
    Continuous (fun x => |x 0 - t| + 4 * radius x) := /-impl-/
  ((continuous_apply _).sub continuous_const).abs.add (continuous_const.mul radius_continuous)

lemma diamond_time (hx : x ∈ diamond t R) : |x 0 - t| ≤ R := /-impl-/
  hx.trans' (le_add_of_nonneg_right (by have := radius_nonneg x; positivity))

lemma diamond_radius (hx : x ∈ diamond t R) : radius x ≤ R := /-impl-/ by
  change _ + _ ≤ R at hx
  linarith [abs_nonneg (x 0 - t), radius_nonneg x]

lemma diamond_dist (hx : x ∈ diamond t R) : dist x (X.cons t 0) ≤ R := /-impl-/ by
  rw [dist_pt, X.cons_zero, X.tail_cons, sub_zero]
  exact max_le (diamond_time hx) ((norm_le_len _).trans (diamond_radius hx))

lemma diamond_compact (t R : ℝ) : IsCompact (diamond t R) := /-impl-/
  (isCompact_closedBall (X.cons t (0 : X 3)) R).of_isClosed_subset
    (isClosed_le (diamond_cont t) continuous_const) fun _ => diamond_dist

lemma diamond_interior (hx : |x 0 - t| + 4 * radius x < R) :
    x ∈ interior (diamond t R) := /-impl-/
  mem_interior_iff_mem_nhds.mpr <| ((diamond_cont t).continuousAt.eventually_lt
    continuousAt_const hx).mono fun _ hy => hy.le

lemma blow_reg (z : Polar) : CAt ⊤ blow z := /-impl-/
  c_cons (c_head contDiffAt_snd) (contDiffAt_fst.smul (c_tail contDiffAt_snd))

lemma radius_blow {z : Polar} (hz : Label z.2) : radius (blow z) = |z.1| := /-impl-/ by
  simp [radius, blow, len_smul, len_of_mem_shell hz]

namespace Branch

variable (B : Branch)

lemma abs_sgn : |B.sgn| = 1 := /-impl-/ by cases B <;> simp [sgn]

lemma sgn_sq : B.sgn * B.sgn = 1 := /-impl-/ by cases B <;> simp [sgn]

lemma sgn_mul (x : ℝ) : B.sgn * (B.sgn * x) = x := /-impl-/ by
  rw [← mul_assoc, B.sgn_sq, one_mul]

lemma polar_time (x : Pt) : (B.polar x).2 0 = x 0 := /-impl-/ rfl

lemma polar_label (hx : 0 < radius x) : Label (B.polar x).2 := /-impl-/ by
  simp [Label, mem_shell, polar, len_smul, B.abs_sgn, len_ang (radius_pos.mp hx)]

lemma polar_reg (hx : 0 < radius x) : CAt ⊤ B.polar x := /-impl-/
  (contDiffAt_const.mul (radius_reg hx)).prodMk (c_cons (c_head contDiffAt_id)
    ((contDiffAt_const (c := B.sgn)).smul
      ((contDiffAt_ang (radius_pos.mp hx)).comp _ X.contDiff_tail.contDiffAt)))

lemma blow_polar (x : Pt) : blow (B.polar x) = x := /-impl-/ by
  simp only [blow, polar, radius, X.cons_zero, X.tail_cons, smul_smul]
  rw [mul_right_comm, B.sgn_sq, one_mul, len_smul_ang, X.cons_tail]

lemma abs_of_sgn_nonneg (hp : 0 ≤ B.sgn * t) : |t| = B.sgn * t := /-impl-/ by
  simpa [abs_mul, B.abs_sgn] using abs_of_nonneg hp

lemma abs_pos (hp : 0 < B.sgn * t) : |t| = B.sgn * t := /-impl-/
  B.abs_of_sgn_nonneg hp.le

lemma polar_blow {z : Polar} (hz : Label z.2) (hp : 0 < B.sgn * z.1) :
    B.polar (blow z) = z := /-impl-/ by
  have he : (B.polar (blow z)).1 = z.1 := by
    show B.sgn * _ = _
    rw [radius_blow hz, B.abs_pos hp, B.sgn_mul]
  have h := congrArg X.tail (B.blow_polar (blow z))
  change X.tail (blow _) = _ at h
  rw [blow, he, X.tail_cons] at h
  have e : X.tail (blow z) = z.1 • X.tail z.2 := X.tail_cons ..
  rw [e] at h
  exact Prod.ext he (X.ext_tail rfl (smul_right_injective _ (right_ne_zero_of_mul hp.ne') h))

lemma exists_of_ne (ht : t ≠ 0) : ∃ B : Branch, 0 < B.sgn * t := /-impl-/ by
  rcases ht.lt_or_gt with h | h
  · exact ⟨incoming, by simpa [sgn]⟩
  · exact ⟨outgoing, by simpa [sgn]⟩

end Branch
end Veil

/-! ## Normalization of rays and contact -/

namespace Axis

lemma fire_time (a : Axis) (G : Pt → Mat 4) (x : Pt) (t : ℝ) :
    a.fire G x t 0 = t := /-impl-/ rfl

namespace GoodAt
variable (ha : a.GoodAt G (x 0)) (hx : Label x)
include ha hx

lemma clear : a.Clear G x (x 0) := /-impl-/ by
  refine Segment.self (Sky.good (ha.at_pos.of_le le_top) hx) ?_
  exact Sky.event_phase G (a.pos (x 0)) (X.tail x) ▸ ha.metric

lemma fire_self : a.fire G x (x 0) = a.pos (x 0) := /-impl-/
  Sky.hit_self (ha.at_pos.of_le le_top) hx

lemma q_self : a.q G x (x 0) = (G (a.pos (x 0))).skyQ (X.tail x) := /-impl-/
  Sky.q_self (ha.at_pos.of_le le_top) hx

omit hx

private lemma varsReg :
    CAt ⊤ (fun z : Pt × ℝ => (a.pos (z.1 0), X.tail z.1, z.2)) (x, t) := /-impl-/
  let h : CAt ⊤ (fun z : Pt × ℝ => z.1 0) (x, t) := c_head contDiffAt_fst
  (h.thenPost ha.pos_reg).prodMk ((c_tail contDiffAt_fst).prodMk contDiffAt_snd)

lemma segment_near {D : Set Pt} (hd : IsOpen D)
    (hc : Segment G (x 0) t (Sky.phase G (a.pos (x 0)) (X.tail x)) D) :
    ∀ᶠ z : Pt × ℝ in 𝓝 (x, t), Segment G (z.1 0) z.2
      (Sky.phase G (a.pos (z.1 0)) (X.tail z.1)) D := /-impl-/ by
  have h₁ : CAt ⊤ (fun z : Pt × ℝ => z.1 0) (x, t) := c_head contDiffAt_fst
  have hv := varsReg (t := t) ha
  have h := CAt.thenPost (hv.fst.prodMk hv.snd.fst) (Sky.phase_reg ha.at_pos _)
  exact (h₁.prodMk (hv.snd.snd.prodMk h)).continuousAt.eventually (Segment.eventually hc hd)

end GoodAt

namespace Clear
variable (hc : a.Clear G x t)
include hc

lemma sub (hu : u ∈ uIcc (x 0) t) : a.Clear G x u := /-impl-/
  Segment.mono hc hu

lemma metric : ∀ᶠ y in 𝓝 (a.fire G x t), TemporalAt ⊤ G y := /-impl-/
  Segment.mem hc

set_option linter.unusedSectionVars false in -- uniform API
lemma fire_self : a.fire G x (x 0) = a.pos (x 0) := /-impl-/ by
  unfold fire Sky.hit Sky.ride
  rw [a.pos_time, flow_self]
  exact Sky.event_phase G (a.pos (x 0)) _

lemma flow : Flows G 0 ((a.pos (x 0)) 0) t (Sky.phase G (a.pos (x 0)) (X.tail x)) := /-impl-/
  hc.flows

lemma q_null : (G (a.fire G x t)).inv.bil (a.q G x t) (a.q G x t) = 0 := /-impl-/
  Sky.q_null hc.flow

lemma q_time : (G (a.fire G x t)).inv.mv (a.q G x t) 0 < 0 := /-impl-/
  Sky.q_sign hc.flow

lemma light_path :
    ∃ v, HasDerivAt (a.fire G x) v t ∧ Lightlike (G (a.fire G x t)) dtCov v := /-impl-/ by
  refine ⟨_, ray_deriv hc.flow, ?_⟩
  have h := hc.flow.good.lightlike
  rw [hc.flow.good.base] at h
  exact h

lemma q_unique_vel :
    let v := (G (a.fire G x t)).inv.mv (a.q G x t)
    HasDerivAt (a.fire G x) ((v 0)⁻¹ • v) t := /-impl-/ by
  let g := G (a.fire G x t)
  let p := (Sky.ride G (a.pos (x 0)) (X.tail x) t).2
  have h : HasDerivAt (a.fire G x) (clock g 0 p • vel g 0 p) t := ray_deriv hc.flow
  have hg : Temporal g := hc.metric.self_of_nhds.temporal
  rw [clock_eq hg] at h
  dsimp only [q, Sky.q]
  rw [Mat.mv_neg, Pi.neg_apply, inv_neg, neg_smul_neg]
  exact h

private lemma sky : ∀ u ∈ uIcc ((a.pos (x 0)) 0) t, CAt (⊤ + 1) G
    (Sky.hit G (a.pos (x 0)) (X.tail x) u) := /-impl-/ by
  rw [top_add]
  exact fun u hu => (hc.sub hu).metric.self_of_nhds.smooth

variable (ha : a.GoodAt G (x 0))
include ha

lemma fire_reg : CAt ⊤ (fun z => a.fire G z.1 z.2) (x, t) := /-impl-/
  ha.varsReg.thenPost (Sky.hit_reg hc.flow hc.sky)

lemma q_reg : CAt ⊤ (fun z => a.q G z.1 z.2) (x, t) := /-impl-/
  ha.varsReg.thenPost (Sky.q_reg hc.flow hc.sky)

lemma near :
    ∀ᶠ z : Pt × ℝ in 𝓝 (x, t), a.Clear G z.1 z.2 := /-impl-/ by
  have hd : IsOpen {p | ∀ᶠ p' in 𝓝 p, TemporalAt ⊤ G p'} :=
    isOpen_iff_mem_nhds.mpr fun _ h => eventually_eventually_nhds.mpr h
  exact ha.segment_near hd hc

lemma contact (hx : Label x) (v : Pt × ℝ) :
    a.q G x t ⬝ᵥ fderiv ℝ (fun z => a.fire G z.1 z.2) (x, t) v =
      v.1 0 := /-impl-/ by
  have i := Moves.id (x, t) v
  have h := (((i.fst.apply 0).deriv ha.vel).pair (i.fst.tail.pair i.snd)).trans
    (Moves.of_diff ((Sky.hit_reg hc.flow hc.sky).diff le_top))
  unfold fire q
  rw [h.velocity, Sky.contact hc.flow hx]
  dsimp only
  rw [dotProduct_smul, ha.at_pos.temporal.skyQ_normal, smul_eq_mul, mul_one]

end Clear
end Axis

/-! ## Label geometry and criterion for a decoder -/

namespace Veil

lemma Label.radius_eq (hx : Label x) : radius x = 1 := /-impl-/
  len_of_mem_shell hx

lemma Label.radius_pos' (hx : Label x) : 0 < radius x := /-impl-/
  hx.radius_eq.symm ▸ zero_lt_one

/-- Normalize a label. -/
@[expose] def reel (x : Pt) : Pt := X.cons (x 0) (ang (X.tail x))

lemma Label.reel_eq (hx : Label x) : reel x = x := /-impl-/ by
  simp [reel, ang_of_mem hx]

lemma label_reel (hx : 0 < radius x) : Label (reel x) := /-impl-/ by
  simpa [reel, Label] using ang_mem (radius_pos.mp hx)

lemma reel_reg (hx : 0 < radius x) : CAt ⊤ reel x := /-impl-/
  c_cons (c_head contDiffAt_id)
    ((contDiffAt_ang (radius_pos.mp hx)).comp _ X.contDiff_tail.contDiffAt)

lemma Label.reel_tendsto (hx : Label x) : Tendsto reel (𝓝 x) (𝓝 x) := /-impl-/
  (reel_reg hx.radius_pos').continuousAt.tendsto.trans_eq (congrArg _ hx.reel_eq)

lemma blow_reel (x : Pt) : blow (radius x, reel x) = x := /-impl-/ by
  simp [blow, radius, reel, len_smul_ang]

lemma blow_one (x : Pt) : blow (1, x) = x := /-impl-/ by simp [blow]

end Veil
namespace Axis

/-- Ray map with spare label amplitude, giving smooth local diffeomorphisms
on ordinary linear spaces whenever rays decode. -/
@[expose] def spare (a : Axis) (G : Pt → Mat 4) (z : Pt × ℝ) : Pt × ℝ :=
  (a.fire G (reel z.1) z.2, radius z.1)

lemma spare_eq (a : Axis) (G : Pt → Mat 4) (hx : Label x) (t : ℝ) :
    a.spare G (x, t) = (a.fire G x t, 1) := /-impl-/ by
  simp [spare, hx.radius_eq, hx.reel_eq]

lemma Clear.spare_reg (hc : a.Clear G x t) (ha : a.GoodAt G (x 0)) (hx : Label x) :
    CAt ⊤ (a.spare G) (x, t) := /-impl-/ by
  have h : CAt ⊤ (fun z : Pt × ℝ => (reel z.1, z.2)) (x, t) :=
    ((reel_reg hx.radius_pos').comp (f := Prod.fst) (x, t) contDiffAt_fst).prodMk contDiffAt_snd
  have h₂ : CAt ⊤ (fun z => a.fire G z.1 z.2) (reel x, t) := by
    rw [hx.reel_eq]; exact hc.fire_reg ha
  have i : CAt ⊤ Prod.fst (x, t) := contDiffAt_fst
  exact (h.thenPost h₂).prodMk (i.thenPost (radius_reg hx.radius_pos'))

lemma left_germ_upgrade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f g : E → E} {z : E} (hf : CAt ⊤ f z)
    (hg : DifferentiableAt ℝ g (f z)) (hl : ∀ᶠ u in 𝓝 z, g (f u) = u) :
    CAt ⊤ g (f z) ∧ ∀ᶠ y in 𝓝 (f z), f (g y) = y := /-impl-/ by
  have i : Function.Injective (fderiv ℝ f z) :=
    (injective_iff_map_eq_zero _).mpr fun v hv => by
      have h := (Moves.of_diff (v := v) (hf.diff le_top)).trans (Moves.of_diff hg)
      rw [← h.eq (Moves.id z v) hl, hv, map_zero]
  obtain ⟨map, reg, -⟩ := hf.inverse_facts le_top i
  refine ⟨reg g hl, ?_⟩
  rw [← map, eventually_map]
  exact hl.mono fun _ => congrArg f

/-- A differentiable left inverse on physical labels suffices. -/
lemma Clear.decodes {dec : Pt → Pt} (hc : a.Clear G x t) (ha : a.GoodAt G (x 0)) (hx : Label x)
    (hf : ∀ᶠ z : Pt × ℝ in 𝓝 (x, t), Label z.1 → dec (a.fire G z.1 z.2) = z.1)
    (hd : DifferentiableAt ℝ dec (a.fire G x t)) :
    a.Decodes G dec x t := /-impl-/ by
  -- Lift to the inverse of `spare`.
  let j (z : Pt × ℝ) := (blow (z.2, dec z.1), z.1 0)
  have hj : DifferentiableAt ℝ j (a.spare G (x, t)) := by
    rw [spare_eq _ _ hx]
    refine DifferentiableAt.prodMk ?_ (by fun_prop)
    exact ((blow_reg _).diff le_top).comp _ (differentiableAt_snd.prodMk
      (hd.comp (f := Prod.fst) _ differentiableAt_fst))
  have hl : ∀ᶠ z in 𝓝 (x, t), j (a.spare G z) = z := by
    have h₁ : Tendsto Prod.fst (𝓝 (x, t)) (𝓝 x) := continuousAt_fst
    filter_upwards [((hx.reel_tendsto.comp h₁).prodMk_nhds continuousAt_snd).eventually hf,
      h₁.eventually (radius_continuous.continuousAt.eventually
        (lt_mem_nhds hx.radius_pos'))] with z h hz
    dsimp only [Function.comp_apply] at h
    simp [j, spare, h (label_reel hz), fire_time, blow_reel]
  have h := left_germ_upgrade (hc.spare_reg ha hx) hj hl
  rw [spare_eq _ _ hx] at h
  have i : CAt ⊤ (fun p => (p, (1 : ℝ))) (a.fire G x t) := contDiffAt_id.prodMk contDiffAt_const
  have hb : ∀ᶠ p in 𝓝 (a.fire G x t), Label (dec p) ∧ a.fire G (dec p) (p 0) = p := by
    filter_upwards [i.continuousAt.eventually h.2] with p hp
    simp only [j, blow_one, spare, Prod.mk.injEq] at hp
    have hp' : Label (dec p) := hp.2
    exact ⟨hp', hp'.reel_eq ▸ hp.1⟩
  refine ⟨hf, hb, ?_, ?_⟩
  · simpa only [j, blow_one] using (i.thenPost h.1).fst
  -- Vary the endpoint via the decoder; use contact.
  funext k
  let v : Pt := Pi.single k 1
  have e := Moves.id (a.fire G x t) v
  have f := (((Moves.of_diff hd).change (hf.self_of_nhds hx) rfl).pair
    ((e.apply 0).change (fire_time ..) rfl)).trans (Moves.of_diff ((hc.fire_reg ha).diff le_top))
  have hf := f.eq e (hb.mono fun _ h' => h'.2)
  have he := hc.contact ha hx (fderiv ℝ dec (a.fire G x t) v, v 0)
  rw [hf] at he
  simpa [v, jac] using he.symm

namespace Decodes
variable {dec : Pt → Pt} (hd : a.Decodes G dec x t) (hx : Label x)
include hd hx

lemma read : dec (a.fire G x t) = x := /-impl-/ hd.forward.self_of_nhds hx

lemma tendsto : Tendsto (fun p => (dec p, p 0)) (𝓝 (a.fire G x t)) (𝓝 (x, t)) := /-impl-/
  Tendsto.prodMk_nhds
    (hd.smooth.continuousAt.tendsto.trans_eq (congrArg _ (hd.read hx)))
    ((continuous_apply 0).continuousAt (x := a.fire G x t))

lemma germ {dec' : Pt → Pt} (h' : a.Decodes G dec' x t) :
    dec =ᶠ[𝓝 (a.fire G x t)] dec' := /-impl-/ by
  filter_upwards [hd.back, (hd.tendsto hx).eventually h'.forward] with p hp he
  simpa only [hp.2] using (he hp.1).symm

lemma germ_axis {dec' : Pt → Pt} {a' : Axis}
    (h' : a'.Decodes G dec' x t) (he : a.pos (x 0) = a'.pos (x 0))
    (ha : a.GoodAt G (x 0)) (ha' : a'.GoodAt G (x 0)) :
    dec =ᶠ[𝓝 (a.fire G x t)] dec' := /-impl-/ by
  have h : Tendsto (fun p => dec p 0) (𝓝 (a.fire G x t)) (𝓝 (x 0)) :=
    (continuous_apply 0).continuousAt.tendsto.comp (hd.tendsto hx).fst_nhds
  filter_upwards [hd.back, (hd.tendsto hx).eventually h'.forward, h.eventually (ha.germ ha' he).1]
    with p hp h₁ h₂
  have he' : a'.fire G (dec p) (p 0) = p := by
    simpa only [fire, pos, h₂] using hp.2
  simpa only [he'] using (h₁ hp.1).symm

variable (ha : a.GoodAt G (x 0)) (hc : a.Clear G x t)
include ha hc

set_option linter.unusedSectionVars false in -- uniform API
lemma near :
    ∀ᶠ z : Pt × ℝ in 𝓝 (x, t), Label z.1 → a.Decodes G dec z.1 z.2 := /-impl-/ by
  have hr : ∀ᶠ p in 𝓝 (a.fire G x t), CAt 1 dec p :=
    (hd.smooth.lower le_top).ev (by decide)
  have h : ContinuousAt (fun z => z.1 0) (x, t) :=
    (continuous_apply 0).continuousAt.tendsto.comp continuousAt_fst
  filter_upwards [(hc.fire_reg ha).continuousAt.eventually hr, hc.near ha, h.eventually ha.near,
    hd.forward.eventually_nhds] with z hz c a f l
  exact c.decodes a l f hz.diff1

lemma eikonal :
    ∀ᶠ p in 𝓝 (a.fire G x t),
      let q := StableAttractors.jac dec p 0
      CAt ⊤ dec p ∧ (G p).inv.bil q q = 0 ∧ (G p).inv.mv q 0 < 0 := /-impl-/ by
  filter_upwards [hd.back, (hd.tendsto hx).eventually ((hd.near hx ha hc).and (hc.near ha))]
    with p hp h
  have d := h.1 hp.1
  have hj := d.jac
  rw [hp.2] at hj
  dsimp only
  rw [hj]
  have e := And.intro d.smooth (And.intro h.2.q_null h.2.q_time)
  rwa [hp.2] at e

end Decodes
end Axis

/-! ## Using the heart: shooting and decoding -/

namespace Veil.Heart

/-- Label in a branch, evaluated in axis coordinates. -/
@[expose] def leaf (h : Heart) (B : Branch) (x : Pt) : Pt :=
  (h.back (B.polar x)).2

lemma polar_patch (B : Branch) (hx : x ∈ diamond t R) (hp : 0 < radius x) :
    B.polar x ∈ patch t R := /-impl-/ by
  refine ⟨B.polar_label hp, diamond_time (x := x) hx, ?_⟩
  simpa [Branch.polar, abs_mul, B.abs_sgn, abs_of_pos hp] using diamond_radius hx

lemma patch_mono (h : v ≤ R) : patch t v ⊆ patch t R := /-impl-/
  fun _ hz => ⟨hz.1, hz.2.1.trans h, hz.2.2.trans h⟩

lemma Works.pos {F J : Polar → Polar} {f : Polar → ℝ} {z : Polar}
    (h : Works F J f z) : 0 < f z := /-impl-/
  lt_of_lt_of_le (by norm_num) h.bound.1

namespace Good
variable {h : Heart} (hh : h.Good a G t R)
include hh

lemma mono (hv : v ≤ R) : h.Good a G t v := /-impl-/
  ⟨fun u hu => hh.axis u (by linarith), fun z hz => hh.front z (patch_mono (by linarith) hz),
    fun z hz => hh.back z (patch_mono (by linarith) hz)⟩

lemma axis_short (hu : |u - t| ≤ R) : a.GoodAt G u := /-impl-/
  hh.axis _ (by linarith [abs_nonneg (u - t)])

lemma axis_diamond (hx : x ∈ diamond t R) : a.GoodAt G (x 0) := /-impl-/
  hh.axis_short (diamond_time hx)

omit hh in
private lemma scaled {r k : ℝ} (hr : 0 ≤ r) (hk : k ∈ Icc (1/2) 2) :
    r * k ∈ Icc (r/2) (2 * r) := /-impl-/
  ⟨by rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hk.1 hr,
   by rw [mul_comm 2]; exact mul_le_mul_of_nonneg_left hk.2 hr⟩

section
variable (hx : Label x) (hv : |x 0 - t| ≤ R) (hu : |u - t| ≤ R)
include hx hv hu

lemma front_short : h.FrontGood a G (u - x 0, x) := /-impl-/ by
  refine hh.front _ ⟨hx, hv.trans (by linarith [abs_nonneg (u - t)]), ?_⟩
  dsimp only
  have e := abs_sub_le u t (x 0)
  rw [abs_sub_comm t] at e
  linarith [abs_nonneg (u - t)]

lemma clear_short : a.Clear G x u := /-impl-/ by
  simpa using (hh.front_short hx hv hu).clear

lemma front_fire :
    blow (h.front (u - x 0, x)) = a.localize (a.fire G x u) := /-impl-/ by
  have f := hh.front_short hx hv hu
  have he : a.lab (blow (h.front (u - x 0, x))) = a.fire G x u := by simpa using f.blow
  rw [← he]
  symm
  apply Axis.GoodAt.localize_lab (G := G)
  change a.GoodAt G ((h.front _).2 0)
  simpa [f.time] using hh.axis_short hu

lemma radius_front :
    radius (a.localize (a.fire G x u)) = |(h.front (u - x 0, x)).1| := /-impl-/ by
  rw [← hh.front_fire hx hv hu, radius_blow (hh.front_short hx hv hu).works.label]

lemma radius_fire :
    radius (a.localize (a.fire G x u)) ∈ Icc (|u - x 0|/2) (2 * |u - x 0|) := /-impl-/ by
  have f := (hh.front_short hx hv hu).works
  rw [hh.radius_front hx hv hu, f.factor, abs_mul, abs_of_pos f.pos]
  exact scaled (abs_nonneg _) f.bound

lemma leaf_fire (B : Branch) (hb : 0 < B.sgn * (u - x 0)) :
    h.leaf B (a.localize (a.fire G x u)) = x := /-impl-/ by
  have f := (hh.front_short hx hv hu).works
  have s : 0 < B.sgn * (h.front (u - x 0, x)).1 := by
    rw [f.factor, ← mul_assoc]
    exact mul_pos hb f.pos
  rw [leaf, ← hh.front_fire hx hv hu, B.polar_blow f.label s, f.inverse]

lemma decodes_fire (B : Branch) (hb : 0 < B.sgn * (u - x 0)) :
    a.Decodes G (h.read a B) x u := /-impl-/ by
  simpa using (hh.front_short hx hv hu).decoder B hb

end

section
variable (B : Branch)

-- Wide phase bounds to obtain actual neighborhood statements even at the edge.

section
variable (hw : x ∈ diamond t (4 * R))
include hw

private lemma bound_wide :
    B.sgn * (x 0 - h.phase B x) ∈ Icc (radius x / 2) (2 * radius x) := /-impl-/ by
  unfold phase
  rw [sub_sub_cancel, ← mul_assoc]
  have e : B.sgn * (B.polar x).1 = radius x := B.sgn_mul _
  rw [e]
  rcases (radius_nonneg x).eq_or_lt with he | hp
  · simp [← he]
  · exact scaled hp.le (hh.back _ (polar_patch B hw hp)).works.bound

private lemma dist_wide : |x 0 - h.phase B x| ≤ 2 * radius x := /-impl-/ by
  have h := hh.bound_wide B hw
  have hp := (div_nonneg (radius_nonneg x) (by norm_num : (0 : ℝ) ≤ 2)).trans h.1
  exact (B.abs_of_sgn_nonneg hp).le.trans h.2

end

variable (hx : x ∈ diamond t R)
include hx

omit hh in
private lemma wider : x ∈ diamond t (4 * R) := /-impl-/ by
  have hr := (radius_nonneg x).trans (diamond_radius hx)
  change _ + _ ≤ R at hx
  exact hx.trans (by linarith)

omit hh in
private lemma wider_near (hr : 0 < R) : ∀ᶠ y in 𝓝 x, y ∈ diamond t (4 * R) := /-impl-/
  mem_interior_iff_mem_nhds.mp (diamond_interior (lt_of_le_of_lt hx (by linarith)))

lemma phase_bound :
    B.sgn * (x 0 - h.phase B x) ∈ Icc (radius x / 2) (2 * radius x) := /-impl-/
  hh.bound_wide B (wider hx)

lemma read_germ :
    (fun p => h.read a B (a.lab p)) =ᶠ[𝓝 x] h.leaf B := /-impl-/ by
  filter_upwards [(continuous_apply 0).continuousAt.eventually (hh.axis_diamond hx).near] with p hp
  rw [read, hp.localize_lab]; rfl

section
variable (hp : 0 < radius x)
include hp

lemma back_polar : h.BackGood (B.polar x) := /-impl-/
  hh.back _ (polar_patch B (wider hx) hp)

lemma phase_germ :
    h.phase B =ᶠ[𝓝 x] (fun p => h.leaf B p 0) := /-impl-/ by
  have hr := hp.trans_le (diamond_radius hx)
  filter_upwards [wider_near hx hr, radius_continuous.continuousAt.eventually (lt_mem_nhds hp)]
    with p hw hp
  have f := hh.back _ (polar_patch B hw hp)
  rw [phase, leaf, ← f.works.factor, sub_eq_iff_eq_add, f.time, B.polar_time]

lemma phase_eq : h.phase B x = h.leaf B x 0 := /-impl-/
  (hh.phase_germ B hx hp).self_of_nhds

lemma leaf_reg : CAt ⊤ (h.leaf B) x := /-impl-/
  ((B.polar_reg hp).thenPost (hh.back_polar B hx hp).works.smooth).snd

lemma phase_reg : CAt ⊤ (h.phase B) x := /-impl-/
  (c_head (hh.leaf_reg B hx hp)).congr (hh.phase_germ B hx hp)

lemma label : Label (h.leaf B x) := /-impl-/
  (hh.back_polar B hx hp).works.label

lemma sgn : 0 < B.sgn * (x 0 - h.leaf B x 0) := /-impl-/ by
  rw [← hh.phase_eq B hx hp]
  exact (half_pos hp).trans_le (hh.phase_bound B hx).1

lemma leaf_dist : |x 0 - h.leaf B x 0| ≤ 2 * radius x := /-impl-/ by
  rw [← hh.phase_eq B hx hp]
  exact hh.dist_wide B (wider hx)

lemma clock_lt : |h.leaf B x 0 - t| < R := /-impl-/ by
  apply (abs_sub_le _ (x 0) _).trans_lt
  rw [abs_sub_comm _ (x 0)]
  linarith only [hh.leaf_dist B hx hp, show |x 0 - t| + 4 * radius x ≤ R from hx, hp]

lemma clock : |h.leaf B x 0 - t| ≤ R := /-impl-/
  (hh.clock_lt B hx hp).le

lemma clear : a.Clear G (h.leaf B x) (x 0) := /-impl-/
  hh.clear_short (hh.label B hx hp) (hh.clock B hx hp) (diamond_time hx)

lemma fire_leaf : a.fire G (h.leaf B x) (x 0) = a.lab x := /-impl-/ by
  have f := hh.front_short (hh.label B hx hp) (hh.clock B hx hp) (diamond_time hx)
  have g := hh.back_polar B hx hp
  have e : h.front (x 0 - h.leaf B x 0, h.leaf B x) = B.polar x := by
    convert g.works.inverse using 2
    exact Prod.ext (by rw [leaf, sub_eq_iff_eq_add', g.time, B.polar_time]) rfl
  simpa [e, B.blow_polar] using f.blow.symm

lemma decodes : a.Decodes G (h.read a B) (h.leaf B x) (x 0) := /-impl-/
  hh.decodes_fire (hh.label B hx hp) (hh.clock B hx hp) (diamond_time hx) B (hh.sgn B hx hp)

variable (hu : u ∈ uIcc (h.leaf B x 0) (x 0))
include hu

lemma between : |u - t| ≤ R := /-impl-/ by
  rw [← Real.dist_eq]
  exact (convex_closedBall t R).segment_subset (hh.clock B hx hp) (diamond_time hx)
    (by rwa [segment_eq_uIcc])

private lemma orient :
    0 ≤ B.sgn * (u - h.leaf B x 0) ∧ 0 ≤ B.sgn * (x 0 - u) := /-impl-/ by
  have s := hh.sgn B hx hp
  rcases mem_uIcc.mp hu with ⟨p, q⟩ | ⟨p, q⟩
  · have b := (pos_of_mul_pos_left s (sub_nonneg.mpr (p.trans q))).le
    exact ⟨mul_nonneg b (sub_nonneg.mpr p), mul_nonneg b (sub_nonneg.mpr q)⟩
  · have b := (neg_of_mul_pos_left s (sub_nonpos.mpr (p.trans q))).le
    exact ⟨mul_nonneg_of_nonpos_of_nonpos b (sub_nonpos.mpr q),
      mul_nonneg_of_nonpos_of_nonpos b (sub_nonpos.mpr p)⟩

/-- Along the ray back toward its vertex. -/
lemma height :
    |u - t| + 4 * radius (a.localize (a.fire G (h.leaf B x) u)) ≤
      |x 0 - t| + 4 * radius x - |x 0 - u| := /-impl-/ by
  let y := h.leaf B x
  let f d := (h.front (d, y)).1
  let s v := f (v - y 0)
  have hy := hh.label B hx hp
  have ty := hh.clock B hx hp
  have F {v} (hv : v ∈ uIcc (y 0) (x 0)) :=
    hh.front_short hy ty (hh.between B hx hp hv)
  have signed {v} (hv : v ∈ uIcc (y 0) (x 0)) :
      B.sgn * s v = radius (a.localize (a.fire G y v)) := by
    rw [hh.radius_front hy ty (hh.between B hx hp hv)]
    apply Eq.symm
    apply B.abs_of_sgn_nonneg
    rw [(F hv).works.factor, ← mul_assoc]
    exact mul_nonneg (hh.orient B hx hp hv).1 (F hv).works.pos.le
  let c v := deriv f (v - y 0)
  have ds v (hv : v ∈ uIcc u (x 0)) : HasDerivAt s (c v) v :=
    have pos : 0 < c v := (half_pos one_pos).trans_le (F (uIcc_subset_uIcc_right hu hv)).der.1
    (differentiableAt_of_deriv_ne_zero pos.ne').hasDerivAt.comp_sub_const v (y 0)
  obtain ⟨z, hz, eq⟩ := mvt_uIcc ds
  have e : |x 0 - u|/2 ≤ B.sgn * (s (x 0) - s u) := by
    rw [eq, mul_left_comm, ← B.abs_of_sgn_nonneg (hh.orient B hx hp hu).2,
      div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right (F (uIcc_subset_uIcc_right hu hz)).der.1 (abs_nonneg _)
  rw [mul_sub, signed right_mem_uIcc, signed hu, hh.fire_leaf B hx hp,
    (hh.axis_diamond hx).localize_lab] at e
  linarith only [e, abs_sub_le u (x 0) t, abs_sub_comm u (x 0)]

lemma stay : a.localize (a.fire G (h.leaf B x) u) ∈ diamond t R := /-impl-/ by
  unfold diamond
  rw [mem_ofPred, Axis.localize_time, Axis.fire_time]
  exact (hh.height B hx hp hu).trans ((sub_le_self _ (abs_nonneg _)).trans hx)

lemma along (hne : u ≠ h.leaf B x 0) :
    let y := a.localize (a.fire G (h.leaf B x) u)
    0 < radius y ∧ h.leaf B y = h.leaf B x := /-impl-/ by
  have hl := hh.label B hx hp
  have c := hh.clock B hx hp
  have d := hh.between B hx hp hu
  exact ⟨(half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))).trans_le (hh.radius_fire hl c d).1,
    hh.leaf_fire hl c d B (by
      rw [← B.abs_of_sgn_nonneg (hh.orient B hx hp hu).1]
      exact abs_pos.mpr (sub_ne_zero.mpr hne))⟩

end

/-- In particular, through the axis. -/
lemma phase_continuous (hr : 0 < R) : ContinuousAt (h.phase B) x := /-impl-/ by
  rcases (radius_nonneg x).eq_or_lt with he | hp
  · have e : h.phase B x = x 0 := by simp [phase, Branch.polar, ← he]
    rw [ContinuousAt, e]
    have hv : Tendsto (fun y => y 0 - h.phase B y) (𝓝 x) (𝓝 0) := by
      apply squeeze_zero_norm' ((wider_near hx hr).mono (fun y hy => hh.dist_wide B hy))
      simpa [← he] using (radius_continuous.continuousAt (x := x)).tendsto.const_mul 2
    simpa using ((continuous_apply 0).continuousAt (x := x)).tendsto.sub hv
  · exact (hh.phase_reg B hx hp).continuousAt

end

lemma metric (hx : x ∈ diamond t R) :
    ∀ᶠ y in 𝓝 (a.lab x), TemporalAt ⊤ G y := /-impl-/ by
  by_cases hp : X.tail x = 0
  · have e : a.lab x = a.pos (x 0) := by simp [Axis.lab, hp, Axis.pos]
    rw [e]
    exact (hh.axis_diamond hx).metric
  · have hr := radius_pos.mpr hp
    rw [← hh.fire_leaf .incoming hx hr]
    exact (hh.clear .incoming hx hr).metric

end Good
end Veil.Heart

-- begin internal

end
/-! ## Building the heart -/

namespace HeartWork

section
variable (G a)
def utc (z : Polar) := z.2 0 + z.1

def chord (z : Polar) := X.tail (a.localize (a.fire G (reel z.2) (utc z)))

/-- Spatial chord divided by flight duration (in axis frame). -/
def speed (z : Polar) := slopeAt (chord G a) (0, z.2) (1, 0) z.1

def k (z : Polar) := len (speed G a z)

/-- Polar ray map `front`, through zero, carrying spare amplitude. -/
def f (z : Polar) : Polar :=
  (z.1 * k G a z, X.cons (utc z) (radius z.2 • ang (speed G a z)))

/-- Inverts near every regular fixed point. -/
def j : Polar → Polar := nearFixInv (f G a)

def heart : Heart := ⟨f G a, k G a, j G a, fun z => (k G a (j G a z))⁻¹⟩

def radial (z : Polar) := fderiv ℝ (fun y => (f G a y).1) z (1, 0)

structure Short (z : Polar) : Prop where
  start : a.GoodAt G (z.2 0)
  finish : a.GoodAt G (utc z)
  pos : 0 < radius z.2
  clear : a.Clear G (reel z.2) (utc z)

/-- Near zero flight duration; suffices for inversion and decoding. -/
structure Fine (z : Polar) : Prop extends Short G a z where
  rate : k G a z ∈ Icc (1/2) 2
  der : radial G a z ∈ Icc (1/2) 2
  inj : Function.Injective (fderiv ℝ (f G a) z)
  value : j G a (f G a z) = z
end

lemma utc_reg (z : Polar) : CAt ⊤ utc z :=
  (c_head contDiffAt_snd).add contDiffAt_fst

lemma step (z : Polar) : (0, z.2) + z.1 • (1, 0) = z := by simp

variable {z : Polar}
lemma pairReg (hz : 0 < radius z.2) : CAt ⊤ (fun y => (reel y.2, utc y)) z :=
  ((reel_reg hz).comp (f := Prod.snd) z contDiffAt_snd).prodMk (utc_reg _)

lemma base (ha : a.GoodAt G (x 0)) (hx : 0 < radius x) : Short G a (0, x) := by
  have h : a.GoodAt G (reel x 0) := ha
  exact ⟨ha, by simpa [utc], hx, by rw [utc, add_zero]; exact h.clear (label_reel hx)⟩

namespace Short
variable (h : Short G a z)
include h

lemma at_reel : a.GoodAt G (reel z.2 0) := h.start

lemma at_fire : a.GoodAt G ((a.fire G (reel z.2) (utc z)) 0) := h.finish

lemma near : ∀ᶠ y in 𝓝 z, Short G a y := by
  have c : CAt ⊤ (fun y => y.2 0) z := c_head contDiffAt_snd
  filter_upwards [c.continuousAt.eventually h.start.near,
    (utc_reg z).continuousAt.eventually h.finish.near,
    (radius_continuous.comp continuous_snd).continuousAt.eventually (lt_mem_nhds h.pos),
    (pairReg h.pos).continuousAt.eventually (h.clear.near h.at_reel)] with y h₁ h₂ h₃ h₄
  exact ⟨h₁, h₂, h₃, h₄⟩

lemma chord_reg : CAt ⊤ (chord G a) z :=
  c_tail (((pairReg h.pos).thenPost (h.clear.fire_reg h.at_reel)).thenPost h.at_fire.localize_reg)

lemma speed_reg : CAt ⊤ (speed G a) z := by
  refine contDiffAt_slopeAt (contDiffAt_const.prodMk contDiffAt_snd)
    contDiffAt_const contDiffAt_fst ?_ ?_
  · simpa using (base h.start h.pos).chord_reg
  · rw [step]; simpa using h.chord_reg

lemma k_reg (hk : 0 < k G a z) : CAt ⊤ (k G a) z :=
  h.speed_reg.thenPost (contDiffAt_len (len_pos.mp hk))

lemma f_reg (hk : 0 < k G a z) : CAt ⊤ (f G a) z :=
  (contDiffAt_fst.mul (h.k_reg hk)).prodMk (c_cons (utc_reg _)
    (((radius_reg h.pos).comp (f := Prod.snd) z contDiffAt_snd).smul
      (h.speed_reg.thenPost (contDiffAt_ang (len_pos.mp hk)))))

lemma speed_zero (hz : z.1 = 0) : speed G a z = X.tail (reel z.2) := by
  rw [speed, hz, slopeAt_zero, show (0, z.2) = z by rw [← hz]]
  let x := reel z.2
  have l : Label x := label_reel h.pos
  have b : a.GoodAt G (x 0) := h.start
  have i := Moves.id (0 : ℝ) 1
  have m := ((i.pair (Moves.const 0 1 z.2)).change (show (0, z.2) = z by rw [← hz]) rfl).trans
    (Moves.of_diff (h.chord_reg.diff le_top))
  have d := Sky.tangent (b.at_pos.of_le le_top) l
  have u := (((Moves.const 0 1 (x 0)).add i).change (add_zero _) (zero_add 1)).deriv d
  have e := b.fire_self l
  have r : CAt ⊤ a.localize (a.pos (x 0)) := Axis.GoodAt.localize_reg b
  have w := ((u.change e (one_smul _ _)).trans (Moves.of_diff (r.diff le_top))).tail
  refine (m.eq w (Eventually.of_forall fun _ => rfl)).trans ?_
  rw [← jac_mv, b.jac_localize, Mat.skyVec,
    Mat.inv_mv_mv b.at_pos.temporal.skyFrame_det.ne', X.tail_cons]

section
variable (hz : z.1 = 0)
include hz

lemma one : k G a z = 1 := by rw [k, h.speed_zero hz]; exact (label_reel h.pos).radius_eq

lemma fixed : f G a z = z := by
  simpa [f, hz, utc, h.speed_zero hz, reel, radius, len_smul_ang] using
    (show (0, z.2) = z by rw [← hz])

lemma kp : 0 < k G a z := (h.one hz).symm ▸ zero_lt_one

lemma reg : CAt ⊤ (f G a) z := h.f_reg (h.kp hz)

lemma first (v : Polar) : Moves (fun y => (f G a y).1) z v (f G a z).1 v.1 := by
  exact ((Moves.id z v).fst.mul (Moves.of_diff ((h.k_reg (h.kp hz)).diff le_top))).change
    rfl (by rw [hz, zero_mul, h.one hz, mul_one, zero_add])

-- Triangular: preserves the radial coordinate to first order;
-- fixes the whole face, even with spare norms.

lemma inj : Function.Injective (fderiv ℝ (f G a) z) := by
  refine (injective_iff_map_eq_zero _).mpr fun v e => ?_
  have m := (Moves.of_diff ((h.reg hz).diff le_top)).change rfl e
  have hv : v.1 = 0 := (h.first hz v).eq m.fst .rfl
  have i := ((Moves.const z v (0 : ℝ)).pair (Moves.id z v).snd).change
    (show (0, z.2) = z by rw [← hz]) (show (0, v.2) = v by rw [← hv])
  symm
  apply (i.trans m).eq i
  have t := i.diff.continuousAt.tendsto
  rw [i.value] at t
  exact (t.eventually h.near).mono fun y hy => hy.fixed rfl

lemma fine : ∀ᶠ y in 𝓝 z, Fine G a y := by
  have hf : CAt ⊤ (fun y => (f G a y).1) z := (h.reg hz).fst
  have hr : CAt ⊤ (radial G a) z := (hf.fderiv_c le_top).clm_apply contDiffAt_const
  have b {g : Polar → ℝ} (hg : CAt ⊤ g z) (he : g z = 1) :
      ∀ᶠ y in 𝓝 z, g y ∈ Icc (1/2) 2 :=
    hg.continuousAt (Icc_mem_nhds (by rw [he]; norm_num) (by rw [he]; norm_num))
  have inv := (h.reg hz).nearFixInv le_top (h.inj hz) (h.fixed hz)
  filter_upwards [h.near, b (h.k_reg (h.kp hz)) (h.one hz), b hr (h.first hz (1, 0)).velocity,
    ((h.reg hz).inverse_facts le_top (h.inj hz)).2.2.2, inv.2.1]
    with y hy hk hd hi hv using ⟨hy, hk, hd, hi, hv⟩

end

lemma atLabel (l : Label z.2) : a.Clear G z.2 (utc z) := by
  simpa only [l.reel_eq] using h.clear

lemma chord_eq : z.1 • speed G a z = chord G a z := by
  rw [speed, smul_slopeAt, step, sub_eq_self]
  have e := h.at_reel.fire_self (label_reel h.pos)
  change a.fire G _ (z.2 0) = _ at e
  simp [chord, utc, e, Axis.localize_pos]

lemma blow_eq (l : Label z.2) : blow (f G a z) = a.localize (a.fire G z.2 (utc z)) := by
  refine X.ext_tail rfl ?_
  simp only [blow, f, k, X.tail_cons, l.radius_eq, one_smul]
  rw [← smul_smul, len_smul_ang, h.chord_eq, chord, l.reel_eq]

end Short

namespace Fine
variable (h : Fine G a z)
include h

lemma positive : 0 < k G a z := lt_of_lt_of_le (by norm_num) h.rate.1

lemma smooth : CAt ⊤ (f G a) z := h.f_reg h.positive

lemma label : Label (f G a z).2 ↔ Label z.2 := by
  simp [Label, mem_shell, f, len_smul, abs_of_pos h.pos, len_ang (len_pos.mp h.positive)]
  rfl

lemma sign {B : Branch} (hb : 0 < B.sgn * z.1) : 0 < B.sgn * (f G a z).1 := by
  change 0 < _ * (_ * _)
  rw [← mul_assoc]; exact mul_pos hb h.positive

lemma polar {B : Branch} (l : Label z.2) (hb : 0 < B.sgn * z.1) :
    B.polar (a.localize (a.fire G z.2 (utc z))) = f G a z := by
  rw [← h.blow_eq l]
  exact B.polar_blow (h.label.mpr l) (h.sign hb)

lemma deriv_eq : deriv (fun s => (f G a (s, z.2)).1) z.1 = radial G a z :=
  let d : CAt ⊤ (fun y => (f G a y).1) z := h.smooth.fst
  (((Moves.id z.1 1).pair (Moves.const _ _ z.2)).trans
    (Moves.of_diff (d.diff le_top))).to_deriv.deriv

end Fine

section
variable (n : ∀ᶠ y in 𝓝 z, Fine G a y)
include n

lemma inverse : CAt ⊤ (j G a) (f G a z) :=
  have h := n.self_of_nhds
  (h.smooth.inverse_facts le_top h.inj).2.1 _ (n.mono fun _ hy => hy.value)

lemma decoder (l : Label z.2) (B : Branch) (hb : 0 < B.sgn * z.1) :
    a.Decodes G ((heart G a).read a B) z.2 (utc z) := by
  have h := n.self_of_nhds
  refine (h.atLabel l).decodes h.start l ?_ ?_
  · let d (p : Pt × ℝ) := (p.2 - p.1 0, p.1)
    have dt : Tendsto d (𝓝 (z.2, utc z)) (𝓝 z) := by
      have c : Continuous d := by unfold d; fun_prop
      simpa [d, utc] using (c.tendsto (z.2, utc z))
    have s : ∀ᶠ y in 𝓝 z, 0 < B.sgn * y.1 :=
      (continuousAt_const.mul continuousAt_fst).eventually (lt_mem_nhds hb)
    filter_upwards [dt.eventually n, dt.eventually s] with p hp hs l
    have e := hp.polar l hs
    rw [show utc (d p) = p.2 by simp [d, utc]] at e
    exact congrArg Prod.snd ((congrArg (j G a) e).trans hp.value)
  · let p := a.fire G z.2 (utc z)
    have ha : a.GoodAt G (p 0) := h.finish
    have hr : 0 < radius (a.localize p) := by
      rw [← h.blow_eq l, radius_blow (h.label.mpr l)]
      exact abs_pos.mpr (right_ne_zero_of_mul (h.sign hb).ne')
    have hj : CAt ⊤ (j G a) (B.polar (a.localize p)) := by rw [h.polar l hb]; exact inverse n
    exact CAt.diff (((ha.localize_reg.thenPost (B.polar_reg hr)).thenPost hj).snd) le_top

lemma front (l : Label z.2) : (heart G a).FrontGood a G z := by
  have h := n.self_of_nhds
  refine ⟨⟨h.smooth, h.k_reg h.positive, h.one, h.fixed, rfl, h.rate, h.label.mpr l, h.value⟩,
    rfl, ?_, ?_, h.atLabel l, decoder n l⟩
  · change a.lab (blow (f G a z)) = a.fire G z.2 (utc z)
    rw [h.blow_eq l]
    exact Axis.GoodAt.lab_localize (G := G) h.finish
  · exact h.deriv_eq.symm ▸ h.der

lemma back (l : Label (f G a z).2) : (heart G a).BackGood (f G a z) := by
  have h := n.self_of_nhds
  have v := h.value
  have e (hz : (f G a z).1 = 0) := (mul_eq_zero.mp hz).resolve_right h.positive.ne'
  unfold heart
  refine ⟨?_, by dsimp only; rw [v]; rfl⟩
  dsimp only
  refine ⟨inverse n, ?_, fun hz => by rw [v, h.one (e hz), inv_one],
    fun hz => v.trans (h.fixed (e hz)).symm,
    ?_, ?_, v.symm ▸ h.label.mp l, congrArg (f G a) h.value⟩
  · have gp : CAt ⊤ (k G a) (j G a (f G a z)) := by rw [v]; exact h.k_reg h.positive
    exact ((inverse n).thenPost gp).inv (by rw [v]; exact h.positive.ne')
  · rw [v]
    exact (mul_inv_cancel_right₀ h.positive.ne' _).symm
  · rw [v]
    have p := h.positive
    exact ⟨by simpa using one_div_le_one_div_of_le p h.rate.2,
      by simpa using one_div_le_one_div_of_le (by norm_num) h.rate.1⟩

end

def State (G : Pt → Mat 4) (a : Axis) (h : Heart) (y : Polar) :=
  a.GoodAt G (y.2 0) ∧ h.FrontGood a G y ∧ h.BackGood y ∧
  len (X.tail y.2 - X.tail (h.back y).2) < 1/8

lemma state (hs : Short G a z) (hz : z.1 = 0) :
    ∀ᶠ y in 𝓝 z, Label y.2 → State G a (heart G a) y := by
  have map := ((hs.reg hz).inverse_facts le_top (hs.inj hz)).1
  rw [hs.fixed hz] at map
  have g := (hs.fine hz).eventually_nhds
  have h : Tendsto (f G a) (𝓝 z) (𝓝 z) := map.le
  have close : ∀ᶠ y in 𝓝 z, len (X.tail (f G a y).2 - X.tail y.2) < 1/8 := by
    have θ := (X.continuous_tail.comp continuous_snd).tendsto z
    exact ((continuous_len.tendsto _).comp ((θ.comp h).sub θ)).eventually (gt_mem_nhds (by simp))
  -- Write test point as image of a nearby `y`; both fine.
  rw [← map, eventually_map]
  filter_upwards [g, h.eventually g, close] with y n m d l
  have i := n.self_of_nhds
  have k := m.self_of_nhds
  exact ⟨k.start, front m l, back n l, by simpa only [heart, i.value]⟩

def rim (t : ℝ) (d : X 3) : Polar := (0, X.cons t d)

lemma build (ha : a.GoodAt G t) : ∃ h, ∃ R > 0, ∀ y ∈ Heart.patch t R, State G a h y := by
  let K := rim t '' shell 3
  have hk : IsCompact K := (isCompact_shell 3).image
    (continuous_const.prodMk (X.continuous_cons.comp (continuous_const.prodMk continuous_id)))
  let h := heart G a
  have hK : K ⊆ interior {y | Label y.2 → State G a h y} := by
    rintro _ ⟨d, hd, rfl⟩
    refine mem_interior_iff_mem_nhds.mpr (state (base ?_ ?_) rfl)
    · exact ha
    · exact Label.radius_pos' (by simp [Label, hd])
  obtain ⟨R, hR, hsub⟩ := hk.exists_cthickening_subset_open isOpen_interior hK
  refine ⟨h, R, hR, fun y hy => interior_subset (hsub ?_) hy.1⟩
  refine Metric.mem_cthickening_of_dist_le _ _ _ _ ⟨_, hy.1, rfl⟩ ?_
  simp [rim, Prod.dist_eq, dist_pt, hy.2.1, hy.2.2]

end HeartWork
public section

-- end internal

/-- Heart existence: local polar geometry including both branches through
the vertices. Further guaranteed small deflection on the inverse patch. -/
lemma Axis.GoodAt.heart (ha : a.GoodAt G t) :
    ∃ R > 0, ∃ h : Heart, h.Good a G t R ∧
      ∀ z ∈ Heart.patch t R, len (X.tail z.2 - X.tail (h.back z).2) < 1/8 := /-impl-/ by
  obtain ⟨h, R, hR, H⟩ := HeartWork.build ha
  have l : 4 * (R/8) ≤ R := by linarith
  refine ⟨R/8, by positivity, h, ⟨?_, fun z hz => (H z (Heart.patch_mono l hz)).2.1,
    fun z hz => (H z (Heart.patch_mono l hz)).2.2.1⟩,
    fun z hz => (H z (Heart.patch_mono (by linarith) hz)).2.2.2⟩
  intro u hu
  obtain ⟨d, hd⟩ := nonempty_shell (by decide : 0 < 3)
  exact (H (0, X.cons u d) ⟨by simpa [Label], hu.trans (by linarith), by simpa using hR.le⟩).1

/-! ## Using a beam -/

namespace Veil.Beam
variable {b : Beam} {D : Set Pt}

lemma tube_mono (h : v ≤ w) : b.tube G v ⊆ b.tube G w := /-impl-/
  fun _ ⟨t, x, l, e⟩ => ⟨t, x, labels_mono h l, e⟩

lemma punct_mono (h : v ≤ w) : b.punct G v ⊆ b.punct G w := /-impl-/
  fun _ ⟨t, x, l, e⟩ => ⟨t, x, labels_mono h l, e⟩

lemma punct_tube : b.punct G w ⊆ b.tube G w := /-impl-/
  fun _ ⟨t, x, l, e, _⟩ => ⟨t, x, l, e⟩

lemma fire_mem (hx : x ∈ Labels b.o w) (ht : t ≤ b.hi) :
    b.a.fire G x t ∈ b.tube G w := /-impl-/ ⟨ht, x, hx, rfl⟩

lemma fire_punct (hx : x ∈ Labels b.o w) (ht : t ≤ b.hi) (hne : t ≠ x 0) :
    b.a.fire G x t ∈ b.punct G w := /-impl-/ ⟨ht, x, hx, rfl, hne⟩

namespace Good
variable (h : b.Good G D w)
include h

lemma mono (hv : v ≤ w) : b.Good G D v := /-impl-/
  ⟨h.center, fun t ht => h.axis t (ht.trans hv), (add_le_add le_rfl hv).trans_lt h.gap,
    fun x hx => h.clear x (labels_mono hv hx),
    fun x hx => h.stay x (labels_mono hv hx),
    fun t ht => h.vertex t (ht.trans hv),
    fun x hx => h.exit x (labels_mono hv hx),
    fun x hx => h.decodes x (labels_mono hv hx),
    fun t ht hp => h.noVertex t (ht.trans hv) (punct_mono hv hp)⟩

section

variable (hx : x ∈ Labels b.o w)
include hx

lemma launch : b.a.GoodAt G (x 0) := /-impl-/ h.axis _ (labels_time hx)

lemma lt_hi : x 0 < b.hi := /-impl-/ by
  linarith [h.gap, (abs_le.mp (labels_time hx)).2]

lemma before (ht : t ≤ x 0) : b.a.fire G x t ∈ D := /-impl-/
  h.stay x hx _ (h.lt_hi hx).le (by
    rw [(h.launch hx).fire_self hx.1]; exact h.vertex _ (labels_time hx)) t ht

lemma along (ht : t ≤ b.hi) (hd : b.a.fire G x t ∈ D)
    (hu : u ∈ uIcc (x 0) t) : b.a.fire G x u ∈ D := /-impl-/ by
  rcases mem_uIcc.mp hu with p | p
  · exact h.stay x hx _ ht hd u p.2
  · exact h.before hx p.2

lemma dec_fire (ht : t ≤ b.hi) (hne : t ≠ x 0) :
    b.dec (b.a.fire G x t) = x := /-impl-/
  (h.decodes x hx _ ht hne).read hx.1

lemma jac_fire (ht : t ≤ b.hi) (hne : t ≠ x 0) :
    jac b.dec (b.a.fire G x t) 0 = b.a.q G x t := /-impl-/
  (h.decodes x hx _ ht hne).jac

end

lemma pos_mem (ht : |t - b.o 0| ≤ w) : b.a.pos t ∈ b.tube G w := /-impl-/ by
  obtain ⟨x, hx, rfl⟩ := labels_times h.center ht
  rw [← (h.launch hx).fire_self hx.1]
  exact fire_mem hx (h.lt_hi hx).le

lemma tube_compact (t : ℝ) : IsCompact {p ∈ b.tube G w | t ≤ p 0} := /-impl-/ by
  let K := Labels b.o w ×ˢ Icc t b.hi
  have hf : ContinuousOn (fun z => b.a.fire G z.1 z.2) K := fun z hz =>
    ((h.clear _ hz.1 _ hz.2.2).fire_reg (h.launch hz.1)).continuousAt.continuousWithinAt
  convert ((labels_compact _ _).prod isCompact_Icc).image_of_continuousOn hf using 1
  symm
  ext p
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨fire_mem hz.1 hz.2.2, hz.2.1⟩
  · rintro ⟨⟨ht, x, hx, e⟩, hl⟩; exact ⟨(x, p 0), ⟨hx, hl, ht⟩, e⟩

lemma tube_closed : IsClosed (b.tube G w) := /-impl-/ by
  refine isClosed_iff_frequently.mpr fun p hp => ?_
  obtain ⟨t, ht⟩ := exists_lt (p 0)
  have e := hp.and_eventually ((continuous_apply 0).continuousAt.eventually (le_mem_nhds ht))
  exact (isClosed_iff_frequently.mp (h.tube_compact t).isClosed p e).1

lemma metric (hp : p ∈ b.tube G w) :
    ∀ᶠ y in 𝓝 p, TemporalAt ⊤ G y := /-impl-/ by
  obtain ⟨t, x, hx, e⟩ := hp
  rw [← e]; exact (h.clear _ hx _ t).metric

lemma punct_or (hp : p ∈ b.tube G w) : p ∈ b.punct G w ∨
    (|p 0 - b.o 0| ≤ w ∧ b.a.pos (p 0) = p) := /-impl-/ by
  obtain ⟨t, x, hx, e⟩ := hp
  by_cases ht : p 0 = x 0
  · rw [ht, (h.launch hx).fire_self hx.1] at e
    right; rw [ht]; exact ⟨labels_time hx, e⟩
  · exact .inl ⟨t, x, hx, e, ht⟩

lemma time_lt (hp : p ∈ b.tube G w) (hd : p ∈ closure D) : p 0 < b.hi := /-impl-/ by
  obtain ⟨t, x, hx, e⟩ := hp
  refine t.lt_of_ne fun ht => h.exit _ hx ?_
  rwa [← ht, e]

lemma punct_interior (hv : v < w) (hp : p ∈ b.punct G v) (ht : p 0 < b.hi) :
    p ∈ interior (b.punct G w) := /-impl-/ by
  obtain ⟨_, x, hx, e, n⟩ := hp
  have d := h.decodes x (labels_mono hv.le hx) _ ht.le n
  have c := d.tendsto hx.1
  have back := d.back
  rw [e] at back c
  have N : ∀ᶠ z : Pt × ℝ in 𝓝 (x, p 0), z.2 ≠ z.1 0 :=
    (isOpen_ne_fun continuous_snd ((continuous_apply 0).comp continuous_fst)).mem_nhds n
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [back, c.fst_nhds.eventually (labels_near hv hx),
    c.snd_nhds.eventually (ge_mem_nhds ht), c.eventually N]
    with y hy hl ht hn using ⟨ht, _, hl hy.1, hy.2, hn⟩

section
variable (hp : p ∈ b.punct G w)
include hp

private lemma data : b.dec p ∈ Labels b.o w ∧ b.a.fire G (b.dec p) (p 0) = p ∧
    p 0 ≠ b.dec p 0 := /-impl-/ by
  obtain ⟨t, x, l, e, n⟩ := hp
  have v := h.dec_fire l t n
  rw [e] at v
  rw [v]
  exact ⟨l, e, n⟩

lemma mem : b.dec p ∈ Labels b.o w := /-impl-/ (h.data hp).1

lemma fire_dec : b.a.fire G (b.dec p) (p 0) = p := /-impl-/ (h.data hp).2.1

lemma ne : p 0 ≠ b.phase p := /-impl-/ (h.data hp).2.2

lemma decoder : b.a.Decodes G b.dec (b.dec p) (p 0) := /-impl-/
  h.decodes _ (h.mem hp) _ hp.1 (h.ne hp)

lemma dec_reg : CAt ⊤ b.dec p := /-impl-/ by
  rw [← h.fire_dec hp]; exact (h.decoder hp).smooth

lemma phase_reg : CAt ⊤ b.phase p := /-impl-/ c_head (h.dec_reg hp)

lemma jac_dec : jac b.dec p 0 = b.a.q G (b.dec p) (p 0) := /-impl-/ by
  have e := (h.decoder hp).jac
  rwa [h.fire_dec hp] at e

omit h hp in
lemma grad_phase (c : DifferentiableAt ℝ b.dec p) :
    (fun i => pd i b.phase p) = jac b.dec p 0 := /-impl-/
  funext fun _ => ((Moves.of_diff c).apply 0).velocity

lemma eikonal :
    ∀ᶠ y in 𝓝 p,
      let q := fun i => pd i b.phase y
      CAt ⊤ b.phase y ∧ (G y).inv.bil q q = 0 ∧ (G y).inv.mv q 0 < 0 := /-impl-/ by
  have e := (h.decoder hp).eikonal (h.mem hp).1 (h.launch (h.mem hp)) (h.clear _ (h.mem hp) _ hp.1)
  rw [h.fire_dec hp] at e
  filter_upwards [e] with y hy
  rw [grad_phase (hy.1.diff le_top)]
  exact ⟨c_head hy.1, hy.2⟩

lemma punct_iff (hv : v ≤ w) : p ∈ b.punct G v ↔ b.dec p ∈ Labels b.o v := /-impl-/
  ⟨fun e => (h.mono hv).mem e, fun e => ⟨hp.1, _, e, h.fire_dec hp, h.ne hp⟩⟩

lemma tube_iff (hv : v ≤ w) : p ∈ b.tube G v ↔ b.dec p ∈ Labels b.o v := /-impl-/ by
  rw [← h.punct_iff hp hv]
  refine ⟨fun e => ?_, fun e => punct_tube e⟩
  refine ((h.mono hv).punct_or e).resolve_right ?_
  rintro ⟨ht, he⟩
  exact h.noVertex _ (ht.trans hv) (by rwa [he])

end

end Good
end Veil.Beam
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
