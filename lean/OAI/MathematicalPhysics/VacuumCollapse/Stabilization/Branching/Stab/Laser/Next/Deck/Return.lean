module

import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Ha.Rings
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDEPrincipalCalc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManODEPath
import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.StabRegAPI
public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck.Transport
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck

open scoped Names

open_stabilization_methods

/-!
# Ray transport for exterior continuation

Optical backward ray flow and pure retarded solver. This implements
the geometric-optics transport solve on a raw deck, used in WKB
continuation (Hn), both west and east.

We may transport directly with data defined only on the open active
region, even only finitely differentiable, not necessarily periodic in
time. We use an ODE on the background geometry. The backward ray vector
field is normalized by age increase and smoothly stopped inside the shadow,
where we require sources to vanish. We lift the flow for parallel transport.

The solver `Deck.pass` works on an open lane; cutoffs and estimates later.
-/

set_option autoImplicit false
set_option genInjectivity false
set_option genSizeOf false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Stab SmoothBranching.Stab.Laser
  SmoothBranching.Stab.Laser.Next

open Branching.Ha SmoothBranching.Ha Branching.WJ SmoothBranching.WJ Branching.EAlg SmoothBranching.EAlg Branching.Ground SmoothBranching.Ground SmoothBranching.Ultra Set
open scoped Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed

sb_fix_matrix

open Filter

variable {d : Deck} {q b : ℕ}

open scoped ContDiff

/-! ## Backwards ray field

The transport operator in this file has vector part `vec`, not twice
that. We flow backwards, normalizing for age to go at rate minus one
where it matters, with a cutoff to stay inside the layer at the back.
-/

variable (d) in
abbrev ray := d.beam.vec d.baseA

section

variable (d)

def speed (x : Sp) := d.ray x 0
def throttle (x : Sp) := Real.smoothTransition (d.h x + 1)

def load (x : Sp) := d.throttle x / d.speed x

def backward (x : Sp) := -(d.load x) • d.ray x

def tube := {x | x ∈ closure d.active ∧ d.beam.ρ x ≤ 7}

def lane := {x | x ∈ d.active ∧ d.beam.ρ x < 7}

theorem lane_tube : d.lane ⊆ d.tube :=
  fun _ h => ⟨subset_closure h.1, h.2.le⟩

def hold (c : ℝ) := {x ∈ d.tube | d.beam.age x ≤ c}
end

namespace Firm
open SmoothBranching.Extensions

variable (hd : d.Firm q b)
include hd

theorem ray_periodic : Function.Periodic d.ray d.jump := fun x => by
  have h : grad d.beam.φ (x + d.jump) = grad d.beam.φ x := by
    funext i
    rw [grad, grad, pd, ← fderiv_comp_add_right, funext hd.road.collar.per_φ]; rfl
  unfold ray Beam.vec
  rw [h, baseA, Function.comp_apply, jump_periodic hd.base_per]
  rfl

theorem load_periodic : Function.Periodic d.load d.jump := fun x => by
  unfold load throttle speed
  rw [hd.echo, hd.ray_periodic]

theorem backward_periodic : Function.Periodic d.backward d.jump := fun x => by
  unfold backward
  rw [hd.load_periodic, hd.ray_periodic]

def label := hd.road.data.choose
def bond := hd.road.data.choose_spec.choose

theorem paved_all {x} (hx : x ∈ closure d.active) (hl : d.beam.ρ x < 10) :
    d.beam.Paved d.baseA hd.label q (Tiny q) hd.bond x :=
  hd.road.data.choose_spec.choose_spec.2.2 _ hx hl

theorem paved {x} (hx : x ∈ d.tube) :
    d.beam.Paved d.baseA hd.label q (Tiny q) hd.bond x :=
  hd.paved_all hx.1 (hx.2.trans_lt (by norm_num))

theorem ray_cd {k : ℕ} (hk : k < q) {x} (hx : x ∈ d.tube) :
    ContDiffAt ℝ k d.ray x :=
  (Reduced.psym_cd (hd.cd_base hk x) (hd.good hx.1)).matrix_mulVec
    ((hd.paved hx).cd_φ.grad (by exact_mod_cast hk))

theorem speed_ne {x} (hx : x ∈ d.tube) : d.speed x ≠ 0 :=
  left_ne_zero_of_mul (hd.paved hx).flight.ne'

theorem load_cd {k : ℕ} (hk : k < q) {x} (hx : x ∈ d.tube) :
    ContDiffAt ℝ k d.load x := by
  refine ContDiffAt.div ?_ ?_ (hd.speed_ne hx)
  · exact Real.smoothTransition.contDiff.contDiffAt.comp x
      ((hd.cd_height.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).add contDiffAt_const)
  · exact (ContinuousLinearMap.proj (R := ℝ) 0).contDiff.comp_contDiffAt x (hd.ray_cd hk hx)

theorem backward_cd {k : ℕ} (hk : k < q) {x} (hx : x ∈ d.tube) :
    ContDiffAt ℝ k d.backward x :=
  (hd.load_cd hk hx).neg.smul (hd.ray_cd hk hx)

theorem hold_closed (c : ℝ) : IsClosed (d.hold c) := by
  simpa only [hold, tube, mem_ofPred_eq, and_assoc] using hd.road.closed 7 (by norm_num) c

theorem hold_folds (c : ℝ) : Folds (d.hold c) d.jump := by
  apply hd.folds (fun _ h => h.1.1) (hd.hold_closed c)
  intro x
  simp only [hold, tube, mem_ofPred_eq]
  rw [hd.jump_closure, hd.road.collar.per_ρ, hd.road.collar.per_age]

theorem jump_lane (x) : x + d.jump ∈ d.lane ↔ x ∈ d.lane := by
  change (_ ∈ d.active ∧ _) ↔ (_ ∈ d.active ∧ _)
  rw [hd.jump_active, hd.road.collar.per_ρ]

theorem lane_open : IsOpen d.lane := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  exact (hd.open_active.eventually_mem hx.1).and
    ((hd.paved (d.lane_tube hx)).cd_ρ.continuousAt.eventually (gt_mem_nhds hx.2))

theorem orthogonal {x} (hx : x ∈ d.tube) :
    grad d.beam.φ x ⬝ᵥ d.ray x = 0 := by
  rw [← (hd.paved hx).null]
  simp only [ray, Beam.vec, Matrix.mulVec, dotProduct, symb, boxJet, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem null_ray {x} (hx : x ∈ d.tube) : bil (met d.u x) (d.ray x) (d.ray x) = 0 := by
  let k := grad d.beam.φ x
  have h : k ⬝ᵥ d.ray x = 0 := hd.orthogonal hx
  have hm := Reduced.sliced_decode _ |>.mpr (hd.good hx.1)
  generalize he : d.ray x = v at *
  have e : v = Reduced.psym (d.u.uncurry x) *ᵥ k := he.symm
  rw [bil, dotProduct_comm]
  nth_rw 1 [e]
  unfold met
  rw [Reduced.psym_decode, Matrix.smul_mulVec, Matrix.mulVec_smul,
    mv_inv hm.det_ne, smul_dotProduct, h, smul_zero]

theorem backward_time {x} (hx : x ∈ d.tube) :
    d.backward x 0 = -d.throttle x := by
  rw [backward, load, Pi.smul_apply, ← speed, smul_eq_mul, neg_mul,
    div_mul_cancel₀ _ (hd.speed_ne hx)]

theorem backward_age {x} (hx : x ∈ d.tube) :
    fderiv ℝ d.beam.age x (d.backward x) = -d.throttle x := by
  rw [← hd.backward_time hx, backward, map_smul, ray, (hd.paved hx).lifetime]
  rfl

theorem inward {x} (hx : x ∈ d.tube) (ht : 0 < d.throttle x) {g : Scalar}
    (hp : (Cone.ofSlice (met d.u x)).temporal (grad g x)) :
    fderiv ℝ g x (d.backward x) < 0 := by
  have hs : Sliced (met d.u x) := (Reduced.sliced_decode _).mpr (hd.good hx.1)
  have hv : 0 < (d.load x • d.ray x) 0 := by
    rw [Pi.smul_apply, smul_eq_mul, load, ← speed, div_mul_cancel₀ _ (hd.speed_ne hx)]
    exact ht
  rw [backward, neg_smul, map_neg, neg_lt_zero, ← grad_dot]
  refine hp _ (hs.causal_iff.mpr ⟨?_, hv.le⟩) (fun h => ?_)
  · simp only [bil_smul_left, bil_smul_right, hd.null_ray hx, mul_zero, le_rfl]
  · rw [h] at hv
    exact lt_irrefl _ hv

end Firm

/-! ## Invariance -/

private theorem ahead {f : ℝ → ℝ} {v t} (h : HasDerivAt f v t) (hv : v < 0) :
    ∀ᶠ s in 𝓝[>] t, f s < f t := by
  filter_upwards [nhdsGT_le_nhdsNE _ (h.tendsto_slope.eventually (gt_mem_nhds hv)),
    self_mem_nhdsWithin] with s hs ht
  change slope f t s < 0 at hs
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr (show t < s from ht)), zero_mul, sub_neg] at hs
  exact hs

private theorem forbid {f : ℝ → ℝ} {s t v} (hst : s < t) (h : HasDerivAt f v t) (hv : v < 0)
    (hle : ∀ r ∈ Icc s t, f r ≤ f t) : False := by
  have hl : ∀ᶠ r in 𝓝[<] t, slope f t r < 0 :=
    nhdsLT_le_nhdsNE _ (h.tendsto_slope.eventually (gt_mem_nhds hv))
  obtain ⟨r, h', hm⟩ := (hl.and (eventually_mem_set.mpr (Icc_mem_nhdsLT hst))).exists
  rw [slope_def_field] at h'
  exact not_le.mpr h' (div_nonneg_of_nonpos
    (sub_nonpos.mpr (hle r hm)) (sub_nonpos.mpr hm.2))

private theorem increment (f : ℝ → ℝ) {s t v} (hst : s ≤ t)
    (h : ∀ r ∈ Icc s t, HasDerivAt f v r) :
    f t - f s = v * (t - s) := by
  obtain rfl|hlt := hst.eq_or_lt
  · simp
  obtain ⟨_, _, he⟩ := exists_hasDerivAt_eq_slope f (fun _ => v) hlt
    (fun _ hx => (h _ hx).continuousAt.continuousWithinAt)
    (fun _ hx => h _ (Ioo_subset_Icc_self hx))
  exact (eq_div_iff (sub_pos.mpr hlt).ne').mp he |>.symm

namespace Firm

variable (hd : d.Firm q b)
include hd

theorem one_lt : 1 < q := lt_of_lt_of_le (by decide) hd.large

theorem q_ne : (q : ℕ∞ω) ≠ 0 := by
  exact_mod_cast (zero_lt_one.trans hd.one_lt).ne'

variable {s t : ℝ} {y : ℝ → Sp}

theorem locked (hst : s ≤ t)
    (dy : ∀ r ∈ Icc s t, HasDerivAt y (d.backward (y r)) r)
    (mem : ∀ r ∈ Icc s t, y r ∈ closure d.active ∧ d.beam.ρ (y r) < 8) :
    d.beam.ρ (y t) = d.beam.ρ (y s) := by
  have e := increment (d.beam.ρ ∘ y) (v := 0) hst fun r hr => by
    obtain ⟨hm, hl⟩ := mem r hr
    have p := hd.paved_all hm (hl.trans (by norm_num))
    have h := (p.cd_ρ.differentiableAt hd.q_ne).hasFDerivAt.comp_hasDerivAt r (dy r hr)
    rw [backward, map_smul, ray, p.lock, smul_zero] at h
    exact h
  rw [zero_mul] at e
  exact sub_eq_zero.mp e

theorem high_of_throttle {x} (ha : 0 < d.throttle x) : -d.depth < d.h x := by
  by_contra! he
  exact ha.ne' (Real.smoothTransition.zero_of_nonpos (by linarith [hd.deep]))

theorem coast {t} (dy : HasDerivAt y (d.backward (y t)) t) (ht : y t ∈ d.tube)
    (ha : 0 < d.throttle (y t)) (he : rad (sp (y t)) = d.R) :
    ∃ v < 0, HasDerivAt ((rad ∘ sp) ∘ y) v t := by
  have hw : d.rate ≤ 0 := by
    by_contra! hr
    have hx := mem_ball.mp (hd.contained hr _ (hd.high_of_throttle ha).le)
    rw [torRad_eq (mem_cube_of_rad (he.trans_le (hd.radius.2.trans (by norm_num)))), he] at hx
    linarith only [hx]
  refine ⟨_, hd.inward ht ha (hd.outflow.1 hw _ he),
    HasFDerivAt.comp_hasDerivAt t (DifferentiableAt.hasFDerivAt ?_) dy⟩
  have hn : sp (y t) ≠ 0 := by
    intro hz
    rw [hz, rad_zero] at he
    exact (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 0.05) hd.radius.1).ne he
  exact (differentiableAt_rad hn).comp _ (txCLE 3).symm.differentiableAt.snd

theorem drift (hst : s ≤ t)
    (dy : ∀ r ∈ Icc s t, HasDerivAt y (d.backward (y r)) r)
    {c} (hs : y s ∈ d.hold c)
    (stable : (∀ r ∈ Icc s t, y r = y s) ∨ (∀ r ∈ Icc s t, 0 < d.throttle (y r))) :
    y t ∈ d.hold c ∧ (y s ∈ d.lane → y t ∈ d.lane) := by
  have ht := right_mem_Icc.mpr hst
  obtain h|ha := stable
  · rw [h t ht]
    exact ⟨hs, id⟩
  have hc : ContinuousOn y (Icc s t) :=
    fun _ hr => (dy _ hr).continuousAt.continuousWithinAt
  have mem : Icc s t ⊆ y ⁻¹' d.hold c := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ hs ?_
    · rw [inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc (hd.hold_closed c)
    rintro r ⟨⟨hm, hm'⟩, hr⟩
    have hrt := Ico_subset_Icc_self hr
    have hy := (dy r hrt).continuousAt
    have low := hm.2.trans_lt (by norm_num : (7 : ℝ) < 8)
    have outer : ∀ᶠ u in 𝓝[>] r, rad (sp (y u)) < d.R := by
      obtain h|h := (rad_le hm.1).lt_or_eq
      · exact hy.continuousWithinAt.eventually (d.open_field.mem_nhds h)
      obtain ⟨_, hv, hd⟩ := hd.coast (dy r hrt) hm (ha r hrt) h
      rw [← h]
      exact ahead hd hv
    have local' : ∀ᶠ u in 𝓝[>] r,
        u ∈ Icc s t ∧ y u ∈ closure d.active ∧ d.beam.ρ (y u) < 8 := by
      filter_upwards [Icc_mem_nhdsGT hr.2, outer, hy.continuousWithinAt.eventually
        ((hd.paved hm).cd_ρ.continuousAt.eventually (gt_mem_nhds low))] with u hu ho hl
      have hut := Icc_subset_Icc_left hr.1 hu
      exact ⟨hut, subset_closure ⟨ho, hd.high_of_throttle (ha u hut)⟩, hl⟩
    obtain ⟨v, hv, hlocal⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp local'
    have hv' := ((hd.paved hm).cd_age.differentiableAt hd.q_ne).hasFDerivAt.comp_hasDerivAt r
      (dy r hrt)
    rw [hd.backward_age hm] at hv'
    filter_upwards [Ioc_mem_nhdsGT hv, ahead hv' (neg_lt_zero.mpr (ha r hrt))] with u hu hu'
    refine ⟨?_, hu'.le.trans hm'⟩
    obtain ⟨hut, hmu, _⟩ := hlocal hu
    refine ⟨hmu, le_trans (hd.locked hu.1.le
      (fun _ h => dy _ (Icc_subset_Icc hr.1 hut.2 h)) ?_).le hm.2⟩
    intro w hw
    obtain h|h := hw.1.eq_or_lt
    · exact h ▸ And.intro hm.1 low
    · exact (hlocal ⟨h, hw.2.trans hu.2⟩).2
  have hmem : ∀ r ∈ Icc s t, y r ∈ d.tube := fun _ h => (mem h).1
  refine ⟨mem ht, fun hl => ?_⟩
  have lock := hd.locked hst dy fun r hr =>
    ⟨(hmem r hr).1, (hmem r hr).2.trans_lt (by norm_num)⟩
  refine ⟨⟨?_, hd.high_of_throttle (ha _ ht)⟩, lock.trans_lt hl.2⟩
  obtain h|h := hst.eq_or_lt
  · exact h ▸ hl.1.1
  refine (rad_le (hmem _ ht).1).lt_of_ne fun he => ?_
  obtain ⟨_, hv, hc⟩ := hd.coast (dy _ ht) (hmem _ ht) (ha _ ht) he
  exact forbid h hc hv fun _ hr => (rad_le (hmem _ hr).1).trans_eq he.symm

/-- Backwards, the strict shadow is invariant. -/
theorem darkens (hst : s ≤ t)
    (dy : ∀ r ∈ Icc s t, HasDerivAt y (d.backward (y r)) r)
    (mem : ∀ r ∈ Icc s t, y r ∈ d.lane)
    (hs : d.h (y s) < 0) : d.h (y t) < 0 := by
  have hc : ContinuousOn (d.h ∘ y) (Icc s t) :=
    hd.cd_height.continuous.comp_continuousOn
      fun _ hr => (dy _ hr).continuousAt.continuousWithinAt
  -- A strictly negative barrier
  obtain ⟨a, ha, h0⟩ := exists_between (max_lt hs (by norm_num : (-1 : ℝ) < 0))
  obtain ⟨hs', hmin⟩ := max_lt_iff.mp ha
  suffices Icc s t ⊆ (d.h ∘ y) ⁻¹' Iic a from (this (right_mem_Icc.mpr hst)).trans_lt h0
  refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ hs'.le ?_
  · rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  rintro r ⟨hle, hr⟩
  have hrt := Ico_subset_Icc_self hr
  have hd' := (hd.cd_height.differentiable (by decide) (y r)).hasFDerivAt.comp_hasDerivAt r
    (dy _ hrt)
  obtain h|h := (show (d.h ∘ y) r ≤ a from hle).lt_or_eq
  · exact hd'.continuousAt.continuousWithinAt (Iic_mem_nhds h)
  subst a
  change -1 < d.h (y r) at hmin
  change d.h (y r) < 0 at h0
  have hv := hd.inward (d.lane_tube (mem _ hrt))
    (Real.smoothTransition.pos_of_pos (by linarith))
    (hd.outflow.2 _ (mem _ hrt).1.1 (abs_le.mpr ⟨hmin.le, by linarith⟩))
  exact (ahead hd' hv).mono fun _ h => h.le

end Firm

def anchor (d : Deck) := Classical.epsilon fun a : ℝ => ∀ x ∈ d.tube, 0 < d.beam.age x + a

def wait (d : Deck) (x : Sp) := d.beam.age x + d.anchor

theorem Firm.wait_pos (hd : d.Firm q b) {x} (hx : x ∈ d.tube) : 0 < d.wait x :=
  Classical.epsilon_spec (p := fun a : ℝ => ∀ x ∈ d.tube, 0 < d.beam.age x + a)
    ⟨hd.bond + 1, fun y hy => by linarith only [(hd.paved hy).age]⟩ x hx

/-! ## The lifted ODE

We use the maximal evolution on a C¹ locus. Its propagator component
maps **back to** the initial fiber; thus if the ODE runs backwards,
the propagator goes forwards along the ray. We start at the identity
propagator.

For global existence in the tube we combine uniform short existence,
covariance (including a flow-composition rule), and invariance.
-/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section

variable (d) (B : Sp → (E →L[ℝ] E))

def wind (x : Sp) : Sp × (E →L[ℝ] E) :=
  (d.backward x, -(d.load x) • B x)

def liftWind (p : ℝ × Sp × (E →L[ℝ] E)) : Sp × (E →L[ℝ] E) :=
  let w := d.wind B p.2.1
  (w.1, p.2.2 * w.2)

def retro : Evolution (Sp × (E →L[ℝ] E)) :=
  ode {p | ContDiffAt ℝ 1 (d.wind B) p.2.1} (d.liftWind B)

def past (x : Sp) : ℝ → Sp × (E →L[ℝ] E) :=
  (d.retro B).flow 0 (x, 1)

theorem past_zero (x) : d.past B x 0 = (x, 1) :=
  (d.retro B).flow_self ..

end

structure Fair (d : Deck) (B : Sp → (E →L[ℝ] E)) (k : ℕ) : Prop where
  firm : ∃ q b, d.Firm q b ∧ k < q
  pos : 0 < k
  periodic : Function.Periodic B d.jump
  cd : ∀ x ∈ d.tube, ContDiffAt ℝ k B x

variable {B : Sp → (E →L[ℝ] E)} {k : ℕ}

private theorem liftWind_cd {l : ℕ∞ω} {p : ℝ × Sp × (E →L[ℝ] E)}
    (h : ContDiffAt ℝ l (d.wind B) p.2.1) : ContDiffAt ℝ l (d.liftWind B) p := by
  have h' := h.comp p contDiffAt_snd.fst
  exact h'.fst.prodMk (contDiffAt_snd.snd.mul h'.snd)

theorem retro_good [CompleteSpace E] (d : Deck) (B : Sp → (E →L[ℝ] E)) : (d.retro B).Good := by
  apply ode_good_of_contDiffOn
  · apply (isOpen_iff_mem_nhds).mpr
    intro p h
    change ContDiffAt ℝ 1 (d.wind B) p.2.1 at h
    have hc : ContinuousAt (fun q => q.2.1) p := continuousAt_snd.fst
    exact hc (h.eventually (by decide))
  · intro p h
    change ContDiffAt ℝ 1 (d.wind B) p.2.1 at h
    exact (liftWind_cd (p := p) h).contDiffWithinAt

namespace Fair

variable (h : d.Fair B k)
include h

theorem wind_per : Function.Periodic (d.wind B) d.jump := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  intro x
  rw [wind, wind, h.periodic, hd.backward_periodic, hd.load_periodic]

theorem wind_cd {x} (hx : x ∈ d.tube) : ContDiffAt ℝ k (d.wind B) x := by
  obtain ⟨_, _, hd, hk⟩ := h.firm
  exact (hd.backward_cd hk hx).prodMk ((hd.load_cd hk hx).neg.smul (h.cd _ hx))

theorem k_one : (1 : ℕ∞ω) ≤ k := by exact_mod_cast h.pos

variable [CompleteSpace E] {x : Sp} {s t : ℝ}
omit h in
theorem moves (hl : (d.retro B).Lives 0 (x, 1) t) :
    HasDerivAt (fun s => (d.past B x s).1) (d.backward (d.past B x t).1) t ∧
    HasDerivAt (fun s => (d.past B x s).2)
      ((d.past B x t).2 * (d.wind B (d.past B x t).1).2) t := by
  have hall := Evolution.Good.hasDerivAt (d.retro_good B) hl
  exact ⟨(ContinuousLinearMap.fst ℝ Sp (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t hall,
    (ContinuousLinearMap.snd ℝ Sp (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt t hall⟩

theorem carry (hl : (d.retro B).Lives 0 (x, 1) t) (s) (m : ℤ) (M : E →L[ℝ] E) :
    (d.retro B).Lives s (x + m • d.jump, M) (s+t) ∧
    (d.retro B).flow s (x + m • d.jump, M) (s+t) =
      ((d.past B x t).1 + m • d.jump, M * (d.past B x t).2) := by
  let z (r : ℝ) := ((d.past B x (r-s)).1 + m • d.jump, M * (d.past B x (r-s)).2)
  have per := h.wind_per.zsmul m
  have hg := d.retro_good B
  have hz : (d.retro B).Sol z (uIcc s (s+t)) := by
    intro r hr
    have hu := (show Monotone (· - s) from fun _ _ h => sub_le_sub_right h _).mapsTo_uIcc hr
    rw [sub_self, add_sub_cancel_left] at hu
    have lr := hg.uIcc_life hl hu
    let y := d.past B x (r-s)
    constructor
    · change ContDiffAt ℝ 1 (d.wind B) (y.1 + m • d.jump)
      rw [← funext per.sub_eq]
      refine ContDiffAt.comp (g := d.wind B) (f := (· - m • d.jump)) _ ?_
        (contDiffAt_id.sub contDiffAt_const)
      rw [add_sub_cancel_right]
      exact hg.finish lr
    · apply HasDerivAt.hasDerivWithinAt
      change HasDerivAt z
        (((d.wind B (y.1 + m • d.jump)).1,
          M * y.2 * (d.wind B (y.1 + m • d.jump)).2)) r
      rw [per, mul_assoc]
      obtain ⟨ha, hb⟩ := moves lr
      have ha := ha.scomp r ((hasDerivAt_id' r).sub_const s)
      have hb := hb.scomp r ((hasDerivAt_id' r).sub_const s)
      rw [one_smul] at ha hb
      have hp := (ha.add_const (m • d.jump)).prodMk (hb.const_mul M)
      exact hp
  have e : z s = (x + m • d.jump, M) := by simp only [z, sub_self, past_zero, mul_one]
  refine ⟨⟨z, hz, e⟩, ?_⟩
  rw [← e, hg.eq_of_sol isPreconnected_uIcc hz left_mem_uIcc right_mem_uIcc]
  simp only [z, add_sub_cancel_left]

theorem jump_past (x : Sp) (t) :
    d.past B (x + d.jump) t = ((d.past B x t).1 + d.jump, (d.past B x t).2) := by
  by_cases hl : (d.retro B).Lives 0 (x, 1) t
  · simpa only [one_smul, zero_add, one_mul, past] using (h.carry hl 0 1 1).2
  have hl' : ¬(d.retro B).Lives 0 (x + d.jump, 1) t := fun h' => hl (by
    simpa only [neg_smul, one_smul, add_neg_cancel_right, zero_add]
      using (h.carry h' 0 (-1) 1).1)
  simp only [past, Evolution.flow, dite_eq_right hl, dite_eq_right hl']

theorem stays (ht : 0 ≤ t) {c} (hx : x ∈ d.hold c)
    (hl : (d.retro B).Lives 0 (x, 1) t) :
    (d.past B x t).1 ∈ d.hold c ∧ (x ∈ d.lane → (d.past B x t).1 ∈ d.lane) := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have hg := d.retro_good B
  have life : Icc 0 t ⊆ (d.retro B).life 0 (x, 1) := (uIcc_of_le ht ▸ hg.uIcc_life hl)
  have init : (d.past B x 0).1 = x := by rw [past_zero]
  suffices (d.past B x t).1 ∈ d.hold c ∧
      ((d.past B x 0).1 ∈ d.lane → (d.past B x t).1 ∈ d.lane) by rwa [init] at this
  refine hd.drift ht (fun _ hr => (moves (life hr)).1) (init.symm ▸ hx) ?_
  by_cases hn : ∀ r ∈ Icc 0 t, 0 < d.throttle (d.past B x r).1
  · exact .inr hn
  left
  push Not at hn
  obtain ⟨r, hr, hz⟩ := hn
  let z := d.past B x r
  have hz' : d.throttle z.1 = 0 := le_antisymm hz (Real.smoothTransition.nonneg _)
  have sol : (d.retro B).Sol (fun _ => z) (Icc 0 t) := by
    intro a _
    have he : d.liftWind B (a, z) = 0 := by
      simp [liftWind, wind, backward, load, hz']
    exact ⟨hg.finish (life hr), he.symm ▸ hasDerivWithinAt_const ..⟩
  have e := hg.unique isPreconnected_Icc (hg.mono (hg.sol_flow 0 (x, 1)) life) sol hr rfl
  exact fun _ hm => congrArg Prod.fst ((e hm).trans (e (left_mem_Icc.mpr ht)).symm)

theorem lives (hx : x ∈ d.tube) (ht : 0 ≤ t) : (d.retro B).Lives 0 (x, 1) t := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  obtain ⟨K, hc, hs, hk⟩ := hd.hold_folds (d.beam.age x)
  have hg := d.retro_good B
  have init {y} (hy : y ∈ d.tube) : (d.retro B).Lives 0 (y, 1) 0 :=
    hg.lives_refl ((h.wind_cd hy).of_le h.k_one)
  have near : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ y ∈ K, (d.retro B).Lives 0 (y, 1) s := by
    refine hc.eventually_forall_of_forall_eventually fun y hy => ?_
    have cont : ContinuousAt (fun p : ℝ × Sp =>
        ((0 : ℝ), (p.2, (1 : E →L[ℝ] E)), p.1)) (0, y) :=
      continuousAt_const.prodMk ((continuousAt_snd.prodMk continuousAt_const).prodMk
        continuousAt_fst)
    exact cont (hg.isOpen_flowSet.mem_nhds (init (hs hy).1))
  obtain ⟨δ, hδ, step⟩ := (frequently_gt_nhds 0 |>.and_eventually near).exists
  have iter (n : ℕ) : (d.retro B).Lives 0 (x, 1) (n*δ) := by
    induction n with
    | zero => rw [Nat.cast_zero, zero_mul]; exact init hx
    | succ n ih =>
      obtain ⟨m, hm⟩ := hk _ (h.stays (by positivity) ⟨hx, le_rfl⟩ ih).1
      rw [Nat.cast_succ, add_mul, one_mul]
      refine hg.lives_trans ih ?_
      have hh := (h.carry (step _ hm) (n*δ) (-m) (d.past B x (n*δ)).2).1
      rw [neg_smul, add_neg_cancel_right] at hh
      exact hh
  obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
  exact hg.uIcc_life (iter n) (Icc_subset_uIcc ⟨ht, ((div_lt_iff₀ hδ).mp hn).le⟩)

theorem younger (hx : x ∈ d.tube) (ht : 0 ≤ t) :
    d.beam.age (d.past B x t).1 ≤ d.beam.age x :=
  (h.stays ht ⟨hx, le_rfl⟩ (h.lives hx ht)).1.2

theorem maps (hx : x ∈ d.tube) (ht : 0 ≤ t) : (d.past B x t).1 ∈ d.tube :=
  (h.stays ht ⟨hx, le_rfl⟩ (h.lives hx ht)).1.1

theorem lane (hx : x ∈ d.lane) (ht : 0 ≤ t) : (d.past B x t).1 ∈ d.lane :=
  (h.stays ht ⟨d.lane_tube hx, le_rfl⟩ (h.lives (d.lane_tube hx) ht)).2 hx

theorem semigroup (hx : x ∈ d.tube) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    d.past B x (s+t) =
    ((d.past B (d.past B x s).1 t).1, (d.past B x s).2 * (d.past B (d.past B x s).1 t).2) := by
  have eq := (h.carry (h.lives (h.maps hx hs) ht) s 0 (d.past B x s).2).2
  simp only [zero_smul, add_zero, Prod.mk.eta] at eq
  exact ((d.retro_good B).flow_flow (h.lives hx hs) (h.lives hx (add_nonneg hs ht))).symm.trans eq

theorem cd_past (hx : x ∈ d.tube) (ht : 0 ≤ t) :
    ContDiffAt ℝ k (Function.uncurry (d.past B)) (x, t) := by
  have hcd := Evolution.Good.contDiffAt_flowMap (d.retro_good B) (h.lives hx ht)
    h.k_one (by simp) fun u hu => liftWind_cd (h.wind_cd (h.maps hx ((uIcc_of_le ht) ▸ hu).1))
  exact hcd.comp (x, t) (contDiffAt_const.prodMk ((contDiffAt_fst.prodMk contDiffAt_const).prodMk
    contDiffAt_snd))

theorem lock (hx : x ∈ d.tube) (ht : 0 ≤ t) :
    d.beam.ρ (d.past B x t).1 = d.beam.ρ x := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have l := hd.locked ht (fun _ hr => (moves (h.lives hx hr.1)).1)
    (fun _ hr => ⟨(h.maps hx hr.1).1, (h.maps hx hr.1).2.trans_lt (by norm_num)⟩)
  rwa [past_zero] at l

theorem grad_past (hx : x ∈ d.lane) (ht : 0 ≤ t) :
    HasDerivAt (fun u => (d.past B x u).1) (d.backward (d.past B x t).1) t :=
  (moves (h.lives (d.lane_tube hx) ht)).1

theorem lit (hx : x ∈ d.lane) (he : 0 ≤ d.h (d.past B x t).1) (hs : s ∈ Icc 0 t) :
    0 ≤ d.h (d.past B x s).1 := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  exact le_of_not_gt fun hn => he.not_gt <| hd.darkens hs.2
    (fun _ hu => h.grad_past hx (hs.1.trans hu.1))
    (fun _ hu => h.lane hx (hs.1.trans hu.1)) hn

theorem later_dark (hx : x ∈ d.lane) (ht : 0 ≤ t) (he : d.h (d.past B x t).1 ≤ 0) :
    ∀ᶠ u in 𝓝[>] t, d.h (d.past B x u).1 < 0 := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have hm := h.lane hx ht
  have hd' := (hd.cd_height.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t
    (h.grad_past hx ht)
  rcases he.lt_or_eq with hn|hz
  · exact hd'.continuousAt.continuousWithinAt (Iio_mem_nhds hn)
  exact (ahead hd' (hd.inward (d.lane_tube hm)
    (Real.smoothTransition.pos_of_pos (by rw [hz]; norm_num))
    (hd.outflow.2 _ hm.1.1 (by rw [hz]; norm_num)))).mono fun _ hu => hu.trans_le he

theorem bright (hx : x ∈ d.lane) (he : 0 < d.h (d.past B x t).1) (hs : s ∈ Icc 0 t) :
    0 < d.h (d.past B x s).1 := by
  rcases hs.2.lt_or_eq with hst|heq
  · by_contra! hn
    obtain ⟨u, hd, hu⟩ := ((h.later_dark hx hs.1 hn).and
      (eventually_mem_set.mpr (Icc_mem_nhdsGT hst))).exists
    exact hd.not_ge (h.lit hx he.le ⟨hs.1.trans hu.1, hu.2⟩)
  · exact heq.symm ▸ he

theorem age (hx : x ∈ d.lane) (ht : 0 ≤ t) (he : 0 ≤ d.h (d.past B x t).1) :
    d.beam.age (d.past B x t).1 = d.beam.age x - t := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have e := increment (fun s => d.beam.age (d.past B x s).1) (v := -1) ht fun s hs => by
    have hm := d.lane_tube (h.lane hx hs.1)
    have one : d.throttle (d.past B x s).1 = 1 :=
      Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (h.lit hx he hs))
    have hall := ((hd.paved hm).cd_age.differentiableAt hd.q_ne).hasFDerivAt.comp_hasDerivAt s
      (h.grad_past hx hs.1)
    rwa [hd.backward_age hm, one] at hall
  rw [past_zero] at e
  linarith only [e]

theorem time (hx : x ∈ d.lane) (ht : 0 ≤ t) (he : 0 ≤ d.h (d.past B x t).1) :
    (d.past B x t).1 0 = x 0 - t := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  have e := increment (fun s => (d.past B x s).1 0) (v := -1) ht fun s hs => by
    have hm := d.lane_tube (h.lane hx hs.1)
    have one : d.throttle (d.past B x s).1 = 1 :=
      Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (h.lit hx he hs))
    rw [← one, ← hd.backward_time hm]
    exact (ContinuousLinearMap.proj (R := ℝ) 0).hasFDerivAt.comp_hasDerivAt s (h.grad_past hx hs.1)
  rw [past_zero] at e
  linarith only [e]

theorem label (hd : d.Firm q b) (hx : x ∈ d.lane) (ht : 0 ≤ t) :
    hd.label (d.past B x t).1 = hd.label x := by
  funext i
  have e := increment (fun s => hd.label (d.past B x s).1 i) (v := 0) ht fun s hs => by
    have p := hd.paved (d.lane_tube (h.lane hx hs.1))
    have hall := (p.cd_L.differentiableAt hd.q_ne).hasFDerivAt.comp_hasDerivAt s
      (h.grad_past hx hs.1)
    rw [backward, map_smul, ray, p.station, smul_zero] at hall
    exact (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt s hall
  rw [past_zero, zero_mul] at e
  exact sub_eq_zero.mp e

theorem shade (hx : x ∈ d.lane) (ht : 0 ≤ t) (hs : d.h x < 0) :
    d.h (d.past B x t).1 < 0 := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  exact hd.darkens ht (fun _ hr => (moves (h.lives (d.lane_tube hx) hr.1)).1)
    (fun _ hr => h.lane hx hr.1) (by rw [past_zero]; exact hs)

omit [CompleteSpace E] in
theorem wait_pos (hx : x ∈ d.lane) : 0 < d.wait x := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  exact hd.wait_pos (d.lane_tube hx)

theorem dark (hx : x ∈ d.lane) (ht : d.wait x ≤ t) : d.h (d.past B x t).1 < 0 := by
  by_contra! he
  have ht' := (h.wait_pos hx).le.trans ht
  have p := h.wait_pos (h.lane hx ht')
  unfold wait at p ht
  rw [h.age hx ht' he] at p
  linarith only [p, ht]

end Fair

/-! ## Retarded solver -/

open MeasureTheory

def takeIntegral (a b : ℝ) : (ℝ → E) →ₗ[ℝ] E :=
  total (fun f => IntervalIntegrable f volume a b) (fun f => ∫ t in a..b, f t)

theorem takeIntegral_eq {a b : ℝ} {f : ℝ → E} (hf : IntervalIntegrable f volume a b) :
    takeIntegral a b f = ∫ t in a..b, f t := by
  unfold takeIntegral
  refine total_eq ?_ ?_ hf
  · exact fun _ _ hx hy => ⟨hx.add hy, intervalIntegral.integral_add hx hy⟩
  · exact fun r x hx => ⟨hx.smul r, intervalIntegral.integral_smul r x⟩

section

variable (d) (B)

def parcel (f : Pad → E) (z : Pad) (t : ℝ) : E :=
  (d.past B z.1 t).2 (d.load (d.past B z.1 t).1 • f ((d.past B z.1 t).1, z.2))

def pass : (Pad → E) →ₗ[ℝ] (Pad → E) where
  toFun f z := takeIntegral 0 (d.wait z.1) (d.parcel B f z)
  map_add' f g := by
    funext z
    have ha : d.parcel B (f + g) z = d.parcel B f z + d.parcel B g z := by
      funext t; simp only [Pi.add_apply, parcel, smul_add, map_add]
    simp only [ha, map_add, Pi.add_apply]
  map_smul' r f := by
    funext z
    have ha : d.parcel B (r • f) z = r • d.parcel B f z := by
      funext t; simp only [Pi.smul_apply, parcel, smul_comm _ r, map_smul]
    simp only [ha, map_smul, Pi.smul_apply, RingHom.id_apply]

end

variable {f : Pad → E}

structure RaySource (d : Deck) (n : ℕ) (f : Pad → E) : Prop where
  cd : ∀ z ∈ padded d.active, ContDiffAt ℝ n f z
  dark : EqOn f 0 (padded d.row)

theorem RaySource.low {n : ℕ} (hf : d.RaySource n f) (hn : 0 < n) : d.RaySource 1 f :=
  ⟨fun _ hx => (hf.cd _ hx).of_le (by exact_mod_cast hn), hf.dark⟩

variable [CompleteSpace E]

namespace Fair

variable (h : d.Fair B k)
include h

variable {z : Pad}

theorem parcel_joint {n} (hn : n ≤ k) (hf : d.RaySource n f) (hx : z.1 ∈ d.lane)
    {t} (ht : 0 ≤ t) :
    ContDiffAt ℝ n (Function.uncurry (d.parcel B f)) (z, t) := by
  obtain ⟨_, _, hd, hk⟩ := h.firm
  have pf := ((h.cd_past (d.lane_tube hx) ht).of_le (Nat.cast_le.mpr hn)).comp (z, t)
    (contDiffAt_fst.fst.prodMk contDiffAt_snd)
  have hm := h.lane hx ht
  have load := hd.load_cd (hn.trans_lt hk) (d.lane_tube hm)
  exact pf.snd.clm_apply ((load.comp (z, t) pf.fst).smul
    ((hf.cd ((d.past B z.1 t).1, z.2) hm.1).comp (z, t) (pf.fst.prodMk contDiffAt_fst.snd)))

theorem parcel_cd (hf : d.RaySource 1 f) (hx : z.1 ∈ d.lane) {t} (ht : 0 ≤ t) :
    ContDiffAt ℝ 1 (d.parcel B f z) t :=
  (h.parcel_joint h.pos hf hx ht).comp t (contDiffAt_const.prodMk contDiffAt_id)

theorem parcel_ii (hf : d.RaySource 1 f) (hx : z.1 ∈ d.lane)
    {a b} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (d.parcel B f z) volume a b :=
  (show ContinuousOn _ _ from fun _ ht =>
    (h.parcel_cd hf hx ((le_min ha hb).trans ht.1)).continuousAt.continuousWithinAt
  ).intervalIntegrable

theorem parcel_end (hf : d.RaySource 1 f) (hx : z.1 ∈ d.lane) {t} (ht : d.wait z.1 ≤ t) :
    d.parcel B f z t = 0 := by
  have hm : ((d.past B z.1 t).1, z.2) ∈ padded d.row :=
    ⟨(h.lane hx ((h.wait_pos hx).le.trans ht)).1, h.dark hx ht⟩
  rw [parcel, hf.dark hm, Pi.zero_apply, smul_zero, map_zero]

theorem pass_eq (hf : d.RaySource 1 f) (hx : z.1 ∈ d.lane) {T} (hT : d.wait z.1 ≤ T) :
    d.pass B f z = ∫ t in 0..T, d.parcel B f z t := by
  have hw := (h.wait_pos hx).le
  rw [← intervalIntegral.integral_add_adjacent_intervals (h.parcel_ii hf hx le_rfl hw)
      (h.parcel_ii hf hx hw (hw.trans hT)), ← takeIntegral_eq (h.parcel_ii hf hx le_rfl hw),
      intervalIntegral.integral_congr (g := fun _ => 0) ?_, intervalIntegral.integral_zero, add_zero]
  · rfl
  · intro t ht
    exact h.parcel_end hf hx ((uIcc_of_le hT) ▸ ht).1

theorem pass_zero (hf : d.RaySource 1 f) (hx : z.1 ∈ d.lane)
    (hz : ∀ t, 0 ≤ t → f ((d.past B z.1 t).1, z.2) = 0) :
    d.pass B f z = 0 := by
  rw [h.pass_eq hf hx le_rfl, intervalIntegral.integral_congr (g := fun _ => 0) ?_,
    intervalIntegral.integral_zero]
  intro t ht
  rw [parcel, hz t (((uIcc_of_le (h.wait_pos hx).le) ▸ ht).1), smul_zero, map_zero]

theorem row_zero (hf : d.RaySource 1 f) (hx : z.1 ∈ d.lane) (hz : d.h z.1 < 0) :
    d.pass B f z = 0 :=
  h.pass_zero hf hx fun _ ht => hf.dark ⟨(h.lane hx ht).1, h.shade hx ht hz⟩

theorem angle_period (hf : d.RaySource 1 f) {r}
    (hp : ∀ x ∈ d.active, Function.Periodic (fun t => f (x, t)) r) {x} (hx : x ∈ d.lane) :
    Function.Periodic (fun t => d.pass B f (x, t)) r := by
  intro t
  dsimp only
  rw [h.pass_eq hf (z := (x, t+r)) hx le_rfl, h.pass_eq hf (z := (x, t)) hx le_rfl]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : 0 ≤ s := (((uIcc_of_le (h.wait_pos hx).le) ▸ hs)).1
  have he := hp _ (h.lane hx hs').1 t
  dsimp only at he
  simp only [parcel, he]

theorem echo (hf : d.RaySource 1 f) (hp : Shifts (padded d.active) (d.jump, 0) f) :
    Shifts (padded d.lane) (d.jump, 0) (d.pass B f) := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  intro z hx
  have hx' : (z + (d.jump, 0)).1 ∈ d.lane := (hd.jump_lane _).mpr hx
  have hw : d.wait (z + (d.jump, 0)).1 ≤ d.wait z.1 :=
    (congrArg (· + d.anchor) (hd.road.collar.per_age z.1)).le
  rw [h.pass_eq hf hx' hw, h.pass_eq hf hx le_rfl]
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hs' : 0 ≤ s := ((uIcc_of_le (h.wait_pos hx).le) ▸ hs).1
  simp only [parcel, Prod.fst_add, Prod.snd_add, h.jump_past]
  have he := hp ((d.past B z.1 s).1, z.2) (h.lane hx hs').1
  rw [Prod.mk_add_mk] at he
  rw [he, hd.load_periodic]

theorem translate (hf : d.RaySource 1 f) (hx : z.1 ∈ d.lane) {s : ℝ} (hs : 0 ≤ s) :
    (d.past B z.1 s).2 (d.pass B f ((d.past B z.1 s).1, z.2)) =
      ∫ t in s..(s+d.wait z.1), d.parcel B f z t := by
  have hh : ((d.past B z.1 s).1, z.2).1 ∈ d.lane := h.lane hx hs
  have hw := (h.wait_pos hx).le
  have hw' : d.wait (d.past B z.1 s).1 ≤ d.wait z.1 :=
    add_le_add_left (h.younger (d.lane_tube hx) hs) _
  rw [h.pass_eq hf hh hw',
    ← (d.past B z.1 s).2.intervalIntegral_comp_comm (h.parcel_ii hf hh le_rfl hw)]
  have tr := intervalIntegral.integral_comp_add_left (a := 0) (b := d.wait z.1) (d.parcel B f z) s
  rw [add_zero] at tr
  rw [← tr]
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : 0 ≤ t := ((uIcc_of_le hw) ▸ ht).1
  rw [parcel, parcel, h.semigroup (d.lane_tube hx) hs ht']
  rfl

omit h in
private theorem slide {g : ℝ → E} {a : ℝ} (hii : IntervalIntegrable g volume 0 a)
    (hc : ContDiffAt ℝ 1 g 0) (he : ContDiffAt ℝ 1 g a) :
    HasDerivAt (fun s => ∫ t in s..(s+a), g t) (g a - g 0) 0 := by
  have hm (r) (hr : ContDiffAt ℝ 1 g r) : StronglyMeasurableAtFilter g (𝓝 r) volume := by
    obtain ⟨_, hs, ho, hx⟩ := mem_nhds_iff.mp (hr.eventually (by decide))
    exact ContinuousAt.stronglyMeasurableAtFilter ho (fun y hy =>
      (show ContDiffAt ℝ 1 g y from hs hy).continuousAt) _ hx
  have hd := intervalIntegral.integral_hasFDerivAt hii (hm 0 hc) (hm a he)
    hc.continuousAt he.continuousAt
  have hp := (hasDerivAt_id' (0 : ℝ)).prodMk ((hasDerivAt_id' 0).add_const a)
  nth_rw 1 [show ((0 : ℝ), a) = (0, 0+a) by rw [zero_add]] at hd
  have q := hd.comp_hasDerivAt (f := _) 0 hp
  change HasDerivAt _ ((1 : ℝ) • g a - (1 : ℝ) • g 0) 0 at q
  rw [one_smul, one_smul] at q
  exact q

theorem solves (hf : d.RaySource 1 f) (hx : z.1 ∈ d.lane)
    (diff : DifferentiableAt ℝ (d.pass B f) z) :
    fderiv ℝ (d.pass B f) z (d.ray z.1, 0) + B z.1 (d.pass B f z) = f z := by
  obtain ⟨_, _, hd, _⟩ := h.firm
  by_cases hr : d.h z.1 < 0
  · have he : d.pass B f =ᶠ[𝓝 z] 0 := by
      filter_upwards [continuousAt_fst (hd.lane_open.mem_nhds hx),
        continuousAt_fst (hd.open_row.mem_nhds ⟨hx.1, hr⟩)] with w hw hw'
      exact h.row_zero hf hw hw'.2
    rw [he.fderiv_eq, he.eq_of_nhds, hf.dark (show z ∈ padded d.row from ⟨hx.1, hr⟩)]
    simp
  have hw := (h.wait_pos hx).le
  have rhs := slide (h.parcel_ii hf hx le_rfl hw) (h.parcel_cd hf hx le_rfl) (h.parcel_cd hf hx hw)
  have endz := h.parcel_end hf hx le_rfl
  rw [endz, parcel, past_zero] at rhs
  obtain ⟨ha, hb⟩ := moves (h.lives (d.lane_tube hx) le_rfl)
  rw [past_zero] at ha hb
  have dz := ha.prodMk (hasDerivAt_const (0 : ℝ) z.2)
  have hdiff : HasFDerivAt (d.pass B f) (fderiv ℝ (d.pass B f) z)
      ((d.past B z.1 0).1, z.2) := by
    rw [past_zero]
    exact diff.hasFDerivAt
  have lhs := hb.clm_apply (hdiff.comp_hasDerivAt 0 dz)
  simp only [one_mul, Function.comp_apply, past_zero, Prod.mk.eta] at lhs
  have e := (uniqueDiffOn_Ici 0 _ self_mem_Ici).eq_deriv _ lhs.hasDerivWithinAt
    (rhs.hasDerivWithinAt.congr (fun _ => h.translate hf hx) (h.translate hf hx le_rfl))
  change (-(d.load z.1)) • B z.1 (d.pass B f z) +
      fderiv ℝ (d.pass B f) z (d.backward z.1, 0) = 0 - d.load z.1 • f z at e
  have ew : (d.backward z.1, (0 : ℝ)) = -(d.load z.1) • (d.ray z.1, 0) :=
    Prod.ext rfl (smul_zero _).symm
  rw [ew, map_smul, add_comm, ← smul_add, zero_sub, ← neg_smul] at e
  have nth : 0 < d.throttle z.1 :=
    Real.smoothTransition.pos_of_pos (by linarith)
  have nl : d.load z.1 ≠ 0 := div_ne_zero nth.ne' (hd.speed_ne (d.lane_tube hx))
  exact smul_right_injective E (neg_ne_zero.mpr nl) e

end Fair

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Stab.Laser.Next.Deck
