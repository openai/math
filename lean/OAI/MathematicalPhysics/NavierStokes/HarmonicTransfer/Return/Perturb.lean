module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Picard
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Return.Basic
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TwoRegionControl.RegionGeometry
import OAI.Analysis.AsymptoticField.Flow.Quantitative
import OAI.Analysis.AsymptoticField.MatrixJet
import OAI.Analysis.AsymptoticField.AnalyticDisc.DiscMatrix
import OAI.Combinatorics.Fin.SmallCardinal
import OAI.Analysis.AsymptoticField.Tropical.NormRules

/-!
# Returning in a perturbed velocity

Use a reference family of trajectories as a chart for the backward solve.
We need only spatial jets, even for the velocity. We pay for the inverse
Jacobian, solving for the motion of labels via a leg with `drift` as the
charge (and no linear strain). We propagate solver properties including
comparison and disc dependence. This works for flexible fees, so can also
be used in the baseline and the delayed return.

Then we apply this solver in parent and child frames. For the cove
estimate including the tangential inequality we don't need a completely
fresh prediction: we simply reparametrize the return by a tightly
controlled slide in its labels.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.Flow
open OAI.Analysis.AsymptoticField.SeparatedParameters OAI.Combinatorics.Fin
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.Return

open Analysis.AsymptoticField Set Metric Filter
open scoped FastCol

variable [Scale]

open TwoRegionControl Return.Path

@[expose] public section
variable [Params]

/-- A velocity perturbation allowed for re-diagnosis. -/
structure Admits (c : Chart) (v w v' w' : Wind) : Prop where
  parent : Sound parentTimes (fun t => tube coveBall (fee 267)⁻¹ (c.parent t))
    (fee 267)⁻¹ (fee 270)⁻¹ (v' - v)
  child : Sound childTimes (fun t => tube coveBall (fee 267)⁻¹ (c.child t))
    (fee 267)⁻¹ (fee 270)⁻¹ (w' - w)

/-- Velocity distance on reference footprint (no buffer needed). -/
structure Close (c : Chart) (v w v' w' : Wind) (δ : ℝ) : Prop where
  parent : ∀ t ∈ parentTimes, ∀ x ∈ coveBall,
    ‖v t (c.parent t x) - v' t (c.parent t x)‖ ≤ δ
  child : ∀ t ∈ childTimes, ∀ x ∈ coveBall,
    ‖w t (c.child t x) - w' t (c.child t x)‖ ≤ δ

/-- A family of perturbed return charts with stable dependence on the field. -/
structure Perturbed (c : Chart) (l : Shore) (v w : Wind)
    (c' : Wind → Wind → Chart) : Prop where
  diagnoses : ∀ {v' w'}, Admits c v w v' w' → Diagnoses (fee 269) l v' w' (c' v' w')
  near : ∀ {v' w' δ}, Admits c v w v' w' → Close c v w v' w' δ →
    ChartDist c (c' v' w') (fee 270 * δ)
  lip : ∀ {v' w' v'' w'' δ}, Admits c v w v' w' → Admits c v w v'' w'' →
    Close c v' w' v'' w'' δ → ChartDist (c' v' w') (c' v'' w'') (fee 270 * δ)

theorem ChartDist.inverse {a b : Chart} {δ : ℝ} (h : ChartDist a b δ) :
    CoveDist a.inverse b.inverse (‖rSide‖⁻¹ * δ) := by
  intro x hx
  rw [Chart.inverse, Chart.inverse, toSide, toSide, ← smul_sub,
    sub_sub_sub_cancel_right, norm_smul, norm_inv]
  exact mul_le_mul_of_nonneg_left (h.parent _ back_mem x hx)
    (inv_nonneg_of_nonneg (norm_nonneg _))

end

namespace Relay

@[expose] public section Flexible

/-! ## Rerouting one stretch (in any frame). -/

/-- Price sheet for perturbation over one or more stretches. -/
structure Budget where
  L : Set AsymptoticVector3
  /-- Reference paths: fee. -/
  A : ℝ
  /-- Perturbation: physical-space buffer and jet width. -/
  b : ℝ
  /-- Perturbation: amplitude. -/
  ε : ℝ
  /-- Relabeling: jet width. -/
  r : ℝ
  thick : Thick r L
  one_le : 1 ≤ A
  nonneg : 0 ≤ ε
  error : ε ≤ A
  buffer : b ≤ A⁻¹
  pos : 0 < r
  rad : r ≤ b
  compose : r / A⁻¹ * A ≤ b
  small : A ^ 5 * ε < r

/-- Amplitude of label shift. -/
abbrev Budget.amp (p : Budget) := p.A ^ 5 * p.ε

namespace Budget

variable (p : Budget)

lemma fee_pos : 0 < p.A := one_pos.trans_le p.one_le

lemma amp_nonneg : 0 ≤ p.amp := mul_nonneg (pow_nonneg p.fee_pos.le _) p.nonneg

lemma width : p.r ≤ p.A⁻¹ := p.rad.trans p.buffer

end Budget

/-- Slides form a semigroup acting on the labels. -/
structure Slide (p : Budget) (f : AsymptoticVector3 → AsymptoticVector3) : Prop where
  reg : RegularOn f p.L
  diff : ∀ x ∈ p.L, JetBound (closedBall 0 p.r) (f - id) x p.amp

lemma id_slide {p : Budget} : Slide p id where
  reg := RegularOn.id
  diff _ _ := by
    rw [sub_self]
    exact (JetBound.const 0).mono (norm_zero.trans_le p.amp_nonneg)

namespace Slide

variable {p : Budget} {f g : AsymptoticVector3 → AsymptoticVector3} (h : Slide p f)
include h

lemma maps : MapsTo f p.L p.L :=
  fun _ hx => p.thick.mem hx ((h.diff _ hx).norm.trans p.small.le)

private lemma jet {x} (hx : x ∈ p.L) :
    PositiveOrderJetBound (closedBall 0 p.r) f x (closedBall 0 p.r) := by
  -- Write as displacement plus identity.
  have i := PositiveOrderJetBound.id (x := x)
    (mem_closedBall_self (x := (0 : AsymptoticVector3)) p.pos.le) Subset.rfl
  refine ((h.diff _ hx).map.add i ?_).congr ?_
  · exact fun _ hx _ hy => mem_closedBall_zero_iff.mpr
      (um_add (hx.trans p.small.le) (mem_closedBall_zero_iff.mp hy))
  · filter_upwards with _ using (sub_add_cancel ..).symm

lemma comp (k : Slide p g) : Slide p (f ∘ g) where
  reg := h.reg.comp k.reg k.maps
  diff _ hx := by
    have a := ((h.diff _ (k.maps hx)).comp (k.jet hx)).add (k.diff _ hx)
    rw [max_self] at a
    exact a.congr (Eventually.of_forall fun _ => (sub_add_sub_cancel ..).symm)

end Slide

/-- Reference trajectories to perturb. -/
structure Stretch (p : Budget) where
  a : 𝓡
  b : 𝓡
  v : Wind
  F : Wind

namespace Stretch

variable {p : Budget} (s : Stretch p)

abbrev I := Icc s.a s.b

def ConstantDet : Prop :=
  ∃ d : 𝓡, p.A⁻¹ ≤ ‖d‖ ∧ ∀ t ∈ s.I, ∀ x ∈ p.L, (jacobianWithin univ (s.F t) x).det = d

/-- Reference estimates for applying the perturbation theory on this stretch. -/
structure Valid : Prop where
  le : s.a ≤ s.b
  times : s.I ⊆ Icc 0 Slot.last
  ni : NearlyInternalOn (Function.uncurry s.F) (s.I ×ˢ p.L)
  reg : ∀ t ∈ s.I, RegularOn (s.F t) p.L
  jet : ∀ t ∈ s.I, ∀ x ∈ p.L, JetBound (closedBall 0 p.A⁻¹) (s.F t) x p.A
  traj : ∀ x ∈ p.L, CTraj s.v (fun t => s.F t x) s.I
  det : s.ConstantDet

lemma Valid.of_rides {s : Stretch p} (le : s.a ≤ s.b) (times : s.I ⊆ Icc 0 Slot.last)
    (h : Rides s.I p.L p.A s.v s.F) (det : s.ConstantDet) : s.Valid :=
  ⟨le, times, h.ni, h.reg, h.jet, h.traj, det⟩

/-- Perturbation estimates (for new velocity `w`). -/
abbrev Admits (w) := Sound s.I (fun t => tube p.L p.b (s.F t)) p.b p.ε (w - s.v)

end Stretch
end Flexible

/-! ## Solver by Picard iteration in labels -/

namespace Stretch

open scoped Matrix Matrix.Norms.Elementwise Topology

variable {p : Budget} (s : Stretch p)

def leg : Leg where
  a := s.a
  b := s.b
  D := 1
  L := p.L
  r := p.r
  m := 1
  M := p.amp
  δ := 1

/-- Pull back the perturbation by the chart, to get the charge
(velocity field in label coordinates). -/
def drift (w : Wind) (t : 𝓡) (x : AsymptoticVector3) :=
  (jacobianWithin univ (s.F t) x)⁻¹ *ᵥ ((w - s.v) t (s.F t x))

/-- Labels in the reference family of the backward motion in field `w`. -/
public def label (w : Wind) := s.leg.solve (s.drift w)

/-- The rerouted trajectories (actual positions). -/
@[expose] public def solve (w : Wind) (t : 𝓡) (x : AsymptoticVector3) :=
  s.F t (s.label w t x)

lemma leg_push (t t' : 𝓡) : s.leg.push t t' = id := by
  funext x
  apply ext3 <;> simp [Leg.push_coords, leg]

lemma leg_lin : s.leg.lin = 0 := by
  funext t x
  simp [Leg.lin, leg]

namespace Valid

variable {s} (h : s.Valid) {x : AsymptoticVector3} {t : 𝓡} {w : Wind}
include h

lemma leg : s.leg.Valid where
  le := h.le
  reg := RegularOn.const 1
  pos _ := one_pos
  anti _ _ _ := le_rfl
  thick := p.thick
  push_mem t _ := by rw [leg_push]; exact mapsTo_id _
  r_pos := p.pos
  ni := NearlyInternalOn.const 1
  nonneg _ _ := zero_le_one
  integral := by
    have lo := h.times (left_mem_Icc.mpr h.le)
    have hi := h.times (right_mem_Icc.mpr h.le)
    change ‖intervalIntegral s.a s.b (fun _ => (1 : 𝓡))‖ ≤ 1
    simpa [intervalIntegral_const] using norm_mono (sub_nonneg.mpr h.le)
      ((sub_le_self _ lo.1).trans hi.2)
  M_nonneg := p.amp_nonneg
  small := by change p.amp * 1 < p.r; simpa using p.small

lemma narrow : ∀ t ∈ s.I, ∀ x ∈ p.L, JetBound (closedBall 0 p.r) (s.F t) x p.A :=
  fun t ht x hx => (h.jet t ht x hx).mono_set (closedBall_subset_closedBall p.width)

/-- Spatial derivatives are jointly NI. -/
lemma smooth : CNIDiff s.F s.I p.L :=
  CNIDiff.of_cjet h.ni h.reg (closedBall_mem_nhds _ p.pos)
    (fun _ hx _ hv _ ht => p.thick.step hx (mem_closedBall_zero_iff.mp hv) ht.le) h.narrow

lemma det_ne (ht : t ∈ s.I) (hx : x ∈ p.L) :
    (jacobianWithin univ (s.F t) x).det ≠ 0 := by
  obtain ⟨_, a, e⟩ := h.det
  rw [e _ ht _ hx]
  exact norm_pos_iff.mp ((inv_pos.mpr p.fee_pos).trans_le a)

/-- The inverse Jacobian costs the fifth power of the fee.
Here it helps to have *constant* determinant. -/
lemma jet_inv (ht : t ∈ s.I) (hx : x ∈ p.L) :
    JetBound (closedBall 0 p.r) (fun y => (jacobianWithin univ (s.F t) y)⁻¹) x (p.A ^ 5) := by
  obtain ⟨d, a, e⟩ := h.det
  have pos := inv_pos.mpr p.fee_pos
  have j := (h.jet _ ht _ hx).cjac pos Subset.rfl
  have c : JetBound (closedBall 0 p.A⁻¹) (fun y => (jacobianWithin univ (s.F t) y).det) x ‖d‖ := by
    apply (JetBound.const d).congr
    exact ((p.thick.isOpen p.pos).eventually_mem hx).mono (e _ ht)
  have i := j.matInv_of_det c (h.det_ne ht hx) (by rw [e _ ht _ hx])
  apply (i.mono_set (closedBall_subset_closedBall p.width)).mono
  rw [show p.A ^ 5 = p.A * (p.A / p.A⁻¹) ^ 2 by simp only [div_inv_eq_mul]; ring]
  exact mul_le_mul_of_nonneg_right (by simpa using inv_anti₀ pos a) (sq_nonneg _)

lemma force (g : s.Admits w) : s.leg.Force (s.drift w) := by
  have m t : MapsTo (s.F t) p.L (tube p.L p.b (s.F t)) :=
    fun _ => mem_tube (p.pos.le.trans p.rad)
  constructor
  · exact (h.smooth.ni_jacobian.matInv (fun _ hp => h.det_ne hp.1 hp.2)).mulVec
      (g.ni.comp (NearlyInternalOn.id.fst.prod h.ni) (fun _ z => ⟨z.1, m _ z.2⟩))
  · intro t ht
    exact (((h.reg _ ht).jacobianWithin_univ (p.thick.isOpen p.pos)).matInv
      (fun _ => h.det_ne ht)).mulVec ((g.reg _ ht).comp (h.reg _ ht) (m t))
  · intro t ht x hx
    rw [show s.leg.m t = 1 by rfl, norm_one, mul_one]
    refine (h.jet_inv ht hx).mulVec ((g.jet t ht _ (m t hx)).comp (f := s.F t) ?_)
    -- Pay for composing the perturbation with the reference map:
    -- narrow its inputs to the slide width.
    exact PositiveOrderJetBound.narrow_ball ((h.jet t ht x hx).map.mono
      (fun _ hz => mem_closedBall_zero_iff.mpr hz)) p.pos p.width p.compose

/-- Use the spatial regularity for a chain rule along moving labels. -/
lemma chain (ht : t ∈ s.I) {y : 𝓡 → AsymptoticVector3} (hx : y t ∈ p.L)
    {z} (hd : HasDerivWithinAt y z s.I t) :
    HasDerivWithinAt (fun u => s.F u (y u))
      (jacobianWithin univ (s.F t) (y t) *ᵥ z + s.v t (s.F t (y t))) s.I t := by
  have d := h.smooth.deriv_touch ht Subset.rfl ((p.thick.isOpen p.pos).mem_nhds hx)
    (continuousWithinAt_const (b := y t)) rfl (hd.sub_const _)
  rw [jacobianWithin_mulVec]
  exact (d.add ((h.traj _ hx).deriv _ ht)).congr_of_mem (fun _ _ => (sub_add_cancel ..).symm) ht

section
variable (g : s.Admits w)
include g

lemma leg_solution : s.leg.Solution (s.drift w) :=
  h.leg.solution (h.force g)

/-- Label motion at each time is a small slide. -/
public lemma slide (ht : t ∈ s.I) : Slide p (s.label w t) where
  reg := (h.leg_solution g).reg t ht
  diff x hx := by
    have d := (h.leg_solution g).diff _ ht _ hx
    rw [leg_push, show s.leg.M * s.leg.δ = p.amp from mul_one _] at d
    exact d

public lemma endpoint (hx : x ∈ p.L) :
    s.label w s.b x = x := (h.leg_solution g).endpoint _ hx

public lemma ni_solve : NearlyInternalOn (Function.uncurry (s.solve w)) (s.I ×ˢ p.L) :=
  h.ni.comp (NearlyInternalOn.id.fst.prod (h.leg_solution g).ni)
    (fun _ z => ⟨z.1, (h.slide g z.1).maps z.2⟩)

public lemma reg_solve (ht : t ∈ s.I) : RegularOn (s.solve w t) p.L :=
  (h.reg t ht).comp (h.slide g ht).reg (h.slide g ht).maps

/-- Rerouted paths follow the new velocity. -/
public lemma traj_solve (hx : x ∈ p.L) : CTraj w (fun t => s.solve w t x) s.I := by
  refine ⟨(h.ni_solve g).comp (NearlyInternalOn.id.prod (.const x))
    (fun _ t => ⟨t, hx⟩), fun t ht => ?_⟩
  have d := ((h.leg_solution g).traj _ hx).deriv _ ht
  rw [leg_lin, zero_add] at d
  change HasDerivWithinAt (fun t => s.label w t x) (s.drift w t (s.label w t x)) _ _ at d
  have m := (h.slide g ht).maps hx
  have c := h.chain ht m d
  rw [drift, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (h.det_ne ht m).isUnit,
    Matrix.one_mulVec, Pi.sub_apply, Pi.sub_apply, sub_add_cancel] at c
  exact c

end

/-- New paths with an additional slide at endpoint (e.g. to mate with
a continuation). -/
public lemma rerouted
    (sound : Sound s.I (fun t => tube p.L p.A⁻¹ (s.F t)) p.A⁻¹ p.A s.v)
    (g : s.Admits w) {f} (k : Slide p f) {C : ℝ} (high : p.A ≤ C) (rad : C⁻¹ ≤ p.r) :
    Rides s.I p.L C w (fun t x => s.solve w t (f x)) where
  ni := (h.ni_solve g).comp (NearlyInternalOn.id.fst.prod
    (k.reg.ni.comp NearlyInternalOn.id.snd (fun _ z => z.2))) (fun _ z => ⟨z.1, k.maps z.2⟩)
  reg _ ht := (h.reg_solve g ht).comp k.reg k.maps
  jet _ ht _ hx :=
    let j := (h.slide g ht).comp k
    (((h.narrow _ ht _ (j.maps hx)).comp (j.jet hx)).mono_set
      (closedBall_subset_closedBall rad)).mono high
  sound := by
    have j := g.add (sound.mono Subset.rfl (fun _ _ => tube_mono p.buffer) p.buffer le_rfl)
    rw [sub_add_cancel, max_eq_right p.error] at j
    have b := rad.trans p.rad
    refine j.mono Subset.rfl ?_ b high
    rintro t ht _ ⟨x, hx, hy⟩
    exact ⟨_, (h.slide g ht).maps (k.maps hx), closedBall_subset_closedBall b hy⟩
  traj _ hx := h.traj_solve g (k.maps hx)

/-- Disc dependence by composing with the chart. -/
public lemma disc {u : 𝓡 → Wind} {y : 𝓡 → AsymptoticVector3}
    (g : ∀ z, ‖z‖ < 1 → s.Admits (u z))
    (gd : ∀ t ∈ s.I, ∀ x ∈ p.L, Disc (fun z => u z t (s.F t x)))
    (hy : Disc y) (h0 : y 0 ∈ p.L) (hb : ∀ z, ‖z‖ < 1 → ‖y z - y 0‖ ≤ p.r)
    (t) (ht : t ∈ s.I) :
    Disc (fun z => s.solve (u z) t (y z)) := by
  have m : Disc (fun z => s.label (u z) t (y z)) :=
    h.leg.disc (fun z hz => h.force (g z hz))
      (fun t ht x hx => (Disc.const _).mulVec ((gd t ht x hx).sub (.const _)))
      hy h0 hb _ ht
  have slide := h.slide (g 0 (by simp)) ht
  refine arc_eval m p.pos ?_ (p.thick _ (slide.maps h0))
    (fun _ _ => h.reg t ht) (fun _ _ => h.narrow t ht) (fun _ _ => Disc.const _)
  intro z hz
  have mem := p.thick.mem h0 (hb z hz)
  refine um_trans (((h.slide (g z hz) ht).diff _ mem).norm.trans p.small.le)
    (um_trans (hb z hz) ?_)
  rw [norm_sub_rev]
  exact (slide.diff _ h0).norm.trans p.small.le

/-- Lipschitz comparison in label coordinates. -/
lemma compare {v} (f : s.Admits v) (g : s.Admits w) {δ} (d : 0 ≤ δ)
    (diff : ∀ t ∈ s.I, ∀ x ∈ p.L, ‖v t (s.F t x) - w t (s.F t x)‖ ≤ δ)
    (ht : t ∈ s.I) (hx : x ∈ p.L) {y} (hy : y ∈ p.L)
    (k : ‖x - y‖ ≤ p.A ^ 5 * δ) :
    ‖s.label v t x - s.label w t y‖ ≤ p.A ^ 5 * δ := by
  have a := pow_nonneg p.fee_pos.le 5
  have e := h.leg.compare (h.force f) (h.force g) (mul_nonneg a d)
  rw [show s.leg.δ = 1 by rfl, mul_one] at e
  refine (e ?_ _ ht _ hx _ hy).trans (max_le k le_rfl)
  intro t ht x hx
  simp only [drift, Pi.sub_apply]
  rw [← Matrix.mulVec_sub, sub_sub_sub_cancel_right, show s.leg.m t = 1 by rfl, norm_one, mul_one]
  exact (norm_mulVec_le ..).trans
    (mul_le_mul (h.jet_inv ht hx).norm (diff t ht x hx) (norm_nonneg _) a)

lemma label_self (g : s.Admits s.v) (ht : t ∈ s.I) (hx : x ∈ p.L) :
    s.label s.v t x = x := by
  have e := (h.leg_solution g).finer _ hx 0 le_rfl (by intros; simp [drift]) _ ht
  rwa [leg_push, id_eq, zero_mul, norm_le_zero_iff, sub_eq_zero] at e

end Valid
end Stretch

/-! ## Specialize for perturbing the return diagnosis -/

variable [p : Params]

omit [Params] in
lemma zero_mem : 0 ∈ childTimes := left_mem_Icc.mpr enter_pos.le

variable [FarApart]

abbrev rad := (fee 268)⁻¹

abbrev budget : Budget where
  L := coveBall
  A := fee 266
  b := (fee 267)⁻¹
  ε := (fee 270)⁻¹
  r := rad
  thick := Thick.closedBall (by trop [])
  one_le := by trop []
  nonneg := by trop []
  error := by trop []
  buffer := by trop []
  pos := by trop []
  rad := by trop []
  compose := by trop []
  small := by trop []

namespace Slide

variable {f : AsymptoticVector3 → AsymptoticVector3} (h : Slide budget f) {x y : AsymptoticVector3}
include h

lemma delta (hx : x ∈ coveBall) (hy : y ∈ coveBall) :
    ‖(f x - f y) - (x - y)‖ ≤ wi 0.5 * ‖x - y‖ := by
  have a := lip_jet budget.pos budget.thick (h.reg.sub RegularOn.id) h.diff hx hy
  rw [sub_sub_sub_comm, mul_comm]
  exact a.trans (mul_le_mul_of_nonneg_left (by trop []) (norm_nonneg _))

lemma lip (hx : x ∈ coveBall) (hy : y ∈ coveBall) :
    ‖f x - f y‖ ≤ ‖x - y‖ := by
  exact um_pass ((h.delta hx hy).trans
    (mul_le_of_le_one_left (norm_nonneg _) (by trop []))) le_rfl

/-- Sliding the diagnostic. Only its new determinant is needed as side condition.
Compare pairs of labels in `tangent`: use smallness of the *separation
change*, together with the Lipschitz bound on the slide. -/
lemma cove {l : Shore} {B} (k : Cove l B)
    (d : ∀ x ∈ coveBall, (jacobianWithin univ (B ∘ f) x).det = (Nscl ^ 3)⁻¹) :
    Cove l (B ∘ f) where
  reg := k.reg.comp h.reg h.maps
  jet x hx := (k.jet _ (h.maps hx)).comp ((h.jet hx).narrow_ball (Real.exp_pos _)
    (by trop []) (by rw [div_mul_cancel₀ _ budget.pos.ne']))
  det := d
  lip hx hy := (k.lip (h.maps hx) (h.maps hy)).trans
    (mul_le_mul_of_nonneg_left (h.lip hx hy) (norm_nonneg _))
  tangent {x y} hx hy := by
    refine um_trans ((k.tangent (h.maps hx) (h.maps hy)).trans
      (mul_le_mul_of_nonneg_left (h.lip hx hy)
        (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))) ?_
    rw [← smul_sub, ← plane_sub, norm_smul, mul_comm (wi 0.5), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_plane_le _).trans (h.delta hx hy)) (norm_nonneg _)
  center := by
    refine um_stay k.center ?_
    rw [← plane_sub]
    refine ((norm_plane_le _).trans ((k.lip (h.maps zero_mem_coveBall) zero_mem_coveBall).trans ?_))
    rw [mul_comm (e 170)⁻¹]
    exact mul_le_mul_of_nonneg_left
      ((h.diff _ zero_mem_coveBall).norm.trans (by trop [])) (norm_nonneg _)
  thin hx := k.thin (h.maps hx)

end Slide

namespace Stretch

variable {s : Stretch budget}

namespace Valid

variable (h : s.Valid) {t : 𝓡} {x y : AsymptoticVector3}
include h

/-- Error readout: coming back to physical space costs a fee increase. -/
lemma pass {δ} (ht : t ∈ s.I) (hx : x ∈ coveBall) (hy : y ∈ coveBall)
    (d : 0 ≤ δ) (k : ‖x - y‖ ≤ budget.A ^ 5 * δ) :
    ‖s.F t x - s.F t y‖ ≤ fee 270 * δ := by
  refine (lip_jet budget.pos budget.thick (h.reg t ht) (h.narrow t ht) hx hy).trans ?_
  refine (mul_le_mul_of_nonneg_right k (div_nonneg budget.fee_pos.le budget.pos.le)).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (show budget.A ^ 5 * (fee 266 / rad) ≤ fee 270 by trop []) d

end Valid
end Stretch

/-! ## Combining the solves at issue. -/

structure Input where
  c : Chart
  v : Wind
  w : Wind

namespace Input

variable (i : Input)

abbrev parent : Stretch budget := ⟨tBack, 1, i.v, i.c.parent⟩

abbrev child : Stretch budget := ⟨0, tEnter, i.w, i.c.child⟩

abbrev abides := Admits i.c i.v i.w

abbrev handoff (w) := i.child.label w 0

/-- Combined rerouting: to arrive with the desired final label, compose the
parent rerouting with the appropriate handoff computed from the child. -/
def route (v w : Wind) : Chart where
  parent t x := i.c.parent t (i.parent.label v t (i.handoff w x))
  child t x := i.c.child t (i.child.label w t x)

abbrev valid (l) := Diagnoses (fee 266) l i.v i.w i.c

variable {i} {l : Shore} (h : i.valid l)
include h

lemma pbase : i.parent.Valid :=
  .of_rides watch.back_one.le parent_subset_Icc h.parent
    ⟨_, by trop [], (Diagnoses.volumes h (Real.exp_pos _)).parent⟩

lemma cbase : i.child.Valid :=
  .of_rides enter_pos.le child_subset_Icc h.child
    ⟨_, by trop [], (Diagnoses.volumes h (Real.exp_pos _)).child⟩

variable {v w v' w' : Wind}

lemma diagnoses (g : i.abides v w) :
    Diagnoses (fee 269) l v w (i.route v w) := by
  have p := pbase h
  have c := cbase h
  have high : budget.A ≤ fee 269 := by trop []
  have radius : (fee 269)⁻¹ ≤ budget.r := by trop []
  have m : Slide budget (i.handoff w) := c.slide g.child zero_mem
  have pp := p.rerouted h.parent.sound g.parent m high radius
  have cc := c.rerouted h.child.sound g.child id_slide high radius
  have issue x (hx : x ∈ coveBall) :
      (i.route v w).parent 1 x = Nscl⁻¹ • (i.route v w).child 0 x := by
    change i.c.parent 1 (i.parent.label _ i.parent.b _) = _
    rw [p.endpoint g.parent (m.maps hx)]
    exact h.issue _ (m.maps hx)
  have arrival x (hx : x ∈ coveBall) :
      (i.route v w).child tEnter x = rSide • x := by
    change i.c.child tEnter (i.child.label _ i.child.b _) = _
    rw [c.endpoint g.child hx]
    exact h.arrival _ hx
  refine ⟨pp, cc, ?_, ?_, issue, arrival, ?_⟩
  · exact fun t ht _ hx =>
      h.parent_loc t ht _ ((p.slide g.parent ht).maps (m.maps hx))
  · exact fun t ht _ hx => h.child_loc t ht _ ((c.slide g.child ht).maps hx)
  · exact ((p.slide g.parent back_mem).comp m).cove h.cove
      (Chart.volumes (c := i.route v w)
        (pp.preserved (Real.exp_pos _) isOpen_coveBall)
        (cc.preserved (Real.exp_pos _) isOpen_coveBall) issue arrival).inverse

lemma lip (g : i.abides v w) (g' : i.abides v' w') {δ} (r : Close i.c v w v' w' δ) :
    ChartDist (i.route v w) (i.route v' w') (fee 270 * δ) := by
  have p := pbase h
  have c := cbase h
  have d := (norm_nonneg _).trans (r.child _ zero_mem _ zero_mem_coveBall)
  have child t (ht : t ∈ childTimes) x (hx : x ∈ coveBall) :=
    c.compare g.child g'.child d r.child ht hx hx
      (by rw [sub_self, norm_zero]; exact mul_nonneg (pow_nonneg budget.fee_pos.le _) d)
  -- For chaining we have kept the child error in label units.
  constructor
  · intro t ht x hx
    have m := (c.slide g.child zero_mem).maps hx
    have m' := (c.slide g'.child zero_mem).maps hx
    exact p.pass ht ((p.slide g.parent ht).maps m) ((p.slide g'.parent ht).maps m') d
      (p.compare g.parent g'.parent d r.parent ht m m' (child _ zero_mem x hx))
  · exact fun t ht x hx =>
      c.pass ht ((c.slide g.child ht).maps hx) ((c.slide g'.child ht).maps hx) d
        (child t ht x hx)

lemma perturbed : Perturbed i.c l i.v i.w i.route where
  diagnoses := diagnoses h
  lip g g' r := lip h g g' r
  near {v w δ} g r := by
    -- Compare against zero perturbation: it gives the original paths
    -- on labels (the movement in labels solves the zero field).
    have s : i.abides i.v i.w := by
      constructor <;> rw [sub_self] <;> exact Sound.zero (inv_pos.mpr (Real.exp_pos _)).le
    have k := lip h s g r
    have e t (ht : t ∈ childTimes) x (hx : x ∈ coveBall) :
        i.child.label i.w t x = x := (cbase h).label_self s.child ht hx
    constructor
    · intro t ht x hx
      have z := k.parent t ht x hx
      have a : i.parent.label i.v t x = x := (pbase h).label_self s.parent ht hx
      change ‖i.c.parent t (i.parent.label _ _ (i.child.label _ 0 _)) - _‖ ≤ _ at z
      rwa [e _ zero_mem x hx, a] at z
    · intro t ht x hx
      have z := k.child t ht x hx
      change ‖i.c.child t (i.child.label _ _ _) - _‖ ≤ _ at z
      rwa [e t ht x hx] at z

end Input
end Relay

/-- Recompute returns after small changes to the fields in either frame. -/
public theorem Diagnoses.perturb [Params] [FarApart] {l : Shore} {v w c}
    (h : Diagnoses (fee 266) l v w c) :
    ∃ c', Perturbed c l v w c' :=
  ⟨_, Relay.Input.perturbed (i := ⟨c, v, w⟩) h⟩

end HarmonicTransfer.Return

end

end OAI.MathematicalPhysics.NavierStokes
