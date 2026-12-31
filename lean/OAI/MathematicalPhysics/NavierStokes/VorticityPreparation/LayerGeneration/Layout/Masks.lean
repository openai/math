module

import OAI.Analysis.NormEstimates.ProductBound.FiniteProduct
public import OAI.Analysis.Calculus.JetBounds.Special
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.Layout.Profile

/-! # Interior masks

Positive temperature defines the aperture. Tiny temperatures near its
edge can be quenched while preserving the plateau; this leaves the
actual pushed mask compactly supported in the domain modulo periods.
We use smooth boxes also, besides the given masks of the Ward.

-/

open OAI.Analysis.Calculus.JetBounds OAI.Analysis.IncompressibleFlow.VolumePreserving
open OAI.Analysis.NormEstimates OAI.Analysis.VectorCalculus

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Layout

open Set Filter Metric VortexLayer VortexWinding
open scoped Real Topology ContDiff FastVector

/-- Certificate for model-coordinate temperatures. -/
structure Mask (p : TierBudgets) (f : R3 → ℝ) (P : ℝ) : Prop where
  range (x) : f x ∈ Icc 0 1
  periodic (x k) : f (x + period k) = f x
  jet (k x) : JetBoundAt k 2 (p.tierBudget 35000)⁻¹ f x P

variable {p : TierBudgets}

namespace Mask
variable {f g : R3 → ℝ} {P Q : ℝ}

theorem mono (h : Mask p f P) (hp : P ≤ Q) : Mask p f Q :=
  ⟨h.range, h.periodic, fun k x => (h.jet k x).weaken hp⟩

theorem continuous (h : Mask p f P) : Continuous f :=
  continuous_iff_continuousAt.mpr fun x => (h.jet 0 x).smooth.continuousAt

theorem mul (h : Mask p f P) (b : Mask p g Q) :
    Mask p (fun x => f x * g x) (P * Q) where
  range x := ⟨mul_nonneg (h.range x).1 (b.range x).1,
    ProductBound.le_one (h.range x).2 (b.range x).1 (b.range x).2⟩
  periodic x k := by rw [h.periodic, b.periodic]
  jet k x := (h.jet k x).mul (b.jet k x)

theorem compl (h : Mask p f P) : Mask p (fun x => 1 - f x) (1 + P) where
  range x := ⟨sub_nonneg.mpr (h.range x).2, sub_le_self _ (h.range x).1⟩
  periodic x k := by rw [h.periodic]
  jet k x := by simpa using (JetBoundAt.const 1).sub (h.jet k x)

end Mask

theorem Rate.into {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G} {x r A k B} (h : Rate f x r A)
    (t : JetBoundAt k 2 A g (f x) B) :
    JetBoundAt k 2 r (fun y => g (f y)) x B :=
  t.comp' (h.c k) (h.high k)

/-! ### Boxes with a fixed margin -/

namespace Mask

def strip (a r x : ℝ) := cutBall a (0.98 * r) r x

/-- Mask for a tube centered horizontally at `c`, with 2% margin. -/
def box (c r : ℝ) (x : R3) := strip c r (x 0) * strip 0 1 (x 1)

variable {c r : ℝ}

private theorem gap (hr : 0 < r) : 0.98 * r < r := mul_lt_of_lt_one_left hr (by norm_num)

private theorem isStrip (i : Fin 3) (hr : (p.tierBudget 34000)⁻¹ ≤ r)
    (s : ∀ x k, (x + period k) i = x i) : Mask p (fun x : R3 => strip c r (x i)) 36 where
  range _ := ⟨cutBall_nonneg, cutBall_le_one⟩
  periodic x k := by rw [s]
  jet k x := by
    let L : R3 →L[ℝ] ℝ := EuclideanSpace.proj i
    have hl : ‖L‖ ≤ 1 :=
      L.opNorm_le_bound zero_le_one (fun x => by rw [one_mul]; exact abs_entry x i)
    have j := Rate.clm L x (by bill [] : 0 < (p.tierBudget 35000)⁻¹)
    refine (j.weaken ?_).into (jetAt_cutBall (by bill [hr]) (gap (by bill [hr])))
    rw [show r - _ = 0.02 * r by ring]
    bill [hr, hl]

theorem isBox (hr : (p.tierBudget 34000)⁻¹ ≤ r) : Mask p (box c r) (36 * 36) :=
  (isStrip 0 hr (by simp)).mul (isStrip 1 (by bill []) (by simp))

private theorem of_strip (hr : 0 < r) {x} (h : strip c r x ≠ 0) : |x - c| ≤ r :=
  tsupport_cutBall (by positivity) (gap hr) (subset_tsupport _ h)

theorem of_box (hr : 0 < r) {x} (h : box c r x ≠ 0) : |x 0 - c| ≤ r ∧ |x 1| ≤ 1 :=
  ⟨of_strip hr (left_ne_zero_of_mul h), by simpa using of_strip one_pos (right_ne_zero_of_mul h)⟩

theorem box_eq (hr : 0 < r) {x : R3} (hx : |x 0 - c| ≤ 0.98 * r) (hy : |x 1| ≤ 0.98) :
    box c r x = 1 := by
  rw [box, strip, strip, cutBall_one (gap hr) hx, cutBall_one (gap one_pos), mul_one]
  simpa [Real.dist_eq]

end Mask

/-! ### Masked flat bodies -/

theorem hot_one {B : Flat} {x} (h : B.warm (B.model x) = 1) : B.hot x = 1 := by
  rw [Flat.hot, h, Flat.quench_one]

structure Body (p : TierBudgets) (B : Flat) : Prop where
  one : 1 ≤ B.r
  size : Within (p.tierBudget 34000) B.d 1
  mask : Mask p B.warm (p.tierBudget 35000)
  region : B.D ⊆ region

namespace Body
variable {B : Flat} (h : Body p B)
include h

theorem shape : Shape B where
  r := one_pos.trans_le h.one
  d := by bill [h.size]
  region := h.region
  open_D := isOpen_lt continuous_const h.mask.continuous
  periodic x k := by simp [Flat.D, h.mask.periodic]

theorem hot_range (x) : B.hot x ∈ Icc 0 1 :=
  let t := h.mask.range (B.model x)
  let q := Flat.quench_bounds t.1
  ⟨q.1, q.2.trans t.2⟩

theorem hot_periodic : ZPer B.per B.hot := by
  intro x
  rw [Flat.hot, Flat.hot, h.shape.model_zper, h.mask.periodic]

theorem hot_inside : tsupport B.hot ⊆ B.dom := by
  let S := {x | 0.01 ≤ B.warm (B.model x)}
  have hs : IsClosed S := isClosed_le continuous_const (h.mask.continuous.comp B.model.continuous)
  have e : Function.support B.hot ⊆ S :=
    fun _ hx => le_of_not_gt fun h => hx (Flat.quench_zero h.le)
  intro x hx
  exact (by norm_num : (0 : ℝ) < 0.01).trans_le (closure_minimal e hs hx)

theorem quench_jet (k x) :
    JetBoundAt k 2 (p.tierBudget 36000)⁻¹ (Flat.quench ∘ B.warm) x (p.tierBudget 36000) := by
  have a := Rate.of_jet (by bill []) (fun k => h.mask.jet k x)
  have b : Rate (fun y => 100 * B.warm y - 1) x (p.tierBudget 36000)⁻¹ (1 / 2048) :=
    ((a.smul 100).add_const (-1)).shrink (by bill [])
  exact (((h.mask.jet k x).shrink (by bill [])).mul
    (b.into (jetAt_smoothTransition _))).weaken (by bill [])

theorem hot_jet (k) (r : ℝ) (hr : B.r ≤ r) (x y : R3) :
    JetBoundAt k 2 (p.geo⁻¹ * (B.r / r)) (fun z => B.hot (x + axis r z)) y p.geo := by
  simp only [Flat.hot, map_add, Flat.model, zoom_zoom]
  exact (((Rate.clm _ y (by bill [h.one, hr])).const_add _).weaken
    (by bill [h.one, h.size, hr])).into ((h.quench_jet k _).weaken (by bill []))

theorem interior (R F) : (B.chart R F).Interior (tsupport B.hot) where
  closed := isClosed_tsupport _
  subset := h.hot_inside
  periodic := by
    let g := Homeomorph.addRight (B.per • ez)
    intro x
    change (x ∈ g ⁻¹' tsupport B.hot) = (x ∈ tsupport B.hot)
    rw [← tsupport_comp_eq_preimage, show B.hot ∘ g = B.hot from funext h.hot_periodic]

end Body

/-! ### Mask choices -/

namespace Venue
variable (v : Venue)

theorem mask : Mask v.p v.w.warm (v.p.tierBudget 35000) where
  range := v.ward.warm_range
  periodic := v.ward.warm_shift
  jet k x := ((v.ward.warm_jet k x).shrink (by bill [])).weaken (by bill [])

theorem bodyT : Body v.p v.T :=
  ⟨by bill [], by bill [], v.mask, v.zone⟩

theorem bodyU : Body v.p v.U :=
  ⟨by bill [], by bill [], v.mask, v.zone⟩

/-- Pillar covering the pilot parking ball by its plateau. -/
def pilot :=
  Flat.mk (v.p.tierBudget 33000) 1 v.w.warm

@[scoped trop_rule] theorem pilot_d : v.pilot.d = v.p.tierBudget 33000 := rfl

theorem pilot_body : Body v.p v.pilot :=
  ⟨le_rfl, by bill [], v.mask, v.zone⟩

def pilotCenter := v.p.pilot - v.pilot.d • volumeCoordinates 0

def hang (x) := v.pilotCenter + v.pilot.place x

theorem pilot_cover : closedBall v.p.pilot (v.p.tierBudget 32000) ⊆
    v.hang '' {x | v.pilot.hot x = 1} := by
  intro x hx
  have hz : (v.pilot.d)⁻¹ • (x - v.p.pilot) + volumeCoordinates 0 ∈
      closedBall (volumeCoordinates 0) (v.p.tierBudget 0)⁻¹ := by
    rw [mem_closedBall, dist_eq_norm_sub, add_sub_cancel_right, norm_smul, ← dist_eq_norm_sub]
    bill [mem_closedBall.mp hx]
  obtain ⟨y, hy, he⟩ := v.purse.open_zero hz
  refine ⟨v.pilot.label y, ?_, ?_⟩
  · apply hot_one
    rw [v.pilot_body.shape.model_label]
    apply v.warm false
    rw [show Twin.location false = 0 from rfl, sub_zero]
    exact ctube_mono (by norm_num) (by norm_num) (tube_subset_ctube hy)
  · rw [hang, pilotCenter, Flat.place, v.pilot_body.shape.model_label, he, smul_add,
        smul_inv_smul₀ (by bill [])]
    abel

theorem pilot_dist {x} (hx : x ∈ v.pilot.dom) :
    dist (v.hang x) v.p.pilot ≤ v.p.tierBudget 34000 := by
  rw [dist_eq_norm_sub, hang, pilotCenter, Flat.place,
    show ∀ a b c : R3, a - b + c - a = c - b by intros; abel, ← smul_sub, norm_smul]
  have g := v.purse.size 0 (by constructor <;> norm_num)
  refine (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _)).trans ?_
  bill [g, v.purse.size _ (v.pilot_body.region hx)]

/-! ### Wings

Room centers are 0 and 4. Use two wings *outward*;
they can be carried simultaneously by the same ferry without touching
even the bridges in the image of the split body.
-/

def wingCenter (b) := Twin.location b + Rigging.stepOut b

private theorem wing_center (b) : wingCenter b 1 = 0 := by
  cases b <;> simp [wingCenter, Twin.location, Rigging.stepOut]

def wingMask (b) := Mask.box (wingCenter b 0) 0.32

/-- The two wings as one body, sharing mask and cutoff estimates. -/
def wing :=
  Flat.mk v.U.d v.U.r (fun x => 1 - (1 - wingMask false x) * (1 - wingMask true x))

theorem wing_room (b) {x} (hx : v.U.model x - wingCenter b ∈ ctube 0.313 0.313) :
    v.wing.hot x = 1 := by
  apply hot_one
  have k : |v.U.model x 1| ≤ 0.313 := by simpa [wing_center] using hx.2
  have e : wingMask b (v.U.model x) = 1 :=
    Mask.box_eq (by norm_num) (hx.1.trans (by norm_num)) (k.trans (by norm_num))
  change 1 - (1 - wingMask false (v.U.model x)) * (1 - wingMask true (v.U.model x)) = 1
  cases b <;> rw [e] <;> simp

private theorem wing_on {x} (hx : x ∈ v.wing.D) :
    v.w.warm x = 1 ∧ x 0 ∈ Ferry.board := by
  obtain ⟨b, hb⟩ : ∃ b, wingMask b x ≠ 0 := by
    by_contra! h
    change 0 < 1 - (1 - wingMask false x) * (1 - wingMask true x) at hx
    simp [h] at hx
  obtain ⟨a, y⟩ := Mask.of_box (by norm_num) hb
  constructor
  · apply v.warm b
    have s : |wingCenter b 0 - Twin.location b 0| ≤ 0.65 := by
      simp [wingCenter]
      cases b <;> norm_num [Rigging.stepOut]
    have e : Twin.location b 1 = 0 := by cases b <;> rfl
    refine ⟨?_, by simpa [e] using y⟩
    exact (abs_sub_le (x 0) (wingCenter b 0) _).trans ((add_le_add a s).trans (by norm_num))
  · have h : x 0 ∈ closedBall (wingCenter b 0) 0.32 := a
    rw [Real.closedBall_eq_Icc] at h
    cases b
    · refine .inl (Icc_subset_Icc ?_ ?_ h) <;> norm_num [wingCenter, Twin.location, Rigging.stepOut]
    · refine .inr (Icc_subset_Icc ?_ ?_ h) <;> norm_num [wingCenter, Twin.location, Rigging.stepOut]

theorem wing_hot {x} (hx : x ∈ v.wing.dom) : v.U.hot x = 1 :=
  hot_one (v.wing_on hx).1

theorem wing_board {x} (hx : x ∈ v.wing.dom) : v.U.model x 0 ∈ Ferry.board :=
  (v.wing_on hx).2

private theorem wing_zone : v.wing.D ⊆ v.w.zone :=
  fun _ hx => show 0 < v.w.warm _ from (v.wing_on hx).1.symm ▸ one_pos

theorem wing_dom : v.wing.dom ⊆ v.U.dom := fun _ hx => v.wing_zone hx

theorem wing_clear {x} (hx : x ∈ v.T.dom) : v.bind x ∉ v.wing.dom := by
  intro h
  obtain ⟨l, r⟩ := (v.bind_heart hx).2.1
  exact (v.wing_board h).elim (fun a => (l.trans a.2).not_gt (by norm_num))
    (fun b => (b.1.trans r).not_gt (by norm_num))

theorem wing_body : Body v.p v.wing :=
  ⟨v.bodyU.one, v.bodyU.size,
   (((Mask.isBox (by bill [])).compl.mul (Mask.isBox (by bill [])).compl).compl).mono (by bill []),
   v.wing_zone.trans v.zone⟩

/-! ### Final parking before replay -/

theorem native_size {x} (hx : x ∈ v.U.dom) : ‖v.U.place x‖ ≤ v.p.tierBudget 30100 := by
  rw [Flat.place, norm_smul]
  bill [v.purse.size _ (v.zone hx)]

/-- Parking step starting with data in its native large body.
Use the ferry to park the wings, then turn the passengers
that did not board (the data needed for replay). -/
structure Parks (F : Motion) : Prop where
  free : Free F (v.p.tierBudget 32500)
  replay (x) : x ∈ v.T.dom →
    F 1 (v.U.place (v.bind x)) = v.stack v.is 1 (cyc3 (v.T.place x))
  far (x) : x ∈ v.wing.dom → v.p.tierBudget 31000 ≤ ‖F 1 (v.U.place x)‖

theorem parks : ∃ F, v.Parks F := by
  obtain ⟨G, g, e⟩ := v.purse.ferries v.U.d (v.p.tierBudget 32000) (by bill [])
  obtain ⟨F, f, c⟩ := v.purse.turn
  have h x (hx : x ∈ v.U.dom) : ‖v.U.place x‖ ≤
    v.p.tierBudget 32000 / 10 := by bill [v.native_size hx]
  have r x : v.U.place x 0 / v.U.d = v.U.model x 0 := mul_div_cancel_left₀ _ (by bill [])
  refine ⟨_, (g.trans f).mono (by bill []), fun x hx => ?_, fun x hx => ?_⟩
  · have k := v.bind_mapsTo hx
    rw [Motion.trans_apply, (e _ (h _ k)).2, c _ (by bill [v.native_size k]),
      v.bind_place hx, v.roll_stack]
    rw [r]; exact .inl (v.bind_heart hx).2.1
  · have k := v.wing_dom hx
    let z : R3 := v.p.tierBudget 32000 • unitVec 0
    have nz : ‖z‖ = v.p.tierBudget 32000 := by rw [norm_smul, norm_unitVec]; bill []
    have large : v.p.tierBudget 31000 < ‖v.U.place x + z‖ := by
      have l := norm_sub_le (v.U.place x + z) (v.U.place x)
      rw [add_sub_cancel_left] at l
      bill [nz, l, v.native_size k]
    rw [Motion.trans_apply, (e _ (h _ k)).1 (by rw [r]; exact v.wing_board hx),
      f.fixed large]
    exact large.le

end Venue

end VorticityPreparation.LayerGeneration.Layout

end

end OAI.MathematicalPhysics.NavierStokes
