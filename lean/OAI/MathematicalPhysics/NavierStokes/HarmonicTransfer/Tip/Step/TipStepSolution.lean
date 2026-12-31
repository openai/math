module

import Mathlib.Analysis.Calculus.Deriv.Prod
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.IntegratedTrek
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Tip.Step.Tangent
public import OAI.Analysis.Harmonic.SolidHarmonic.NearlyInternalCalculus
import OAI.Analysis.AsymptoticField.Stress.Bounds
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Dynamics.Tame
public import OAI.Analysis.AsymptoticField.Material

/-!
# Finishing the tip step solver

Paper II A5. From label trajectories to a verified physical
solution. Finally this supplies a solver and engine with all
guarantees.

## Returning to physical coordinates

Fields in a slice are easy to express, regular, and tame on plots in
moving coordinates. For the passage to a genuine solution we also need
*spacetime* regularity of the fields in fixed coordinates. And we want
them tame even on trial plots, after an affordable restriction of the
parameter disc.

We argue by Taylor expansion. Physical fields and **all their spatial
derivatives** are analytic on moving plots, by inversion of just the
coordinate Jacobian. So their Taylor series gives analytics at fixed
points too, with cost; we only need coarse spatial Cauchy estimates.
-/

open OAI.Analysis.AsymptoticField AnalyticDisc
open PlanarIsometry
open SeparatedParameters Signature
open Stress OAI.Analysis.Harmonic.SolidHarmonic
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped Hyperfinite OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace HarmonicTransfer.Tip.Step

open Analysis.AsymptoticField Set Function Filter Engine Metric
open scoped Matrix Matrix.Norms.Elementwise Topology

section

variable [Scale]

section

def Slice.photo (f : Slice) (x : AsymptoticVector3) := (f.raw x, f.ink x)

variable [Params] [FarApart] {r R : ℝ} {s : Shape} {f : Slice}

namespace Sound

variable (h : Sound s r R f)
include h

theorem ink (x) : f.ink (f.Φ x) = f.q x :=
  congrArg f.q (h.chart.left x)

theorem W (x) : f.raw.W (f.Φ x) = f.stringVector x :=
  congrArg f.stringVector (h.chart.left x)

theorem a (x) : f.raw.a (f.Φ x) = f.a x :=
  congrArg Tag.a (h.ink x)

theorem pushed : Push f.Φ f.ω f.raw.ω :=
  h.chart.pushed h.good h.splits

theorem string_stamp : Stamp s (de 1) f.stringVector where
  reg := (h.film.reg.fst.apply 1).smul h.span_regular
  supp x hx := by
    rw [Slice.stringVector, h.film.supp hx]
    exact zero_smul _ _
  co x hx := (((h.film.co hx).fst.apply 1).smul (h.span_co hx)).mono
    (by trop [h.rate.pose, h.rate.pos, (h.good.box hx).horiz_le])

theorem photo_regular : Regular f.photo :=
  let hi : Regular f.ink := h.film.reg.comp h.chart.regInv (mapsTo_univ ..)
  (h.pushed.reg.prod ((h.string_stamp.reg.comp h.chart.regInv
    (mapsTo_univ ..)).prod (hi.fst.apply 0))).prod hi

theorem photo_jet (x) : JetBound (box (de (-610))) f.photo x cost :=
  let hm := (h.chart.inv_map x).mono (box_mono (show _ ≤ de (-200) from by trop []))
  let hi := (h.film.jet h.good (by trop []) _).comp hm
  let hs := (h.string_stamp.jet h.good (by trop []) _).comp hm
  (((h.chart.vort_jet h.good h.splits x).prod (hs.prod (hi.fst.apply 0))).prod hi).mono
    (by trop [])

theorem outside {x} (hx : 1 < ‖x‖) : f.photo x = 0 := by
  obtain ⟨x, rfl⟩ := h.chart.bijective.2 x
  have hm : ¬s.mark x := fun hm => hx.not_ge ((h.chart.unit _).mpr (h.good.norm_le hm))
  change ((f.raw.ω _, f.raw.W _, f.raw.a _), _) = _
  rw [h.pushed.outside _ hx, h.W, h.a, h.ink, h.string_stamp.supp hm, h.a_stamp.supp hm,
    h.film.supp hm]
  rfl

end Sound

theorem Batch.photo {J : Type} {J₀ : ℕ → Type} [Model J J₀] {S : Set J}
    {s : J → Shape} {f : J → Slice} (h : Batch S s r R f) :
    NearlyInternalOn (fun p => (f p.1).photo p.2) (S ×ˢ univ) := by
  have hΦ : ∀ j ∈ S, ∃ s r R, Chart s r R (f j).Φ :=
    fun j hj => ⟨_, _, _, (h.sound j hj).chart⟩
  have hn := NearlyInternalOn.id.fst.prod (Chart.invNI hΦ h.Φ)
  have hi := h.q.comp hn (fun _ hp => ⟨hp.1, trivial⟩)
  have hs := h.span.comp hn (fun _ hp => ⟨hp.1, trivial⟩)
  have hw := Chart.vortNI (ω := fun j => (f j).ω) hΦ h.Φ h.ω
  exact (hw.prod (((hi.fst.apply 1).smul hs).prod (hi.fst.apply 0))).prod hi

namespace Pencil

variable {f : 𝓡 → Slice} (h : Pencil s r R f) {x : AsymptoticVector3}

include h

theorem inverse (hx : ‖x‖ ≤ 1) :
    Disc (fun z => (jacobianWithin univ (f z).Φ x)⁻¹) :=
  (h.jac hx).matInv_of_norm_le fun z hz => by
    rw [(h.sound z hz).chart.det_unit, (h.sound 0 (by simp)).chart.det_unit]

theorem moving (hx : ‖x‖ ≤ 1) :
    Disc (fun z => (f z).photo ((f z).Φ x)) := by
  have hw : Disc (fun z => (f z).w ((f z).Φ x)) :=
    ((h.inverse hx).adjugate.mulVec (h.ω x)).congr fun z hz => by
      have hc := (h.sound z hz).chart
      rw [Slice.w, vorticity, hc.jac_inv_apply, hc.left]
  have hi : Disc (fun z => (f z).ink ((f z).Φ x)) :=
    (h.q x).congr fun z hz => ((h.sound z hz).ink x).symm
  have hW : Disc (fun z => (f z).raw.W ((f z).Φ x)) :=
    (((h.q x).fst.apply 1).smul (h.span hx)).congr fun z hz =>
      ((h.sound z hz).W x).symm
  exact (hw.prodMk (hW.prodMk (hi.fst.apply 0))).prodMk hi

/-- Restricting the parameter enough, analyticity holds in fixed space coordinates too. -/
theorem fixed {a : 𝓡} (ha : ‖a‖ ≤ de (-1000)) (x : AsymptoticVector3) :
    Disc (fun z => (f (a * z)).photo x) := by
  have small z (hz : ‖z‖ < 1) : ‖a * z‖ < 1 := by trop [hz, ha]
  by_cases hx : 1 < ‖x‖
  · exact (Disc.const 0).congr fun z hz => ((h.sound _ (small z hz)).outside hx).symm
  have hc := (h.sound 0 (by simp)).chart
  obtain ⟨x, rfl⟩ := hc.bijective.2 x
  have hx := (hc.unit x).mp (le_of_not_gt hx)
  let X z := (f z).Φ x
  have hX : Disc X := h.chart.disc x hx
  let b := ds (-1)
  have hb : ‖b‖ = de (-1) := by trop []
  have unit : ‖a‖ ≤ 1 := by trop [ha]
  have motion : BufferedCylinder.Dynamics.Motion {x | ‖x‖ ≤ 1} univ (fun z => (f (a * z)).Φ) :=
    { source := um_box_isOpen zero_lt_one
      target := isOpen_univ
      moves := fun _ => mapsTo_univ ..
      reg := fun hz => (h.sound _ (small _ hz)).chart.reg.onSet
      disc := fun hx => (h.chart.disc _ hx).scale_any unit
      unit := fun hz _ => (h.sound _ (small _ hz)).chart.det_unit _ }
  refine motion.taylor_disc (fun _ hz => (h.sound _ (small _ hz)).photo_regular)
    (fun _ hx => (h.moving hx).scale_any unit) hx (.const (X 0))
    b ⟨by trop [hb], by trop [hb]⟩ cost ?_
  intro z hz w hw t _
  have bd : ‖X 0 - X (a * z)‖ ≤ ‖a * z‖ := by
    have he := (hX.bdisc (A := 1) (fun w hw =>
      ((h.sound w hw).chart.unit _).mpr hx)).norm_sub_le
        (show ‖(0 : 𝓡)‖ < 1 from by simp) (small z hz)
    simpa using he
  have wb : ‖w‖ ≤ de (-610) := by
    rw [hw]
    trop [bd, hb, ha, hz]
  exact ⟨trivial, fun _ => ((h.sound _ (small z hz)).photo_jet _).bound _ fun _ hu =>
    (List.mem_replicate.mp hu).2.symm ▸ wb⟩

end Pencil

/-! ### Spacetime jets -/

section

omit [Scale] in
theorem cost_large : 1 ≤ cost := by trop []

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

structure Smooth (g : 𝓡 → AsymptoticVector3 → Y) : Prop where
  reg : RegularOn (uncurry g) (dates ×ˢ univ)
  jet : ∀ t ∈ dates, ∀ x, JetBound (closedBall 0 cost⁻¹) (uncurry g) (t, x) cost

theorem smooth [ModelVectorSpace Y Y₀] {g : 𝓡 → AsymptoticVector3 → Y}
    (hn : NearlyInternalOn (uncurry g) (dates ×ˢ univ))
    (hr : ∀ t ∈ dates, Regular (g t))
    (hj : ∀ t ∈ dates, ∀ x, JetBound (box (de (-610))) (g t) x cost)
    (hd : ∀ t ∈ dates, ∀ a : 𝓡, ‖a‖ ≤ cost⁻¹ → ∀ x, Disc (fun z => g (t + a * z) x)) :
    Smooth g := by
  have : IsUltrametricDist Y := ModelVectorSpace.ultraDist
  have : CompleteSpace Y := ModelVectorSpace.complete
  have h₁ := dates_region (r := cost⁻¹) (by trop []) (by trop [])
  have h₂ : DiscRegion 𝓡 (univ : Set AsymptoticVector3) (closedBall 0 cost⁻¹) :=
    .univ_closedBall (by trop [])
  have hm : DiscMap 𝓡 (dates ×ˢ univ) (closedBall 0 cost⁻¹ ×ˢ closedBall 0 cost⁻¹)
      (uncurry g) cost := by
    apply DiscMap.of_separate h₁ h₂
    · intro x _ t ht a ha
      refine Disc.bdisc ?_ fun z hz => (hj _ (h₁.add_smul ht ha hz) x).norm
      simp_rw [smul_eq_mul, mul_comm _ a]
      exact hd t ht a (mem_closedBall_zero_iff.mp ha) x
    · intro t ht
      refine DiscMap.of_cjet h₂ (hr t ht) fun x _ => (hj t ht x).mono_set fun v hv => ?_
      exact (mem_closedBall_zero_iff.mp hv).trans (by trop [])
  refine ⟨hm.regOn (h₁.prod h₂) hn, fun _ ht _ => ?_⟩
  rw [← Prod.mk_zero_zero, ← closedBall_prod_same]
  exact hm.cjet (h₁.prod h₂) hn ⟨ht, trivial⟩

end

namespace Route.Valid

variable [NearlyInternal.ColKernelTheory] [Sig.SolveTheory] {c : Route} (h : c.Valid r R)
include h

theorem smooth_y : Smooth (fun t => (c.run t).y) := by
  refine smooth h.batch.y (fun t ht => (h.now ht).scene.tame.reg) ?_
    (fun _ ht _ ha => (h.timePencil ht (ha.trans (by trop []))).y)
  intro t ht x
  have hs := h.now ht
  exact ((hs.scene.tame.cjet hs.rate.base x).mono (by trop [])).mono_set
    (box_mono (by trop [hs.rate.clip_ge hs.good x]))

theorem reg_Φ :
    RegularOn (fun z => (c.run z.1).Φ z.2) (dates ×ˢ univ) :=
  h.suits.reg.comp (RegularOn.id.fst.prod (RegularOn.id.snd.add h.smooth_y.reg)) (mapsTo_univ ..)

attribute [local instance] stepEngine

theorem reg_ξ :
    RegularOn (fun z => (c.run z.1).ξ z.2) (dates ×ˢ univ) := by
  suffices hs : Smooth (fun t => (c.run t).B) from RegularOn.id.snd.add hs.reg
  refine smooth h.batch.B (fun t ht => (h.now ht).sway.reg) ?_
    (fun _ ht _ ha => (h.timePencil ht (ha.trans (by trop []))).B)
  intro t ht x
  have hs := h.now ht
  exact (((hs.sway.stamp hs.good).jet hs.good zero_le_one x).mono (by trop [])).mono_set
    (box_mono (by trop []))

theorem photo : Smooth (fun t => (c.run t).photo) := by
  refine smooth h.batch.photo (fun t ht => (h.now ht).photo_regular)
    (fun t ht => (h.now ht).photo_jet) ?_
  intro t ht a ha x
  let b := ds (-1000)
  have hb : ‖b‖ = de (-1000) := by trop []
  have hb0 : b ≠ 0 := norm_pos_iff.mp (by trop [hb])
  have hd := (h.timePencil ht (a := a / b) (by trop [ha, hb])).fixed hb.le x
  simpa only [← mul_assoc, div_mul_cancel₀ _ hb0] using hd

theorem snapshot : Smooth (raw c) :=
  ⟨h.photo.reg.fst, fun t ht x => (h.photo.jet t ht x).fst⟩

theorem tags : Smooth (ink c) :=
  ⟨h.photo.reg.snd, fun t ht x => (h.photo.jet t ht x).snd⟩

theorem start_match :
    Match c 0 (c.data.reset (invFun (chart (c.trek.p 0) c.y))) := by
  have he : (c.run 0).data = c.data := by
    rw [run, h.start, h.entry]
  rw [← he, ← h.startY]
  exact (h.now dates_zero).seam h.initialTurn

theorem stop_match :
    Match c 1 ((c.run 1).data.reset (invFun (c.run 1).Φ)) :=
  (h.now dates_one).seam h.finalTurn

theorem ink_support {t} (ht : t ∈ dates) :
    support (ink c t) ⊆ closedBall 0 1 := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun he =>
    hx (congrArg Prod.snd ((h.now ht).outside he))

theorem confined : Raw.Confined dates (raw c) := by
  intro t ht x hx
  rw [mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun he =>
    hx (congrArg Prod.fst ((h.now ht).outside he))

theorem pushed {t} (ht : t ∈ dates) :
    Push (c.run t).Φ (c.run t).ω (raw c t).ω :=
  (h.now ht).pushed

theorem bs_reg :
    RegularOn (fun z => (raw c z.1).b z.2) (dates ×ˢ univ) :=
  Raw.regularOn_b dates_open h.snapshot.reg h.confined

theorem vel_reg [HarmCol] :
    RegularOn (uncurry (Engine.vel c)) (dates ×ˢ univ) :=
  Raw.velocity_regularOn dates_open h.snapshot.reg h.confined
    ((VJet.regular_ceval _).after
      ((h.suits.regular_cmd.after RegularOn.id.fst).prod RegularOn.id.snd)) (.const _)

theorem physical {t} (ht : t ∈ dates) :
    PhysicalVelocity (raw c t).ω :=
  let hs := h.now ht
  (velocity hs.scene hs.splits).physical

theorem far {t} (ht : t ∈ dates) {x} (hx : 1 < ‖x‖) :
    JetBound (closedBall 0 width) (fun s => (raw c s).b x) t cost := by
  refine DiscMap.cjet ?_ date_region
    (h.bs_reg.ni.comp (NearlyInternalOn.id.prod (.const x)) (fun _ hs => ⟨hs, trivial⟩)) ht
  intro s hs a ha
  refine Disc.bdisc ?_ fun z hz =>
    ((h.physical (date_region.add_smul hs ha hz)).vel x).trans (by trop [])
  simp_rw [smul_eq_mul, mul_comm _ a]
  exact (h.timePencil hs (mem_closedBall_zero_iff.mp ha)).vel.exterior x hx

end Route.Valid

end

/-!
## Verification of the physical equation in the tip step

Pullback formulas:
* vorticity as closed two-form; force as a one-form;
* string tangent as a vector field;
* tags as scalars.

All changes of variables are exact, locally, on the support of the fields.
We need the angular vector `Z` to transport only where the angular marker is
nonzero; there, `ξ` has zero material derivative. At symmetric seams,
the vector automatically returns to angular form (see `Sound.seam`).
-/

section

open Material

theorem around {t} (ht : t ∈ dates) (x : AsymptoticVector3) : dates ×ˢ univ ∈ 𝓝 (t, x) :=
  (dates_open.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩

variable [Params] [FarApart] {r R : ℝ}

/-! ### Identifying the force -/

section Stress

variable {s : Shape} {f : Slice} (h : Sound s r R f) (hm : ∀ x, (f.q x).Marker)
  {x : AsymptoticVector3}

namespace Sound

include h hm

theorem along (hx : f.a x ≠ 0) :
    f.raw.W (f.Φ x) = f.span x := by
  rw [h.W, Slice.stringVector, (hm x).force hx, one_smul]

theorem safe (hx : f.raw.a x ≠ 0) :
    cost⁻¹ ≤ ‖f.raw.W x‖ := by
  obtain ⟨x, rfl⟩ := h.chart.bijective.2 x
  rw [h.a] at hx
  have he : s.mark x := not_not.mp fun he => hx (h.a_stamp.supp he)
  rw [h.along hm hx]
  trop [h.span_lower he, h.rate.pose, h.good.L_ge he, h.rate.pos]

/-- Under the marker conditions the commutator force in label coordinates
agrees with pulling back the physical one-form, also where stress vanishes. -/
theorem pull (x) :
    f.force x = (jacobianWithin univ f.Φ x)ᵀ *ᵥ f.raw.force (f.Φ x) := by
  let j y := Raw.dir (f.raw.W y)
  have he : f.stressDir = fun y => f.a y • j (f.Φ y) := by
    funext y
    unfold Slice.stressDir j
    by_cases hy : f.a y = 0
    · simp [hy]
    · rw [h.along hm hy]
  rw [Slice.force, he, Raw.force, h.a]
  by_cases hx : f.a x = 0
  · simp [hx]
  have hn : f.raw.W (f.Φ x) ≠ 0 := norm_pos_iff.mp ((by trop [] : 0 < cost⁻¹).trans_le
    (h.safe hm (by rw [h.a]; exact hx)))
  have hw : RegularAt f.raw.W (f.Φ x) := h.photo_regular.fst.snd.fst.atPoint
  have hj : RegularAt j (f.Φ x) := (Raw.reg_dir hn).comp hw
  have hc := h.chart.reg.regAt (x := x) univ_mem
  rw [h.a_stamp.reg.gcdr.dirDerivWithin_smul (hj.comp hc).cdr,
    hj.cdr.dirDerivWithin_after hc.cdr, h.along hm hx, Slice.span, jacobianWithin_mulVec]
  rw [smul_add, smul_comm (f.a x) (dirDerivWithin _ _ _ _), add_sub_cancel_left, smul_smul, sq]

end Sound

end Stress

attribute [local instance] stepEngine stepSolver

variable [NearlyInternal.ColKernelTheory] [Sig.SolveTheory]

/-- Lifted string tangent in label coordinates. -/
def Slice.thread (f : Slice) (x : AsymptoticVector3) := (f.q x).g • f.Z x

def Route.wind (c : Route) (t : 𝓡) (x : AsymptoticVector3) :=
  c.d • (c.run t).u c.shape x

abbrev Route.P (c : Route) (t : 𝓡) := (c.run t).Φ

namespace Route.Valid

variable {c : Route} (h : c.Valid r R) {t} (ht : t ∈ dates) {x : AsymptoticVector3}

include h ht

/-! ### Instantaneous change of coordinates

Identify `Φ` as a spacetime change of coordinates between label drift
(`wind`, scaled relative velocity) and space velocity. Only used on the unit ball;
in the exterior the equations for physical fields are trivial. -/

theorem wave (hx : ‖x‖ ≤ 1) :
    dirDerivWithin univ 1 (fun s => c.P s x) t =
      imposed c t (c.P t x) +
        jacobianWithin univ (c.run t).p (x + (c.run t).y x) *ᵥ
          (c.d • (c.run t).yDot c.shape x) := by
  let p := c.trek.p
  let z := x + (c.run t).y x
  let w := c.d • (c.run t).yDot c.shape x
  have hp : RegularAt (uncurry p) (t, z) := h.suits.reg.atPoint
  have hd : HasDerivAt (fun s => c.P s x) (Material.rate t (fun _ => w) p z) t := by
    exact hasDerivAt_dirDerivWithin_comp hp.diff ((hasDerivAt_id' t).prodMk
      ((h.deriv_y ht x).const_add x))
  have hb : ‖p t z‖ ≤ PrescribedStep.cabin :=
    (((h.now ht).chart.unit x).mpr hx).trans (by trop [])
  rw [dirDerivWithin_of_hasDerivAt hd, Material.rate_eq hp,
    dirDerivWithin_of_hasDerivAt (h.suits.wave _ _ hb), jacobianWithin_mulVec]
  rfl

theorem point (x) : RegularAt (uncurry c.P) (t, x) :=
  h.reg_Φ.regAt (around ht x)

theorem drives (hx : ‖x‖ ≤ 1) :
    Material.rate t (c.wind t) c.P x = Engine.vel c t (c.P t x) := by
  have hu := (h.now ht).chart.isUnit x
  let y := c.P t x
  let j := jacobianWithin univ (c.run t).p (x + (c.run t).y x) *ᵥ (c.run t).yDot c.shape x
  let w := (raw c t).b y
  have he : jacobianWithin univ (c.P t) x *ᵥ (c.run t).u c.shape x = w - j :=
    mulVec_inv _ hu _
  rw [Material.rate_eq (h.point ht x),
    h.wave ht hx, ← jacobianWithin_mulVec, wind, Matrix.mulVec_smul,
    Matrix.mulVec_smul, he, add_assoc, ← smul_add]
  change _ + c.d • (j + (w - j)) = _
  rw [add_sub_cancel]
  rfl

theorem wind_point (x) : RegularAt (c.wind t) x :=
  (RegularAt.const _).smul (h.now ht).drift.reg.atPoint

theorem exterior (hx : 1 < ‖x‖) :
    ∀ᶠ z in 𝓝 (t, x), (c.run z.1).photo z.2 = 0 := by
  filter_upwards [around ht x, (continuous_snd.norm.tendsto (t, x)).eventually
    (lt_mem_nhds hx)] with z hz hx'
  exact (h.now hz.1).outside hx'

theorem ink_point (x) : RegularAt (uncurry (ink c)) (t, x) :=
  h.tags.reg.regAt (around ht x)

theorem raw_point (x) : RegularAt (uncurry (raw c)) (t, x) :=
  h.snapshot.reg.regAt (around ht x)

/-! ### Scalars -/

theorem through (x) :
    (fun z => (c.run z.1).q z.2) =ᶠ[𝓝 (t, x)] fun z => ink c z.1 (c.P z.1 z.2) := by
  filter_upwards [around ht x] with z hz
  exact ((h.now hz.1).ink z.2).symm

theorem q_point (x) : RegularAt (uncurry (fun s => (c.run s).q)) (t, x) :=
  ((h.ink_point ht (c.P t x)).comp (g := uncurry (ink c))
    (f := fun z : 𝓡 × AsymptoticVector3 => (z.1, c.P z.1 z.2))
    (RegularAt.id.fst.prod (h.point ht x))).congr (h.through ht x)

theorem q_rate (x) :
    Material.rate t (c.wind t) (fun s => (c.run s).q) x = 0 := by
  rw [Material.rate_eq (h.q_point ht x), dirDerivWithin_of_hasDerivAt (h.deriv_q ht x),
    Slice.qDot, smul_neg, wind, dirDerivWithin_smul_dir, neg_add_cancel]

theorem transported (x) :
    Material.rate t (Engine.vel c t) (ink c) x = 0 := by
  by_cases hx : ‖x‖ ≤ 1
  · obtain ⟨y, rfl⟩ := (h.now ht).chart.bijective.2 x
    have hy := ((h.now ht).chart.unit y).mp hx
    change Material.rate _ _ _ (c.P t y) = 0
    rw [← Material.rate_change (h.point ht y) (h.drives ht hy) (h.ink_point ht _)]
    exact (Material.rate_congr (g := fun s => (c.run s).q)
      (h.through ht y).symm).trans (h.q_rate ht y)
  · refine (Material.rate_congr (g := fun _ _ => 0) ?_).trans (dirDerivWithin_const (0 : Tag) _)
    filter_upwards [h.exterior ht (not_le.mp hx)] with z hz
    exact congrArg Prod.snd hz

omit ht in
theorem ribbon : HyperfiniteJoining.Ribbon dates (Engine.vel c) cost (labels c) where
  isOpen := dates_open
  large := cost_large
  reg := (h.tags.reg.fst.apply 2).prod h.tags.reg.snd
  confined _ ht x hx :=
    h.ink_support ht fun he => hx (by rw [labels, he]; rfl)
  jet t ht x :=
    let hj := h.tags.jet t ht x
    ((hj.fst.apply 2).prod hj.snd).mono (max_le le_rfl le_rfl)
  transported t ht x := by
    have hi := h.ink_point ht x
    refine ((hi.fst.apply 2).cdr.dirDerivWithin_prod hi.snd.cdr _).trans ?_
    have he := h.transported ht x
    dsimp only [Material.rate] at he
    rw [hi.fst.cdr.dirDerivWithin_apply, hi.cdr.dirDerivWithin_fst, hi.cdr.dirDerivWithin_snd, he]
    rfl

theorem component (i : Fin 3) (x) :
    Material.rate t (c.wind t) (fun s y => ((c.run s).q y).1 i) x = 0 := by
  have hq := h.q_point ht x
  have he := h.q_rate ht x
  dsimp only [Material.rate] at he
  refine (hq.fst.cdr.dirDerivWithin_apply i _).trans ?_
  rw [hq.cdr.dirDerivWithin_fst, he]
  rfl

/-! ### String tangent

For the angular vector we chain two changes of coordinates: pull back static
spin by `ξ`, cut off by the inner marker (supported where `ξ` transports), then
push forward by `Φ`. -/

theorem ξ_point (x) : RegularAt (uncurry (fun s => (c.run s).ξ)) (t, x) :=
  h.reg_ξ.regAt (around ht x)

theorem ξ_rate (hx : ((c.run t).q x).A = 1) :
    Material.rate t (c.wind t) (fun s => (c.run s).ξ) x = 0 := by
  have hr := (h.now ht).sway.reg.regAt (x := x) univ_mem
  rw [Material.rate_eq (h.ξ_point ht x)]
  change dirDerivWithin univ 1 (fun s => x + (c.run s).B x) t +
    dirDerivWithin univ _ (fun y => y + (c.run t).B y) x = 0
  rw [dirDerivWithin_of_hasDerivAt ((h.deriv_b ht x).const_add x), Slice.bDot, hx, neg_smul, one_smul,
    RegularAt.id.cdr.dirDerivWithin_add hr.cdr, dirDerivWithin_id_univ,
      wind, dirDerivWithin_smul_dir, ← smul_add, ← smul_add,
    sub_eq_add_neg, ← neg_add, neg_add_cancel, smul_zero]

theorem Z_point (x) : RegularAt (uncurry (fun s => (c.run s).Z)) (t, x) :=
  ((Material.spatial_jacobianWithin (h.ξ_point ht x)).matInv ((h.now ht).ξ_unit x).ne_zero).mulVec
    ((h.ξ_point ht x).clm O2.spin)

theorem thread_point (x) : RegularAt (uncurry (fun s => (c.run s).thread)) (t, x) :=
  ((h.q_point ht x).fst.apply 1).smul (h.Z_point ht x)

theorem marked (hm : Engine.Marked c) (x) : ((c.run t).q x).Marker := by
  rw [← (h.now ht).ink]
  exact hm t ht _

theorem pattern (hm : Engine.Marked c) (hx : ((c.run t).q x).g ≠ 0) :
    Material.moves t (c.wind t) (fun s => (c.run s).Z) x := by
  let ξ s := (c.run s).ξ
  let V (_ : 𝓡) (y : AsymptoticVector3) := O2.spin y
  have ha : Material.Change t (c.wind t) (fun _ => 0) ξ x := by
    refine ⟨h.wind_point ht x, .const _, h.ξ_point ht x, ?_⟩
    have hg : ContinuousAt (fun y => ((c.run t).q y).g) x :=
      ((Material.slice (h.q_point ht x)).fst.apply 1).diff.continuousAt
    filter_upwards [hg.eventually_ne hx] with y hy
    exact h.ξ_rate ht ((h.marked ht hm y).buffer hy)
  have hv : RegularAt (uncurry V) (t, ξ t x) :=
    RegularAt.id.snd.clm O2.spin
  have he : Material.moves t (fun _ => 0) V (ξ t x) := by
    rw [Material.moves, Material.rate_eq hv]
    unfold V
    rw [dirDerivWithin_const, dirDerivWithin_zero_dir, dirDerivWithin_const, add_zero]
  refine (ha.moves_iff ((h.now ht).ξ_unit x).ne_zero hv (h.Z_point ht x) ?_).mp he
  filter_upwards [around ht x] with z hz
  exact (mulVec_inv _ ((h.now hz.1).ξ_unit z.2) _).symm

theorem thread (hm : Engine.Marked c) (x) :
    Material.moves t (c.wind t) (fun s => (c.run s).thread) x := by
  let g s y := ((c.run s).q y).g
  have hg : RegularAt (uncurry g) (t, x) := (h.q_point ht x).fst.apply 1
  have hz : Material.rate t (c.wind t) g x = 0 := h.component ht 1 x
  change Material.rate _ _ _ _ = dirDerivWithin univ (g t x • (c.run t).Z x) _ _
  refine (Material.rate_smul hg (h.Z_point ht x)).trans ?_
  rw [hz, zero_smul, zero_add, dirDerivWithin_smul_dir]
  by_cases hx : g t x = 0
  · simp [hx]
  rw [h.pattern ht hm hx]

/-! ### Vorticity -/

theorem labelVort (x) :
    Material.vort t (c.wind t) (fun s => (c.run s).ω)
      (fun y => (c.d * c.stress) • (c.run t).force y) x := by
  let f := c.run t
  let N y := (f.u c.shape y ⨯₃ f.ω y) + c.stress • f.force y
  have he y : (c.wind t y ⨯₃ (c.run t).ω y) + (c.d * c.stress) • (c.run t).force y =
      c.d • N y := by
    simp [wind, N, f, smul_add, smul_smul]
  rw [Material.vort, dirDerivWithin_of_hasDerivAt (h.deriv_ω ht x), funext he]
  exact (ccurl_smul_post N c.d x).symm

/-! ### Returning through the chart -/

theorem window (hm : Engine.Marked c) : Raw.Window cost (raw c t) where
  large := cost_large
  reg := (h.now ht).photo_regular.fst
  jetNorm x := (h.now ht).photo_jet x |>.fst.mono_set fun v hv =>
    (mem_closedBall_zero_iff.mp hv).trans (by trop [])
  support := (h.confined _ ht).trans (Metric.closedBall_subset_closedBall cost_large)
  safe _ := (h.now ht).safe (h.marked ht hm)
  div := (h.pushed ht).div

variable [HarmCol]

theorem change (hx : ‖x‖ ≤ 1) :
    Material.Change t (c.wind t) (Engine.vel c t) c.P x where
  base := h.wind_point ht x
  space := Material.slice (h.vel_reg.regAt (around ht _))
  chart := h.point ht x
  drives := by
    filter_upwards [unit_mem hx] with y hy
    exact h.drives ht hy

theorem shader (hm : Engine.Marked c) :
    Raw.Shader (imposed c t) c.d c.stress t (raw c) := by
  refine Raw.shader_of_local (h.raw_point ht) fun x => ?_
  by_cases hx : 1 < ‖x‖
  · exact .off ((h.exterior ht hx).mono fun _ he => congrArg Prod.fst he)
  have hs := h.now ht
  obtain ⟨y, rfl⟩ := hs.chart.bijective.2 x
  have hy := (hs.chart.unit y).mp (le_of_not_gt hx)
  refine Raw.Local.push (P := c.P) (m := fun s => (c.run s).a)
    (h.change ht hy) (h.window ht hm) (h.raw_point ht (c.P t y)) (hs.chart.isUnit y).ne_zero
    (h.labelVort ht y) (h.thread ht hm y) (h.component ht 0 y)
    (h.thread_point ht y) ?_ ?_
  · filter_upwards [around ht y] with z hz
    have hs' := h.now hz.1
    rw [Slice.thread, Matrix.mulVec_smul]
    exact ⟨(hs'.pushed.pull z.2).symm, hs'.W _, hs'.a _⟩
  · filter_upwards with z
    rw [hs.pull (h.marked ht hm), Matrix.mulVec_smul]
    rfl

omit ht in
theorem report : Report c where
  start := h.start_match
  stop := h.stop_match
  ink_reg := h.tags.reg
  ink_confined _ := h.ink_support
  transported _ := h.transported
  raw_reg := h.snapshot.reg
  vel_reg := h.vel_reg
  velocity _ := h.physical
  ribbon := h.ribbon
  scene hm := {
    isOpen := dates_open
    large := cost_large
    reg := h.snapshot.reg
    confined := h.confined
    jet := h.snapshot.jet
    safe := fun _ ht => (h.window ht hm).safe
    div := fun _ ht => (h.window ht hm).div
    shader := fun _ ht => h.shader ht hm
    far := fun _ ht _ => h.far ht
  }

end Route.Valid

theorem engineOK [HarmCol] :
    EngineOK where
  report h := h.report
  ni h hb :=
    let hn := (hb.batch h).photo.assocRight
    ⟨hn.fst, hn.snd⟩
  exterior h hp _ ht := (hp.pencil h ht).vel.exterior
  disc h hp _ ha _ ht x := ((hp.pencil h ht).fixed (ha.le.trans (by trop [])) x).fst

end

end

/-! ## Construction step -/

theorem supply [NearlyInternal.ColKernelTheory] [HarmCol]
    [Sig.SolveTheory] :
    WStep (FarApart)
      (Solver Engine SolverOK : EngineOK) := by
  filter_upwards
  intros
  exact ⟨stepSolver, stepEngine, solverOK, engineOK⟩

end HarmonicTransfer.Tip.Step

end

end OAI.MathematicalPhysics.NavierStokes
