module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Proxy
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Canvas
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Atlas.Premium
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.BufferedCylinder.Calendar
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ApertureScript.Slice.Deal
import OAI.Analysis.AsymptoticField.MatrixNorm
import OAI.Analysis.AsymptoticField.JetScale
import OAI.Analysis.AsymptoticField.PlanarIsometry.Basic
import OAI.Analysis.AsymptoticField.MotionOperators
import OAI.Analysis.AsymptoticField.Vector
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Bearing.SymbolAlgebra
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.PortEnvironment.Launch.LateAperturesAndDepthGauges
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.VorticityClearance.Linger
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.WindingPlacement.Readout

/-!
# Q slicing at K

Extract the mock data and lane marks. See `deal` at the end.
-/

open OAI.Analysis.AsymptoticField PlanarIsometry
open SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.ApertureScript.Slice

open Analysis.AsymptoticField Set
open Orr NonlinearStack MovingDomain StressInverse
open PolarPhase (pr)
open scoped Matrix Matrix.Norms.Elementwise FastCol

variable [Scale]

/-!
## Reading spacetime tickets on the wide run

`Base.focus`: instantiate the slice proxy from the old guide
and its comparison with the actual pose. In particular we can use
the old guide to **first** order in the lever directions (with
all orders remaining on the pricing sheet); we do not charge
for a lever jet of the comparison errors.
-/

section

open Matrix

variable [Params] {d : ProbeBudget}

namespace Base

variable [HarmonicTransfer.FarApart] (b : Base d) {z v : ST}

include b

lemma extent (hz : z ∈ d.yard) (hv : v ∈ (wide d).sheet.dir z) :
    ‖v.1‖ < Ports.reach z.1 / pr 541 ∧ ‖v.2‖ < d.tier.H⁻¹ ∧ ‖v.2 2‖ < d.tier.payZ⁻¹ := by
  have both : v.1 ∈ (wide d).time.dir z.1 ∧ v.2 ∈ (wide d).land.dir z.2 := by
    rcases hv with ⟨e, h⟩ | ⟨e, h⟩
    · exact ⟨h, e ▸ b.thick.land.zero hz.2⟩
    · exact ⟨e ▸ b.thick.time.zero hz.1, h⟩
  exact ⟨b.reach hz.1 both.1, (cap_lt (by rw [b.k]; trop) (by rw [b.k]; trop)).mp both.2⟩

variable {Y : Type} {Y₀ : ℕ → Type} [Model Y Y₀] [NormedAddCommGroup Y]
  [NormedSpace 𝓡 Y] [ModelVectorSpace Y Y₀] [FiniteDimensional 𝓡 Y] {f : ST → Y} {a : ℝ}

lemma read (h : RegularOn f d.yard) (ha : 0 ≤ a)
    (g : ∀ z ∈ d.yard, ∀ v ∈ (wide d).sheet.dir z, ∀ c : 𝓡, ‖c‖ ≤ pr 300 →
      JetBound {c • v} f z a) :
    MovingDomain.LineExtensionBound (wide d).sheet f a := by
  refine LineExtensionBound.mk' ha h.ni fun z v hy => ?_
  let c := Geo.rod (pr 300)
  have e : ‖c‖ = pr 300 := Geo.norm_rod (by trop)
  have ok := b.thick.ok
  refine MovingDomain.fare_of_cjet h ok.open_dom hy.stays (fun _ ht => ?_)
    (show 1 < ‖c‖ by rw [e]; trop) (mem_singleton _)
  have hv := hy.mem_dir ok
  have r := ok.move hy.mem hv _ ht
  exact g _ r.1 v (r.2.ge hv) c e.le

lemma see {r} (hr : Atlas.smoothZ ≤ r) (h : RegularOn f d.yard) (ha : 0 ≤ a)
    (g : ∀ z ∈ d.yard, JetBound (Atlas.postmark z.1 r) f z a) :
    MovingDomain.LineExtensionBound (wide d).sheet f a := by
  refine b.read h ha fun z hz v hv c hc => (g z hz).mono_set (singleton_subset_iff.mpr ?_)
  obtain ⟨ht, hx, hy⟩ := b.extent hz hv
  rw [b.k] at hx hy
  refine ⟨?_, (norm_hor_le _).trans ?_, ?_⟩
  · change ‖c • v.1‖ ≤ _
    rw [norm_smul]; trop [ht, hc]
  · rw [Prod.smul_snd, norm_smul]; trop [hc, hx]
  · rw [Prod.smul_snd, Pi.smul_apply, norm_smul]; trop [hc, hy, hr]

def Handles (d : ProbeBudget) :=
  ∀ i, MovingDomain.LineExtensionBound (wide d).sheet (fun z => lever d i z.2) Atlas.station

lemma ticket (handles : Handles d) (h : RegularOn f d.yard)
    (g : ∀ z ∈ d.yard, Atlas.Ticket f z) :
    b.Gilt f (pr 538) := by
  have hr : Atlas.smoothZ ≤ Atlas.station := by trop
  have cdreg (v) : RegularOn (dirDerivWithin univ v f) d.yard :=
    h.cds_univ b.thick.ok.open_dom [v]
  apply stamp _ (b.see hr (cdreg _) (by trop) fun _ hz => (g _ hz).fee)
  refine ⟨b.see hr h (by trop) (fun z hz => (g z hz).bill), ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have u (j) : MovingDomain.LineExtensionBound (wide d).sheet
    (dirDerivWithin univ (0, asymptoticUnitVec j) f) (pr 538 / Atlas.station) := by
    refine b.see hr (cdreg _) (by trop) fun z hz =>
      (g z hz).bill.dirDerivWithin_of_width _ (by trop) ?_
    intro c hc
    have e : ‖c • asymptoticUnitVec j‖ =
      Atlas.station := by rw [norm_smul, hc, norm_asymptoticUnitVec, mul_one]
    refine ⟨?_, (norm_hor_le _).trans e.le, (norm_le_pi_norm ..).trans e.le⟩
    rw [Prod.smul_fst, smul_zero, mem_ofPred, norm_zero]
    exact mul_nonneg (Ports.reach_pos _).le (by trop)
  have l (j) := (((handles i).apply j).smul (u j)).mono (show _ ≤ pr 538 by trop)
  exact (LineExtensionBound.sum (s := Finset.univ)
    (by trop) (fun j _ => l j)).congr fun _ _ =>
    dirDerivWithin_eq_sum_asymptoticUnitVec_right ..

end Base

variable [BufferedCylinder.Day] [Cadence.Act] [LaunchLabels.Address] [VorticityClearance.Motif]

def song (z : ST) := VorticityClearance.rhythm z.2

def lens (Z : Vec) : Proxy where
  F := MovingDomain.frame Z
  D := Atlas.vacuum Z
  a := Atlas.swing Z
  χ := song

lemma snapshot {Z : Vec} {z} (g : Atlas.Guide Z z) : Snapshot (lens Z) z := by
  exact ⟨g.det, g.trace, g.symmetric, g.ortho, g.rate, g.transport⟩

namespace Base

variable [HarmonicTransfer.FarApart] (b : Base d) {Z : Vec}

open scoped FastMatrix in
lemma focus (r : RegularOn Z d.yard) (g : ∀ z ∈ d.yard, Atlas.Guide Z z)
    (h : ∀ z ∈ d.yard, Atlas.Stamp d.Y Z z)
    (q : Bell d song) (k : Handles d) :
    Mock b (lens Z) := by
  have o := b.thick.ok.open_dom
  have rf := r.frame o
  have f := b.ticket k rf fun z hz => (g z hz).sample
  have i : b.Gilt (lens Z).inv (pr 538 ^ 2) :=
    f.adjugate.congr fun z hz => inv_of_det_one (g z hz).det
  have n := i.transpose.mulVec (.const (asymptoticUnitVec 2))
  rw [norm_asymptoticUnitVec, mul_one] at n
  have sq x (hx : x ∈ d.yard) := (snapshot (g x hx)).square
  have sqr := n.dot n
  have den : b.Gilt (lens Z).den (pr 538 ^ 6) :=
    (sqr.inv sq <| b.see (by trop) ((sqr.loan.reg b.thick.ok).inv sq)
      (by trop) fun z hz => (g z hz).weight).mono (by trop)
  have strain : b.Gilt (Geo.strain Z) (pr 538) := b.ticket k
    (((r.cds_univ o [(1, 0)]).frame o).matMul (i.loan.reg b.thick.ok))
    fun z hz => (g z hz).strain
  have tangent : b.Gilt (lens Z).a (pr 538 ^ 9) :=
    (den.smul ((strain.transpose.sub strain).neg.mulVec n)).mono (by trop)
  have wave := tangent.vecMulVec n
  have grad : b.Gilt (lens Z).D ink := (strain.sub wave).mono (by trop)

  refine {
    snap := fun hz => snapshot (g _ hz)
    frame := f.mono (by trop)
    inv := i.mono (by trop)
    grad := grad
    tangent := tangent.mono (by trop)
    den := den.mono (by trop)
    bell := q
    normal := ?_
    error := ?_
    axes := ?_
  }
  · have rn := n.loan.reg b.thick.ok
    have a := b.c.move.reg_inv.transpose.mulVec (RegularOn.const (asymptoticUnitVec 2))
    rw [← neg_sub]
    exact ((b.see le_rfl ((a.mono b.c.yard_sub).sub rn) (by trop)
      fun z hz => (h z hz).near).neg).mono (by trop)
  · have e := (b.c.move.reg_strainY.mono b.c.yard_sub).sub
      ((grad.loan.reg b.thick.ok).add ((q.fee.smul wave.loan).reg b.thick.ok))
    exact (b.see le_rfl e (by trop) fun z hz => (h z hz).error).mono (by trop)
  · intro v hv vn
    have a := (b.c.move.reg_frame.mono b.c.yard_sub).sub rf
    exact (b.see le_rfl (a.mulVec (.const v)) (by trop)
      fun z hz => (h z hz).axes v hv vn).mono (by trop)

end Base
end

/-!
## Reading the proxy at K
-/

section

open Cadence PortEnvironment

variable [Params]

section Levers

open Bearing
variable [HarmonicTransfer.FarApart] [Material.Farm] [YardLaws]

/-- Lever directions are the basis through re-anchoring, divided by
the vertical rate. The chart's inverse shear (about κ^.74) fits. -/
private lemma handles {d : ProbeBudget} (k : d.tier = .K)
    (sub : d.omega ⊆ yard 8) (bx : Bearing.Box d.psi) (g : Atlas.Canvas d.psi) :
    Base.Handles d := by
  have land : (wide d).land.Sub broad := by
    refine ⟨sub, ?_⟩
    change ∀ {x}, x ∈ _ → {v | ‖cap d.tier.H d.tier.payZ v‖ < 1} ⊆ _
    rw [k]
    exact fun _ _ h => paid_broad h.le
  have l : MovingDomain.LineExtensionBound broad d.basis (Atlas.boost 0.74) := by
    apply broad_improve bx.basis_hasLineExtensionBound (by trop)
    intro x hx
    rw [← bx.inverse hx]
    exact g.nearUndo.shear _ (g.onto.mapsTo hx)
  intro i
  refine ((LineExtensionBound.const _ _).smul
    (((l.restrict land).comp (wide d).place).mulVec (.const _ _))).mono ?_
  rw [k, norm_inv, Geo.norm_rod (by trop), norm_asymptoticUnitVec]
  trop

end Levers

section

wvariable HarmonicTransfer.FarApart YardLaws FinalInsertion.Settled
  GridOK BufferedCylinder.Dates BufferedCylinder.PaidOK
  ReferenceMotion.Days Depth₁ Atlas.Publish Atlas.Poster Atlas.Premium

lemma Base.intake {dark : Bool} (b : Base (FinalInsertion.desk dark))
    (q : Bell (FinalInsertion.desk dark) song) :
    Mock b (lens Atlas.old) := by
  have domain := FinalInsertion.desk_D dark
  have sub : (FinalInsertion.desk dark).omega ⊆ yard 8 := by
    intro x hx
    have h := domain.le hx
    rw [Launch.domain, ite_eq_left rfl] at h
    exact h.2.1
  have evening {t} (ht : t ∈ (FinalInsertion.desk dark).days) : Atlas.Evening t := by
    rw [FinalInsertion.station_eq] at ht
    exact ⟨Launch.K.screen ht, (Depth₁.anti 0 (Launch.K.noon_pin ht).1.le).trans
      ((Launch.K.pin_shallow (Nat.zero_le _)).trans (by trop))⟩
  refine b.focus (Atlas.Poster.reg.mono ?_)
    (fun _ h => Atlas.Poster.proxy (evening h.1) (sub h.2)) ?_ q (handles b.k sub ?_ ?_)
  · exact fun _ h => ⟨(evening h.1).1, sub h.2⟩
  · intro z hz
    rw [show (FinalInsertion.desk dark).Y = _ from Atlas.Publish.y]
    exact Atlas.Poster.compare (evening hz.1) (domain.le (b.c.yard_sub hz))
  · rw [show (FinalInsertion.desk dark).psi = _ from Atlas.Publish.psi]
    exact Atlas.Publish.bearing.box
  · rw [show (FinalInsertion.desk dark).psi = _ from Atlas.Publish.psi]
    exact Atlas.Premium.short.moor.toCanvas

end

end

/-!
## K: sliced plane transactions

It remains to fit the tripod to the stationary lane stripes.
The χ of the rank-one wave lives in a different lane. Along a label
all profiles are static.
-/

section

open Cadence Material

variable [Params]

section Phase

variable [LaunchLabels.Address] [BufferedCylinder.Day] [Act] {d : ProbeBudget}

open WindingPlacement (cue)

private def mark [FinalInsertion.Collars] (i : Fin 6) : Signal :=
  fun z => (station i).chirp (cue z.2) ^ 2

wvariable GridOK
variable [HarmonicTransfer.FarApart] {f : 𝓡 → 𝓡}

private lemma fee (b : Base d) (h : Regular f)
    (j : ∀ x, JetBound (Metric.closedBall 0 1) f x 1) :
    MovingDomain.LineExtensionBound (wide d).sheet (fun z => f (cue z.2)) 1 := by
  have r := h.after WindingPlacement.cue_regular
  refine b.read (r.after RegularOn.id.snd) zero_le_one ?_
  intro z hz v hv c hc
  have hz' := (b.extent hz hv).2.2
  rw [b.k] at hz'
  have u := WindingPlacement.cue_jet (P := {(c • v).2}) (by
    rintro _ rfl
    rw [norm_mul, GridOK.norm_kappa, Prod.smul_snd, Pi.smul_apply, norm_smul]
    trop [hz', hc]) z.2
  exact ((j _).comp u).comp_linear (x := z) (.snd ..) (by rintro _ rfl; rfl)

private lemma signal (b : Base d) (h : VorticityClearance.Layer.Loop f) :
    Bell d (fun z => f (cue z.2)) where
  fee := fee b h.reg h.jet
  still z _ := by
    have dc := ((h.reg.after WindingPlacement.cue_regular).regAt Filter.univ_mem (x := z.2)).cdat 0
    rw [dirDerivWithin_univ, map_zero] at dc
    exact (dc.comp (x := z) (v := (1, 0)) (.snd .id)).eqn
  primitive := by
    refine ⟨_, ((LineExtensionBound.const _ kappa⁻¹).mul (fee b h.reg' h.jet')).mono
      (by rw [norm_inv, GridOK.norm_kappa, mul_one]), ?_⟩
    intro z _
    ext i
    change dirDerivWithin univ (asymptoticUnitVec i)
      (fun y => kappa⁻¹ * VorticityClearance.Layer.beat f (cue y)) z.2 = _
    rw [WindingPlacement.phased h.reg', h.primitive]
    simp [asymptoticUnitVec, Pi.single_apply, eq_comm]

end Phase

section Stripes

wvariable FinalInsertion.CollarLaw

private lemma stripe {i z} (h : mark i z ≠ 0) :
    z.2 ∈ (station i).patch 0.001 :=
  FinalInsertion.CollarLaw.chirp_arc _ fun e => h (by simp [mark, e])

wvariable FinalInsertion.StationLaw VorticityClearance.Motif

private lemma off (i z) : mark i z * song z = 0 := by
  rw [mul_eq_zero]
  by_contra! h
  have a := VorticityClearance.Motif.inside h.2
  have b := FinalInsertion.StationLaw.arc_zone _
    (FinalInsertion.StationLaw.arc_mono _ (by norm_num) (stripe h.1))
  exact Option.some_ne_none _ (WindingPlacement.Fans.zone_unique
    (WindingPlacement.Fans.fan_mono (by norm_num) b) (WindingPlacement.Fans.fan_mono (by norm_num) a))

end Stripes

wvariable HarmonicTransfer.FarApart YardLaws FinalInsertion.Settled
  GridOK BufferedCylinder.Dates BufferedCylinder.PaidOK
  ReferenceMotion.Days Depth₁ Atlas.Publish Atlas.Poster Atlas.Premium
  Badge FinalInsertion.StationLaw FinalInsertion.CollarLaw StressInverse.Law

/-- Slicing for Q. Applies in both solver regimes. -/
lemma deal {dark : Bool} (b : Base (FinalInsertion.desk dark)) :
    Deal (FinalInsertion.desk dark) := by
  have m := b.intake (signal b VorticityClearance.Motif.loop)
  have s : Stage b (lens Atlas.old) mark := {
    m with
    mark_fee := fun _ => signal b (VorticityClearance.Layer.port _)
    off := fun i z _ => off i z
    stripe := fun _ _ _ => stripe
  }
  exact s.deal (Atlas.Publish.world dark)

end

end PressureFeedback.ApertureScript.Slice

end

end OAI.MathematicalPhysics.NavierStokes
