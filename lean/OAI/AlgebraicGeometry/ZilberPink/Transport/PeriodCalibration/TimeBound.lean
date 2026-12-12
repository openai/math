module

public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.Criterion
public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.Separation
public import OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration.Energy
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.IntegerWire
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity
import all OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.VariationEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat.HeatRelaxationProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ComplexProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.TailProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.SchwarzProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ClampedSpeedsProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.ColumnEnergiesProofs
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetricResults
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCostsProofs

/-!
Time estimate and calibration oval for VHS. Cf *Arithmetic estimates* Vestment, Till, Mint.
-/

@[expose] public noncomputable section
namespace OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration

open Grid OAI.NumberTheory.Transcendence PeriodBounds HodgeBounds ShearCalibration SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel Circuit
open Filter Real
open scoped _root_.Topology Alphabet

open Matrix OAI.NumberTheory.Transcendence.MumfordTate.Spec Equiv
open scoped UpperHalfPlane
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Cabin.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Density.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Keel.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CompatibleLocalPrices.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.GridBounds.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.ContragredientLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.IntegerLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.CoreLaw.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Variations.holds
attribute [local instance] OAI.NumberTheory.Transcendence.PeriodBounds.Vec.Meter.holds

def lamp (L : TensorBand) {k : ℝ} {a : ThermalData k} {t : Therm}
    (B : Pairing L.n) (W : GridW a t) (F : Filtration L.n) : a.c.fuel.A L.X :=
  (Vec.assign B W F).restrict (L.R.all _)

def force (d : ℕ) :=
  8*(32*gain d) + ((d:ℝ)^2 + 1) * (2*(32*gain d))^2

lemma force_le (d : ℕ) : 8*(32*gain d) ≤ force d :=
  le_add_of_nonneg_right (by positivity)

lemma force_pos (d : ℕ) : 0 < force d := by unfold force gain; positivity

variable (L : TensorBand) {k : ℝ} {a : ThermalData k} {t : Therm}

abbrev power := force (Fintype.card L.n)
abbrev halfStep (k C : ℝ) := exp ((C-1/2)*k)
abbrev labels : GL L.n ℤ →* Perm L.X := DigitWindows.ccontra _

/-- Ready on all punctured lines of given size. -/
structure PairingBounds (B : Pairing L.n) (W : GridW a t) (C e : ℝ) (N : ℕ) : Prop where
  localized : (W 0).Localized
  maxwell (i : ℤ) : i.natAbs ≤ B.L → (W i).Maxwell
  rates : ∃ b h : ℝ, 0 ≤ b ∧ 0 ≤ h ∧
    (∀ i : ℤ, i.natAbs ≤ B.L → Protocol.edgeH W i ≤ h) ∧
    (∀ p : L.n → ℤ, (∀ j, (p j).natAbs ≤ B.L) →
      OrbitBound (StateSpace.cfamily (W ∘ p)) b) ∧
    power L * b ≤ halfStep k C ∧
    power L * h * ((N+1:ℝ)^2 * tide) ≤ e * (log k / k)

variable {L} {B : Pairing L.n} {W : GridW a t} {N : ℕ} {C e : ℝ}
  {F F' : Filtration L.n}

theorem caps_lamp : Caps t.l t.u (lamp L B W F) := StateSpace.caps_restrict ..

theorem labels_add (g : GL L.n ℤ) (x y : L.X) :
    labels L g (x+y) = labels L g x + labels L g y := map_add (DigitWindows.ccontraAdd _ g) x y

namespace PairingBounds
variable (s : PairingBounds L B W C e N)

private lemma index {q g} (hf : OAI.NumberTheory.Transcendence.IteratedPeriods.PolarizedFlagFrame B F q g) (i : L.n) : (q i).natAbs ≤ B.L := by
  have : -(B.L:ℤ) ≤ q i ∧ q i ≤ B.L := Finset.mem_Icc.mp (hf.step i); omega

private lemma occurs (h : B.Positive F) (i : ℤ) (hi : Vec.Occurs F i) : i.natAbs ≤ B.L := by
  obtain ⟨_,_,hf⟩ := Vec.Variations.frame h
  obtain ⟨j,rfl⟩ := (Vec.Variations.occurs hf i).mp hi
  exact index hf j

include s

lemma coins (h : B.Positive F) (i : ℤ) (hi : Vec.Occurs F i) : (W i).Maxwell :=
  s.maxwell i (occurs h i hi)

/-- Change of marking. -/
lemma swing (h : B.Positive F) (h' : B.Positive F') (g : GL L.n ℤ)
    (iso : B.Isom (g.val.map Int.cast))
    (fg : F' = push (g.val.map Int.cast) F) :
    lamp L B W F' = run (labels L g) (lamp L B W F) := by
  subst F'
  unfold lamp
  rw [Vec.Variations.assignment.reframe h (s.coins h) _ iso.isUnit iso h']
  exact StateSpace.restrict_wire_int ..

variable {F : ℂ → Filtration L.n}
private lemma rated {S : Type} {p : ℍ → S} {ρ : deck p → Matrix L.n L.n ℤ}
    (hf : Vec.PeriodFamily ρ B F) :
    ∃ b h, Vec.Rated Vec.gauge W B F b h ∧
      power L * b ≤ halfStep k C ∧
      power L * h * ((N+1:ℝ)^2 * tide) ≤ e * (log k / k) := by
  obtain ⟨b,h,b₀,h₀,E,orb,sp,fee⟩ := s.rates

  exact ⟨b,h,⟨b₀,h₀,fun z => s.coins (hf.positive _ z.2),
    fun z i hi _ => E i (occurs (hf.positive _ z.2) i hi),
    fun _ q _ hm => orb q (index hm)⟩,sp,fee⟩

lemma oval {U : TopologicalSpace.Opens ℂ} {p : ℍ → U}
    (fin : (U:Set ℂ)ᶜ.Finite) (two : 2 ≤ (U:Set ℂ)ᶜ.ncard)
    (num : (U:Set ℂ)ᶜ.ncard ≤ N) (hp : Fleet .hyp p)
    (ρ : deck p →* GL L.n ℤ) (hf : Vec.PeriodFamily (fun d => (ρ d).val) B F) :
    Oval t k C e p ((labels L).comp ρ) (fun z => lamp L B W (F z)) := by
  obtain ⟨b,h,r,sp,fee⟩ := s.rated hf
  obtain ⟨g,hg⟩ := Keel.gown hp.toModel
  have ae := tide_spec.2 N fin num hp.toModel hg
  have fp : 0 < power L := force_pos _
  let d := Fintype.card L.n
  have gp : 0 ≤ gain d := by unfold gain; positivity
  have f1 : 4*(32*gain d) ≤ power L := by linarith only [force_le d, gp]
  have f2 : Vec.tag L.n * (2*(32*gain d))^2 ≤ power L :=
    le_add_of_nonneg_left (by positivity)
  obtain ⟨lip,pr⟩ := (Vec.one_bill hp hg Vec.Meter.canonical hf r tight fp.le f1 f2).finite L.R

  have k0 : 0 ≤ k := (by norm_num : (0:ℝ) ≤ 2).trans a.c.large
  exact ⟨fin,two,hp,fun _ => labels_add _,fun d z =>
    s.swing (hf.positive _ z.2) (hf.positive _ (d.val z).2) _
      (hf.isom d) (hf.equivariant d z),
    fun _ => caps_lamp,
    lip.weaken (toNNReal_le_toNNReal (sp.trans (exp_le_exp.mpr (by gcongr; linarith)))),
    pr.trans ((mul_le_mul_of_nonneg_left ae (mul_nonneg fp.le r.h0)).trans fee)⟩

/-- Disk comparison in half-plane coordinates, no monodromy. -/
lemma near (hf : ∀ z : ℂ, 0 < z.im → B.Positive (F z) ∧ OAI.NumberTheory.Transcendence.MumfordTate.H.VHS.Horizontal F z)
    {x y : ℂ} (hx : 1/2 ≤ x.im) (hy : 1/2 ≤ y.im) :
    dist (lamp L B W (F x)) (lamp L B W (F y)) ≤ halfStep k C * dist x y := by
  have hf' : Vec.PeriodFamily (p := (id : ℍ → ℍ)) (fun _ => 1) B F := by
    refine ⟨IsIntegralRep.of_hom (1 : deck (id : ℍ → ℍ) →* Matrix L.n L.n ℤ),fun z h => (hf z h).1,fun z h => (hf z h).2, ?_, ?_⟩
    · intro d; simp [Pairing.Isom]
    · intro d z
      rw [show d.val z = z from d.prop z]; simp
  obtain ⟨b,h,r,sp,_⟩ := s.rated hf'
  have op : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have cv : Convex ℝ {z : ℂ | 1/2 ≤ z.im} := convex_halfSpace_ge Complex.imLm.isLinear _
  refine ((StateSpace.lipschitz_restrict _).dist_le_mul _ _).trans ?_
  rw [NNReal.coe_one,one_mul]
  refine SurfaceMetric.dist_le_of_pitch cv (f := fun z => Vec.assign B W (F z)) ?_ hx hy
  intro z hz
  change 1/2 ≤ z.im at hz
  have pos : 0 < z.im := by linarith
  have low := (Vec.punctum hf' Vec.Meter.canonical r tight op (fun _ h => h)
    (y := fun z => Vec.assign B W (F z)) (fun _ _ => rfl) z pos).1
  refine low.mono (le_trans ?_ sp)
  rw [mul_comm (power L)]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (force_le _)) r.b0
  have g : 0 ≤ gain (Fintype.card L.n) := by unfold gain; positivity
  have zi : z.im⁻¹ ≤ 2 := by rw [inv_le_comm₀ pos (by norm_num)]; linarith
  linarith only [mul_le_mul_of_nonneg_left zi g]

end PairingBounds
end OAI.AlgebraicGeometry.ZilberPink.Transport.PeriodCalibration
