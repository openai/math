module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.MachineDegreeDivision
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Sensor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeTotal

/-!
# The cone sensor in station variables

Reflecting proof; ADS return observation, radial echo, station mechanics
and price problem. We always take the sensor of the regular filling. Thus
neither the actual sensor nor its divided version has any screen control
argument.

Usage:
* `Boat.sensor` with `Port` (ordinary aperture regime). Results under
  `LensTheory`.
* `Boat.divSensor` with `Deck`, by division (degree zero here).
  Results additionally under `Degree.SensorTheory`. This includes
  precision upon continuation.

The two theorem packages are proved separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Screen

variable [Request] [Design] [Block] [Loom] [OptNorm] [Tidy]

/-! ## Physical sensor -/

def Boat.sensor (v : Boat) : KS2 → K :=
  WGeo.sensor v.actual.ν v.reg

class LensTheory : Prop where
  chord {v : Boat} {plate p} : v.Port plate false p →
    WGeo.Sensor.Chord (v.grid.plan plate false p (.base v.grid)) (c 114) v.actual v.reg
  sensor_width {v : Boat} {plate p} : v.Port plate false p → EvenZ p v.sensor
  sensor_price {v : Boat} {plate p} : v.Port plate false p → Price (-lumen) v.sensor
  arc {V : K → Boat} {plate p} :
    Boat.Move V → (∀ t ∈ delta, (V t).Port plate false p) →
    Arc (fun t => (V t).sensor)
  joint {X R : Type} [Reps X R] {V : X → Boat} {U} :
    Boat.Joint V U → (∀ t ∈ U, ∃ plate p, (V t).Port plate false p) →
    LiftsOn (fun t : X × KS2 => (V t.1).sensor t.2) (U ×ˢ Set.univ)

  sensor_phase {v : Boat} {plate p} : v.Port plate false p → ∀ φ,
    (v.phase φ).sensor = v.sensor
  sensor_rotate {v : Boat} {plate p} : v.Port plate false p → v.Axial → ∀ θ n,
    (v.rotate θ).sensor (KS2.rotate (KS3.az θ) n) = v.sensor n
  sensor_reindex {v w : Boat} {plate plate' p σ} :
    v.Port plate false p → w.Port plate' false p → Boat.Reindex σ v w →
    w.sensor = v.sensor
  sensor_ghost {v w : Boat} {plate plate' p} :
    v.Port plate false p → w.Port plate' false p → Boat.Flux v w →
    w.sensor = v.sensor

alias Boat.Port.chord := LensTheory.chord
alias Boat.Port.sensor_width := LensTheory.sensor_width
alias Boat.Port.sensor_price := LensTheory.sensor_price
alias Boat.Port.sensor_phase := LensTheory.sensor_phase
alias Boat.Port.sensor_rotate := LensTheory.sensor_rotate
alias Boat.Port.sensor_reindex := LensTheory.sensor_reindex
alias Boat.Port.sensor_ghost := LensTheory.sensor_ghost
alias Boat.Move.sensor := LensTheory.arc
alias Boat.Joint.sensor := LensTheory.joint

/-! ## Divided sensor -/

def Boat.divSensor (v : Boat) (lam : Dose) (n : KS2) : K :=
  Degree.desc 0 0 (fun z => (v.inflate z).sensor n) lam

class Degree.SensorTheory : Prop where
  divSensor_hol {v : Boat} {plate p} : v.Deck plate false p →
    Hol v.divSensor occPool
  sensor_eq {v : Boat} {plate p z} : v.Deck plate false p → z ∈ ampPool →
    (v.inflate z).sensor = v.divSensor (z^2)
  arc {V : K → Boat} {plate p} {lam : K → Dose} :
    Boat.Move V → (∀ t ∈ delta, (V t).Deck plate false p) →
    Arc lam → (∀ t ∈ delta, lam t ∈ occPool) →
    Arc (fun t => (V t).divSensor (lam t))
  joint {X R : Type} [Reps X R] {V : X → Boat} {U} {lam : X → Dose} :
    Boat.Joint V U → (∀ t ∈ U, ∃ plate p, (V t).Deck plate false p) →
    LiftsOn (fun t : X × Site => lam t.1 t.2) {t | t.1 ∈ U} →
    (∀ t ∈ U, lam t ∈ occPool) →
    LiftsOn (fun t : X × KS2 => (V t.1).divSensor (lam t.1) t.2) (U ×ˢ Set.univ)

alias Boat.Deck.divSensor_hol := Degree.SensorTheory.divSensor_hol
alias Boat.Deck.sensor_eq := Degree.SensorTheory.sensor_eq
alias Boat.Move.divSensor := Degree.SensorTheory.arc
alias Boat.Joint.divSensor := Degree.SensorTheory.joint

variable [Degree.SensorTheory] [ArcTheory]
open Degree

namespace Boat.Deck

variable {v w : Boat} {plate plate' : Tray} {p p' : ℝ} {lam lam' : Dose}
variable (h : v.Deck plate false p)
include h

theorem divSensor_compare {g : Dose → KS2 → K} (hg : Hol g occPool)
    {r} (he : ∀ z ∈ ampPool, Price r ((v.inflate z).sensor - g (z^2)))
    (hl : lam ∈ occPool) : Price r (v.divSensor lam - g lam) :=
  fun n => price_of_sq ((h.divSensor_hol.apply n).sub (hg.apply n))
    (fun z hz _ => by rw [← h.sensor_eq hz]; exact he z hz n) hl

variable [LensTheory] [FitTheory]

theorem divSensor_price (hl : lam ∈ occPool) : Price (-lumen) (v.divSensor lam) :=
  fun n => price_of_sq (f := fun lam => v.divSensor lam n) (h.divSensor_hol.apply n)
    (fun z hz _ => by rw [← h.sensor_eq hz]; exact (h.port_full hz).sensor_price n) hl

theorem divSensor_phase (hl : lam ∈ occPool) (φ : Phase) :
    (v.phase φ).divSensor lam = v.divSensor lam := by
  funext n
  refine eqOn_of_sq ((h.phase φ).divSensor_hol.apply n) (h.divSensor_hol.apply n) ?_ hl
  intro z hz _
  rw [← h.sensor_eq hz, ← (h.phase φ).sensor_eq hz,
    ← phase_inflate, (h.port_full hz).sensor_phase]

theorem divSensor_rotate (ha : v.Axial) (hl : lam ∈ occPool) (θ : K) (n : KS2) :
    (v.rotate θ).divSensor lam (KS2.rotate (KS3.az θ) n) = v.divSensor lam n := by
  refine eqOn_of_sq ((h.rotate θ).divSensor_hol.apply _) (h.divSensor_hol.apply n) ?_ hl
  intro z hz _
  rw [← h.sensor_eq hz, ← (h.rotate θ).sensor_eq hz,
    ← rotate_inflate, (h.port_full hz).sensor_rotate (ha.inflate z)]

theorem divSensor_ghost (hw : w.Deck plate' false p') (hf : Boat.Flux v w)
    (hl : lam ∈ occPool) (hl' : lam' ∈ occPool) (he : ∀ i, v.x i ≠ 0 → lam' i = lam i) :
    w.divSensor lam' = v.divSensor lam := by
  funext n
  refine agree_of_sq (hw.divSensor_hol.apply n) (h.divSensor_hol.apply n) ?_ hl' hl he
  intro z' hz' z hz _ _ he'
  rw [← h.sensor_eq hz, ← hw.sensor_eq hz',
    (h.port_full hz).sensor_ghost (hw.port_full hz') (hf.inflate he')]

theorem divSensor_reindex (hw : w.Deck plate' false p') {σ} (hs : Boat.Reindex σ v w)
    (hl : lam ∈ occPool) :
    w.divSensor (lam ∘ σ) = v.divSensor lam := by
  funext n
  have hσ : Hol (fun lam => w.divSensor (lam ∘ σ) n) occPool :=
    fun {l} ha hd => hw.divSensor_hol (g := fun t => l t ∘ σ)
      (fun i => ha (σ i)) (fun _ ht => (hd ht).comp hs.lifts) n
  refine eqOn_of_sq hσ (h.divSensor_hol.apply n) ?_ hl
  intro z hz _
  change w.divSensor ((z ∘ σ)^2) n = _
  have hz' := hz.comp hs.lifts
  rw [← h.sensor_eq hz, ← hw.sensor_eq hz',
    (h.port_full hz).sensor_reindex (hw.port_full hz') (hs.inflate z)]

theorem divSensor_width (hl : lam ∈ occPool) (hst : plate.Stays p lam) :
    EvenZ p (v.divSensor lam) := by
  refine closed_stays_of_sq ⟨fun _ => rfl, .const 0⟩ ?_ ?_ ?_ h.divSensor_hol
    (fun _ hd => ⟨_, h.divSensor_price hd⟩) ∅ (fun i hi => (Finset.notMem_empty i hi).elim)
    (fun z hz hs _ => by
      rw [← h.sensor_eq hz]
      exact (h.port hz le_rfl h.tier.2 hs).sensor_width) hl hst
  · intro f g hf hg
    exact
      ⟨fun x => congrArg₂ (· + ·) (hf.even x) (hg.even x),
       hf.reg.lifts.add hg.reg.lifts, fun x hx => (hf.reg.hol x hx).add (hg.reg.hol x hx)⟩
  · intro c f hf
    exact
      ⟨fun x => congrArg (c * ·) (hf.even x),
       (LiftsOn.const c).mul hf.reg.lifts, fun x hx => (Hol.const c).mul (hf.reg.hol x hx)⟩
  · intro f hf
    refine ⟨?_, ?_, ?_⟩
    · intro x
      refine eq_of_price fun a => ?_
      obtain ⟨g, hg, hp⟩ := hf a
      exact (hp (-x)).sub_trans ((hg.even x).symm ▸ (hp x).sub_symm)
    · exact LiftsOn.limit fun a =>
        let ⟨g,hg,hp⟩ := hf a; ⟨g,hg.reg.lifts,fun x _ => (hp x).sub_symm⟩
    · intro x hx y ha hd
      choose g hg hp using (fun n : ℕ => hf n)
      exact arc_of_convs (fun n => (hg n).reg.hol x hx ha hd)
        (fun t _ a => (tendsto_natCast_atTop_atTop.eventually
          (Filter.eventually_ge_atTop a)).mono (fun n hn => (hp n (y t)).sub_symm.mono hn))

theorem divSensor_width_full (hl : lam ∈ occPool) :
    EvenZ 1.1 (v.divSensor lam) :=
  (h.mono h.tier.2 le_rfl).divSensor_width hl (h.stays_full lam)

end Boat.Deck

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
