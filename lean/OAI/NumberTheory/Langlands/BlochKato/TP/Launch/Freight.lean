module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.Launch.Cargo
import OAI.NumberTheory.Langlands.BlochKato.TP.Y.Calcium
import OAI.NumberTheory.Langlands.BlochKato.TP.Budget.Tints
import OAI.NumberTheory.Langlands.BlochKato.TP.Sail.Cruise.Course
import OAI.NumberTheory.Langlands.BlochKato.TP.Peel.LinearProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pack.PackProof
import OAI.NumberTheory.Langlands.BlochKato.TP.Pad.World.Multiplier
import OAI.NumberTheory.Langlands.BlochKato.TP.RadAPI.RadClosure

/-!
# Triangle estimate capacity, TP Paper 9
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Launch

open ED ED.Code

variable {K d : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K] [Fintype d]

public theorem cargo_tec [Division] [TorsionData] [Phases] (R : Rates K) [R.Valid] (χ : Chime K d) :
    Cargo R χ (fun D p _ => Peel.Tec D p) := by
  intro _ _ _ w W B h
  have : W.B.Scalar := W.has_multiplier
  have : SMulCommClass K0 W.E.R W.R := W.commute_multiplier
  have : RadAPI := RadAPI.proved
  have mk : Light.MarkAPI R := h.timber.mark
  have ready := h.timber.ready
  refine Sail.board _ _ h.creek ready.rect (Peel.linearAPI mk) ?_
  intro m _ x y t p s hw i l j
  obtain ⟨q, k⟩ := Y.from_gallery hw.ne ready.gallery W.excellent rfl (m := fun I => I.mass 0)
    (fun I hi => ready.lit_ray hi _ (fun _ => W.excellent.radial.aura_add ..) hw.ne)
    (ready.lit (J m) hw.ne)
  let : Module s.D.E.R W.R := (inferInstance : Module W.E.R W.R)
  have : W.B.toSpectrum.Resonates s.D.E := (inferInstance : W.B.toSpectrum.Resonates W.E)
  have : W.B.FiniteLength s.D.E := (inferInstance : W.B.FiniteLength W.E)
  have c : Sail.Cruise s R (Pad.Chart.little K) w W.B _ q
      (W.B.includeCadre W.E w (Coef.pair m)) := {
    ex := W.excellent
    lit := l
    film := k
    base := rfl
    zoom := {
      inj := W.B.includeCadre_injective ..
      x a := (k.pulse.x_eq a).symm
      y b := (k.pulse.y_eq b).symm
      span d := by rw [k.pulse.plain]; exact W.B.bench_X ..
    }
    low := Iff.rfl
  }
  intro _ _ _ _ _ _ _
  exact c.paid i mk Pack.proved j

end OAI.NumberTheory.Langlands.BlochKato.TP.Launch
