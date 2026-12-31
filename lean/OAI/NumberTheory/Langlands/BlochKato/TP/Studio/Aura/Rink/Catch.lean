module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Flight
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink.Ray
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Shines.Glass

/-!
# Critical pivot via a window map

The flight is a scale-ball map; launch from the scalar window and transfer
through the world etching window. This gives a linear section-valued map
costing Flash. In particular the ray traces the value precisely through
light representatives, independent of choice of perch drawing.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink

open ED Scale _root_.Filter Horizontal
open Y hiding badge

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable {d : Type} [Fintype d] {A : Aura K} {R : Rates K} {χ : Chime K d}
variable (r : A.Rink R χ) {I : Batch}
variable (s : A.Shines R) (q : QBatch I)
variable (x : ℕ) (p : d → GaussRat)
variable (v : Place ℚ) (h : HB I)

open Classical in
/-- Perch lift. Only meaningful for active axis, unit marker, height ≥ 1. -/
def receive :
    r.lamp.Slides I →ₗ[A.Z.R] (A.dust I).X.W (perch x berth v h) :=
  if ok : r.active x ∧ OnPitch χ p ∧ 1 ≤ h then
    (flight ok.1 ok.2.1 (perch_lane ok.2.2 (draw h)) _).scaled (r.lamp.drum I)
      (s.rubbing q (A.perch_table ok.2.2 (draw h)))
  else 0

variable {r x p v h}
variable (hx : r.active x) (hp : OnPitch χ p)

include hx hp

lemma received
    {l e t} (he : Den e) (ht : (r.lamp.drum I).Rep e t l)
    {i f} (hh : 1 ≤ h) (hi : Draw h i) (tf : A.Tableau (perch x berth v h) f) :
    ∃ y, (s.lit q tf.high).lightWin.Rep (Flash * e) y (r.receive s q x p v h l) ∧
      s.toStageLights.Traces q tf y (r.ray I x p v i t) := by
  let tab := A.perch_table (x := x) (v := v) hh (draw h)
  have k := throw_trace (v := v) t hx hp hh (draw h) s.toStageLights q
  refine ⟨_, ?_, follow_ray (draw h) s.toStageLights q hi tf k⟩
  rw [← s.rubbing_rep q tab, LinearEquiv.apply_symm_apply,
    receive, dite_eq_left ⟨hx, hp, hh⟩]
  exact Ball.Map.scaled_rep _ _ he ht

lemma receive_flash {l t} (ht : (r.lamp.drum I).Rep 1 t l)
    (hh : 1 ≤ h) {f} (tf : A.Tableau (perch x berth v h) f) :
    ∃ y, (s.lit q tf.high).lightWin.Rep Flash y (r.receive s q x p v h l) ∧
      s.toStageLights.Traces q tf y (r.ray I x p v (reps h) t) := by
  simpa only [mul_one] using received s q hx hp Den.one ht hh (draw h) tf

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Aura.Rink
