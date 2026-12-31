module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit.RampaAPI
public import OAI.NumberTheory.Langlands.BlochKato.TP.Amp.Pitch

/-!
# Digit encoding at amplitude `pitch`
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit

open Amp

variable {R V X Y L : Type} [Ring R]
  [AddCommGroup V] [Module R V] [AddCommGroup X] [Module R X]
  [AddCommGroup Y] [Module R Y] [AddCommGroup L] [Module R L]
  {B : Ball R V}

section
variable (W : Window B X) (ice : HR → Submodule R Y)
  (lat : L →ₗ[R] Y) (red : L →ₗ[R] V) (hz : HZ →+* Module.End R Y)

def pitchMap : ice room →ₗ[R] ice topCut := by
  classical
  exact if h : Set.MapsTo (hz drone) (ice room) (ice topCut)
    then (hz drone).restrict (fun _ hx => h hx) else 0

/-- Like encode, but first multiply by the amplitude. -/
def send : ice room →ₗ[R] X := (encode W ice lat red).comp (pitchMap ice hz)

structure OnPitch : Prop extends Valid W ice lat red hz where
  drone_bij : Set.BijOn (hz drone) (ice room) (ice topCut)
  drone_ker {y : Y} : y ∈ ice room → (hz drone y ∈ ice 1 ↔ y ∈ ice pitch⁻¹)

end

namespace OnPitch

variable {W : Window B X} {ice : HR → Submodule R Y}
  {lat : L →ₗ[R] Y} {red : L →ₗ[R] V} {hz : HZ →+* Module.End R Y}
  (h : OnPitch W ice lat red hz)
include h

lemma drone_mem {y : Y} (hy : y ∈ ice room) : hz drone y ∈ ice topCut :=
  h.drone_bij.mapsTo hy

lemma pitchMap_apply (y : ice room) : (pitchMap ice hz y : Y) = hz drone y := by
  unfold pitchMap
  rw [dite_eq_left h.drone_bij.mapsTo]
  rfl

lemma send_surj : Function.Surjective (send W ice lat red hz) := by
  refine h.surj.comp (f := pitchMap ice hz) ?_
  intro z
  obtain ⟨y,hy,hyz⟩ := h.drone_bij.surjOn z.property
  exact ⟨⟨y,hy⟩, Subtype.ext ((h.pitchMap_apply _).trans hyz)⟩

lemma send_ker {y : ice room} :
    send W ice lat red hz y = 0 ↔ (y : Y) ∈ ice pitch⁻¹ := by
  unfold send
  rw [LinearMap.comp_apply, h.toValid.ker, h.pitchMap_apply, h.drone_ker y.property]

lemma send_apply (y : ice room) :
    send W ice lat red hz y =
      encode W ice lat red ⟨hz drone y, h.drone_mem y.property⟩ :=
  congrArg (encode W ice lat red) (Subtype.ext (h.pitchMap_apply y))

lemma send_rep {d : HZ} (hd : Den d) {y : ice room} {p : L}
    (hp : lat p - hz (d * drone) y ∈ ice d.intReal) :
    W.Rep d (red p) (send W ice lat red hz y) := by
  rw [h.send_apply]
  apply h.toValid.rep hd
  rw [map_mul] at hp
  exact hp

end OnPitch

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Digit
