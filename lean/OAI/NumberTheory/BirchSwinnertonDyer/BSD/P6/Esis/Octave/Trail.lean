module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Octave.Droplet
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Concert
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.Waterline.Inlet
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis.Reciprocity
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.PathMark.BacklotAccess

/-!
# Slant extensions from K lifts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis

open CategoryTheory Plate Common Spray Garden Sing ExtQ Edge Polar
open scoped Common.Analytic TensorProduct Real

namespace Octave

variable {E : EC ℚ} {D t : ℕ} [Tall D]
variable {ι : Type} [Fintype ι] {P : ι → Tile D} {Q : Tile D}
  (hp : ∀ i, P i ≠ 0) (hq : Q ≠ 0)

open PathMark Waterline

theorem raw_lift (t) (hq : Q ≠ 0) :
    ∃ α : LiftK D t, valueB α = raw t Q := (raw_twice hq).lifts

include hp in
lemma raw_twice_sum : Twice (∑ i, raw t (P i)) :=
  .sum fun i ↦ raw_twice (hp i)

variable (φ : PoseD D E)
include hp hq

lemma hue_casts :
    (lamp D t).Casts (2*(t+1) : ℕ)
      ((φ.feedsHigh t here).pourOne ℚ) (∑ i, raw t (P i)) (raw t Q) (hue φ t P Q) := by
  obtain ⟨T,hT,-⟩ := reciprocity (φ.feedsHigh t here) (lamp_dark D t)
    (raw_twice_sum hp).precious (raw_twice hq).precious E.qp_proj
    (0 : E.pt (.id ℚ)) (map_zero (E.toGS.map here rfl))
  exact Classical.epsilon_spec ⟨_,hT⟩

section
variable (C : Crossing φ.f) {α β : LiftK D t}
    (a : valueB α = ∑ i, raw t (P i)) (b : valueB β = raw t Q)
    {z} (hz : Descends (cup (lamp D t) α β) z)
include a b hz

lemma basin_hue : basin E (t+1) (C.transfer z) = hue φ t P Q :=
  Waterline.trace (φ.feeds here) _ C (raw_twice_sum hp).precious.deg
    (raw_twice hq).precious.deg a b hz (hue_casts hp hq φ)

lemma basin_proffer : basin E (t+1) (hushSign t • C.transfer z) = proffer φ t P Q := by
  rw [map_smul, basin_hue hp hq φ C a b hz, proffer]

end

theorem hue_backlot : hue φ t P Q ∈ backlot E (t+2) := by
  obtain ⟨α,a⟩ := (raw_twice_sum (t := t) hp).lifts
  obtain ⟨β,b⟩ := raw_lift t hq
  obtain ⟨_,hz⟩ := descends_exists (cup (lamp D t) α β)
  obtain ⟨C⟩ := vine_crossing (φ.feeds here)
  rw [← basin_hue hp hq φ C a b hz, backlot_eq]
  exact mem_backyard_succ.mpr ⟨_,basin_read _⟩

end Octave
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Esis
