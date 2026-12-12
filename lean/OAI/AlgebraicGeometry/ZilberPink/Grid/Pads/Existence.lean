module

public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pad.Calculus
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Center
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Stack
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Integer
public import OAI.AlgebraicGeometry.ZilberPink.Grid.Pads.Scale
import OAI.AlgebraicGeometry.ZilberPink.Grid.Register.Existence

/-!
This follows the Hodge grid (§§L1–3) and wire calculus (§F) of the Zilber–Pink
manuscript and uses the formalization of *Arithmetic estimates*.
-/

public noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
open OAI.NumberTheory.Transcendence.PeriodBounds

open Nonstandard ValuedLattice Filter

class Kit (M : World) [Arith M] [BandRules M] : Prop extends BandLaw M,
  TensorData M, StackEnv M, MirrorData M, TurnEnv M, IntEnv M, ScaleData M, BeltData M

theorem Kit.event : ∀ᵂ M, ∀ [BandRules M], Kit M := by
  eventually M =>
  intro _
  exact {
    toBandLaw := ‡BandLaw.event
    toTensorData := ‡TensorData.event
    toStackEnv := by have h := ‡StackEnv.event; exact h
    toMirrorData := ‡MirrorData.event
    toTurnEnv := by have h := ‡TurnEnv.event; exact h
    toIntEnv := by have h := ‡IntEnv.event; exact h
    toScaleData := ‡ScaleData.event
    toBeltData := ‡BeltData.event
  }

attribute [local instance low] ixOf_finite

variable [M : World] [Arith M] [BandRules M] [Kit M]
variable {k : ★ ℝ} {a : ★ Arena} {t : Temp}

def orbit (b : Model k a t) (z : Orb b .unit) : PadCalculus k a t where
  toRegisterModel := b.toRegisterModel
  huge_k := b.huge_k
  Orb I := Orb b (ixOf I)
  orbLattice {I} _ _ := inferInstance
  orbTally {I} _ _ := inferInstance
  orbExists {I} _ _ := ⟨stack (fun _ : I => z)⟩
  Sound := Sounds
  band_ K X := X.band K
  tensor_ := tensor
  stack_ X := stack X
  play_ := play
  conj_ := mirror
  scale_ {I} := scale I
  restrict_band_ := restrict_band
  eventually_gap_ X Y := by rw [gap_eq]; exact eventually_toll X Y
  band_tensor_ := band_tensor
  ht_tensor_ := height_tensor
  band_stack_ K X := band_stack X K
  ht_stack_ X := height_stack X
  play_one_ {I} _ _ _ := by let := Fintype.ofFinite I; exact play_one
  play_mul_ hg hh := play_mul hg hh
  gap_play_ := gap_play
  ht_play_ := height_play
  play_tensor_ := play_tensor
  band_integral_ := band_integral
  band_conj_ K I _ _ := band_mirror b (ixOf I) K
  conj_conj_ := mirror_twice
  ht_conj_ := height_mirror
  conj_play_ := play_mirror
  conj_tensor_ := tensor_mirror
  scale_eq_play_ {I} := scale_eq I
  scale_le_ {I} _ _ _ := by let := Fintype.ofFinite I; exact scale_le I
  band_scale_two_ {I} _ _ := by let := Fintype.ofFinite I; exact band_scale_two I
  sound_for I _ _ _ h := ⟨_, sound b h⟩
  sound_exists_ X := ⟨_, X.sounds⟩
  sound_viable_ := Sounds.viable
  sound_ht_ := Sounds.height_eq
  sound_gap_ hx hy := (gap_eq ..).trans (hx.toll_eq hy)
  sound_band_ := Sounds.band
  sound_near_ := Sounds.near
  sound_band_eq_ := Sounds.band_eq
  sound_low_ hx hy := (hx.sort_pair hy).1
  sound_high_ hx hy := (hx.sort_pair hy).2
  sound_tensor_ := Sounds.tensor
  sound_stack_ x X := sound_stack X x
  sound_conj_ := Sounds.conj
  sound_play_ := Sounds.turn_inside
  sound_scale_ {I} _ _ _ _ hx _ hz := by
    classical
    let := Fintype.ofFinite I
    exact hx.turn_scale hz
  sound_hub_ := sound_hub

theorem exists_orbital (hk : Huge k) (ha : Fit a) (g : t.Good) {x : Roll a t .unit}
    (hx : x.Viable) : Nonempty (PadCalculus k a t) := by
  obtain ⟨bench⟩ := bench_exists a hk.log g
  let b : Model k a t := ⟨bench,hk,ha⟩
  exact ⟨orbit b (orb b hx)⟩

end OAI.AlgebraicGeometry.ZilberPink.Grid.PadModel
