module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Sash.SachetLocal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Amplitude.AmplitudeF

/-!
# Loom: price-measurable padding of both readings
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters


namespace Loom

variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Arith Measurements Filter Patchwork _root_.MeasureTheory Conservatory
open scoped Ac PF.PrimeCentral _root_.Topology Classical

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {c : Conservatory B} {p : Nat.Primes}

namespace Sash

open ArithmeticGeometry.Langlands

open _root_.NumberField Story

variable (c p)

section
variable (x : Reading)

abbrev scarlet : Hue c p x.lab :=
  fun s u => x.radio (angle c p x.F s u)

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]

@[implicit_reducible] def rose [ProfileAPI] : Dye c p x.lab where
  y s u := .physical (fun i => integerMap (angle c p x.F s u) (i.elim 0 x.y))
  ok _ _ := Measurements.Reading.valid_physical _
  lc s u := (angle_lc x.F u).mono fun v h => by rw [h]

lemma bright_rose [VerticalSystem] [TestAPI] [Pricing] :
    Bright (scarlet c p x) (rose c p x) x.a x.b 1 where
  entries := by
    funext s u
    exact Measurements.Reading.pull_physical _ _
  sky i := Amplitude.reading _ x (fun s => angle c p x.F s (i.rep s))
  room s u := Amplitude.reading _ x (fun _ => angle c p x.F s u)
end

variable (x : Cube)
variable {J : Type} [Fintype J] (b : Module.Basis J ℤ (𝓞 x.F))

abbrev azure : Hue c p x.letters :=
  fun s u => x.radio (angle c p x.F s u)

abbrev cobalt : Hue c p x.letters :=
  fun s u => x.relay b (angle c p x.F s u)

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval]


@[implicit_reducible] def iris [ProfileAPI] (f : x.letters → 𝓞 x.F) : Dye c p x.letters where
  y s u := .arith ((angle c p x.F s u).comp x.color.toRingEquiv.toRingHom) x.q
    (fun i => i.elim 0 f)
  ok _ _ := Measurements.Reading.valid_branch ..
  lc s u := (angle_lc x.F u).mono fun v h => by rw [h]

variable [VerticalSystem] [TestAPI] [Pricing]
variable {E : Finset Nat.Primes} (hx : x.Valid E) (hp : p ∈ E)
include hx hp

lemma bright_azure :
    Bright (azure c p x) (iris c p x OKMod.rep) x.a x.b x.q where
  entries := by
    funext s u
    exact Measurements.Reading.pull_branch _ _ _ _
  sky i := Amplitude.box _ x (fun s => angle c p x.F s (i.rep s)) hx hp
  room s u := Amplitude.box _ x (fun _ => angle c p x.F s u) hx hp

lemma bright_cobalt :
    Bright (cobalt c p x b) (iris c p x (First.BasisRead.rep b)) x.a x.b x.q where
  entries := by
    funext s u
    exact Measurements.Reading.pull_branch _ _ _ _
  sky i := Amplitude.box_basis _ x (fun s => angle c p x.F s (i.rep s)) hx hp b
  room s u := Amplitude.box_basis _ x (fun _ => angle c p x.F s u) hx hp b

end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
