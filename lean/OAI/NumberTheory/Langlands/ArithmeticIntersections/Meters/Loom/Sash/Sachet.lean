module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Sash.Strand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirTent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Mist.MistWave

/-!
# Loom: sash for a reading/box atom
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

open Air PF.Charts

variable {X : Type} [Finite X]

abbrev Hue (c : Conservatory B) (p : Nat.Primes) (X : Type) [Finite X] :=
  ∀ s, c.space p s → Measurements.Reading p X

variable [VerticalSystem] (y : Hue c p X) (d : Dye c p X)

open Beam Amplitude

/-- Local reading uniformity, padding and price identities. -/
structure Bright (a b wt : ℝ) : Prop where
  entries : d.read = y
  sky (i : c.Sky p) : Tone (c.harp i).r (fun s => y s (i.rep s)) a b wt
  room (s : ℕ) (u : c.space p s) : Tone (cell c s u) (fun _ => y s u) a b wt

variable (r : Air.Range) (σ : Rise) {h : ℝ} (hh : 0 ≤ h)

@[implicit_reducible] def sachet : Sash c p (fun _ => X) :=
  fun s => .pile (kiln c p (fun _ => X) r.base s) (d.strand (tentWave r σ hh) s)

variable {r y d} {wt : ℝ}

include hh in
lemma Bright.wet (ok : Bright y d r.lo r.hi wt) :
    (Mist.page y r.lo r.hi σ r.base h).Wet (fun _ => 1) := by
  intro i
  rw [Mist.page_clip]
  exact (ok.sky i σ σ _ _ _ _ r.heat hh r.heat hh).left.tame

variable [TestAPI] [TestNet]


lemma Bright.covers (ok : Bright y d r.lo r.hi wt) :
    (sachet d r σ hh).Covers (Mist.page y r.lo r.hi σ r.base h)
      (fun _ => cost r.lo r.hi (Real.log (Nat.card X)) 0 wt σ (mode r.base h)) where
  raw s u := by
    rw [← ok.entries]
    exact truncated r σ hh ((cell c s u).c s) c.ap (d.valid s u) 0
  price s u := by
    have t := (ok.room s u σ σ _ _ _ _ r.heat hh r.heat hh).left
    exact (t.tame.clear s).real.symm.trans (congrArg _ (t.price s))
  tight := by
    filter_upwards [kiln_tight c p (fun _ => X) r.base, d.strand_tight (tentWave r σ hh)]
      with s hs ht
    exact hs.pile ht
  wash s := (kiln_wash c p (fun _ => X) r.base s).pile (d.strand_wash _ _)

end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
