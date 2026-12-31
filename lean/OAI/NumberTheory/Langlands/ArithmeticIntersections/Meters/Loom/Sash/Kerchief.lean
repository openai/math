module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Loom.Sash.Strand
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Air.AirTransmit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Mist.MistWave

/-!
# Loom: sash for fixed digit atoms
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

variable {X : Type} [Finite X] {r : Air.Range}

open Digit
variable [AddCommGroup X] {Z : Type}

variable (c) in
@[implicit_reducible] def pigment (x : Note p X Z r) (z : Z) : Dye c p X where
  y _ _ := Measurements.Reading.da p _ (fun o => o.elim 0 (fun i => x.row z (DA.ι p i)))
  ok _ _ := Measurements.Reading.valid_da_digit ..
  lc _ _ := .of_forall fun _ => rfl

lemma pigment_read (x : Note p X Z r) (z : Z) (s u) :
    (pigment c x z).read s u = x.wire z :=
  Measurements.Reading.pull_da _ _

variable (c)
variable [VerticalSystem] (xs : List (Note p X Z r)) (z : Z)

@[implicit_reducible] def kerchief : Sash c p (fun _ => X) :=
  fun s => .pile (kiln c p (fun _ => X) r.base s)
    (.stack fun x : {x // x ∈ xs} => (pigment c x.val z).strand x.val.w s)

lemma kerchief_wash [TestNet] (s) : (kerchief c xs z s).Wash :=
  (kiln_wash c p (fun _ => X) r.base s).pile (Fabric.wash_stack fun _ => Dye.strand_wash _ _ _)

section
variable [TestAPI]

lemma kerchief_tight : ∀ᶠ s in atTop, (kerchief c xs z s).Tight (c.ceiling s) := by
  have : ∀ᶠ s in atTop, ∀ x : {x // x ∈ xs},
      ((pigment c x.val z).strand x.val.w s).Tight (c.ceiling s) :=
    eventually_all.mpr fun _ => Dye.strand_tight ..
  exact ((kiln_tight c p (fun _ => X) r.base).and this).mono
    fun _ h => h.1.pile (Fabric.stack_tight h.2)

lemma kerchief_raw (s u) :
    (kerchief c xs z s).raw u = (Mist.puff xs (fun _ _ => z)).pose s u := by
  simp only [kerchief,Fabric.pile,Fabric.pair,Fabric.stack,Dye.strand_raw,pigment_read]
  unfold Mist.puff
  simp only
  rw [← air,cutRows, iSup_subtype]
  rfl

end
variable [PacketAPI] [PeriodAPI] [PPower p X] [TestNet]

lemma kerchief_covers (hr : r.Octave p) :
    (kerchief c xs z).Covers (Mist.puff xs (fun _ _ => z))
      (fun _ => (physical p X).cost (lattice xs z)) where
  raw := kerchief_raw c xs z
  price _ _ :=
    (Cuts.packet_paid _ _ (valid xs hr z) ((Air.window xs).choose_spec z)).price
  tight := kerchief_tight ..
  wash := kerchief_wash c xs z

omit [TestNet] in
theorem puff_wet (hr : r.Octave p) :
    (Mist.puff xs (c := c) (fun _ _ => z)).Wet (fun _ => 1) := by
  intro i
  rw [Mist.puff_clip]
  exact ((mild xs _ hr).choose_spec _).1

end Sash
end Loom
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters
