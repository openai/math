module
public import OAI.NumberTheory.BSD.RADCOM.C02.Sync.Gala
public import OAI.NumberTheory.BSD.RADCOM.C02.Zoom

/-!
# Output of the core synchronization argument

At each place the final room admits a full unit-scale passage from
a family of samples (in final units) at that place, preserving the
evaluation of signals. The unit change is encapsulated in
`Rhythm.zoom` in the samples themselves.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C02.Sync

open OAI.NumberTheory.HeckeWeil AR G Filter
open scoped Topology

variable {F : Frame} [Copies F] {S : Signals F}
variable {P : Type} {ν : P → ℝ} {R : Rhythm ν}

/-- Final local room representation. -/
structure Wire (r : R.Beat → Room S) (v : P) (L : Room S) where
  σ : Type 1
  i : σ → ℕ
  j (a : σ) : R.Sample (i a) v
  p : Passage (fun a => (R.zoom r ⟨i a, v, j a⟩).W) L.W (fun _ => 1)
  full : p.Full
  rel {A : F} (x : S.Var A) {t : ℝ} (ht : 0 ≤ t) :
    p.Rel (fun a => (R.zoom r ⟨i a, v, j a⟩).play x t) (L.play x t)
  small : Tendsto (fun a => R.rate (i a)) p.filter (𝓝 0)

abbrev Wire.beat {r : R.Beat → Room S} {v : P} {L : Room S}
    (w : Wire r v L) (a : w.σ) : R.Beat := ⟨w.i a, v, w.j a⟩

/-- Synchronized stage and representations. -/
structure Console (r : R.Beat → Room S) where
  localRoom : P → Room S
  g : Gala ν localRoom
  wire (v : P) : Wire r v (localRoom v)

end OAI.NumberTheory.BSD.RADCOM.C02.Sync
