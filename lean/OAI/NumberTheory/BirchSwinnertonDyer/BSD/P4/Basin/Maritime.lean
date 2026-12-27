module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Sky
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Graph.Roc.Bollard
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict.Exit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Spinnaker
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Landing.Cloth.Cloth

/-!
# Interface to a global run: full residues and exiting lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Category Limits Subobject
open BSD.SharedCat

namespace BSD.P4.Basin

open Landing Soundings Rec Filling Local Graph Depth Log P3.Raw Reflex

variable {B : Basin} {Y : Primary} {p : Nat.Primes}
  {s : Soundings} {S Ω : Finset Nat.Primes} {r : Radius p} {d : ℤ → ℝ}

open Strict SharedCat

local notation "π" => Frac.functor (some (p : ℕ))
local notation "L" => flotilla B.R p
local notation "φ" => ballastR B.R

def Harbor.Takes (h : B.Harbor Y s S Ω r d) (g : B.Gravel)
    {wharf : Wharf (basin (B.pair Y) p p).complex (g.raft Y p d).slot.term
      ((B.driftwood Y).image (keel B.R p).rev) r₀.a r₀.ell}
    (bench : Afloat wharf r.cut (r.high (jump p)) r.q)
    {I : Type} [Fintype I] (x : Roc I B.filament h.loft) : Prop :=
  (h.drift g).press.Coverage ∧
  (L).toKeel.Bed (x.low.image φ).term (wharf.lat r₀.ell) ∧
  ∃ q : Quay bench.mooring (Exit.loc (h.drift g).press) (Exit.arch (h.drift g).press)
          ((x.pre φ).cx L),
    (∀ i, q.lat i = (x.pre φ).lat L (wharf.lat r₀.ell) i) ∧
    ∀ (m : Marking Y) (t : B.Inkling m) (z : B.filament ⟶ x.X.term 1),
      (weakens B.R).map z = crumb t ≫ h.loft.vert.qB 1 →
      B.bleu p t ≫ (π).map (q.qB.f 1) = (π).map (B.win p ≫ (keel B.R p).rev.map z)

/-- Landing for a global run.
The hypothesis on `z` in `run` means it's the paint column for `m`
at this vertical quotient, with a suitable contact `t`.
-/
structure Maritime (h : B.Harbor Y s S Ω r d) (g : B.Gravel) where
  wharf : Wharf (basin (B.pair Y) p p).complex (g.raft Y p d).slot.term
      ((B.driftwood Y).image (keel B.R p).rev) r₀.a r₀.ell
  bench : Afloat wharf r.cut (r.high (jump p)) r.q
  run {I : Type} [Fintype I] (x : Roc I B.filament h.loft) : h.Takes g bench x
  coat : wharf.ref = Cloth.ref p ((B.refrain Y).good_envelope (B.song Y).motif.weather h.stable.tidy)
  rain (t : ℝ) (i : ℤ) : wharf.set t i ≫ wharf.readout.f i =
      g.setTrench Y p d t i ≫ (g.deluge Y p).f i

lemma Maritime.read {h : B.Harbor Y s S Ω r d} {g : B.Gravel}
    (M : Maritime h g) (t u : ℝ) (hu : r₀.a ≤ u) (i : ℤ) :
    M.wharf.read t u i = ((g.chant Y p d u hu).tune i).app t := by
  rw [Bugle.read, ← assoc, M.rain, assoc]
  exact g.set_deluge_survey ..

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
