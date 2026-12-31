module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Pinned
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
Pinning for inclusion sales (age not necessary).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission _root_.CategoryTheory Lab

variable {mode : Seal.Mode}
variable {I : Type} {S : Theme I}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]

variable {U : UFrame I} {x : Years K S}
variable {F : Face} {m n : S.Records}

lemma pins_sale [SealLaw] [BookLaw] (h : (x.stage U).Sale mode F m F n 1) :
    Pins (Extends U x mode F m F n Eq) (x.next U mode F m F n) := by
  let e := h.admit
  constructor
  · exact ⟨e.includes,e.gen,fun z hz => ⟨z,hz,rfl⟩,
      by rintro z hz _ _ rfl; exact e.at_here.shows hz⟩
  · intro _ k
    exact e.source.ready.unique (e.target.ready.seated mode) (r := 1) (s := 1)
      ⟨k.seeds, fun z hz => k.gauges.reads z hz z hz rfl⟩
      ⟨e.gen, fun _ hz => e.at_here.shows hz⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
