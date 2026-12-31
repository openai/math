module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance.Extends
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.DepotKeys
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.At

/-!
Gauge readings and seed-diagram inclusion determine an arrow;
this characterizes horizontal extensions through entries.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance

open LatticeModifications Supply Emission _root_.CategoryTheory Lab

variable {mode : Seal.Mode}
variable {I : Type} {S : Theme I}
variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]

variable {U : UFrame I} {x : Years K S} {p : x.Buttons} {s : ℕ → ℕ}
variable {F G : Face} {m n : S.Records}
variable {R : (F → ℂ) → (G → ℂ) → Prop}

variable [DayLaw] [SealLaw]

lemma Extends.unique (a : x.Grown U p s F m) (b : x.Grown U p s G n)
    {f g} (h : Extends U x mode F m G n R f) (k : Extends U x mode F m G n R g) :
    f = g := by
  obtain ⟨_,src⟩ := a
  obtain ⟨_,dst⟩ := b
  choose! w hw ew using h.gauges.meets
  let p' := fun z => (x.venue U mode G n).P.price (w z)
  have c : ∀ ⦃z⦄, z ∈ F.cone.tube → mode.Complete (p' z) :=
    fun z hz => (dst.lights mode).ready.seated mode (hw z hz)
  exact (src.lights mode).ready.unique c
    (r := 1) (s := 1)
    ⟨h.seeds, fun z hz => h.gauges.reads z hz _ (hw z hz) (ew z hz)⟩
    ⟨k.seeds, fun z hz => k.gauges.reads z hz _ (hw z hz) (ew z hz)⟩

variable [BookLaw]

lemma extends_next (a : x.Grown U p s F m) (b : x.Grown U p s G n)
    (aug : Theme.Records.Augment U F m G n 1)
    (adm : (x.stage U).Admits mode F G n)
    (gauges : Measured (x.venue U mode F m) (x.venue U mode G n) R
      (x.next U mode F m G n)) :
    Extends U x mode F m G n R (x.next U mode F m G n) := by
  obtain ⟨_,src⟩ := a
  obtain ⟨_,dst⟩ := b
  have e : (x.stage U).Admission mode F m G n 1 :=
    ⟨src.sale mode dst aug,adm⟩
  exact ⟨e.includes,e.gen,gauges⟩

lemma extends_inclusion (h : x.Incl U p s F m n 1) :
    Extends U x mode F m F n Eq (x.next U mode F m F n) := by
  obtain ⟨⟨_,src⟩,⟨_,dst⟩,aug⟩ := h
  have e := (src.sale mode dst aug).admit
  exact ⟨e.includes,e.gen,fun z hz => ⟨z,hz,rfl⟩,
    by rintro z hz _ _ rfl; exact e.at_here.shows hz⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Provenance
