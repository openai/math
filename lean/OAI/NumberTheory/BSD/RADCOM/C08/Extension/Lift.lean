module
public import OAI.NumberTheory.BSD.RADCOM.C08.Extension.Loom
public import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Spool
public import OAI.NumberTheory.BSD.RADCOM.C08.Section.OptimalDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Renew
open Sheet Coh Diag
universe u

section
variable [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι}
variable {W D : Coh} [W.Here]
variable {G : QGroup} {L : Joint U W D}

/-- Explicit presentation, satisfying also the lower endpoint condition. -/
structure Displays (s : Slide (Strong.id W) L G) (Φ : CoreAction W G) (c : ι → ℝ)
    (A : Part L) (B : ZSeq G ι → D.C.Ob) : Prop extends s.Shows Φ c A B where
  boosted : Boosted U c (s.slice 1)

/-- Vertical asset with a boosted presentation. -/
structure Boost (Φ : CoreAction W G) (c : ι → ℝ)
    (A : Part L) (B : ZSeq G ι → D.C.Ob) : Prop extends Bare Φ c A B where
  exists_displays : ∃ s, Displays s Φ c A B

namespace Spool
variable (p : Spool L.toUltra)

/-- Data witnessing lift: display plus induction-compatible
bundle link for X. -/
structure Runs (s : Slide (Strong.id W) L G) (Φ : CoreAction W G) (c : ι → ℝ)
    (A : Part L) (B : ZSeq G ι → D.C.Ob)
    (t : ι → W.C.Slice) (x : L.BLink) (X : D.C.Ob) : Prop
    extends Displays s Φ c A B where
  thread : p.Thread (s.slice 1) s.clear s.shadow.g t x
  target : x.tgt = X

def Lifts (Φ : CoreAction W G) (c : ι → ℝ)
    (A : Part L) (B : ZSeq G ι → D.C.Ob) (X : D.C.Ob) : Prop :=
  ∃ s t x, p.Runs s Φ c A B t x X

def loom (Φ : CoreAction W G) (c : ι → ℝ)
    (S : D.C.Ob) (ρ : ℝ) (P : Profile G) : Loom L G :=
  ⟨S,P,ρ,p.Lifts Φ c⟩

end Spool
end

class LiftTheory : Prop where
  sound [UPTheory] {ι : Type u} [Small.{1} ι] {U : Ultrafilter ι} [FreeUl U]
    {W D : Coh} [W.Here] [D.Here] {G : QGroup} {L : Joint U W D} [Shifted L]
    {Φ : CoreAction W G} [Φ.Optimal]
    {p : Spool L.toUltra} {c S ρ P} :
    p.Valid Φ c S ρ P → (p.loom Φ c S ρ P).Sound

end OAI.NumberTheory.BSD.RADCOM.Renew
