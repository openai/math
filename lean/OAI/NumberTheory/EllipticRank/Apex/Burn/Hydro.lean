module
public import OAI.NumberTheory.EllipticRank.Apex.Burn.Cage

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Virtual Chip Set Filter Topology

variable {S : Scene} {F : Fleet} {C : Frame S}

variable {D : F.Slot → Set C.M} {K L α : Type} [Field K] [NormedField L]

/-- Entry of product. -/
def Fleet.emit (F : Fleet) {A : Type*} [CommRing A] (w : F.Slot → A) (e : F.Entry) :=
  ∑ i, w (F.x e.1 i e.2.2) * w (F.y e.1 e.2.1 i)

/-- Single center tap (score a). -/
def rodTap (z : Sig S L α) (a : ℝ) : Tape S L α :=
  {Extra.tap z (rod (S.core 0) a)}

namespace Cage
variable (c : Cage D) (f : F.Slot → Row S L)

/-- Blank split introducing a variable masked to slot window. -/
def starter (s : F.Slot) : Tape S L α :=
  {Extra.split (f s) 0 (fun n => (c.cut n s).map C.site)}

/-- Install all slot variables. -/
def ignite : Tape S L α := ∑ s, c.starter f s

/-- Slot signal; note sign convention. -/
def spawn (s : F.Slot) : Sig S L α :=
  -variableAt (f s)

/-- Tap each slot to a, each output to 2a plus h. -/
def flash (a : ℝ) (h : F.I → ℝ) : Tape S L α :=
  (∑ s, rodTap (spawn f s) a) +
    ∑ j, rodTap (F.emit (spawn f) j) (2*a+h j.1)

end Cage

/-- An engine which delivers a return on the literal slot taps system. -/
structure Hydro {v : K →+* L} (E : Engine S (Row S L) v) : Prop where
  blank {α : Type} [Finite α] [Nonempty α] (x : Config S K α) (t : Tape S L α)
    {r : Row S L} (fresh : r ∉ used t) (s : Shape S.Site) :
    E.cost x (t + {.split r 0 s}) = E.cost x t
  earn {F : Fleet} {C : Frame S} {D : F.Slot → Set C.M}
    {R : F.Slot → ℝ} {q : ℝ} (wet : F.Wet R q) (rate : ∀ s, R s < C.mass (D s))
    {a : ℝ} (ha : 1 ≤ a) {h : F.I → ℝ} (hn : ∀ i, 0 ≤ h i)
    {α : Type} [Finite α] [Nonempty α] (x : Config S K α) (t : Tape S L α)
    (c : Cage D) (f : F.Slot → Row S L) (inj : Function.Injective f)
    (fresh : ∀ s, f s ∉ used t) :
    E.cost x t + ↑((∑ s, a*C.mass (D s)) + F.payoff R q h) ≤
      E.cost x (t + c.ignite f + Cage.flash f a h)

end OAI.NumberTheory.EllipticRank.Apex
