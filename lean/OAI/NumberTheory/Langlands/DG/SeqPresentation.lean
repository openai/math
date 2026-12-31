module

public import OAI.NumberTheory.Langlands.Roofs
public import OAI.NumberTheory.Langlands.DG.SeqStop
public import OAI.NumberTheory.Langlands.DG.SeqPost

/-!
# Presentations by sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.seq

open CategoryTheory Limits

variable {R D T : DGCat.{0}}

/-- The presenting sequences themselves. -/
abbrev Scripts (P : Diag seq R → Prop) := (seq ⤇ R).full P

/-- Inclusion. -/
abbrev inputs (P : Diag seq R → Prop) : Strict (Scripts P) (seq ⤇ R) :=
  (seq ⤇ R).ι P

/-- Sending every script to a sequence admitting a colimit. -/
def Admits (P : Diag seq R → Prop) (F : Enh R T) : Prop :=
  ∀ X, P X → ∃ Y, ∃ f : F.comp X ⟶ Y, IsColim f

/-- Given F, universal family of images of scripts. -/
@[instance_reducible]
def perform (P : Diag seq R → Prop) (F : Enh R T) : Enh (Scripts P) (seq ⤇ T) :=
  (F.post seq).comp (inputs P).enh

/-- A diagram of sequences and the induced cocone map from the performed family.
Y takes values in constant sequences (the colimit targets).
-/
structure ScriptCone (P : Diag seq R → Prop) (F : Enh R T) where
  Y : Enh (Scripts P) (seq ⤇ T)
  u : perform P F ⟶ Y
  colim (X) : IsColim (atV u X)

variable {P : Diag seq R → Prop} {F : Enh R T}

abbrev vertZero (T : DGCat) : Strict (seq ⤇ T) T := vert T (K := seq) (0:ℕ)

/-- Sequence colimit functor on scripts upon applying F. -/
@[instance_reducible]
def ScriptCone.apex (c : ScriptCone P F) : Enh (Scripts P) T :=
  (vertZero T).enh.comp c.Y

/--
The enhanced functor j presents D via selected raw sequences P.

A cocone exists whose colimit functor has roofs and is essentially surjective;
in particular it's a localization (with background DG results).
-/
structure Presents [Stable R] (P : Diag seq R → Prop) (j : Enh R D) : Prop where
  stable : (seq ⤇ R).triCat.Stable P
  stops : ∀ (n : ℕ) (X : Diag seq R), Stops n X → P X
  cone : ∃ c : ScriptCone P j, HasRoofs c.apex.h ∧ c.apex.h.EssSurj

/-- F annihilates kernels among scripts. -/
def RespectsNull (P : Diag seq R → Prop) (j : Enh R D) (F : Enh R T) : Prop :=
  ∀ X, P X → IsNull (j.comp X) → IsNull (F.comp X)

/-- The functor G preserves colimits of scripts. -/
def Realizes (P : Diag seq R → Prop) (j : Enh R D) (G : Enh D T) : Prop :=
  ∀ X, P X → ∀ Y (u : j.comp X ⟶ Y), IsColim u → IsColim ((G.post seq).h.map u)

/-- Extension and uniqueness statements. -/
structure ScriptUP (P : Diag seq R → Prop) (j : Enh R D) (T : DGCat.{0}) : Prop where
  extend : ∀ F : Enh R T, Admits P F → RespectsNull P j F →
    ∃ G : Enh D T, Realizes P j G ∧ Nonempty (G.comp j ≅ F)
  bijective : ∀ (G H : Enh D T), Realizes P j G → Realizes P j H →
    Function.Bijective (fun a : G ⟶ H => (j.pre T).h.map a)

end OAI.NumberTheory.Langlands.DG.seq
