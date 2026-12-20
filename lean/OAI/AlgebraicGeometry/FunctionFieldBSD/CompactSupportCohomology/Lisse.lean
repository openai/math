module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle
public import OAI.NumberTheory.Transcendence.Deep.Lisse.Operations

/-!
# Lisse abelian sheaves

Abbreviation for having underlying finite local system.
-/

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.AbSh
variable {S T : Site}

abbrev Lisse (A : AbSh S) := A.sheets.Lisse


variable {A : AbSh S} {B : AbSh S} {C : AbSh T}

lemma Lisse.of_bijective (ha : A.Lisse) (f : A.Hom B)
    (hf : ∀ x, Bijective (f.app x)) :
    B.Lisse :=
  ha.of_map (fun x => Equiv.ofBijective _ (hf x)) f.map

lemma Lisse.pullAb (ha : A.Lisse) (f : Geom T S) :
    (f.pullAb A).Lisse :=
  ha.pull f

lemma Lisse.of_arrow (ha : A.Lisse) (f : A.Arrow C)
    (hf : ∀ x, Bijective (f.app x)) :
    C.Lisse :=
  (ha.pullAb f.base).of_bijective f.hom hf


end OAI.NumberTheory.Transcendence.AbSh
