module

public import OAI.NumberTheory.BSD.RADCOM.C10.Geo.Word
public import OAI.NumberTheory.BSD.RADCOM.C10.Stage.Defs
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter

/-!
# Repeating site geometry with coefficients

A `Root` is a starting stage for a single site (compact noise space,
geometry and a coefficient Cf). Repeat at independent slots, with
an extra global coefficient Y. Root templates on this word support:

* cylinders to larger slot sets;
* external operations on Y;
* box product as meet of cylinders.

**Clarification re box product.** It is called a product because
in a split evaluation (block diagonal covariance) it evaluates, up to
canonical wires, as a product. Not in general.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open Sheet

/-- Single slot starting data. -/
structure Root (s : Kit) where
  Ω : Samples
  geo : SiteGeo Ω
  Cf : s.N.Ob
  rk_Cf : Cf.rk = 1

namespace Root
variable {s : Kit} (r : Root s)

/-- Initial stage of a word geometry. -/
abbrev stage {C D : Type} [Fintype C] [Fintype D] (a : D ↪ C) (Y : s.N.Ob) :
    Stage s (r.Ω.power C) (a : D → C) :=
  ⟨r.geo.word a, .raw (r.Cf.letter C Y)⟩

/-- Templates at root do not depend on which slots are active. -/
abbrev Tpl (C : Type) [Fintype C] (Y : s.N.Ob) :=
  Term s (r.geo.P.repeat C) (r.Cf.letter C Y)

variable {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
  {Y : s.N.Ob}

/-- External cylinder. -/
def ext (C : Type) [Fintype C] (Y : s.N.Ob) (u : s.N.Cut) : r.Tpl C Y :=
  Term.extCut s _ _ ((Finset.univ.ten fun _ : C => r.Cf).full * u)

/-- Cylinder extension along an embedding. -/
def cyl (i : C ↪ D) (t : r.Tpl C Y) : r.Tpl D Y :=
  ((t.lift (r.geo.P.repeatEmb i)).amp (r.Cf.letter (Rest i) 1)).map _
    (r.Cf.extract i Y).inv

/-- External direct image. -/
def image (Z : s.N.Ob) (f : s.N.Arr) (t : r.Tpl C Y) : r.Tpl C Z :=
  t.map _ (r.Cf.withCoeff C f)

/-- Amplification on the right. -/
def amp (Z : s.N.Ob) (t : r.Tpl C Y) : r.Tpl C (Y * Z) :=
  (t.amp Z).cast (r.Cf.letter_mul C Y Z).symm

/-- Amplification on the left (tensor Z). -/
def ampL (Z : s.N.Ob) (t : r.Tpl C Y) : r.Tpl C (Z * Y) :=
  r.image _ (Y.swap Z) (r.amp Z t)

/-- Amplification from unit. -/
def coeff (Z : s.N.Ob) (t : r.Tpl C 1) : r.Tpl C Z :=
  (r.amp Z t).cast (congrArg _ (one_mul Z))

/-- Box product with coefficient (one factor has unit). -/
def pair (i : C ↪ E) (j : D ↪ E) (t : r.Tpl C 1) (u : r.Tpl D Y) :
    r.Tpl E Y :=
  r.coeff Y (r.cyl i t) ⊓ r.cyl j u

end Root
end OAI.NumberTheory.BSD.RADCOM.C10
