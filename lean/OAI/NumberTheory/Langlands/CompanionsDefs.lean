module

public import OAI.NumberTheory.Langlands.TraceSpectra
public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.GeoFrobenius

/-!
# Companions

P8, definition and existence/uniqueness. Working symmetrically,
with embeddings of a fixed algebraic closure of ℚ into each coefficient field.
This is equivalent to fixing once an embedding into ℂ and then using the inverse
of a comparison to transport that embedding to a coefficient field, since every
choice arises in this way.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.FRep

open Filter _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}

variable [PeriodRings]

/-- Two representations are companions if both are geometric semisimple and their
arithmetic Frobenius polynomials agree via the embeddings at almost all places. -/
structure Companions (X : FRep (QpBar p) (AbsGal F)) (j : AlgClosure ℚ →+* QpBar p)
    (Y : FRep (QpBar q) (AbsGal F)) (j' : AlgClosure ℚ →+* QpBar q) : Prop where
  left : X.Geometric
  right : Y.Geometric
  ss : X.Semisimple
  ss' : Y.Semisimple
  roots : ∀ᶠ v in cofinite, SameRoots j j' (X.aFrobRoots v) (Y.aFrobRoots v)

namespace Companions

theorem symm (h : X.Companions j Y j') : Y.Companions j' X j :=
  ⟨h.right, h.left, h.ss', h.ss, h.roots.mono fun _ ⟨u,a,b⟩ => ⟨u,b,a⟩⟩

theorem trans {r : ℕ} [Fact r.Prime] {Z : FRep (QpBar r) (AbsGal F)}
    {j'' : AlgClosure ℚ →+* QpBar r} (h : X.Companions j Y j')
    (h' : Y.Companions j' Z j'') : X.Companions j Z j'' := by
  refine ⟨h.left, h'.right, h.ss, h'.ss', ?_⟩
  filter_upwards [h.roots, h'.roots]
  rintro v ⟨u,hx,hy⟩ ⟨t,hy',hz⟩
  cases Multiset.map_injective j'.injective (hy.trans hy'.symm)
  exact ⟨u,hx,hz⟩

end Companions
end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.FRep

open Filter _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}

variable [PeriodRings]

structure Companions.Basic (X : FRep (QpBar p) (AbsGal F)) (j : AlgClosure ℚ →+* QpBar p)
    (Y : FRep (QpBar q) (AbsGal F)) (j' : AlgClosure ℚ →+* QpBar q) : Prop where
  unique {Y' : FRep (QpBar q) (AbsGal F)} (h : X.Companions j Y' j') : Y.Iso Y'
  simple : X.Simple ↔ Y.Simple
  dim : X.dim = Y.dim

end OAI.NumberTheory.Langlands.FRep

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- Existence/uniqueness and preservation of simples. -/
class CompanionsTheorem [PeriodRings] : Prop where
  exists_right {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} (h : X.Geometric) (s : X.Semisimple)
    (j : AlgClosure ℚ →+* QpBar p) (j' : AlgClosure ℚ →+* QpBar q) :
    ∃ Y, X.Companions j Y j'
  basic {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
    {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}
    (h : X.Companions j Y j') : FRep.Companions.Basic X j Y j'

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.FRep.Companions

open GaloisReciprocity

open Filter _root_.NumberField

variable {F : Type} [Field F] [NumberField F] {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {Y : FRep (QpBar q) (AbsGal F)}
  {j : AlgClosure ℚ →+* QpBar p} {j' : AlgClosure ℚ →+* QpBar q}

variable [PeriodRings] [CompanionsTheorem]

theorem unique (h : X.Companions j Y j') {Y' : FRep (QpBar q) (AbsGal F)}
    (h' : X.Companions j Y' j') : Y.Iso Y' := (CompanionsTheorem.basic h).unique h'

theorem dim (h : X.Companions j Y j') : X.dim = Y.dim :=
  (CompanionsTheorem.basic h).dim

theorem simple (h : X.Companions j Y j') : X.Simple ↔ Y.Simple :=
  (CompanionsTheorem.basic h).simple

theorem refl (h : X.Geometric) (s : X.Semisimple) (j : AlgClosure ℚ →+* QpBar p) :
    X.Companions j X j := by
  obtain ⟨_, h⟩ := CompanionsTheorem.exists_right h s j j
  exact h.trans h.symm

end OAI.NumberTheory.Langlands.FRep.Companions
