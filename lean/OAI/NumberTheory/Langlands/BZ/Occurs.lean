module

public import OAI.NumberTheory.Langlands.BZ.Irr.Basic
public import OAI.NumberTheory.Langlands.SmRep.LengthDefs

/-!
# Heterogeneous occurrence

Relations on a bundled irreducible class and a representation, allowing
initially heterogeneous ranks. This way equalities of bundled classes can
be used by rewriting.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}

/-- Jordan–Hölder constituents (assuming finite length). -/
def constituents (π : SmRep (MGL n K)) : Multiset (Irr K) :=
  π.factors.map (Irr.mk n)

namespace Irr

/-- Occurrence as a subquotient. -/
def Occurs (x : Irr K) (π : SmRep (MGL n K)) : Prop :=
  ∃ h : x.rank = n, (x.repAt h).IsSubquotient π

/-- Occurrence as a subrepresentation. -/
def Embeds (x : Irr K) (π : SmRep (MGL n K)) : Prop :=
  ∃ h : x.rank = n, ∃ f : (x.repAt h).Hom π, Function.Injective f

/-- Occurrence as a quotient. -/
def QuotOf (x : Irr K) (π : SmRep (MGL n K)) : Prop :=
  ∃ h : x.rank = n, ∃ f : π.Hom (x.repAt h), Function.Surjective f

variable {x : Irr K} {π : SmRep (MGL n K)}

lemma Occurs.rank (h : x.Occurs π) : x.rank = n := h.choose
lemma Embeds.rank (h : x.Embeds π) : x.rank = n := h.choose
lemma QuotOf.rank (h : x.QuotOf π) : x.rank = n := h.choose

lemma Embeds.occurs (h : x.Embeds π) : x.Occurs π := by
  obtain ⟨hr, f, hf⟩ := h
  exact ⟨hr, _, f, .id _, hf, Function.surjective_id⟩

lemma QuotOf.occurs (h : x.QuotOf π) : x.Occurs π := by
  obtain ⟨hr, f, hf⟩ := h
  exact ⟨hr, _, .id _, f, Function.injective_id, hf⟩

lemma occurs_iff (hr : x.rank = n) :
    x.Occurs π ↔ (x.repAt hr).IsSubquotient π :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hr, h⟩⟩

lemma embeds_iff (hr : x.rank = n) :
    x.Embeds π ↔ ∃ f : (x.repAt hr).Hom π, Function.Injective f :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hr, h⟩⟩

lemma quotOf_iff (hr : x.rank = n) :
    x.QuotOf π ↔ ∃ f : π.Hom (x.repAt hr), Function.Surjective f :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨hr, h⟩⟩

lemma embeds_rep (x : Irr K) : x.Embeds x.rep :=
  ⟨rfl, .id _, Function.injective_id⟩

lemma quotOf_rep (x : Irr K) : x.QuotOf x.rep :=
  ⟨rfl, .id _, Function.surjective_id⟩

end Irr

end OAI.NumberTheory.Langlands.BZ
