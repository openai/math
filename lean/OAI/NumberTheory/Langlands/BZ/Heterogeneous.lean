module

public import OAI.NumberTheory.Langlands.BZ.OccursBasic
import OAI.NumberTheory.Langlands.SmRep.LengthBasic

/-!
# Heterogeneous isomorphism and embedding

For rewriting and transitivity through rank equalities, especially for
associativity of products and lists.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {n m k : ℕ}

/-- Move a representation to an equal rank. -/
@[instance_reducible]
def castRep (h : n = m) (π : SmRep (MGL n K)) : SmRep (MGL m K) :=
  h ▸ π

/-- Isomorphic after transporting along rank equality. -/
def HIso (π : SmRep (MGL n K)) (σ : SmRep (MGL m K)) : Prop :=
  ∃ h : n = m, (castRep h π).IsIso σ

/-- Embeds into after transporting along rank equality. -/
def HEmbeds (π : SmRep (MGL n K)) (σ : SmRep (MGL m K)) : Prop :=
  ∃ h : n = m, ∃ f : (castRep h π).Hom σ, Function.Injective f

variable {π : SmRep (MGL n K)} {σ : SmRep (MGL m K)} {τ : SmRep (MGL k K)}
variable {ν : SmRep (MGL n K)}

@[simp] lemma castRep_rfl (π : SmRep (MGL n K)) : castRep rfl π = π := rfl

lemma castRep_castRep (h : n = m) (h' : m = k) :
    castRep h' (castRep h π) = castRep (h.trans h') π := by
  subst m k; rfl

namespace HIso

lemma rank (h : HIso π σ) : n = m := h.choose

lemma iff (h : n = m) : HIso π σ ↔ (castRep h π).IsIso σ :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩

@[simp] lemma iff_same : HIso π ν ↔ π.IsIso ν := iff rfl

lemma of_isIso (h : π.IsIso ν) : HIso π ν := iff_same.mpr h

lemma same (h : HIso π ν) : π.IsIso ν := iff_same.mp h

@[refl] lemma refl (π : SmRep (MGL n K)) : HIso π π := .of_isIso (.refl _)

@[symm] lemma symm (h : HIso π σ) : HIso σ π := by
  have := h.rank; subst m
  exact .of_isIso h.same.symm

lemma trans (h : HIso π σ) (h' : HIso σ τ) : HIso π τ := by
  have := h.rank; subst m
  have := h'.rank; subst k
  exact .of_isIso (h.same.trans h'.same)

lemma cast (h : n = m) (π : SmRep (MGL n K)) : HIso π (castRep h π) :=
  ⟨h, .refl _⟩

lemma repAt (x : Irr K) (h : x.rank = n) : HIso x.rep (x.repAt h) := cast h _

lemma embeds (h : HIso π σ) : HEmbeds π σ := by
  obtain ⟨hr, ⟨e⟩⟩ := h
  exact ⟨hr, e.toHom, e.injective⟩

lemma irred_iff (h : HIso π σ) : π.Irred ↔ σ.Irred := by
  have := h.rank; subst m
  exact h.same.irred_iff

lemma ofRep_eq (h : HIso π σ) : Irr.ofRep π = Irr.ofRep σ := by
  have := h.rank; subst m
  exact Irr.ofRep_congr h.same

lemma constituents_eq (h : HIso π σ) : constituents π = constituents σ := by
  have := h.rank; subst m
  exact constituents_congr h.same

lemma finiteLength_iff (h : HIso π σ) : π.FiniteLength ↔ σ.FiniteLength := by
  have := h.rank; subst m
  exact h.same.finiteLength_iff

lemma occurs_iff (h : HIso π σ) (x : Irr K) : x.Occurs π ↔ x.Occurs σ := by
  have := h.rank; subst m
  exact x.occurs_congr h.same

lemma embeds_iff (h : HIso π σ) (x : Irr K) : x.Embeds π ↔ x.Embeds σ := by
  have := h.rank; subst m
  exact x.embeds_congr h.same

lemma quotOf_iff (h : HIso π σ) (x : Irr K) : x.QuotOf π ↔ x.QuotOf σ := by
  have := h.rank; subst m
  exact x.quotOf_congr h.same

lemma ofRep (hi : π.Irred) : HIso (Irr.ofRep π).rep π :=
  of_isIso (Irr.isIso_ofRep hi)

lemma iff_of_irred (hi : π.Irred) (hs : σ.Irred) : HIso π σ ↔ Irr.ofRep π = Irr.ofRep σ :=
  ⟨ofRep_eq, fun e => (ofRep hi).symm.trans (e.symm ▸ ofRep hs)⟩

lemma rep_iff (x : Irr K) :
    HIso x.rep π ↔ π.Irred ∧ Irr.ofRep π = x := by
  constructor
  · intro h
    exact ⟨h.irred_iff.mp x.irred, h.ofRep_eq.symm.trans x.ofRep_rep⟩
  · rintro ⟨hi, rfl⟩
    exact ofRep hi

lemma iff_constituents (x : Irr K) :
    HIso x.rep π ↔ constituents π = {x} :=
  (rep_iff x).trans constituents_eq_singleton.symm

@[simp] lemma rep_rep (x y : Irr K) : HIso x.rep y.rep ↔ x = y := by
  simp [iff_of_irred x.irred y.irred]

end HIso

namespace HEmbeds

lemma rank (h : HEmbeds π σ) : n = m := h.choose

lemma iff (h : n = m) :
    HEmbeds π σ ↔ ∃ f : (castRep h π).Hom σ, Function.Injective f :=
  ⟨fun ⟨_, e⟩ => e, fun e => ⟨h, e⟩⟩

lemma iff_same : HEmbeds π ν ↔ ∃ f : π.Hom ν, Function.Injective f := iff rfl

lemma mk (f : π.Hom ν) (hf : Function.Injective f) : HEmbeds π ν := iff_same.mpr ⟨f, hf⟩

lemma same (h : HEmbeds π ν) : ∃ f : π.Hom ν, Function.Injective f := iff_same.mp h

@[refl] lemma refl (π : SmRep (MGL n K)) : HEmbeds π π := (HIso.refl π).embeds

lemma trans (h : HEmbeds π σ) (h' : HEmbeds σ τ) : HEmbeds π τ := by
  have := h.rank; subst m
  have := h'.rank; subst k
  obtain ⟨f, hf⟩ := h.same
  obtain ⟨g, hg⟩ := h'.same
  exact mk (g.comp f) (hg.comp hf)

lemma isSubquotient (h : HEmbeds π ν) : π.IsSubquotient ν := by
  obtain ⟨f, hf⟩ := h.same
  exact ⟨_, f, .id _, hf, Function.surjective_id⟩

lemma constituents_le (h : HEmbeds π σ) (hs : σ.FiniteLength) :
    constituents π ≤ constituents σ := by
  have := h.rank; subst m
  exact BZ.constituents_le h.isSubquotient hs

lemma iso_of_card_le (h : HEmbeds π σ) (hs : σ.FiniteLength)
    (hc : (constituents σ).card ≤ (constituents π).card) : HIso π σ := by
  have := h.rank; subst m
  rw [card_constituents, card_constituents] at hc
  exact .of_isIso (h.isSubquotient.isIso_of_card_factors_le hs hc)

@[simp] lemma rep_iff (x : Irr K) : HEmbeds x.rep π ↔ x.Embeds π := Iff.rfl

end HEmbeds

namespace Irr

lemma Embeds.hEmbeds {x : Irr K} (h : x.Embeds π) : HEmbeds x.rep π := h

lemma Embeds.htrans {x : Irr K} (h : x.Embeds π) (h' : HEmbeds π σ) : x.Embeds σ :=
  h.hEmbeds.trans h'

lemma Occurs.htrans {x : Irr K} (h : x.Occurs π) (h' : HEmbeds π σ) : x.Occurs σ := by
  have := h'.rank; subst m
  exact h.trans h'.isSubquotient

end Irr

instance : Trans (HIso (K := K) (n := n) (m := m)) (HIso (m := k)) HIso := ⟨HIso.trans⟩

instance : Trans (HEmbeds (K := K) (n := n) (m := m)) (HEmbeds (m := k)) HEmbeds :=
  ⟨HEmbeds.trans⟩

instance : Trans (HEmbeds (K := K) (n := n) (m := m)) (HIso (m := k)) HEmbeds :=
  ⟨fun h h' => h.trans h'.embeds⟩

instance : Trans (HIso (K := K) (n := n) (m := m)) (HEmbeds (m := k)) HEmbeds :=
  ⟨fun h h' => h.embeds.trans h'⟩

end OAI.NumberTheory.Langlands.BZ
