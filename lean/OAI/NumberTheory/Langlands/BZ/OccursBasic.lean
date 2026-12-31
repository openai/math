module

public import OAI.NumberTheory.Langlands.BZ.Irr.Multiplicity
import OAI.NumberTheory.Langlands.SmRep.Length
import OAI.NumberTheory.Langlands.SmRep.FG

/-!
# Occurrence, embedding, quotient and constituent API
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BZ

variable {K : Type} [NontriviallyNormedField K] {n : ℕ}
variable {π σ τ : SmRep (MGL n K)} {x : Irr K}

namespace Irr

lemma Occurs.trans (h : x.Occurs π) (hs : π.IsSubquotient σ) : x.Occurs σ := by
  obtain ⟨hr, h⟩ := h
  exact ⟨hr, h.trans hs⟩

lemma Embeds.trans (h : x.Embeds π) (i : π.Hom σ) (hi : Function.Injective i) :
    x.Embeds σ := by
  obtain ⟨hr, f, hf⟩ := h
  exact ⟨hr, i.comp f, hi.comp hf⟩

lemma QuotOf.trans (h : x.QuotOf π) (p : σ.Hom π) (hp : Function.Surjective p) :
    x.QuotOf σ := by
  obtain ⟨hr, f, hf⟩ := h
  exact ⟨hr, f.comp p, hf.comp hp⟩

lemma Occurs.iso (h : x.Occurs π) (e : π.IsIso σ) : x.Occurs σ :=
  h.trans e.isSubquotient

lemma Embeds.iso (h : x.Embeds π) (e : π.IsIso σ) : x.Embeds σ := by
  obtain ⟨e⟩ := e
  exact h.trans e.toHom e.injective

lemma QuotOf.iso (h : x.QuotOf π) (e : π.IsIso σ) : x.QuotOf σ := by
  obtain ⟨e⟩ := e
  exact h.trans e.symm.toHom e.symm.surjective

lemma occurs_congr (x : Irr K) (e : π.IsIso σ) : x.Occurs π ↔ x.Occurs σ :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩

lemma embeds_congr (x : Irr K) (e : π.IsIso σ) : x.Embeds π ↔ x.Embeds σ :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩

lemma quotOf_congr (x : Irr K) (e : π.IsIso σ) : x.QuotOf π ↔ x.QuotOf σ :=
  ⟨fun h => h.iso e, fun h => h.iso e.symm⟩

lemma embeds_ofRep (hπ : π.Irred) : (ofRep π).Embeds π :=
  (ofRep π).embeds_rep.iso (isIso_ofRep hπ)

lemma quotOf_ofRep (hπ : π.Irred) : (ofRep π).QuotOf π :=
  (ofRep π).quotOf_rep.iso (isIso_ofRep hπ)

lemma occurs_ofRep (hπ : π.Irred) : (ofRep π).Occurs π :=
  (embeds_ofRep hπ).occurs

lemma ofRep_occurs_iff (hπ : π.Irred) : (ofRep π).Occurs σ ↔ π.IsSubquotient σ := by
  constructor
  · intro h
    exact (isIso_ofRep hπ).symm.isSubquotient.trans ((occurs_iff (x := ofRep π) rfl).mp h)
  · exact (occurs_ofRep hπ).trans

lemma ofRep_embeds_iff (hπ : π.Irred) :
    (ofRep π).Embeds σ ↔ ∃ f : π.Hom σ, Function.Injective f := by
  constructor
  · rintro ⟨_, f, hf⟩
    obtain ⟨e⟩ := isIso_ofRep hπ
    exact ⟨f.comp e.symm.toHom, hf.comp e.symm.injective⟩
  · rintro ⟨f, hf⟩
    exact (embeds_ofRep hπ).trans f hf

lemma ofRep_quotOf_iff (hπ : π.Irred) :
    (ofRep π).QuotOf σ ↔ ∃ f : σ.Hom π, Function.Surjective f := by
  constructor
  · rintro ⟨_, f, hf⟩
    obtain ⟨e⟩ := isIso_ofRep hπ
    exact ⟨e.toHom.comp f, e.surjective.comp hf⟩
  · rintro ⟨f, hf⟩
    exact (quotOf_ofRep hπ).trans f hf

lemma Occurs.nontrivial (h : x.Occurs π) : Nontrivial π := by
  obtain ⟨hr, V, f, g, hf, hg⟩ := h
  let := (x.irred_repAt hr).nontrivial
  have : Nontrivial V := hg.nontrivial
  exact Function.Injective.nontrivial hf

lemma exists_occurs (π : SmRep (MGL n K)) (hn : Nontrivial π) : ∃ x : Irr K, x.Occurs π := by
  obtain ⟨σ, hσ, h⟩ := π.exists_irred_isSubquotient hn
  exact ⟨_, (ofRep_occurs_iff hσ).mpr h⟩

lemma exists_embeds (h : π.FiniteLength) (hn : Nontrivial π) : ∃ x : Irr K, x.Embeds π := by
  obtain ⟨σ, f, hσ, hf⟩ := h.exists_irred_sub hn
  exact ⟨_, (embeds_ofRep hσ).trans f hf⟩

lemma exists_quotOf (h : π.FiniteLength) (hn : Nontrivial π) : ∃ x : Irr K, x.QuotOf π := by
  obtain ⟨σ, f, hσ, hf⟩ := h.exists_irred_quot hn
  exact ⟨_, (quotOf_ofRep hσ).trans f hf⟩

end Irr

lemma constituents_congr (e : π.IsIso σ) : constituents π = constituents σ := by
  rw [constituents, constituents, e.factors_eq]

lemma constituents_le (h : π.IsSubquotient σ) (hs : σ.FiniteLength) :
    constituents π ≤ constituents σ :=
  Multiset.map_le_map (h.factors_le hs)

lemma constituents_ses {f : π.Hom σ} {g : σ.Hom τ} (h : SmRep.SES f g) (hs : σ.FiniteLength) :
    constituents σ = constituents π + constituents τ := by
  rw [constituents, h.factors hs, Multiset.map_add]
  rfl

@[simp] lemma card_constituents (π : SmRep (MGL n K)) :
    (constituents π).card = π.factors.card := Multiset.card_map ..

lemma constituents_eq_zero (h : π.FiniteLength) : constituents π = 0 ↔ Subsingleton π := by
  simp [constituents, h.factors_eq_zero]

lemma irred_iff_card_constituents : π.Irred ↔ (constituents π).card = 1 := by
  rw [card_constituents, SmRep.irred_iff_card_factors]

lemma mem_constituents (h : π.FiniteLength) : x ∈ constituents π ↔ x.Occurs π := by
  rw [constituents, Multiset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨rfl, h.mem_factors.mp hy⟩
  · rintro ⟨hr, hq⟩
    subst n
    exact ⟨x.val, h.mem_factors.mpr hq, rfl⟩

lemma finiteLength_of_mem_constituents (h : x ∈ constituents π) : π.FiniteLength := by
  obtain ⟨y, hy, _⟩ := Multiset.mem_map.mp h
  exact SmRep.finiteLength_of_mem_factors hy

lemma occurs_of_mem_constituents (h : x ∈ constituents π) : x.Occurs π :=
  (mem_constituents (finiteLength_of_mem_constituents h)).mp h

lemma constituents_irred (h : π.Irred) : constituents π = {Irr.ofRep π} := by
  rw [constituents, h.factors, Multiset.map_singleton, Irr.ofRep,
    SmRep.Irr.ofRep_eq_irr π h]

lemma constituents_eq_singleton :
    constituents π = {x} ↔ π.Irred ∧ Irr.ofRep π = x := by
  constructor
  · intro h
    have hi : π.Irred := irred_iff_card_constituents.mpr (by rw [h]; simp)
    rw [constituents_irred hi, Multiset.singleton_inj] at h
    exact ⟨hi, h⟩
  · rintro ⟨hi, rfl⟩
    exact constituents_irred hi

namespace Irr

lemma Occurs.eq_ofRep (h : x.Occurs π) (hi : π.Irred) : x = ofRep π := by
  rw [← mem_constituents hi.finiteLength, constituents_irred hi,
    Multiset.mem_singleton] at h
  exact h

lemma occurs_iff_of_irred (hi : π.Irred) : x.Occurs π ↔ x = ofRep π :=
  ⟨fun h => h.eq_ofRep hi, fun h => h.symm ▸ occurs_ofRep hi⟩

lemma embeds_iff_of_irred (hi : π.Irred) : x.Embeds π ↔ x = ofRep π :=
  ⟨fun h => h.occurs.eq_ofRep hi, fun h => h.symm ▸ embeds_ofRep hi⟩

lemma quotOf_iff_of_irred (hi : π.Irred) : x.QuotOf π ↔ x = ofRep π :=
  ⟨fun h => h.occurs.eq_ofRep hi, fun h => h.symm ▸ quotOf_ofRep hi⟩

@[simp] lemma occurs_rep_iff (x y : Irr K) : x.Occurs y.rep ↔ x = y := by
  rw [occurs_iff_of_irred y.irred, ofRep_rep]

@[simp] lemma occurs_repAt_iff (x y : Irr K) (h : y.rank = n) :
    x.Occurs (y.repAt h) ↔ x = y := by subst n; exact occurs_rep_iff x y

@[simp] lemma embeds_rep_iff (x y : Irr K) : x.Embeds y.rep ↔ x = y := by
  rw [embeds_iff_of_irred y.irred, ofRep_rep]

@[simp] lemma embeds_repAt_iff (x y : Irr K) (h : y.rank = n) :
    x.Embeds (y.repAt h) ↔ x = y := by subst n; exact embeds_rep_iff x y

@[simp] lemma quotOf_rep_iff (x y : Irr K) : x.QuotOf y.rep ↔ x = y := by
  rw [quotOf_iff_of_irred y.irred, ofRep_rep]

@[simp] lemma quotOf_repAt_iff (x y : Irr K) (h : y.rank = n) :
    x.QuotOf (y.repAt h) ↔ x = y := by subst n; exact quotOf_rep_iff x y

@[simp] lemma constituents_rep (x : Irr K) : constituents x.rep = {x} :=
  constituents_eq_singleton.mpr ⟨x.irred, x.ofRep_rep⟩

@[simp] lemma constituents_repAt (x : Irr K) (h : x.rank = n) :
    constituents (x.repAt h) = {x} := by subst n; exact x.constituents_rep

lemma multiplicity_pos (h : π.FiniteLength) : 0 < x.multiplicity π ↔ x.Occurs π := by
  classical
  rw [multiplicity_eq_count, Multiset.count_pos, mem_constituents h]

lemma multiplicity_le (x : Irr K) (h : π.IsSubquotient σ) (hs : σ.FiniteLength) :
    x.multiplicity π ≤ x.multiplicity σ := by
  classical
  rw [multiplicity_eq_count, multiplicity_eq_count]
  exact Multiset.le_iff_count.mp (constituents_le h hs) x

end Irr

end OAI.NumberTheory.Langlands.BZ
