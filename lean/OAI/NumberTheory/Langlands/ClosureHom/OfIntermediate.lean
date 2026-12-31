module

public import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-!
# Closure hom for an intermediate field
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

namespace ClosureHom

variable {K : Type} [Field K] (L : IntermediateField K (AlgClosure K))

/-- The closure hom for the intermediate field L realizing its given inclusion. -/
@[expose] def ofIntermediate : ClosureHom K L :=
  ofEmb (algebraMap K L) L.val.toRingHom L.val.commutes

@[simp] lemma ofIntermediate_base : (ofIntermediate L).base = algebraMap K L := rfl

lemma ofIntermediate_bar (x : L) :
    (ofIntermediate L).bar x = algebraMap L (AlgClosure L) x :=
  ofEmb_bar _ _ _ _

lemma ofIntermediate_emb (h : (ofIntermediate L).base.Finite) :
    (ofIntermediate L).emb h = L.val.toRingHom :=
  ofEmb_emb ..

lemma ofIntermediate_image (h : (ofIntermediate L).base.Finite) :
    (ofIntermediate L).image h = L := by
  ext x
  rw [mem_image, ofIntermediate_emb]
  constructor
  · rintro ⟨y, rfl⟩; exact y.prop
  · exact fun hx => ⟨⟨x, hx⟩, rfl⟩

variable [FiniteDimensional K L]

lemma ofIntermediate_finite : (ofIntermediate L).base.Finite :=
  RingHom.finite_algebraMap.mpr inferInstance

lemma ofIntermediate_range : (ofIntermediate L).range = L.fixingSubgroup := by
  rw [← fixingSubgroup_image _ (ofIntermediate_finite L), ofIntermediate_image]

end ClosureHom
end OAI.NumberTheory.Langlands
