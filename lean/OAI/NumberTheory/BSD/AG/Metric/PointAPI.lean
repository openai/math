module

public import OAI.NumberTheory.BSD.AG.Metric.PointDefs

/-!
## API between torus points and points of the curve space
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG.Curve

open RankCircuits RankCircuits.EC ShaFiniteness

/-- `ofPt` is an equivariant additive isomorphism with matching coordinates;
similarly on points over a field of definition. -/
class PtAPI : Prop where
  coords_ofPt (E : Geo) {P : Pt} (h : P ≠ 0) :
    Z E (ofPt E P) = 1 ∧ X E (ofPt E P) = E.T.x P ∧ Y E (ofPt E P) = E.T.y P
  toPt_ofPt (E : Geo) (P : Pt) : toPt E (ofPt E P) = P
  ofPt_toPt (E : Geo) (P : Curve E (.of ℂ)) : ofPt E (toPt E P) = P
  test_auto_ofPt (E : Geo) (g : AutC) (P : Pt) :
    test (ofPt E P) g.toRingHom = ofPt E (E.auto g P)
  ofDefined_bijective (E : Geo) (F : Amb) : Function.Bijective (ofDefined E F)
  test_ofDefined (E : Geo) (F : Amb) (P : Defined E F) :
    test (ofDefined E F P) F.val.toRingHom = ofPt E P

attribute [simp] PtAPI.toPt_ofPt PtAPI.ofPt_toPt

export PtAPI (coords_ofPt toPt_ofPt ofPt_toPt test_auto_ofPt ofDefined_bijective test_ofDefined)

variable [PtAPI]

lemma ofPt_bijective (E : Geo) : Function.Bijective (ofPt E) :=
  ⟨Function.LeftInverse.injective (toPt_ofPt E), fun x => ⟨_, ofPt_toPt E x⟩⟩

lemma toPt_bijective (E : Geo) : Function.Bijective (toPt E) :=
  ⟨Function.LeftInverse.injective (ofPt_toPt E), fun x => ⟨_, toPt_ofPt E x⟩⟩

@[simp] lemma ofPt_eq_zero (E : Geo) (P : Pt) : ofPt E P = 0 ↔ P = 0 :=
  map_eq_zero_iff _ (ofPt_bijective E).1

@[simp] lemma toPt_eq_zero (E : Geo) (P : Curve E (.of ℂ)) : toPt E P = 0 ↔ P = 0 :=
  map_eq_zero_iff _ (toPt_bijective E).1

lemma toPt_test_auto (E : Geo) (g : AutC) (P : Curve E (.of ℂ)) :
    toPt E (test P g.toRingHom) = E.auto g (toPt E P) := by
  obtain ⟨P, rfl⟩ := (ofPt_bijective E).2 P
  rw [test_auto_ofPt, toPt_ofPt, toPt_ofPt]

lemma test_ofPtAt {E : Geo} {F : Amb} {P : Pt} (h : P ∈ Defined E F) :
    test (ofPtAt E F P) F.val.toRingHom = ofPt E P := by
  rw [ofPtAt_def h, test_ofDefined]

lemma toPt_mem_defined (E : Geo) (F : Amb) (P : Curve E (.of F)) :
    toPt E (test P F.val.toRingHom) ∈ Defined E F := by
  obtain ⟨P, rfl⟩ := (ofDefined_bijective E F).2 P
  rw [test_ofDefined, toPt_ofPt]
  exact P.prop

lemma ofPtAt_toPt (E : Geo) (F : Amb) (P : Curve E (.of F)) :
    ofPtAt E F (toPt E (test P F.val.toRingHom)) = P := by
  obtain ⟨P, rfl⟩ := (ofDefined_bijective E F).2 P
  rw [test_ofDefined, toPt_ofPt, ofPtAt_def P.prop]

end OAI.NumberTheory.BSD.AG.Curve
