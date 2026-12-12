import OAI.CategoryTheory.DG.ContextEvaluation
import OAI.Geometry.ExoticSphere.Decomposition.HeightAndSeams

/-!
Projection and reflection of incidence inputs assemble the ordered words at a vertex.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace SlotAction
open _root_.CategoryTheory ContextPresentation

namespace ContextPresentation

variable {C : Type} [LinearGrammar C] {x : Inputs C}

theorem term_then_projection (y : ContextPresentation C) (i : y.ι) (f : x ⟶ y.toInputs) :
    (f ≫ y.projection i).term () = f.term i := by
  rw [Inputs.term_comp, term_projection, LinearGrammar.var_sub]

theorem awake_projection (y : ContextPresentation C) (i : y.ι) :
    Inputs.usedInputs (y.projection i) = {i} := by
  ext j; simp [projection, Inputs.usedInputs_pick, eq_comm]

end ContextPresentation

open Decomposition OAI.Geometry.ExoticSphere.Incidence Manifold.TorusGluing

namespace IncidenceWords

variable {m : Bool}

abbrev incidence (i : live m) (d : IncidentSlots i) : SlotAction.Incidence m :=
  ⟨i, d, d.2⟩

abbrev incidenceProjection (a : SlotAction.Incidence m) :
    (GluingSquare.Incidences m).toInputs ⟶ VertexActions.band :=
  (GluingSquare.Incidences m).projection a

private theorem incidenceBandWord (a : SlotAction.Incidence m) (d : Slot) :
    ((incidenceProjection a).term ()).bandWord d = if d = 0 then [(a, 1)] else [] := by
  rw [incidenceProjection, term_projection, VertexOperation.var_eq', VertexOperation.bandWord_var]
  change (if ((.band : SignedColor) = .band ∧ _) then _ else _) = _
  simp

variable (m) (s : Slot)

theorem slotFree (h : hi s ∉ live m) :
    GluingSquare.slotSide m ≫ GluingSquare.Bands.projection s = incidenceProjection (.low m s) := by
  apply Inputs.hom_ext; rintro ⟨⟩
  rw [term_then_projection]
  apply VertexOperation.ext
  · exact ((GluingSquare.tensorCompatible m s).vertexInput_none rfl).trans
      (((incidenceProjection (.low m s)).term ()).vertexInput_none rfl).symm
  funext d
  rw [incidenceBandWord]
  change (if d = 0 then GluingSquare.incidentPair m s else []) = _
  rw [GluingSquare.incidentPair, dite_eq_right h]

abbrev reflectedInput (h : hi s ∈ live m) :=
  incidenceProjection (.high m s h) ≫ VertexActions.step (mirror s)

theorem disjointReflectedInput (h : hi s ∈ live m) :
    Disjoint (Inputs.usedInputs (incidenceProjection (.low m s)))
      (Inputs.usedInputs (reflectedInput m s h)) := by
  apply Disjoint.mono_right (Inputs.usedInputs_comp_subset _ _)
  rw [incidenceProjection, awake_projection, incidenceProjection, awake_projection]
  exact Set.disjoint_singleton.mpr (Incidence.low_ne_high m s h)

private theorem reflectedInputBandWord (h : hi s ∈ live m) :
    ((reflectedInput m s h).term ()).bandWord 0 = [(Incidence.high m s h, mirror s)] := by
  rw [reflectedInput, VertexActions.step, VertexActions.bandWord_comp_send, incidenceBandWord,
      ite_eq_left rfl, ite_eq_left rfl]
  simp [TorusMatrix.right_one]

theorem slotHere (h : hi s ∈ live m) :
    GluingSquare.slotSide m ≫ GluingSquare.Bands.projection s =
      Inputs.pairing _ _ (disjointReflectedInput m s h) ≫ VertexActions.stack := by
  classical
  apply Inputs.hom_ext; rintro ⟨⟩
  rw [term_then_projection]
  apply VertexOperation.ext
  · exact (VertexOperation.vertexInput_none _ rfl).trans
      (VertexOperation.vertexInput_none _ rfl).symm
  funext d
  rw [VertexActions.bandWord_comp_attachBand]
  simp only [true_and, Bool.true_eq_false, false_and,↓reduceIte]
  change (if d = 0 then GluingSquare.incidentPair m s else []) =
    if d = 0 then
      ((incidenceProjection (.low m s)).term ()).bandWord d ++ ((reflectedInput m s h).term ()).bandWord 0
    else ((incidenceProjection (.low m s)).term ()).bandWord d
  rw [GluingSquare.incidentPair, dite_eq_left h, incidenceBandWord, reflectedInputBandWord]; split <;> simp [*]

/-! ## Vertex -/

variable {m} (i : live m)

private abbrev bandProjection (l : List (IncidentSlots i)) (s : Slot) :=
  if s ∈ l.map Subtype.val then GluingSquare.incidenceWord m i s else []

private theorem memBandProjection {l : List (IncidentSlots i)} {s a t}
    (h : (a, t) ∈ bandProjection i l s) :
    a.s = s ∧ s ∈ l.map Subtype.val ∧ (a, t) ∈ GluingSquare.incidenceWord m i s := by
  unfold bandProjection at h
  split at h
  · exact ⟨((GluingSquare.mem_incidenceWord m).mp h).2.1, by assumption, h⟩
  · cases h

def vertexInput (l : List (IncidentSlots i)) :
    (GluingSquare.Incidences m).toInputs ⟶ (atom (vertex i)).toInputs where
  term _ := {
    vertexInput := none
    bandWord := bandProjection i l
    core := by simp
    band h := (GluingSquare.vertexOperation m i).band (memBandProjection i h).2.2
    nodup _ := by
      unfold bandProjection; split
      · apply (GluingSquare.vertexOperation m i).nodup
      · simp [LinearWord]
    unique h k := (memBandProjection i h).1.symm.trans (memBandProjection i k).1
  }
  disjointInputs := fun _ _ _ _ _ => rfl

theorem vertexInputNil : vertexInput i [] = Inputs.zero _ _ := by
  apply Inputs.hom_ext; rintro ⟨⟩
  apply VertexOperation.ext
  · rfl
  funext d
  change bandProjection i [] d = []
  simp [bandProjection]

theorem vertexInputAll (l : List (IncidentSlots i)) (all : ∀ d, d ∈ l) :
    GluingSquare.vertexSide m ≫ (GluingSquare.Vertices m).projection i = vertexInput i l := by
  apply Inputs.hom_ext; rintro ⟨⟩
  rw [term_then_projection]
  apply VertexOperation.ext
  · rfl
  funext s
  change GluingSquare.incidenceWord m i s = bandProjection i l s
  by_cases h : Incident i s
  · rw [bandProjection, ite_eq_left (List.mem_map.mpr ⟨_, all ⟨s, h⟩, rfl⟩)]
  · rw [bandProjection, GluingSquare.incidenceWord, dite_eq_right h]; simp

variable (l : List (IncidentSlots i)) (d : IncidentSlots i) (h : d ∉ l)

private theorem skip (h : d ∉ l) :
    d.1 ∉ l.map Subtype.val := by
  intro k
  obtain ⟨a, ha, e⟩ := List.mem_map.mp k
  obtain rfl : a = d := Subtype.ext e
  exact h ha

include h

theorem disjointVertexInput :
    Disjoint (Inputs.usedInputs (vertexInput i l)) (Inputs.usedInputs
        (incidenceProjection (incidence i d))) := by
  rw [incidenceProjection, awake_projection, Set.disjoint_singleton_right]
  rintro ⟨_,b|⟨s,t,k⟩⟩
  · cases b
  obtain ⟨rfl, w, _⟩ := memBandProjection i k
  exact skip i l d h w

theorem vertexInputSnoc :
    vertexInput i (l ++ [d]) =
      Inputs.pairing _ _ (disjointVertexInput i l d h) ≫ VertexActions.merge (vertex i) d := by
  classical
  apply Inputs.hom_ext; rintro ⟨⟩
  apply VertexOperation.ext
  · rw [VertexActions.vertexInput_comp_attachBand]; rfl
  funext s
  rw [VertexActions.bandWord_comp_attachBand]
  simp only [true_and, Bool.true_eq_false, false_and,↓reduceIte]
  change bandProjection i (l ++ [d]) s =
    if s = d.1 then bandProjection i l s ++ ((incidenceProjection (incidence i d)).term ()).bandWord 0
    else bandProjection i l s
  rw [incidenceBandWord]
  by_cases e : s = d.1
  · subst s
    rw [bandProjection, ite_eq_left (by simp), ite_eq_left rfl, bandProjection,
        ite_eq_right (skip i l d h), GluingSquare.incidenceWord, dite_eq_left d.prop]
    simp
  · rw [ite_eq_right e]; simp [bandProjection, e]

end IncidenceWords
end SlotAction

end

end OAI.Geometry.ExoticSphere
