import OAI.Geometry.ExoticSphere.SlotAction.Contexts
import OAI.Geometry.ExoticSphere.SlotAction.VertexOperations

/-!
The two routes from incidences to the ambient piece assemble inputs by slot or by vertex.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open _root_.CategoryTheory Incidence Manifold.TorusGluing

/-- Leg of a present vertex. -/
@[ext] structure Incidence (b : Bool) where
  i : live b
  s : Slot
  touch : Incident i.val s

instance {b : Bool} : Finite (SlotAction.Incidence b) :=
  Finite.of_injective (fun p => (p.i, p.s)) fun _ _ h =>
    Incidence.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

instance (b : Bool) (i : Seam) : Decidable (i ∈ live b) := by
  cases b
  · exact inferInstanceAs (Decidable (i ≠ 3))
  · exact .isTrue trivial

abbrev lower (b : Bool) (s : Slot) : live b :=
  ⟨lo s, low_live ..⟩

abbrev upper (b : Bool) (s : Slot) (h : hi s ∈ live b) : live b :=
  ⟨hi s, h⟩

namespace Incidence
variable (b : Bool)

abbrev low (s : Slot) : SlotAction.Incidence b :=
  ⟨lower b s, s, .inl rfl⟩

abbrev high (s : Slot) (h : hi s ∈ live b) : SlotAction.Incidence b :=
  ⟨upper b s h, s, .inr rfl⟩

theorem low_ne_high (s : Slot) (h : hi s ∈ live b) :
    low b s ≠ high b s h := fun e => (lo_lt s).ne (congrArg (fun p => p.i.val) e)

theorem ends (p : SlotAction.Incidence b) :
    p = low b p.s ∨ ∃ h, p = high b p.s h := by
  rcases p.touch with hl|hr
  · exact .inl (Incidence.ext (Subtype.ext hl.symm) rfl)
  · exact .inr ⟨hr.symm ▸ p.i.prop, Incidence.ext (Subtype.ext hr.symm) rfl⟩

end Incidence

namespace GluingSquare

/-! ## Corners -/

abbrev Incidences (b : Bool) : ContextPresentation SignedColor :=
  ContextPresentation.any (fun _ : SlotAction.Incidence b => .band)

abbrev Vertices (b : Bool) : ContextPresentation SignedColor :=
  ContextPresentation.any (fun i : live b => vertex i)

abbrev Bands : ContextPresentation SignedColor :=
  ContextPresentation.index (fun _ : Slot => .band) (Equiv.refl _)

abbrev Incidences' (b : Bool) := (Incidences b).post VertexColor.color

abbrev Vertices' (b : Bool) := (Vertices b).post VertexColor.color

abbrev Bands' := Bands.post VertexColor.color

abbrev Ambient (b : Bool) := ContextPresentation.atom (Color.ambient b)

abbrev changeOfColors := changeOfColorsIncludeColors true Set.univ

abbrev rename := includeColors true Set.univ

/-! ## Vertex side -/

variable (b : Bool)

def incidenceWord (i : live b) (s : Slot) : Word (SlotAction.Incidence b) :=
  if h : Incident i s then [(⟨i, s, h⟩, 1)] else []

theorem mem_incidenceWord {i : live b} {s p t} :
    (p, t) ∈ incidenceWord b i s ↔ p.i = i ∧ p.s = s ∧ t = 1 := by
  constructor
  · unfold incidenceWord
    split
    · intro k
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp k)
      exact ⟨rfl, rfl, rfl⟩
    · simp
  · rintro ⟨rfl, rfl, rfl⟩
    rw [incidenceWord, dite_eq_left p.touch]
    exact List.mem_singleton.mpr rfl

def vertexOperation (i : live b) : VertexOperation (Incidences b).color (vertex i) where
  vertexInput := none
  bandWord := incidenceWord b i
  core := by simp
  band := by
    intro s p t h
    obtain ⟨rfl, rfl, _⟩ := (mem_incidenceWord b).mp h
    exact ⟨rfl, p.touch, by simp⟩
  nodup s := by unfold incidenceWord; split <;> simp [LinearWord]
  unique h k :=
    ((mem_incidenceWord b).mp h).2.1.symm.trans ((mem_incidenceWord b).mp k).2.1

theorem used_vertexOperation {i : live b} {p : SlotAction.Incidence b} :
    p ∈ (vertexOperation b i).used ↔ p.i = i := by
  constructor
  · rintro (h|⟨_,_,k⟩)
    · cases h
    · exact ((mem_incidenceWord b).mp k).1
  · rintro rfl
    exact .inr ⟨p.s, 1, (mem_incidenceWord b).mpr ⟨rfl, rfl, rfl⟩⟩

def vertexSide : (Incidences b).toInputs ⟶ (Vertices b).toInputs where
  term := vertexOperation b
  disjointInputs := fun _ _ _ h k => ((used_vertexOperation b).mp h).symm.trans ((used_vertexOperation b).mp k)

theorem total_vertexSide : Inputs.Total (vertexSide b) :=
  fun p => ⟨p.i, (used_vertexOperation b).mpr rfl⟩

def incidentPair (s : Slot) : Word (SlotAction.Incidence b) :=
  (Incidence.low b s, 1) ::
    (if h : hi s ∈ live b then [(Incidence.high b s h, mirror s)] else [])

theorem mem_incidentPair {s p t} :
    (p, t) ∈ incidentPair b s ↔ p.s = s ∧ t = bridge p.i s := by
  constructor
  · intro k
    rcases List.mem_cons.mp k with e|h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨rfl, (bridge_low s).symm⟩
    · split at h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        exact ⟨rfl, (bridge_high s).symm⟩
      · cases h
  · rintro ⟨es, rfl⟩
    apply List.mem_cons.mpr
    rcases SlotAction.Incidence.ends b p with el|⟨h,er⟩
    · rw [es] at el
      left
      rw [el]
      exact Prod.ext rfl (bridge_low _)
    · right

      have h' : hi s ∈ live b := by rw [← es]; exact h
      have er' : p = Incidence.high b s h' := by subst s; exact er
      rw [dite_eq_left h', er']
      exact List.mem_singleton.mpr (Prod.ext rfl (bridge_high _))

theorem linear_incidentPair (s : Slot) : LinearWord (incidentPair b s) := by
  unfold incidentPair
  split
  · set_option backward.isDefEq.respectTransparency false in simp [LinearWord, (lo_lt s).ne]
  · simp [LinearWord]

def tensorCompatible (s : Slot) : VertexOperation (Incidences b).color .band where
  vertexInput := none
  bandWord r := if r = 0 then incidentPair b s else []
  core := by simp
  band := by
    intro r p t
    split
    · next e => exact fun _ => ⟨rfl, e, by simp⟩
    · simp
  nodup _ := by
    split
    · exact linear_incidentPair ..
    · simp [LinearWord]
  unique := by
    intro r r' i t t'
    split <;> split <;> simp [*]

theorem used_tensorCompatible {s : Slot} {p : SlotAction.Incidence b} :
    p ∈ (tensorCompatible b s).used ↔ p.s = s := by
  constructor
  · rintro (h|⟨r,t,k⟩)
    · cases h
    by_cases e : r = 0
    · exact ((mem_incidentPair (s := s) (t := t) b).mp (by simpa [tensorCompatible, e] using k)).1
    simp [tensorCompatible, e] at k
  · intro e
    right
    refine ⟨0, bridge p.i s, ?_⟩
    exact (mem_incidentPair b).mpr ⟨e, rfl⟩

def slotSide : (Incidences b).toInputs ⟶ Bands.toInputs where
  term := tensorCompatible b
  disjointInputs := fun _ _ _ h k => ((used_tensorCompatible b).mp h).symm.trans ((used_tensorCompatible b).mp k)

theorem total_slotSide : Inputs.Total (slotSide b) :=
  fun p => ⟨p.s, (used_tensorCompatible b).mpr rfl⟩

def pairedWord (s : Slot) : Word (live b) :=
  (lower b s, 1) ::
    (if h : hi s ∈ live b then [(upper b s h, 1)] else [])

theorem mem_pairedWord {s i t} :
    (i, t) ∈ pairedWord b s ↔ Incident i s ∧ t = 1 := by
  constructor
  · intro k
    rcases List.mem_cons.mp k with e|k
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨.inl rfl, rfl⟩
    split at k
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp k)
      exact ⟨.inr rfl, rfl⟩
    · cases k
  · rintro ⟨hl|hr,rfl⟩
    · exact List.mem_cons.mpr (.inl (Prod.ext (Subtype.ext hl.symm) rfl))
    · have h : hi s ∈ live b := by rw [hr]; exact i.prop
      refine List.mem_cons.mpr (.inr ?_)
      rw [dite_eq_left h]
      exact List.mem_singleton.mpr (Prod.ext (Subtype.ext hr.symm) rfl)

def gluingOperation : SlotOperation (Vertices' b).color (.ambient b) where
  slotWord := pairedWord b
  nodup s := by
    unfold pairedWord
    split <;> simp [LinearWord, (lo_lt s).ne]
  dest _ := trivial
  band e := by cases e
  fixed _ h := (mem_pairedWord b).mp h
  core := by
    intro i _ j hj
    rw [show j = i from hj]
    exact i.prop
  low := by
    intro i s _ k
    obtain rfl : i = lower b s := Subtype.ext (show lo s = i from k).symm
    rfl

  high := by
    intro i s _ k
    have e : hi s = i := k
    have h : hi s ∈ live b := by rw [e]; exact i.prop
    obtain rfl : i = upper b s h := Subtype.ext e.symm
    rw [pairedWord, dite_eq_left h]
    rfl

def glueVertices : (Vertices' b).toInputs ⟶ (Ambient b).toInputs where
  term _ := gluingOperation b
  disjointInputs := fun _ _ _ _ _ => rfl

theorem total_glueVertices : Inputs.Total (glueVertices b) := by
  intro i
  obtain ⟨s, h⟩ := touches_some i
  exact ⟨(), s, 1, (mem_pairedWord b).mpr ⟨h, rfl⟩⟩

def stackOperation : SlotOperation Bands'.color (.ambient b) where
  slotWord s := [(s, 1)]
  nodup _ := by simp [LinearWord]
  dest _ := trivial
  band := by
    intro i s t r u _ h k
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
    exact (Prod.mk.inj (List.mem_singleton.mp k)).1
  fixed e := (e rfl).elim
  core _ := fun _ h => (show False from h).elim
  low _ h := (show False from h).elim
  high _ h := (show False from h).elim

def stack : Bands'.toInputs ⟶ (Ambient b).toInputs where
  term _ := stackOperation b
  disjointInputs := fun _ _ _ _ _ => rfl

theorem total_stack : Inputs.Total (stack b) :=
  fun s => ⟨(), s, 1, List.mem_singleton.mpr rfl⟩

theorem slotWord_glueVertices {x : Inputs Color} (f : x ⟶ (Vertices' b).toInputs) (s : Slot) :
    ((f ≫ glueVertices b).term ()).slotWord s =
      ((f.term (lower b s)).slotWord s) ++
        (if h : hi s ∈ live b then (f.term (upper b s h)).slotWord s else []) := by
  change relabel (pairedWord b s) (fun i => (f.term i).slotWord s) = _
  unfold pairedWord
  split <;> simp

theorem slotWord_stack {x : Inputs Color} (f : x ⟶ Bands'.toInputs) (s : Slot) :
    ((f ≫ stack b).term ()).slotWord s =
      (f.term s).slotWord 0 := by
  change relabel [(s, 1)] (fun i => (f.term i).slotWord 0) = _
  simp

theorem slotWord_vertexOperation (i : live b) (s : Slot) (h : Incident i s) :
    ((vertexOperation b i).includeColors).slotWord s = [(⟨i, s, h⟩, bridge i s)] := by
  rw [VertexOperation.slotWord_includeColors _ _ h]
  simp [vertexOperation, VertexOperation.branchWord, incidenceWord, h, wrap, vertex,
      VertexColor.slotTurn]

theorem slotWord_tensorCompatible (s : Slot) :
    ((tensorCompatible b s).includeColors).slotWord 0 = incidentPair b s := by
  rw [VertexOperation.slotWord_includeColors_P _ rfl]
  rfl

def left : (Incidences' b).toInputs ⟶ (Vertices' b).toInputs := changeOfColors.arrow (vertexSide b)

def incidenceToSlots : (Incidences' b).toInputs ⟶ Bands'.toInputs :=
  changeOfColors.arrow (slotSide b)

theorem total_left : Inputs.Total (left b) :=
  (changeOfColors.total_arrow _).mpr (total_vertexSide b)

theorem total_incidenceToSlots : Inputs.Total (incidenceToSlots b) :=
  (changeOfColors.total_arrow _).mpr (total_slotSide b)

theorem comm : left b ≫ glueVertices b = incidenceToSlots b ≫ stack b := by
  apply Inputs.hom_ext; rintro ⟨⟩
  apply SlotOperation.ext; funext s
  rw [slotWord_glueVertices, slotWord_stack]
  change ((vertexOperation b (lower b s)).includeColors).slotWord s ++
      (if h : hi s ∈ live b then ((vertexOperation b (upper b s h)).includeColors).slotWord s else []) =
    ((tensorCompatible b s).includeColors).slotWord 0
  rw [slotWord_tensorCompatible, slotWord_vertexOperation _ _ _ (.inl rfl), incidentPair]
  rw [show bridge (lower b s) s = 1 from bridge_low s]
  split
  · next h =>
    rw [slotWord_vertexOperation _ _ _ (.inr rfl),
      show bridge (upper b s h) s = mirror s from bridge_high s]
    rfl
  · rfl

def restore : (Ambient false).toInputs ⟶ (Ambient true).toInputs where
  term _ :=
    (SlotOperation.var (Ambient false).color ()).enlarge _ (fun _ h => h) (fun _ _ => trivial)
  disjointInputs := fun _ _ _ _ _ => rfl

theorem slotWord_restore_var (s) :
    (restore.term ()).slotWord s = [((), 1)] := by
  change (SlotOperation.var (Ambient false).color ()).slotWord s = _
  rw [SlotOperation.slotWord_var, ite_eq_left (show s ∈ SlotAction.slots
        (.ambient false) from trivial)]

theorem total_restore : Inputs.Total restore := by
  rintro ⟨⟩
  exact ⟨(), 0, 1, by rw [slotWord_restore_var]; simp⟩

theorem slotWord_restore {x : Inputs Color} (f : x ⟶ (Ambient false).toInputs) (s : Slot) :
    ((f ≫ restore).term ()).slotWord s = (f.term ()).slotWord s := by
  change relabel ((restore.term ()).slotWord s) (fun i => (f.term i).slotWord s) = _
  rw [slotWord_restore_var]
  simp

theorem stack_restore : stack false ≫ restore = stack true := by
  apply Inputs.hom_ext; rintro ⟨⟩
  apply SlotOperation.ext; funext s
  rw [slotWord_restore]
  rfl

end GluingSquare
end SlotAction

end

end OAI.Geometry.ExoticSphere
