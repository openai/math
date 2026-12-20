module

public import OAI.NumberTheory.BSD.C10.Stage.System
public import OAI.NumberTheory.BSD.C10.Stage.SlotNary
public import OAI.NumberTheory.BSD.C08.Slot.CoreProof

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C10.XSystem

open ShaFiniteness.Stage.Transport External

variable {e : Engine} {Ω : Sample} (S : XSystem e Ω)
variable {i j k : S.Sel} {I J K : Idx} {E F G : e.External}

/-- Word amplifier slot along a step. -/
abbrev slotPow (h : i ≤ j) (I : Idx) :
    (S.ampPow i I).Slot (S.ampPow j I) :=
  Slot.tensor (fun _ => S.slot h)

/-- Word coefficient slot along a step. -/
abbrev liftSlot (h : i ≤ j) (I : Idx) (E : e.External) :
    (S.total i I E).Slot (S.total j I E) :=
  (S.slotPow h I).tens (.id E)

abbrev ampInj (i : S.Sel) (a : I ↪ J) :
    (S.ampPow i I).Slot (S.ampPow i J) :=
  Slot.inject (fun _ => S.amp i) a

/-- Word coefficient slot along an embedding of words with coefficient slot. -/
abbrev pushSlot (i : S.Sel) (a : I ↪ J) (p : E.Slot F) :
    (S.total i I E).Slot (S.total i J F) :=
  (S.ampInj i a).tens p

theorem slotPow_refl (i : S.Sel) (I : Idx) :
    S.slotPow (le_refl i) I = .id _ := by
  simp [slotPow]

theorem slotPow_comp (h : i ≤ j) (g : j ≤ k) (I : Idx) :
    (S.slotPow g I).comp (S.slotPow h I) = S.slotPow (h.trans g) I := by
  simp [slotPow, ← Slot.tensor_comp]

theorem liftSlot_refl (i : S.Sel) (I : Idx) (E : e.External) :
    S.liftSlot (le_refl i) I E = .id _ := by
  rw [liftSlot, slotPow_refl, Slot.tens_id_id]

theorem liftSlot_comp (h : i ≤ j) (g : j ≤ k) (I : Idx) (E : e.External) :
    (S.liftSlot g I E).comp (S.liftSlot h I E) = S.liftSlot (h.trans g) I E := by
  unfold liftSlot
  rw [← Slot.tens_comp, slotPow_comp, Slot.id_comp]

theorem ampInj_refl (i : S.Sel) (I : Idx) :
    S.ampInj i (.refl I) = .id _ :=
  Slot.inject_refl _

theorem ampInj_trans (i : S.Sel) (a : I ↪ J) (b : J ↪ K) :
    S.ampInj i (a.trans b) = (S.ampInj i b).comp (S.ampInj i a) :=
  Slot.inject_trans _ _ _

theorem pushSlot_refl (i : S.Sel) (I : Idx) (p : E.Slot F) :
    S.pushSlot i (.refl I) p = (Slot.id _).tens p := by
  rw [pushSlot, ampInj_refl]

theorem pushSlot_trans (i : S.Sel) (a : I ↪ J) (b : J ↪ K)
    (p : E.Slot F) (q : F.Slot G) :
    S.pushSlot i (a.trans b) (q.comp p) =
    (S.pushSlot i b q).comp (S.pushSlot i a p) := by
  unfold pushSlot
  rw [ampInj_trans, Slot.tens_comp]

theorem slotPow_comp_ampInj (h : i ≤ j) (a : I ↪ J) :
    (S.slotPow h J).comp (S.ampInj i a) =
    (S.ampInj j a).comp (S.slotPow h I) :=
  Slot.tensor_comp_inject (fun _ => S.slot h) a

theorem liftSlot_comp_pushSlot (h : i ≤ j) (a : I ↪ J) (p : E.Slot F) :
    (S.liftSlot h J F).comp (S.pushSlot i a p) =
    (S.pushSlot j a p).comp (S.liftSlot h I E) := by
  unfold liftSlot pushSlot
  rw [← Slot.tens_comp, slotPow_comp_ampInj, Slot.id_comp,
      ← Slot.tens_comp, Slot.comp_id]

theorem apart_pushSlot (i : S.Sel) {a : I ↪ K} {b : J ↪ K}
    {p : E.Slot G} {q : F.Slot G} (h : Disjoint (Set.range a) (Set.range b))
    (hpq : p.Apart q) :
    (S.pushSlot i a p).Apart (S.pushSlot i b q) :=
  (Slot.apart_inject (fun _ => S.amp i) h).tens hpq

section
variable (i : S.Sel) (I J : Idx)

/-- Reindexing isomorphism. -/
def totalIso (π : I ≃ J) (f : E ≅ₓ F) :
    S.total i I E ≅ₓ S.total i J F :=
  (tensorEquiv π (fun _ => S.amp i)).tens f

theorem iso_totalIso (π : I ≃ J) (f : E ≅ₓ F) :
    Slot.iso (S.totalIso i I J π f) =
    S.pushSlot i π.toEmbedding (.iso f) := by
  rw [totalIso, Slot.iso_tens, Slot.iso_tensorEquiv]

variable (K : Idx) (π : I ⊕ J ≃ K) (f : E ⊗ₓ F ≅ₓ G)

/-- Assemble word coefficients for a binary partition. -/
def totalPair :
    S.total i I E ⊗ₓ S.total i J F ≅ₓ S.total i K G :=
  (interchange ..).trans ((Slot.tensorPair (fun _ => S.amp i) π).tens f)

theorem iso_totalPair_left :
    (Slot.iso (S.totalPair i I J K π f)).comp (.left _ _) =
    S.pushSlot i (.trans .inl π.toEmbedding) (.of f) := by
  rw [totalPair, Slot.iso_trans, Slot.comp_assoc, Slot.iso_interchange_comp_left,
    Slot.iso_tens, ← Slot.tens_comp, Slot.iso_tensorPair_comp_left, Slot.iso_comp_left]

theorem of_totalPair :
    Slot.of (S.totalPair i I J K π f) =
    S.pushSlot i (.trans .inl π.toEmbedding) (.of f) := by
  rw [← Slot.iso_comp_left, iso_totalPair_left]

theorem iso_totalPair_right :
    (Slot.iso (S.totalPair i I J K π f)).comp (.right _ _) =
    S.pushSlot i (.trans .inr π.toEmbedding) ((Slot.iso f).comp (.right _ _)) := by
  rw [totalPair, Slot.iso_trans, Slot.comp_assoc, Slot.iso_interchange_comp_right,
    Slot.iso_tens, ← Slot.tens_comp, Slot.iso_tensorPair_comp_right]

end

end OAI.NumberTheory.BSD.C10.XSystem
