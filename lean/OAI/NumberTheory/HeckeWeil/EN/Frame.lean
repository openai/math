module
public import OAI.NumberTheory.HeckeWeil.EN.Registers
public import OAI.NumberTheory.HeckeWeil.G.Frame

/-!
# Entropy label registers as a G-frame

`(Ent.frame s).Reg` and `Reg s` are definitionally the same. The frame's gates
are a universe lift of `Gate`.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Ent

open G

/-- Pack lifted factors into a lifted product. -/
abbrev pack {α β : Type} : ULift.{1} α × ULift.{1} β ≃ ULift.{1} (α × β) where
  toFun p := ⟨(p.1.down, p.2.down)⟩
  invFun p := (⟨p.down.1⟩, ⟨p.down.2⟩)

/-- The entropy frame at scale `s`. -/
abbrev frame (s : Scale) : Frame where
  Reg := Reg s
  box := Reg.prod
  unit := Reg.unit s
  Gate A B := ULift (Gate A B)
  Ω := ULift s.idx
  axes :=
    let i := Classical.choice (Filter.nonempty_of_mem (f := s.l) Filter.univ_mem).to_subtype
    ⟨⟨i.val⟩⟩
  L A ω := ULift (A ω.down)
  pack := pack
  eval g ω := (Equiv.ulift.trans (g.down ω.down)).trans Equiv.ulift.symm
  faithful := by
    intro A B g h e
    have : g.down = h.down := by
      funext i
      exact Equiv.ext fun x => congrArg ULift.down (e ⟨i⟩ ⟨x⟩)
    cases g; cases h; congr
  id A := ⟨Gate.refl A⟩
  inv g := ⟨g.down.symm⟩
  seq g h := ⟨g.down.trans h.down⟩
  par g h := ⟨g.down.prod h.down⟩
  swap A B := ⟨Gate.swap A B⟩
  assoc A B C := ⟨Gate.assoc A B C⟩
  unitor A := ⟨Gate.runit A⟩
  eval_id := by intros; rfl
  eval_inv := by intros; rfl
  eval_seq := by intros; rfl
  eval_par := by intros; rfl
  eval_swap := by intros; rfl
  eval_assoc := by intros; rfl
  eval_unitor := by intros; rfl

variable {s : Scale} {A B C D : Reg s}

/-- Entropy gate as frame gate. -/
abbrev Gate.up (g : Gate A B) : (frame s).Gate A B := ⟨g⟩

lemma Gate.up_inter :
    (Gate.inter A B C D).up = (frame s).shuffle A B C D := rfl

end OAI.NumberTheory.HeckeWeil.Ent
