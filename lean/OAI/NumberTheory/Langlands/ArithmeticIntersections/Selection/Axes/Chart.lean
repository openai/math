module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes.Wire
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.OrdGrid

/-! # Chart expansion gates

The factor identifications represented by a path of binary splittings.
On the actual slot grid we compute them explicitly as slot reindexings
given by the wiring. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes
open Lab Filter Function

variable {K L : LabelKit} (g : Grid K L)

/-- The splitting step at label level. -/
def join (A : Lab K) (t : Time) :
    Cut → Gate ((g.part t.half A).prod (g.part t.half A)) (g.part t A)
| none => g.combine (front t) A
| some i => g.combine (.half i t) A

/-- Repeat the leaf label at all positions, successively doubling. -/
@[implicit_reducible] def block (A : Lab K) (t : Time) : List Cut → Lab L
| [] => g.part t A
| _ :: cs => (block A t.half cs).prod (block A t.half cs)

def glue (A : Lab K) (t : Time) : (cs : List Cut) → Gate (block g A t cs) (g.part t A)
| [] => .refl _
| e :: cs =>
  ((glue A t.half cs).prod (glue A t.half cs)).trans (join g A t e)

section
variable (F : OrdFrame) (A : Lab F.kit)

/-- Array positions in a block are addressed by bits, then residual slot. -/
def cell (t : Time) (n : ℕ) :
    (cs : List Cut) → (block F.grid A t cs).seq n ≃ (Face t n cs → A.seq n)
| [] => Equiv.refl _
| _ :: cs =>
  let c := cell t.half n cs
  (c.prodCongr c).trans
    ((Equiv.boolArrowEquivProd _).symm.trans (Equiv.curry Bool _ _).symm)

lemma join_slot (t : Time) (e : Cut) (y : ∀ n, Slot t n → A.seq n) :
    join F.grid A t e (F.slotCls t.half A (fun n p => y n (one t n e (false, p))),
      F.slotCls t.half A (fun n p => y n (one t n e (true, p)))) = F.slotCls t A y := by
  cases e
  case' none =>
    refine (F.combine_slotCls (front t) A _ _).trans ((F.slotCls_eq _ A).mpr ?_)
    filter_upwards [(front t).eventually_OK.filter_mono F.free] with n ok
  case' some i =>
    refine (F.combine_slotCls (.half i t) A _ _).trans ((F.slotCls_eq _ A).mpr ?_)
    filter_upwards [(Slice.half i t).eventually_OK.filter_mono F.free] with n ok
  all_goals
    funext p
    obtain ⟨q, rfl⟩ := (Slot.combine _ ok).surjective p
    rw [Slot.join_ok, one, dite_eq_left ok]
    cases q <;> rfl

/-- Wiring identity. Given the top symbol, the gate expansion label
is obtained by reading through the slot wiring. -/
theorem glue_slot (t : Time) (cs : List Cut) (y : ∀ n, Slot t n → A.seq n) :
    glue F.grid A t cs
        ((block F.grid A t cs).cls (fun n => (cell F A t n cs).symm (y n ∘ wire t n cs))) =
      F.slotCls t A y := by
  induction cs generalizing t with
  | nil => rfl
  | cons e cs ih =>
    exact (congrArg (join F.grid A t e) (congrArg₂ Prod.mk
      (ih t.half (fun n p => y n (one t n e (false, p))))
      (ih t.half (fun n p => y n (one t n e (true, p)))))).trans
        (join_slot F A t e y)

end
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Axes
