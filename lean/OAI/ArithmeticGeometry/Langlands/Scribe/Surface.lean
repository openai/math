module

public import Mathlib.Algebra.Group.Subgroup.Map

public import OAI.NumberTheory.Langlands.ConcreteBasic
public import OAI.NumberTheory.Langlands.CutsPi

/-!
# Arrays for adjoining a generic subobject
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.Scribe

open NumberTheory.Langlands

open scoped Ac
open bip

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

abbrev subgroup {D : Ac.{0}} (m : ModelA.{0,0} D) : PP D where
  pred X := AddSubgroup (m.El X)
  latt := inferInstance
  bound := inferInstance
  map f p := p.map (m.act f)
  pre f p := p.comap (m.act f)
  sound := ⟨{
    toModelA := m
    mem p x := x ∈ p
    le_iff _ _ := .rfl
    mem_top _ := trivial
    mem_bot _ := .rfl
    mem_inf _ _ _ := .rfl
    mem_sup _ _ _ := AddSubgroup.mem_sup.trans (exists_congr fun _ => exists_and_left.symm)
    mem_map _ _ _ := .rfl
    mem_pre _ _ _ := .rfl
    mem_neg _ _ := neg_mem_iff
  }⟩

variable {C E : Ac.{0}} [Abel E] (H : AF C E)
variable {U W V : C} {X Y Z : E}

structure Block where
  X : E
  W : C
  test : Sb (bip X (H W))

namespace Block

variable {H} (b : Block H)
abbrev Cursor := {e // e ∈ b.test}
abbrev row (i : b.Cursor) := fst.act i.val
abbrev col (i : b.Cursor) := snd.act i.val

abbrev array : ModelA E where
  El X := b.Cursor → El X
  act f := {
    toFun x i := f (x i)
    map_zero' := funext fun _ => f.map_zero
    map_add' _ _ := funext fun _ => f.map_add _ _
  }
  act_aid _ := funext fun _ => Mor.aid_apply _
  act_seq f g _ := funext fun _ => Mor.seq_apply f g _
  act_add f g _ := funext fun _ => Mor.add_apply f g _

end Block

abbrev surface := PP.pi fun b : Block H => subgroup b.array

/-- Write with witness W: there exists a diagonal value
(which here means a C-arrow applied to the column). -/
def mark (W : C) (P : Sb (bip X (H W))) : (surface H).pred X := fun b => {
  carrier := {x | ∃ f : Mor b.W W, ∀ i, pair (x i) (H.map f (b.col i)) ∈ P}
  zero_mem' := ⟨0, fun i => by change pair 0 _ ∈ _; simp⟩
  add_mem' := by
    rintro x y ⟨f,hf⟩ ⟨g,hg⟩
    refine ⟨f+g, fun i => ?_⟩
    simpa [add_pair] using P.add_mem (hf i) (hg i)
  neg_mem' := by
    rintro x ⟨f,hf⟩
    refine ⟨-f, fun i => ?_⟩
    simpa [neg_pair] using P.neg_mem (hf i)
}

lemma factors {P : Sb (bip X (H W))} {Q : Sb (bip X (H V))}
    (h : mark H W P ≤ mark H V Q) :
    ∃ f : Mor W V, P ≤ (map (aid X) (H.map f)).pull Q := by
  let b : Block H := ⟨X,W,P⟩
  have m : b.row ∈ mark H W P b := ⟨aid W, fun i => by simpa [b, Block.row, Block.col] using i.property⟩
  obtain ⟨f,g⟩ := h b m
  exact ⟨f, fun {e} he => by simpa using g ⟨e,he⟩⟩

end OAI.ArithmeticGeometry.Langlands.Scribe
