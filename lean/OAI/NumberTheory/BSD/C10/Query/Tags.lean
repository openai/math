module
public import OAI.NumberTheory.BSD.C09.Mask.Tags
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

set_option autoImplicit false

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD

namespace Tags

variable {α β : Type*}

section
variable {L M : Type*} [SemilatticeInf L] [OrderTop L]

def meet (P : Tags α) (f : Portion → α → L) : L :=
  P.foldr (fun z a => f z.1 z.2 ⊓ a) ⊤

@[simp]
theorem meet_nil (f : Portion → α → L) : meet [] f = ⊤ := rfl

@[simp]
theorem meet_cons (z : Portion × α) (P : Tags α) (f : Portion → α → L) :
    meet (z::P) f = f z.1 z.2 ⊓ meet P f := rfl

theorem le_meet {P : Tags α} {f : Portion → α → L} {x} :
    x ≤ P.meet f ↔ ∀ z ∈ P, x ≤ f z.1 z.2 := by
  induction P with
  | nil => simp
  | cons z P ih => simp only [meet_cons, _root_.le_inf_iff, List.forall_mem_cons, ih]

theorem meet_on (P : Tags α) (g : α → β) (f : Portion → β → L) :
    (P.on g).meet f = P.meet fun p x => f p (g x) := by
  induction P with
  | nil => rfl
  | cons z P ih => simp [ih]

variable [SemilatticeInf M] [OrderTop M]

theorem map_meet (F : L → M) (ht : F ⊤ = ⊤) (hi : ∀ x y, F (x ⊓ y) = F x ⊓ F y)
    (P : Tags α) (f : Portion → α → L) :
    F (P.meet f) = P.meet fun p x => F (f p x) := by
  induction P with
  | nil => exact ht
  | cons z P ih => simp [ih, hi]

end

theorem meet_eq_inf {L : Type*} [CompleteLattice L] (P : Tags α) (f : Portion → α → L) :
    P.meet f = P.inf f :=
  eq_of_forall_le_iff fun _ => le_meet.trans le_inf_iff.symm

end Tags

open scoped NNReal

def Penalty.tags {α : Type*} (p : Penalty α) (a : ℝ≥0) : Tags α := .chain a p.entries

namespace Penalty
variable {α β : Type*}

@[simp] theorem penalty_tags (p : Penalty α) (a) : (p.tags a).penalty = p :=
  Tags.penalty_chain ..

@[simp] theorem apart_tags (p : Penalty α) (a) : (p.tags a).Apart :=
  Tags.apart_chain ..

theorem tags_push (p : Penalty α) (f : α → β) (a) : (p.push f).tags a = (p.tags a).on f :=
  (Tags.on_chain ..).symm

theorem apart_front_tags (p : Penalty α) (a) (x) :
    Tags.Apart ((.front a,x)::p.tags a) := by
  refine (Tags.apart_cons ..).mpr ⟨?_, apart_tags ..⟩
  intro q hq
  exact Portion.apart_of_le (by rw [Portion.finish_front]; exact Tags.le_start_of_mem_chain hq)

end Penalty

namespace C10.Query
open HeckeWeil.AR ShaFiniteness Stage

/-- Reading the rank of projection to a fresh portion of length `l`
after imposing all tags, via mask pressure `W`. -/
theorem len_project_inf
    {C : Stage} {X Y : C.Obj}
    {α : Type*} [Bot α]
    (pull : Portion → α → X.Cut)
    (W : Penalty α → ℝ)
    (hw : ∀ P : Tags α, P.Apart → len (P.meet pull) = W P.penalty)
    (l : ℝ≥0)
    (proj : X ⟶ₒ Y) (cyl : α → Y.Cut) (hb : cyl ⊥ = ⊥)
    (hp : ∀ U, proj.comap (cyl U) = pull (.front l) U)
    (p : Penalty α) (U : α) :
    len (proj.map ((p.tags l).meet pull) ⊓ cyl U) =
      W (Penalty.one l U + p) - W (Penalty.one l ⊥ + p) := by
  have eq (V : α) :
      W (Penalty.one l V + p) = len ((p.tags l).meet pull ⊓ proj.comap (cyl V)) := by
    rw [hp, inf_comm]
    simpa using (hw _ (p.apart_front_tags l V)).symm
  rw [eq, eq, hb, ← proj.map_inf_comap, proj.len_map, gap, inf_assoc,
    inf_eq_right.mpr (show proj.ker ≤ proj.comap (cyl U) from proj.comap_mono bot_le)]
  rfl

end C10.Query
end OAI.NumberTheory.BSD
