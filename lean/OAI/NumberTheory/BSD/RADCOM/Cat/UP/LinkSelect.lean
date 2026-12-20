module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.LinkOps

/-!
# Choosing a link with prescribed source and target
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]
open Sheet.UP
variable {D : Sheet} {F : (UP U C).Map D} {l m n p : F.UPLink}
variable {a b : D.Arr} {u v : D.Cut}

variable {x : D.Ob} {P : F.UPLink → Prop}

@[no_expose] def pick (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) : F.UPLink := h.choose

theorem pick_spec (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) :
    (pick h).src = X ∧ (pick h).tgt = x ∧ P (pick h) := h.choose_spec

/-- Source and target are definitional. -/
def select (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) : F.UPLink where
  src := X
  tgt := x
  fits := (pick_spec h).1 ▸ (pick h).fits
  dom := (pick_spec h).1 ▸ (pick h).dom
  iso := (pick h).iso
  iso_on := by
    have t := (pick h).iso_on
    rw [(pick_spec h).1, (pick_spec h).2.1] at t
    exact t
  isIso := (pick h).isIso

theorem select_spec (h : ∃ l : F.UPLink, l.src = X ∧ l.tgt = x ∧ P l) :
    P (select h) := by
  have e : pick h = select h := ext (pick_spec h).1 rfl
  rw [← e]
  exact (pick_spec h).2.2

end OAI.NumberTheory.BSD.RADCOM.Sheet.Map.UPLink
