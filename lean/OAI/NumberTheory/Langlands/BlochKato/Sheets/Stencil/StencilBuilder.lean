module

public import OAI.NumberTheory.Langlands.BlochKato.Sheets.Stencil.Collapse
public import OAI.NumberTheory.Langlands.CellFrame
import Mathlib.Tactic.Linarith

/-!
# Making stencils from flags and frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Sheets

open Set

variable {E : Type} [CompleteLattice E] [Ranked E]

namespace Stencil

/-- Build from an assignment to all lower sets (no constraints elsewhere except
those below). -/
structure Ideals (E I : Type) [CompleteLattice E] [Ranked E] [PartialOrder I] where
  atSet : Set I → E
  empty : atSet ∅ = ⊥
  full : atSet univ = ⊤
  sup {s t} (hs : IsLowerSet s) (ht : IsLowerSet t) :
    atSet (s ∪ t) = atSet s ⊔ atSet t
  inf {s t} (hs : IsLowerSet s) (ht : IsLowerSet t) :
    atSet (s ∩ t) = atSet s ⊓ atSet t
  bot : rk (⊥ : E) = 0
  top : rk (⊤ : E) = 1

namespace Ideals
variable {I : Type} [PartialOrder I] (d : Ideals E I)

lemma mono {s t} (hs : IsLowerSet s) (ht : IsLowerSet t) (h : s ⊆ t) :
    d.atSet s ≤ d.atSet t := by
  have eq := d.inf hs ht
  rw [inter_eq_self_of_subset_left h] at eq
  exact inf_eq_left.mp eq.symm

abbrev atom (i : I) := d.atSet (Iic i)
abbrev wt (i : I) := rk (d.atom i) - rk (d.atSet (Iio i))

lemma insert_eq {s} {i : I} (hs : IsLowerSet s) (lt : Iio i ⊆ s) :
    d.atSet (insert i s) = d.atom i ⊔ d.atSet s := by
  have e : Iic i ∪ s = insert i s := by
    rw [below,insert_union, union_eq_self_of_subset_left lt]
  rw [← e]
  exact d.sup (isLowerSet_Iic _) hs

variable [Fintype I]

lemma row_eq {s} (hs : IsLowerSet s) : row d.atom s = d.atSet s :=
  lower_induction (P := fun s => row d.atom s = d.atSet s)
    (by simp [d.empty])
    (fun i s hs _ lt ih => by rw [row_insert,ih,d.insert_eq hs lt]) hs

lemma mass {s} (hs : IsLowerSet s) : rk (row d.atom s) = ∑ i, s.indicator d.wt i := by
  rw [d.row_eq hs]
  refine lower_induction (P := fun s => rk (d.atSet s) = ∑ i, s.indicator d.wt i)
    (by simp [d.empty,d.bot]) (fun i s hs hi lt ih => ?_) hs
  rw [d.insert_eq hs lt,tally_insert hi, ← ih]
  have e : Iic i ∩ s = Iio i :=
    Subset.antisymm (fun j ⟨le,g⟩ => (mem_Iic.mp le).lt_of_ne (by rintro rfl; contradiction))
      (subset_inter (fun _ l => (mem_Iio.mp l).le) lt)
  have g := rk_sup_add_rk_inf (d.atSet (Iic i)) (d.atSet s)
  rw [← d.inf (isLowerSet_Iic _) hs,e] at g
  unfold wt atom
  linarith only [g]

def stencil : Stencil E where
  I := I
  order := inferInstance
  fin := inferInstance
  pin := d.atom
  mono _ _ m := d.mono (isLowerSet_Iic _) (isLowerSet_Iic _) (Iic_subset_Iic.mpr m)
  full := (d.row_eq isLowerSet_univ).trans d.full
  wt := d.wt
  mass := d.mass
  unit := d.top

end Ideals

section Frame
variable {I : Type} [PartialOrder I]

def ofFrame (f : CellFrame E I) (bot : rk (⊥ : E) = 0) (top : rk (⊤ : E) = 1) :
    Ideals E I where
  atSet := f
  empty := f.empty
  full := f.univ
  sup _ _ := f.union _ _
  inf _ _ := f.inter _ _
  bot := bot
  top := top

def push (S : Stencil E) {f : S.I → I} (m : Monotone f) : Ideals E I where
  atSet s := row S.pin (f ⁻¹' s)
  empty := row_empty _
  full := S.full
  sup _ _ := row_union _ _ _
  inf hs ht := S.row_inter (fun _ _ l => hs (m l)) (fun _ _ l => ht (m l))
  bot := S.zero
  top := S.unit

def onto [Fintype I] (S : Stencil E) {f : S.I → I} (m : Monotone f)
    (h : Function.Surjective f) : S.Collapse (S.push m).stencil :=
  ⟨f,m,h,fun hs => ((S.push m).row_eq hs).symm⟩

end Frame
section Chain
variable {I : Type} [LinearOrder I]

def flag (f : I → E) (full : row f univ = ⊤)
    (bot : rk (⊥ : E) = 0) (top : rk (⊤ : E) = 1) : Ideals E I where
  atSet := row f
  empty := row_empty _
  full := full
  sup _ _ := row_union _ _ _
  inf {s t} hs ht := by
    by_cases h : s ⊆ t
    · rw [inter_eq_self_of_subset_left h, inf_of_le_left (row_mono _ h)]
    · obtain ⟨i,hi,no⟩ := not_subset.mp h
      have k : t ⊆ s := fun j hj => hs
        ((le_total j i).resolve_right (fun l => no (ht l hj))) hi
      rw [inter_eq_self_of_subset_right k, inf_of_le_right (row_mono _ k)]
  bot := bot
  top := top

lemma flag_atom {f : I → E} (m : Monotone f) (full bot top i) :
    (flag f full bot top).atom i = f i :=
  row_principal m i

end Chain
end Stencil

end OAI.NumberTheory.Langlands.BlochKato.Sheets
