module

public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.AbelSb
public import Mathlib.Data.Finset.Lattice.Fold
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.BiproConcrete

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal

open scoped Ac


/-! Mounting objects in amplifiers; respecting arrows. -/

namespace Mount

open bipro

variable {C N : Ac} {X X' X'' : C} {P P' P'' : N}

theorem desc_range [Abel C] {I : Type*} [Fintype I] {Y : I → C} (f : ∀ i, Mor (Y i) X) :
    (desc f).range = Finset.univ.sup fun i => (f i).range := by
  refine eq_of_forall_ge_iff (fun U => ?_)
  rw [← U.ker_proj, Mor.range_le_ker_iff, Finset.sup_le_iff]
  simp only [Finset.mem_univ, forall_true_left, Mor.range_le_ker_iff]
  constructor
  · intro h i
    rw [← incl_desc f i, Mor.seq_assoc, h, Mor.seq_zero]
  · intro h
    exact ext_out fun i => by rw [incl_desc_seq, h, Mor.seq_zero]

variable (F : AF N C)

def Fits (e : Mor X (F P)) (e' : Mor X' (F P')) (f : Mor X X') (u : Mor P P') : Prop :=
  f ≫ₐ e' = e ≫ₐ F.map u

variable {I : Type*} [Finite I] {Y Y' : I → C} {E E' : I → N}

def heap (i : ∀ j, Mor (Y j) (F (E j))) : Mor (bipro Y) (F (bipro E)) :=
  desc (fun j => i j ≫ₐ F.map (incl E j))

variable {F}
variable {e : Mor X (F P)} {e' : Mor X' (F P')} {e'' : Mor X'' (F P'')}
variable {i : ∀ j, Mor (Y j) (F (E j))} {i' : ∀ j, Mor (Y' j) (F (E' j))}

namespace Fits

theorem refl (e : Mor X (F P)) : Fits F e e (aid _) (aid _) := by simp [Fits]

theorem seq {f : Mor X X'} {u : Mor P P'} {f' : Mor X' X''} {u' : Mor P' P''}
    (h : Fits F e e' f u) (h' : Fits F e' e'' f' u') :
    Fits F e e'' (f ≫ₐ f') (u ≫ₐ u') := by
  unfold Fits at *
  rw [Mor.seq_assoc, h', ← Mor.seq_assoc, h, Mor.seq_assoc, F.map_seq]

theorem from_heap {f : Mor (bipro Y) X} {u : Mor (bipro E) P}
    (h : ∀ j, Fits F (i j) e (incl Y j ≫ₐ f) (incl E j ≫ₐ u)) :
    Fits F (heap F i) e f u := by
  unfold Fits at *
  apply ext_out
  intro j
  rw [heap, incl_desc_seq, ← Mor.seq_assoc, h, F.map_seq, Mor.seq_assoc]

theorem incl (F : AF N C) (i : ∀ j, Mor (Y j) (F (E j))) (j : I) :
    Fits F (i j) (heap F i) (incl Y j) (incl E j) :=
  incl_desc _ _

theorem desc {f : ∀ j, Mor (Y j) X} {u : ∀ j, Mor (E j) P}
    (h : ∀ j, Fits F (i j) e (f j) (u j)) :
    Fits F (heap F i) e (desc f) (desc u) := by
  apply from_heap
  intro j
  rw [incl_desc, incl_desc]
  exact h j

theorem map {f : ∀ j, Mor (Y j) (Y' j)} {u : ∀ j, Mor (E j) (E' j)}
    (h : ∀ j, Fits F (i j) (i' j) (f j) (u j)) :
    Fits F (heap F i) (heap F i') (map f) (map u) := by
  apply from_heap
  intro j
  rw [incl_map, incl_map]
  exact (h j).seq (.incl ..)

theorem zero (e : Mor X (F P)) (e' : Mor X' (F P')) :
    Fits F e e' 0 0 := by simp [Fits]

theorem proj (F : AF N C) (i : ∀ j, Mor (Y j) (F (E j))) (j : I) :
    Fits F (heap F i) (i j) (proj Y j) (proj E j) := by
  apply from_heap
  intro k
  by_cases h : k = j
  · subst k
    rw [incl_proj, incl_proj]
    exact .refl _
  · rw [incl_proj_ne _ h, incl_proj_ne _ h]
    exact .zero _ _

end Fits

theorem monic_heap [Abel C] (h : ∀ j, (i j).Monic) :
    (heap F i).Monic := by
  intro x y hxy
  apply el_ext
  intro j
  apply h j
  have e := Fits.proj F i j
  unfold Fits at e
  rw [← Mor.seq_apply, ← Mor.seq_apply, e, Mor.seq_apply, Mor.seq_apply, hxy]

end Mount
end OAI.NumberTheory.Langlands.FundamentalCurve.AlignCal
