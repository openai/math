module

public import OAI.NumberTheory.BSD.RADCOM.C14.Atlas.Defs

/-!
# Charts on an atlas

A chart is an iso from A onto the box of addresses s. We package s into
the chart and use `Loc` to assert well-formedness.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace Atlas

@[ext] structure Chart (W : Coh) (α : Type) where
  supp : Finset α
  arr : W.C.Back.Arr

section
variable {W : Coh} {α : Type}

def Chart.pre (e : Chart W α) (u : W.C.Back.Arr) : Chart W α :=
  ⟨e.supp, e.arr ⊚ u⟩

variable [DecidableEq α]

instance : Monoid (Chart W α) where
  one := ⟨∅, 1⟩
  mul e d := ⟨e.supp ∪ d.supp, e.arr * d.arr⟩
  one_mul _ := Chart.ext (Finset.empty_union _) (one_mul _)
  mul_one _ := Chart.ext (Finset.union_empty _) (mul_one _)
  mul_assoc _ _ _ := Chart.ext (Finset.union_assoc ..) (mul_assoc ..)

@[simp] theorem Chart.supp_mul (e d : Chart W α) : (e * d).supp = e.supp ∪ d.supp := rfl
@[simp] theorem Chart.arr_mul (e d : Chart W α) : (e * d).arr = e.arr * d.arr := rfl

end

variable {W : Coh} [W.Metric] [W.Strict] [BackAPI]
  {α : Type} [DecidableEq α] {base : α → W.C.Ob} {M : Type 1} [RankLat M]
  (D : Atlas base M)

structure Loc (s : Finset α) (A : W.C.Ob) (e : Chart W α) : Prop where
  supp : e.supp = s
  on : e.arr :ₒ A.back ⟶ (D.box s).back
  iso : e.arr.Iso

attribute [wt_fwd] Loc.supp Loc.on Loc.iso

def std (s : Finset α) : Chart W α := ⟨s, (D.box s).back.id⟩

theorem loc_std (s : Finset α) : D.Loc s (D.box s) (D.std s) :=
  ⟨rfl, by dsimp only [std]; wt, by dsimp only [std]; wt⟩

def port (i : α) : Chart W α := ⟨{i}, D.enter i⟩

theorem loc_port (i : α) : D.Loc {i} (base i) (D.port i) :=
  ⟨rfl, D.enter_on i, D.enter_iso i⟩

theorem loc_one : D.Loc ∅ 1 1 :=
  ⟨rfl, by change (1 : W.C.Back.Arr) :ₒ _ ⟶ _; rw [D.empty]; wt,
    by change (1 : W.C.Back.Arr).Iso; wt⟩

namespace Loc
open Arr

variable {D} {s t : Finset α} {A B : W.C.Ob} {e d : Chart W α}
  {u v : W.C.Back.Arr}
  (he : D.Loc s A e)
include he

@[wt_fwd] theorem register : W.Register A :=
  (D.register s).of_back (by wt) he.iso.inv

theorem mul (hd : D.Loc t B d) (dj : Disjoint s t) :
    D.Loc (s ∪ t) (A * B) (e * d) where
  supp := by rw [Chart.supp_mul, he.supp, hd.supp]
  on := by rw [Chart.arr_mul, D.union dj]; wt
  iso := by rw [Chart.arr_mul]; wt

theorem pre (on : u :ₒ B.back ⟶ A.back) (i : u.Iso) : D.Loc s B (e.pre u) where
  supp := he.supp
  on := by dsimp only [Chart.pre]; wt
  iso := by dsimp only [Chart.pre]; wt

theorem pre_id : e.pre A.back.id = e := Chart.ext rfl (comp_id he.on.src)

theorem pre_mul_pre (hd : D.Loc t B d) (hu : u.tgt = A.back) (hv : v.tgt = B.back) :
    e.pre u * d.pre v = (e * d).pre (u * v) :=
  Chart.ext rfl (comp_mul_comp (hu.trans he.on.src.symm) (hv.trans hd.on.src.symm))

theorem pre_mul (hd : D.Loc t B d) (hu : u.tgt = A.back) :
    e.pre u * d = (e * d).pre (u * B.back.id) := by
  rwₒ [← he.pre_mul_pre hd, hd.pre_id]

theorem mul_pre (hd : D.Loc t B d) (hv : v.tgt = B.back) :
    e * d.pre v = (e * d).pre (A.back.id * v) := by
  rwₒ [← he.pre_mul_pre hd, he.pre_id]

theorem bridge (hd : D.Loc s B d) :
    ∃ u, (u :ₒ A.back ⟶ B.back) ∧ u.Iso ∧ e = d.pre u := by
  refine ⟨d.arr.inv ⊚ e.arr, by wt, by wt,
    Chart.ext (he.supp.trans hd.supp.symm) ?_⟩
  dsimp only [Chart.pre]
  rwₒ [← comp_assoc, hd.iso.comp_inv, id_comp]

end Loc
end Atlas
end OAI.NumberTheory.BSD.RADCOM.C14
