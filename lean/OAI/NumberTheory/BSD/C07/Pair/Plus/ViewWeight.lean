module

import Mathlib.Data.Rat.Star
public import OAI.NumberTheory.BSD.C07.Pair.Plus.View
public import OAI.NumberTheory.BSD.C07.Pair.Plus.Width
public import OAI.NumberTheory.BSD.C04.Herm.SliceGood
public import OAI.NumberTheory.BSD.C05.GeoMark.Placement

/-!
# Widths in a vertical view

* On the diagonal, we use coordinates on all axes, subject to a condition
  on positivity and frozen widths (`View.Fit`).
  `View.wt` gives the corresponding width on marker axes.
* In case of a full marker action we shall also use real non-diagonal
  widths; `View.full` extends them by the frozen widths.
-/

@[expose] public section
noncomputable section

open scoped ComplexOrder

namespace OAI.NumberTheory.BSD

variable {κ : Type} {Y U : Scope} {cv : Color}

namespace C07.View

variable (v : View κ Y)

def wt (a : κ → ℚ) : Width :=
  diagW (a ∘ v.e)

structure Fit (a : κ → ℚ) : Prop where
  pos : ∀ i, 0 < a i
  frozen : ∀ i ∉ Set.range v.e, a i = v.a i

def slice : Herm.Slice Y κ ℚ :=
  .padDiag v.e v.a

def full (W : Width) : Herm κ ℚ :=
  v.slice.w ((MarkPlace.ofScope Y).get W)

variable {a : κ → ℚ}

@[simp] theorem wt_fill (d : Y → ℚ) :
    v.wt (v.fill d) = diagW d := by
  unfold wt
  congr 1
  funext y
  simp

@[simp] theorem slice_e : v.slice.e = v.e := rfl

theorem slice_diag (d : Y → ℚ) :
    v.slice.w (Herm.diag d) = Herm.diag (v.fill d) :=
  Herm.padDiag_diag _ _ _ (v.fill_e d) (fun _ => v.fill_out d)

theorem wt_update [DecidableEq κ] (a : κ → ℚ) (y : Y) (q : ℚ) :
    v.wt (Function.update a (v.e y) q) = v.wt a + y.val.w (q - a (v.e y)) := by
  change _ = diagW (a ∘ v.e) + y.val.w (q - (a ∘ v.e) y)
  rw [← diagW_update]
  unfold wt
  congr 1
  funext z
  simp [Function.update_apply]

theorem Valid.good_wt {v : View κ Y} (h : v.Valid cv) :
    GoodWidthIn Y (v.wt a) := .diagW h.uni.2

theorem fit_self (h : ∀ i, 0 < v.a i) : v.Fit v.a := ⟨h, fun _ _ => rfl⟩

theorem Valid.fit_fill {v : View κ Y} (hv : v.Valid cv) {d : Y → ℚ}
    (h : ∀ i, 0 < d i) : v.Fit (v.fill d) :=
  ⟨hv.fill_pos h, fun _ => v.fill_out d⟩

namespace Fit

variable {v} (h : v.Fit a)

include h

theorem fill : v.fill (a ∘ v.e) = a :=
  (v.eq_fill (fun _ => rfl) h.frozen).symm

theorem update [DecidableEq κ] (y : Y) {q : ℚ} (hq : 0 < q) :
    v.Fit (Function.update a (v.e y) q) := by
  constructor
  · intro i
    rw [Function.update_apply]
    split
    · exact hq
    · exact h.pos i
  · intro i hi
    have hne : i ≠ v.e y := fun eq => hi ⟨y,eq.symm⟩
    rw [Function.update_of_ne hne]
    exact h.frozen i hi

theorem pd : (v.wt a).PD Y := diagW_pd.mpr (fun _ => h.pos _)

end Fit

theorem fit_one {a₀ : κ → ℚ} {i : κ} {y : Axis}
    (h : ∀ j, 0 < a j) (g : ∀ j ≠ i, a j = a₀ j) :
    (one y i a₀).Fit a :=
  ⟨h, fun j hj => g j (fun eq => hj ⟨⟨y,by simp⟩, eq.symm⟩)⟩

theorem wt_one (y : Axis) (i : κ) (a₀ a : κ → ℚ) :
    (one y i a₀).wt a = y.w (a i) := diagW_singleton _

theorem fit_all (e : Y ≃ κ) (h : ∀ j, 0 < a j) : (all e).Fit a :=
  ⟨h, fun i hi => (hi (e.surjective i)).elim⟩

theorem wt_all (e : Y ≃ κ) (a : κ → ℚ) :
    (all e).wt a = diagW (a ∘ e) := rfl

theorem wt_sub (u : View Y U) (a : κ → ℚ) :
    (v.sub u).wt a = u.wt (a ∘ v.e) := rfl

theorem fit_sub_iff (u : View Y U) :
    (v.sub u).Fit a ↔ v.Fit a ∧ u.Fit (a ∘ v.e) := by
  constructor
  · intro h
    refine ⟨⟨h.pos, fun i hi => ?_⟩, ⟨fun _ => h.pos _, fun y hy => ?_⟩⟩
    · rw [h.frozen i]
      · exact v.fill_out u.a hi
      · rintro ⟨y,rfl⟩; exact hi ⟨u.e y,rfl⟩
    · rw [Function.comp_apply, h.frozen]
      · exact v.fill_e u.a y
      · rintro ⟨z,hz⟩; exact hy ⟨z,v.e.injective hz⟩
  · rintro ⟨hv,hu⟩
    refine ⟨hv.pos, fun i hi => ?_⟩
    change a i = v.fill u.a i
    by_cases h : i ∈ Set.range v.e
    · obtain ⟨y,rfl⟩ := h
      rw [fill_e]
      apply hu.frozen
      rintro ⟨z,rfl⟩
      exact hi ⟨z,rfl⟩
    · rw [fill_out _ _ h, hv.frozen _ h]

theorem slice_sub (u : View Y U) :
    (v.sub u).slice = u.slice.trans v.slice := by
  refine Herm.Slice.ext ?_ ?_
  · rfl
  funext A
  change A.padDiag _ (v.fill u.a) = (A.padDiag _ _).padDiag _ _
  exact (Herm.padDiag_padDiag _ _ _ (fun y _ => (v.fill_e u.a y).symm)
    (fun _ hi => (v.fill_out u.a hi).symm)).symm

def factor : ℚ := ∏ᶠ i : {i // i ∉ Set.range v.e}, v.a i

theorem Valid.slice_good [Finite κ] {v : View κ Y} (hv : v.Valid cv) :
    v.slice.Good v.factor := by
  let := Fintype.ofFinite {i // i ∉ Set.range v.e}
  rw [factor, finprod_eq_prod_of_fintype]
  exact Herm.Slice.good_padDiag _ _ hv.pos

end C07.View

namespace MarkPlace

variable [Finite κ] (p : MarkPlace κ)

theorem put_diag (a : κ → ℚ) :
    p.put (Herm.diag a) = diagW (a ∘ p.eScope.symm) := by
  classical
  refine p.ext_on p (p.in_put _) FMat.In.diagW (fun i j => ?_)
  rw [put_apply, Herm.diag_apply]
  split
  · subst j
    change _ = diagW _ (p.eScope i) (p.eScope i)
    rw [diagW_self, Function.comp_apply, Equiv.symm_apply_apply]
  · rw [diagW_off _ (p.injective.ne ‹_›), Rat.cast_zero]

theorem put_diag_ofScope (d : Y → ℚ) :
    (ofScope Y).put (Herm.diag d) = diagW d := by
  refine (ofScope Y).ext_on (ofScope Y) ((ofScope Y).in_put _)
    (by rw [scope_ofScope]; exact FMat.In.diagW) (fun i j => ?_)
  rw [put_apply, Herm.diag_apply]
  split
  · subst j
    exact (diagW_self d i).symm
  · rw [diagW_off _ ((ofScope Y).injective.ne ‹_›), Rat.cast_zero]

theorem get_diagW (d : Y → ℚ) :
    (ofScope Y).get (diagW d) = Herm.diag d := by
  rw [← put_diag_ofScope, get_put]

theorem row_single [DecidableEq κ] (i : κ) (r : ℚ) :
    p.row (Pi.single i r) = (r : ℂ) • (p i).row := by
  refine p.row_ext (p.support_row _) ?_ (fun j => ?_)
  · exact Finsupp.support_smul.trans (Axis.support_row_subset (p.mem_scope_apply i))
  · simp [Pi.single_apply, Axis.row_apply, p.injective.eq_iff]
    split <;> simp

end MarkPlace

theorem vecPad_single {ι σ R : Type} [DecidableEq ι] [DecidableEq σ] [Zero R]
    (f : ι ↪ σ) (i : ι) (r : R) :
    vecPad f (Pi.single i r) = Pi.single (f i) r := by
  funext j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨j,rfl⟩ := hj
    simp [Pi.single_apply]
  · have : j ≠ f i := fun h => hj ⟨_,h.symm⟩
    rw [vecPad_of_notMem _ hj, Pi.single_eq_of_ne this]

namespace C07.View

variable (v : View κ Y)

theorem full_add (W V : Width) :
    v.full (W+V) = v.full W + ((MarkPlace.ofScope Y).get V).pad v.e := by
  rw [full, MarkPlace.get_add, v.slice.add]; rfl

theorem full_add_put (W : Width) (B : Herm Y ℚ) :
    v.full (W + (MarkPlace.ofScope Y).put B) = v.full W + B.pad v.e := by
  rw [full_add, MarkPlace.get_put]

theorem full_diagW (d : Y → ℚ) :
    v.full (diagW d) = Herm.diag (v.fill d) := by
  rw [full, MarkPlace.get_diagW, slice_diag]

theorem Fit.full_wt {v : View κ Y} {a : κ → ℚ} (h : v.Fit a) :
    v.full (v.wt a) = Herm.diag a := by
  rw [wt, full_diagW, h.fill]

theorem full_add_outer (W : Width) (r : ℚ) (x : Y → ℚ) :
    v.full (W + r • FMat.outer ((MarkPlace.ofScope Y).row x)) =
    v.full W + r • Herm.outer (vecPad v.e x) := by
  rw [← MarkPlace.put_outer, ← MarkPlace.put_smul, full_add_put, Herm.pad_smul, Herm.outer_vecPad]

theorem full_add_pair [DecidableEq κ] (W : Width) (r : ℚ) (i j : Y) (s t : ℚ) :
    v.full (W + r • FMat.outer ((s : ℂ) • i.val.row + (t : ℂ) • j.val.row)) =
    v.full W + r • Herm.outer (Pi.single (v.e i) s + Pi.single (v.e j) t) := by
  have h := v.full_add_outer W r (Pi.single i s + Pi.single j t)
  rw [MarkPlace.row_add, MarkPlace.row_single, MarkPlace.row_single,
    vecPad_add, vecPad_single, vecPad_single] at h
  exact h

end C07.View
end OAI.NumberTheory.BSD
