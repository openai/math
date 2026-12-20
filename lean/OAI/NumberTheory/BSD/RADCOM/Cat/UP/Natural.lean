module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Desc
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.Basic
import OAI.NumberTheory.BSD.RADCOM.Cat.Wt

/-!
# Arrow induction and extension of naturality equations
-/

@[expose] public section
noncomputable section
open Filter OAI.NumberTheory.HeckeWeil.AR
open scoped Topology
namespace OAI.NumberTheory.BSD.RADCOM.Sheet.UP

variable {ι : Type*} {U : Ultrafilter ι}
variable {C : ι → Sheet} [∀ i, (C i).Length]
variable {X Y Z : ∀ i, (C i).Ob}
variable {A B : ∀ i, (C i).Cut}
variable {f g : ∀ i, (C i).Arr}
variable [Small.{1} ι] [UPTheory]

variable [∀ i, (C i).Reg]

/-- To check a property on all arrows, it suffices to check on direct
limits of arrows and check cancellation of denominators. -/
@[elab_as_elim]
theorem arr_induction {P : (UP U C).Arr → Prop} (a : (UP U C).Arr)
    (base : ∀ f, FitsArr U f → P (arr U f))
    (step : ∀ a s : (UP U C).Arr, s.Iso → s.tgt = a.src → P s → P (a ⊚ s) → P a) :
    P a := by
  obtain ⟨s, f, hs, hf, m, e⟩ := exists_fraction a
  exact step _ _ hs.iso m (base _ hs.fits) (e.symm ▸ base _ hf)

variable {D : Sheet} (F G : (UP U C).Map D) [F.Total] [G.Total]

open Arr
attribute [local wt] Map.src_arr Map.tgt_arr Map.dom_all Map.iso_arr

theorem natural_extend
    (η : (UP U C).Ob → D.Arr) (h : ∀ x, η x :ₒ F.ob x ⟶ G.ob x)
    (base : ∀ f, FitsArr U f →
      G.arr (arr U f) ⊚ η (arr U f).src = η (arr U f).tgt ⊚ F.arr (arr U f))
    (a : (UP U C).Arr) :
    G.arr a ⊚ η a.src = η a.tgt ⊚ F.arr a := by
  induction a using arr_induction with
  | base f hf => exact base f hf
  | step a s i m hs has =>
    apply (F.iso_arr i (by wt)).epi.cancel
    · wt
    · wt
    rwₒ [m] at hs
    rwₒ [comp_assoc, ← hs, ← comp_assoc, ← G.arr_comp, comp_assoc _ (F.arr a),
      ← F.arr_comp]
    exact has

theorem arr_ext
    (h : ∀ x, F.ob x = G.ob x)
    (base : ∀ f, FitsArr U f → F.arr (arr U f) = G.arr (arr U f))
    (a : (UP U C).Arr) :
    F.arr a = G.arr a := by
  induction a using arr_induction with
  | base f hf => exact base f hf
  | step a s i m hs has =>
    apply (F.iso_arr i (by wt)).epi.cancel
    · wt
    · wt
    rwₒ [← F.arr_comp, hs, ← G.arr_comp]
    exact has

end OAI.NumberTheory.BSD.RADCOM.Sheet.UP
