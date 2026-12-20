module
public import OAI.NumberTheory.BSD.RADCOM.Cat.UP.Spec
public import Mathlib.Logic.Small.Defs

noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Filter

namespace OAI.NumberTheory.BSD.RADCOM.Sheet

namespace UP

section

/- Transport the specification along an index equivalence. -/

variable {ι κ : Type*} {C : ι → Sheet} [∀ i, (C i).Length] {V : Ultrafilter κ}

private lemma fits_equiv (e : κ ≃ ι) {X : ∀ i, (C i).Ob} :
    Fits (V.map e) X ↔ Fits V (fun j => X (e j)) := Iff.rfl

private lemma FitsCut.preimage (e : κ ≃ ι)
    {B : ∀ j, (C (e j)).Cut} (h : FitsCut V B) :
    ∃ A : ∀ i, (C i).Cut, FitsCut (V.map e) A ∧ (fun j => A (e j)) = B := by
  induction h with
  | @full Y h =>
      obtain ⟨X, hX⟩ := (Equiv.piCongrLeft (fun i => (C i).Ob) e).symm.surjective Y
      subst Y
      exact ⟨_, .full ((fits_equiv e).mpr h), rfl⟩
  | sup _ _ ix iy =>
      obtain ⟨_, hx, rfl⟩ := ix
      obtain ⟨_, hy, rfl⟩ := iy
      exact ⟨_, .sup hx hy, rfl⟩
  | @mono A _ _ hab ib =>
      obtain ⟨_, hb, rfl⟩ := ib
      obtain ⟨a, ha⟩ := (Equiv.piCongrLeft (fun i => (C i).Cut) e).symm.surjective A
      subst A
      exact ⟨a, .mono hb hab, rfl⟩


private lemma FitsArr.equiv (e : κ ≃ ι)
    {f : ∀ i, (C i).Arr} (h : FitsArr (V.map e) f) :
    FitsArr V (fun j => f (e j)) := ⟨h.src, h.tgt⟩

private lemma FitsCut.equiv (e : κ ≃ ι)
    {A : ∀ i, (C i).Cut} (h : FitsCut (V.map e) A) :
    FitsCut V (fun j => A (e j)) := by
  induction h with
  | full h => exact .full ((fits_equiv e).mp h)
  | sup _ _ ih ij => exact .sup ih ij
  | mono _ hab ib => exact .mono ib hab

private theorem exists_of_equiv (e : κ ≃ ι)
    (m : Model V (fun j => C (e j))) :
    Nonempty (Model (V.map e) C) := by
  let d := m.data
  refine ⟨⟨m.D, ?_⟩⟩
  exact {
    ob X := d.ob (fun j => X (e j))
    cut A := d.cut (fun j => A (e j))
    arr f := d.arr (fun j => f (e j))
    ob_congr h := d.ob_congr h
    cut_congr h := d.cut_congr h
    arr_congr h := d.arr_congr h
    ob_reflect hx hy he := d.ob_reflect ((fits_equiv e).mp hx) ((fits_equiv e).mp hy) he
    ob_lift X := by
      obtain ⟨Y, hy, rfl⟩ := d.ob_lift X
      obtain ⟨Z, he⟩ := (Equiv.piCongrLeft (fun i => (C i).Ob) e).symm.surjective Y
      subst Y
      exact ⟨Z, (fits_equiv e).mpr hy, rfl⟩
    cut_lift A := by
      obtain ⟨B, hb, rfl⟩ := d.cut_lift A
      obtain ⟨A, ha, rfl⟩ := hb.preimage e
      exact ⟨A, ha, rfl⟩
    cut_len h := tendsto_map'_iff.mpr (d.cut_len (h.equiv e))
    cut_bot := d.cut_bot
    cut_inf ha hb := d.cut_inf (ha.equiv e) (hb.equiv e)
    cut_sup ha hb := d.cut_sup (ha.equiv e) (hb.equiv e)
    cut_full hx := d.cut_full ((fits_equiv e).mp hx)
    src_arr _ := d.src_arr _
    tgt_arr _ := d.tgt_arr _
    ob_zero := d.ob_zero
    arr_id hx := d.arr_id ((fits_equiv e).mp hx)
    arr_fst hx hy := d.arr_fst ((fits_equiv e).mp hx) ((fits_equiv e).mp hy)
    arr_snd hx hy := d.arr_snd ((fits_equiv e).mp hx) ((fits_equiv e).mp hy)
    arr_comp hg hf := d.arr_comp (hg.equiv e) (hf.equiv e)
    arr_add hf hg := d.arr_add (hf.equiv e) (hg.equiv e)
    cut_map hf ha := d.cut_map (hf.equiv e) (ha.equiv e)
    cut_comap hf ha := d.cut_comap (hf.equiv e) (ha.equiv e)
  }

end

public theorem exists_model {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
    (C : ι → Sheet) [∀ i, (C i).Length] : Nonempty (Model U C) := by
  let e := equivShrink.{1} ι
  have h : ((U.map e).map e.symm) = U := by
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map, Ultrafilter.coe_map, map_map]
    simp
  rw [← h]
  exact exists_of_equiv e.symm (UPTheory.exists_model _ _).some

end UP

public section

variable {ι : Type*} [Small.{1} ι] [UPTheory] (U : Ultrafilter ι)
variable (C : ι → Sheet) [∀ i, (C i).Length]

def UP.model : UP.Model U C := (UP.exists_model U C).some

/-- Rank ultraproduct of sheets. -/
@[expose] def UP : Sheet := (UP.model U C).D

instance : (UP U C).Length := (UP.model U C).length

instance : (UP U C).Ranked := (UP.model U C).ranked

instance : (UP U C).HonestMeets := (UP.model U C).honestMeets

namespace UP

def data : Data U C (UP U C) := (model U C).data

variable {C}

/-- Map from families of objects (for use when `Fits U X`). -/
@[expose] def ob (X : ∀ i, (C i).Ob) : (UP U C).Ob := (data U C).ob X

/-- Map from families of cuts (for use when `FitsCut U A`). -/
@[expose] def cut (A : ∀ i, (C i).Cut) : (UP U C).Cut := (data U C).cut A

/-- Map from families of arrows (for use when `FitsArr U f`). -/
@[expose] def arr (f : ∀ i, (C i).Arr) : (UP U C).Arr := (data U C).arr f

end UP
end
end OAI.NumberTheory.BSD.RADCOM.Sheet
