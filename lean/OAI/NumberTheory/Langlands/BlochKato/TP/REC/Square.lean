module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Diagram

/-!
# Gluing the cohomology of two cuts

Used in TP-REC to extend raw equalizers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.REC

open DC Studio

variable {R : Type} [Ring R]

/-- A map of short exact sequences whose left vertical map has small cone gives
a weak pullback square on cohomology between the middle and right columns. -/
lemma square_glue {X Y Z X' Y' Z' : DC R}
    {f : X ⟶d Y} {g : Y ⟶d Z} (s : Short f g)
    {f' : X' ⟶d Y'} {g' : Y' ⟶d Z'} (s' : Short f' g')
    {u : X ⟶d X'} {v : Y ⟶d Y'} {w : Z ⟶d Z'}
    (hu : ∀ x, f'.f (u.f x) = v.f (f.f x))
    (hw : ∀ y, g'.f (v.f y) = w.f (g.f y))
    (i) (hi : Function.Surjective (u.H i)) (hj : Function.Injective (u.H (i+1)))
    {z : Z.H i} {y' : Y'.H i} (h : w.H i z = g'.H i y') :
    ∃ y, g.H i y = z ∧ v.H i y = y' := by
  have vanish : s.δ i (i+1) rfl z = 0 := by
    apply hj
    rw [map_zero, ← s.δ_naturality s' u v w hu hw, h]
    exact (s'.exact_H_δ i _ rfl).apply_apply_eq_zero _
  obtain ⟨y, rfl⟩ := (s.exact_H_δ i _ rfl z).mp vanish
  obtain ⟨x', hx⟩ := (s'.exact_H i (y' - v.H i y)).mp (by rw [map_sub, square_H hw, h, sub_self])
  obtain ⟨x, rfl⟩ := hi x'
  refine ⟨f.H i x + y, ?_, ?_⟩ <;> rw [map_add]
  · rw [(s.exact_H i).apply_apply_eq_zero x, zero_add]
  · rw [← square_H hu, hx, sub_add_cancel]

variable {D : Type} [AddCommGroup D] [PartialOrder D] [IsOrderedAddMonoid D]
  {F : Fabric R D}

lemma mark_short {a : D} (ha : 0 ≤ a) (d : D) :
    Short (F.up ∅ (sub_le_self d ha)) (F.res (Set.empty_subset {a}) d) := by
  rw [← show insert a (∅ : Set D) = {a} by ext; simp]
  exact (F.monic_empty ha).short d

lemma slot_glue {a b : D} (hb : 0 ≤ b) (ha : F.Monic {b} a)
    (d : D) (i : ℤ) (hvan : (F.slot ∅ (d-a-b)).Van (i+1))
    {za : (F.slot {a} d).H i} {zb : (F.slot {b} d).H i}
    (h : (F.res (by simp : {a} ⊆ ({a,b} : Set D)) d).H i za =
      (F.res (by simp : {b} ⊆ ({a,b} : Set D)) d).H i zb) :
    ∃ z, (F.res (Set.empty_subset _) d).H i z = za ∧
      (F.res (Set.empty_subset _) d).H i z = zb := by
  let s := mark_short (F := F) ha.nonneg d
  let t := ha.short d
  let r := mark_short (F := F) hb (d-a)
  let w := F.res (by simp : {a} ⊆ ({a,b} : Set D)) d
  refine square_glue s t (u := F.res (Set.empty_subset {b}) (d-a))
    (v := F.res (Set.empty_subset {b}) d) (w := w)
    (fun x => (F.res_up (Set.empty_subset {b}) (sub_le_self d ha.nonneg) x).symm) ?_ i
    (surj_of_van (r.exact_H_δ i _ rfl) hvan)
    (inj_of_van (r.exact_H _) hvan) h
  intro y
  obtain ⟨y,rfl⟩ := F.rf_surj _ _ y
  simp only [Fabric.cut, w, F.res_rf]

lemma slot_inj {a : D} (ha : 0 ≤ a) (d : D) (i : ℤ)
    (hvan : (F.slot ∅ (d-a)).Van i) :
    Function.Injective ((F.res (Set.empty_subset {a}) d).H i) :=
  inj_of_van ((mark_short ha d).exact_H i) hvan

end OAI.NumberTheory.Langlands.BlochKato.TP.REC
