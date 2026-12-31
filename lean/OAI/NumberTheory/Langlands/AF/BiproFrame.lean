module

public import OAI.NumberTheory.Langlands.AF.AbelCarries
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Carrying arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

open bipro

variable {C D E : Ac} (F : AF C D) {I J : Type*} [Finite I] [Finite J]

variable {X : I → C} {X' : I → D} {Y : J → C} {Y' : J → D} {Z : C} {Z' : D}
  (a : ∀ i, IsoA (F (X i)) (X' i))
  (b : ∀ j, IsoA (F (Y j)) (Y' j))
  (c : IsoA (F Z) Z')

/-- Frame on biproduct induced by given frames. -/
def biproFrame : IsoA (F (bipro X)) (bipro X') :=
  (F.biproIso X).trans (bipro.iso a)

theorem carries_proj_bipro (i : I) :
    F.Carries (F.biproFrame a) (a i) (proj X i) (proj X' i) := by
  simp [Carries, biproFrame]

theorem carries_incl_bipro (i : I) :
    F.Carries (a i) (F.biproFrame a) (incl X i) (incl X' i) := by
  simp [Carries, biproFrame]

@[simp] theorem biproFrame_refl (X : I → C) :
    F.biproFrame (fun i => .refl (F (X i))) = F.biproIso X := by
  apply IsoA.ext
  simp [biproFrame]

theorem carries_into_bipro_iff (f : Mor Z (bipro X)) (f' : Mor Z' (bipro X')) :
    F.Carries c (F.biproFrame a) f f' ↔
      ∀ i, F.Carries c (a i) (f ≫ₐ proj X i) (f' ≫ₐ proj X' i) := by
  refine ⟨fun h i => h.seq (F.carries_proj_bipro a i), fun h => bipro.ext_in fun i => ?_⟩
  rw [Mor.seq_assoc, ← (F.carries_proj_bipro a i).comm, ← Mor.seq_assoc, ← F.map_seq,
    (h i).comm, Mor.seq_assoc]

theorem carries_from_bipro_iff (f : Mor (bipro X) Z) (f' : Mor (bipro X') Z') :
    F.Carries (F.biproFrame a) c f f' ↔
      ∀ i, F.Carries (a i) c (incl X i ≫ₐ f) (incl X' i ≫ₐ f') := by
  refine ⟨fun h i => (F.carries_incl_bipro a i).seq h, fun h => ?_⟩
  rw [Carries, ← (F.biproFrame a).inv_isIso.cancel_left, IsoA.inv_hom_seq]
  apply bipro.ext_out
  intro i
  rw [← Mor.seq_assoc, (F.carries_incl_bipro a i).inv_comm, Mor.seq_assoc,
    ← Mor.seq_assoc (F.map _), ← F.map_seq, (h i).comm, IsoA.inv_hom_seq]

theorem carries_bipro_lift {f : ∀ i, Mor Z (X i)} {f' : ∀ i, Mor Z' (X' i)}
    (h : ∀ i, F.Carries c (a i) (f i) (f' i)) :
    F.Carries c (F.biproFrame a) (bipro.lift f) (bipro.lift f') := by
  simpa only [carries_into_bipro_iff, lift_proj]

theorem carries_bipro_desc {f : ∀ i, Mor (X i) Z} {f' : ∀ i, Mor (X' i) Z'}
    (h : ∀ i, F.Carries (a i) c (f i) (f' i)) :
    F.Carries (F.biproFrame a) c (bipro.desc f) (bipro.desc f') := by
  simpa only [carries_from_bipro_iff, incl_desc]

theorem carries_bipro_iff_entry (f : Mor (bipro X) (bipro Y)) (f' : Mor (bipro X') (bipro Y')) :
    F.Carries (F.biproFrame a) (F.biproFrame b) f f' ↔
      ∀ j i, F.Carries (a i) (b j) (entry f j i) (entry f' j i) := by
  simp only [carries_into_bipro_iff, carries_from_bipro_iff, entry]

theorem carries_bipro_matrix {f : ∀ j i, Mor (X i) (Y j)} {f' : ∀ j i, Mor (X' i) (Y' j)}
    (h : ∀ j i, F.Carries (a i) (b j) (f j i) (f' j i)) :
    F.Carries (F.biproFrame a) (F.biproFrame b) (matrix f) (matrix f') := by
  simpa only [carries_bipro_iff_entry, entry_matrix]

theorem carries_bipro_map {Y : I → C} {Y' : I → D}
    (b : ∀ i, IsoA (F (Y i)) (Y' i))
    {f : ∀ i, Mor (X i) (Y i)} {f' : ∀ i, Mor (X' i) (Y' i)}
    (h : ∀ i, F.Carries (a i) (b i) (f i) (f' i)) :
    F.Carries (F.biproFrame a) (F.biproFrame b) (bipro.map f) (bipro.map f') := by
  rw [carries_into_bipro_iff]
  intro i
  rw [map_proj, map_proj]
  exact (F.carries_proj_bipro a i).seq (h i)

end OAI.NumberTheory.Langlands.AF
