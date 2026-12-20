module
public import OAI.NumberTheory.BSD.RADCOM.C10.Letter.Arrow

/-!
# Cylinders on slot powers
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM

variable {I J K : Type*}

namespace Rest

variable {i : I ↪ K}

theorem split_mem (e : I ⊕ J ≃ K) (h : ∀ x, e (.inl x) = i x) (j : J) :
    e (.inr j) ∉ Set.range i := by
  rintro ⟨x, eq⟩
  cases e.injective ((h x).trans eq)

/-- Identify complements of a slot embedding. -/
def ident (e : I ⊕ J ≃ K) (h : ∀ x, e (.inl x) = i x) : J ≃ Rest i :=
  Equiv.ofBijective (fun j => ⟨e (.inr j), split_mem e h j⟩) ⟨by
    intro j k h
    exact Sum.inr.inj (e.injective (congrArg (emb i) h)), by
    rintro ⟨k,hk⟩
    obtain ⟨x|j,rfl⟩ := e.surjective k
    · exact False.elim (hk ⟨x, (h x).symm⟩)
    · exact ⟨j,rfl⟩⟩

theorem split_ident (e : I ⊕ J ≃ K) (h : ∀ x, e (.inl x) = i x) :
    ((Equiv.refl I).sumCongr (ident e h)).trans (split i) = e :=
  Equiv.ext (by rintro (x|j); exact (h x).symm; rfl)

instance (a : I ≃ K) : IsEmpty (Rest a.toEmbedding) :=
  ⟨fun k => k.2 (a.surjective _)⟩

end Rest

namespace Sheet.Ob
open Arr Cut Finset

variable {C : Sheet} [C.Tensor] (X : C.Ob)
variable [Fintype I] [Fintype J] [Fintype K] {Y Z : C.Ob}

attribute [local wt] letter_def

theorem extract_equiv (a : I ≃ K) (Y : C.Ob) :
    X.extract a.toEmbedding Y = X.rename a Y := by
  rw [extract, peel_empty_right _ _ a (fun _ => rfl), mul_one]

theorem peel_eq_extract (e : I ⊕ J ≃ K) (i : I ↪ K) (h : ∀ x, e (.inl x) = i x)
    (Y : C.Ob) :
    X.peel e Y 1 = (X.letter I Y).id * X.rename (Rest.ident e h) 1 ⊚ X.extract i Y := by
  rw [← rename_refl, extract, rename_peel, Rest.split_ident]

theorem extract_extract (i : I ↪ J) (j : J ↪ K) (Y : C.Ob) :
    ∃ f : C.Arr,
      (f :ₒ X.letter (Rest (i.trans j)) 1 ⟶ X.letter (Rest i) 1 * X.letter (Rest j) 1) ∧
      f.Iso ∧
      X.extract i Y * (X.letter (Rest j) 1).id ⊚ X.extract j Y =
        (X.letter I Y).id * f ⊚ X.extract (i.trans j) Y := by
  let a := (((Equiv.sumAssoc _ _ _).symm.trans
    ((Rest.split i).sumCongr (.refl _))).trans (Rest.split j))
  let b := Rest.ident (i := i.trans j) a (fun _ => rfl)
  refine ⟨X.peel b 1 1, by wt, by wt, ?_⟩
  simpa only [extract, mul_one] using X.peel_assoc (Rest.split j) (Rest.split i)
    (Rest.split (i.trans j)) b (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) Y 1 1

/-! ## Bloating a cut -/

variable [C.Rectangle]

/-- Cylinder along a slot embedding. -/
def bloat (i : I ↪ K) (Y : C.Ob) (U : C.Cut) : C.Cut :=
  (X.extract i Y).comap (U * (X.letter (Rest i) 1).full)

variable {U V : C.Cut}

@[wt] theorem bloat_le_full (i : I ↪ K) (Y : C.Ob) (U : C.Cut) :
    X.bloat i Y U ≤ (X.letter K Y).full := by unfold bloat; wt

theorem bloat_mono (i : I ↪ K) (Y : C.Ob) : Monotone (X.bloat i Y) :=
  fun _ _ h => comap_mono _ (mul_le_mul_left h _)

@[simp] theorem bloat_full (i : I ↪ K) (Y : C.Ob) :
    X.bloat i Y (X.letter I Y).full = (X.letter K Y).full := by
  rwₒ [bloat, ← full_mul, comap_full, src_extract]

@[simp] theorem bloat_bot (i : I ↪ K) (Y : C.Ob) : X.bloat i Y ⊥ = ⊥ := by
  rw [bloat, bot_mul_cut, comap_bot, (iso_extract ..).mono]

theorem bloat_sup (i : I ↪ K) (Y : C.Ob) (U V : C.Cut) :
    X.bloat i Y (U ⊔ V) = X.bloat i Y U ⊔ X.bloat i Y V := by
  rw [bloat, sup_mul_cut, (iso_extract ..).epi.comap_sup]; rfl

variable {X} in
theorem bloat_inf [C.FlatRects] (i : I ↪ K)
    (hu : U ≤ (X.letter I Y).full) (hv : V ≤ (X.letter I Y).full) :
    X.bloat i Y (U ⊓ V) = X.bloat i Y U ⊓ X.bloat i Y V := by
  rw [bloat, inf_mul_cut hu hv le_rfl, comap_inf]; rfl

theorem bloat_equiv (a : I ≃ K) (Y : C.Ob) (U : C.Cut) :
    X.bloat a.toEmbedding Y U = (X.rename a Y).comap U := by
  rw [bloat, extract_equiv, letter_empty, full_one, mul_one]

variable {X}

theorem bloat_refl (hu : U ≤ (X.letter I Y).full) : X.bloat (.refl I) Y U = U := by
  rw [show Function.Embedding.refl I = (Equiv.refl I).toEmbedding by rfl,
    bloat_equiv, rename_refl, comap_id, inf_of_le_left hu]

theorem map_extract_bloat (i : I ↪ K) (hu : U ≤ (X.letter I Y).full) :
    (X.extract i Y).map (X.bloat i Y U) = U * (X.letter (Rest i) 1).full :=
  (iso_extract ..).epi.map_comap (by wt)

theorem bloat_trans (i : I ↪ J) (j : J ↪ K) (hu : U ≤ (X.letter I Y).full) :
    X.bloat (i.trans j) Y U = X.bloat j Y (X.bloat i Y U) := by
  obtain ⟨f,hf,fi,eq⟩ := X.extract_extract i j Y
  have m : (X.extract i Y * (X.letter (Rest j) 1).id ⊚ X.extract j Y).Iso := by wt
  apply (m.mono.map_inj (by wt) (by wt)).mp
  symm
  rwₒ [map_comp, map_extract_bloat, map_mul_id, map_extract_bloat, eq, map_comp,
    map_extract_bloat, map_id_mul, map_full, fi.epi, hf.tgt, full_mul, mul_assoc]

theorem map_withCoeff_bloat (i : I ↪ K)
    {f : C.Arr} (hf : f :ₒ Y ⟶ Z) (hu : U ≤ (X.letter I Y).full) :
    (X.withCoeff K f).map (X.bloat i Y U) =
      X.bloat i Z ((X.withCoeff I f).map U) := by
  apply ((iso_extract X i Z).mono.map_inj (by wt) (by wt)).mp
  rwₒ [← map_comp, extract_withCoeff_on X i hf, map_comp, map_extract_bloat,
    map_mul_id, map_extract_bloat]

theorem bloat_mul (i : I ↪ K) (hu : U ≤ (X.letter I Y).full) (hv : V ≤ Z.full) :
    X.bloat i (Y * Z) (U * V) = X.bloat i Y U * V := by
  apply ((iso_extract X i (Y * Z)).mono.map_inj (by wt) (by wt)).mp
  rwₒ [map_extract_bloat, extract_mul, map_comp, map_mul_id, map_extract_bloat,
    mul_assoc, mul_assoc, map_id_mul, map_swap_mul le_rfl hv]

theorem bloat_coeff (i : I ↪ K) (hu : U ≤ (X.letter I 1).full) (hv : V ≤ Z.full) :
    X.bloat i Z (U * V) = X.bloat i 1 U * V := by
  simpa only [one_mul] using bloat_mul i hu hv

variable (X) in
theorem bloat_exterior (i : I ↪ K) (hu : U ≤ Y.full) :
    X.bloat i Y ((univ.ten fun _ : I => X).full * U) =
      (univ.ten fun _ : K => X).full * U := by
  rw [← letter_one, bloat_coeff i le_rfl hu, bloat_full, letter_one]

/-! ## Peel on cylinders -/

section
variable (e : I ⊕ J ≃ K)
local notation "L" => Function.Embedding.inl.trans e.toEmbedding
local notation "R" => Function.Embedding.inr.trans e.toEmbedding

theorem map_peel_bloat (hu : U ≤ (X.letter I Y).full) :
    (X.peel e Y 1).map (X.bloat L Y U) =
      U * (X.letter J 1).full := by
  rwₒ [peel_eq_extract X e L (fun _ => rfl), map_comp, map_extract_bloat, map_id_mul,
    map_full, (iso_rename ..).epi, tgt_rename]

theorem map_peel_left (hu : U ≤ (X.letter I Y).full) (Z : C.Ob) :
    (X.peel e Y Z).map (X.bloat L Y U * Z.full) =
      U * (X.letter J Z).full := by
  rwₒ [peel_right, map_mul_id, map_peel_bloat, mul_assoc, ← full_mul, letter_one, letter]

theorem map_peel_right (hv : V ≤ (X.letter J Z).full) (Y : C.Ob) :
    (X.peel e Y Z).map
      ((X.withCoeff K (Z.swap Y)).map (X.bloat R Z V * Y.full)) =
      (X.letter I Y).full * V := by
  apply ((iso_swap (X.letter I Y) (X.letter J Z)).mono.map_inj (by wt) (by wt)).mp
  rwₒ [map_swap_mul le_rfl hv, ← map_comp, swap_peel, map_comp, ← map_comp (X.withCoeff ..),
    ← withCoeff_comp, swap_swap, withCoeff_id, map_id, inf_of_le_left]
  exact map_peel_left _ hv Y

theorem map_peel_right_one (hv : V ≤ (X.letter J Z).full) :
    (X.peel e 1 Z).map (X.bloat R Z V) = (X.letter I 1).full * V := by
  have h := map_peel_right e hv 1
  rwₒ [swap_one_right, withCoeff_id, full_one, mul_one, map_id, inf_of_le_left] at h
  exact h

theorem comap_peel_left (hu : U ≤ (X.letter I Y).full) (Z : C.Ob) :
    (X.peel e Y Z).comap (U * (X.letter J Z).full) = X.bloat L Y U * Z.full := by
  rwₒ [← map_peel_left e hu, (iso_peel ..).mono.comap_map]

theorem comap_peel_right (hv : V ≤ (X.letter J Z).full) (Y : C.Ob) :
    (X.peel e Y Z).comap ((X.letter I Y).full * V) =
      (X.withCoeff K (Z.swap Y)).map (X.bloat R Z V * Y.full) := by
  rwₒ [← map_peel_right e hv, (iso_peel ..).mono.comap_map]

theorem comap_peel_right_one (hv : V ≤ (X.letter J Z).full) :
    (X.peel e 1 Z).comap ((X.letter I 1).full * V) = X.bloat R Z V := by
  rwₒ [← map_peel_right_one e hv, (iso_peel ..).mono.comap_map]

variable [C.PureRects]

theorem comap_peel_mul (hu : U ≤ (X.letter I Y).full) (hv : V ≤ (X.letter J Z).full) :
    (X.peel e Y Z).comap (U * V) =
      X.bloat L Y U * Z.full ⊓
      (X.withCoeff K (Z.swap Y)).map (X.bloat R Z V * Y.full) := by
  rw [← comap_peel_left e hu, ← comap_peel_right e hv, ← comap_inf,
    mul_inf_mul_cut hu le_rfl le_rfl hv, inf_of_le_left hu, inf_of_le_right hv]

theorem comap_peel_pair (hu : U ≤ (X.letter I 1).full) (hv : V ≤ (X.letter J Z).full) :
    (X.peel e 1 Z).comap (U * V) =
      X.bloat L 1 U * Z.full ⊓ X.bloat R Z V := by
  rw [← comap_peel_left e hu, ← comap_peel_right_one e hv, ← comap_inf,
    mul_inf_mul_cut hu le_rfl le_rfl hv, inf_of_le_left hu, inf_of_le_right hv]

end

end Sheet.Ob
end OAI.NumberTheory.BSD.RADCOM
