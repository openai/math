module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.ArithBasic

/-!
# Saturation and cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped ZeroObject

universe u
variable {A : Arith.{u}} {X Y Z : A.C}

theorem size_cut_top (X : A.C) : size (⊤ : Cut X) = mass X := size_top _

theorem size_cut_le (S : Cut X) : size S ≤ mass X := size_le_len _

theorem size_eq_mass (S : Cut X) : size S = mass X ↔ S = ⊤ := size_eq_len_iff _

theorem pushCut_mono (f : X ⟶ Y) : Monotone (pushCut f) :=
  fun _ _ => Subobject.push_mono _

theorem pullCut_mono (f : X ⟶ Y) : Monotone (pullCut f) :=
  fun _ _ => Subobject.pull_mono _

theorem pushCut_le_iff {f : X ⟶ Y} {S : Cut X} {T : Cut Y} :
    pushCut f S ≤ T ↔ S ≤ pullCut f T :=
  Subobject.push_le_iff_le_pull

@[simp] theorem pushCut_id (S : Cut X) : pushCut (𝟙 X) S = S := by
  rw [pushCut, A.η.map_id, Subobject.push_id]

@[simp] theorem pullCut_id (S : Cut X) : pullCut (𝟙 X) S = S := by
  rw [pullCut, A.η.map_id, Subobject.pull_id]

theorem pushCut_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S : Cut X) :
    pushCut (f ≫ g) S = pushCut g (pushCut f S) := by
  rw [pushCut, A.η.map_comp, Subobject.push_comp]

theorem pullCut_comp (f : X ⟶ Y) (g : Y ⟶ Z) (S : Cut Z) :
    pullCut (f ≫ g) S = pullCut f (pullCut g S) := by
  rw [pullCut, A.η.map_comp, Subobject.pull_comp]

@[simp] theorem pushCut_zero (S : Cut X) : pushCut (0 : X ⟶ Y) S = ⊥ := by
  rw [pushCut, A.η.map_zero, Subobject.push_zero]

@[simp] theorem pullCut_zero (T : Cut Y) : pullCut (0 : X ⟶ Y) T = ⊤ := by
  rw [pullCut, A.η.map_zero, Subobject.pull_zero]

theorem pushCut_bot (f : X ⟶ Y) : pushCut f ⊥ = ⊥ :=
  Subobject.push_bot _

theorem pullCut_top (f : X ⟶ Y) : pullCut f ⊤ = ⊤ :=
  Subobject.pull_top _

theorem pushCut_sup (f : X ⟶ Y) (S T : Cut X) :
    pushCut f (S ⊔ T) = pushCut f S ⊔ pushCut f T :=
  Subobject.push_sup _ _ _

theorem pullCut_inf (f : X ⟶ Y) (S T : Cut Y) :
    pullCut f (S ⊓ T) = pullCut f S ⊓ pullCut f T :=
  Subobject.pull_inf _ _ _

theorem pushCut_inf_pullCut (f : X ⟶ Y) (S : Cut X) (T : Cut Y) :
    pushCut f (S ⊓ pullCut f T) = pushCut f S ⊓ T :=
  Subobject.push_inf_pull _ _ _

theorem pullCut_sup_pushCut (f : X ⟶ Y) (T : Cut Y) (S : Cut X) :
    pullCut f (T ⊔ pushCut f S) = pullCut f T ⊔ S :=
  Subobject.pull_sup_push _ _ _

theorem pushCut_pullCut (f : X ⟶ Y) (T : Cut Y) :
    pushCut f (pullCut f T) = pushCut f ⊤ ⊓ T := by
  rw [← pushCut_inf_pullCut, top_inf_eq]

theorem pullCut_pushCut (f : X ⟶ Y) (S : Cut X) :
    pullCut f (pushCut f S) = pullCut f ⊥ ⊔ S := by
  rw [← pullCut_sup_pushCut, bot_sup_eq]

theorem pushCut_top (f : X ⟶ Y) : pushCut f ⊤ = liftCut (imageSubobject f) := by
  rw [pushCut, Subobject.push_top, liftCut_image]

theorem pullCut_bot (f : X ⟶ Y) : pullCut f ⊥ = liftCut (kernelSubobject f) := by
  rw [pullCut, Subobject.pull_bot, liftCut_kernel]

@[simp] theorem pushCut_arrow_top (S : Subobject X) :
    pushCut S.arrow ⊤ = liftCut S := by
  rw [pushCut_top, imageSubobject_mono, Subobject.mk_arrow]

@[simp] theorem pullCut_proj_bot (S : Subobject X) :
    pullCut S.proj ⊥ = liftCut S := by
  rw [pullCut_bot, ← Subobject.pull_bot, Subobject.pull_proj_bot]

theorem pushCut_iso (e : X ≅ Y) (S : Cut X) :
    pushCut e.hom S = pullCut e.inv S :=
  Subobject.push_iso (A.η.mapIso e) S

theorem pullCut_iso (e : X ≅ Y) (T : Cut Y) :
    pullCut e.hom T = pushCut e.inv T :=
  (pushCut_iso e.symm T).symm

section Injective
variable (f : X ⟶ Y) [Mono (A.η.map f)]

theorem pullCut_pushCut_of_mono (S : Cut X) :
    pullCut f (pushCut f S) = S :=
  Subobject.pull_push_of_mono _ _

theorem pushCut_inf (S T : Cut X) :
    pushCut f (S ⊓ T) = pushCut f S ⊓ pushCut f T :=
  Subobject.push_inf _ _ _

theorem pushCut_injective : Function.Injective (pushCut f) :=
  Subobject.push_injective _

theorem pushCut_le_pushCut_iff {S T : Cut X} : pushCut f S ≤ pushCut f T ↔ S ≤ T :=
  Subobject.push_le_push_iff _

theorem pullCut_bot_of_mono : pullCut f ⊥ = ⊥ := by
  rw [pullCut, Subobject.pull_bot, Subobject.kernel_eq_bot_iff]
  infer_instance

end Injective

section Surjective
variable (f : X ⟶ Y) [Epi (A.η.map f)]

theorem pushCut_pullCut_of_epi (T : Cut Y) :
    pushCut f (pullCut f T) = T :=
  Subobject.push_pull_of_epi _ _

theorem pullCut_sup (S T : Cut Y) :
    pullCut f (S ⊔ T) = pullCut f S ⊔ pullCut f T :=
  Subobject.pull_sup _ _ _

theorem pullCut_injective : Function.Injective (pullCut f) :=
  Subobject.pull_injective _

theorem pullCut_le_pullCut_iff {S T : Cut Y} : pullCut f S ≤ pullCut f T ↔ S ≤ T :=
  Subobject.pull_le_pull_iff _

theorem pushCut_top_of_epi : pushCut f ⊤ = ⊤ := by
  rw [pushCut, Subobject.push_top, Subobject.image_eq_top_iff]
  infer_instance

end Surjective

/-! ### Saturated subobjects -/

variable {S T : Subobject X}

theorem Saturated.bundle (h : Saturated S) : Bundle S.quot := h

theorem saturated_iff :
    Saturated S ↔ ∀ T : Subobject X, liftCut T ≤ liftCut S → T ≤ S := by
  rw [Saturated, bundle_iff_bot]
  constructor
  · intro h T hT
    rw [← Subobject.pull_proj_bot S, ← Subobject.push_le_iff_le_pull, le_bot_iff]
    apply h
    rw [liftCut_push, ← le_bot_iff, pushCut_le_iff, pullCut_proj_bot]
    exact hT
  intro h T hT
  rw [← le_bot_iff, ← Subobject.pull_le_pull_iff S.proj, Subobject.pull_proj_bot]
  apply h
  rw [liftCut_pull, hT, pullCut_proj_bot]

theorem Saturated.le_iff (h : Saturated S) :
    T ≤ S ↔ liftCut T ≤ liftCut S :=
  ⟨fun e => liftCut_mono e, saturated_iff.mp h _⟩

theorem Saturated.injective (hs : Saturated S) (ht : Saturated T)
    (e : liftCut S = liftCut T) : S = T :=
  le_antisymm (ht.le_iff.mpr e.le) (hs.le_iff.mpr e.ge)

@[simp] theorem saturated_top (X : A.C) : Saturated (⊤ : Subobject X) :=
  saturated_iff.mpr (fun _ _ => le_top)

theorem saturated_bot_iff : Saturated (⊥ : Subobject X) ↔ Bundle X := by
  simp only [saturated_iff, liftCut_bot, le_bot_iff, bundle_iff_bot]

theorem saturated_bot (X : A.C) [Bundle X] : Saturated (⊥ : Subobject X) :=
  saturated_bot_iff.mpr inferInstance

theorem Saturated.inf (hs : Saturated S) (ht : Saturated T) :
    Saturated (S ⊓ T) := by
  rw [saturated_iff, liftCut_inf]
  intro U h
  rw [le_inf_iff, hs.le_iff, ht.le_iff]
  exact le_inf_iff.mp h

theorem Saturated.pull {U : Subobject Y} (h : Saturated U) (f : X ⟶ Y) :
    Saturated (U.pull f) := by
  rw [saturated_iff, liftCut_pull]
  intro V hV
  rw [← Subobject.push_le_iff_le_pull, h.le_iff, liftCut_push, pushCut_le_iff]
  exact hV

theorem saturated_kernel (f : X ⟶ Y) [Bundle Y] :
    Saturated (kernelSubobject f) := by
  rw [← Subobject.pull_bot]
  exact (saturated_bot _).pull f

theorem Saturated.push (hs : Saturated S) (f : X ⟶ Y)
    (him : Saturated (imageSubobject f)) (hk : kernelSubobject f ≤ S) :
    Saturated (S.push f) := by
  rw [saturated_iff]
  intro T hT
  have hle : T ≤ imageSubobject f :=
    him.le_iff.mpr (hT.trans (liftCut_mono (Subobject.push_le_image _ _)))
  rw [← Subobject.push_pull_of_le hle]
  apply Subobject.push_mono
  rw [hs.le_iff, liftCut_pull]
  apply (pullCut_mono f hT).trans
  rw [← liftCut_pull, Subobject.pull_push_of_le hk]

theorem Saturated.push_mono (hs : Saturated S) (f : X ⟶ Y) [Mono f]
    (him : Saturated (imageSubobject f)) : Saturated (S.push f) :=
  hs.push f him ((Subobject.kernel_eq_bot_iff.mpr inferInstance).le.trans bot_le)

theorem Saturated.push_arrow (hs : Saturated S)
    {U : Subobject (S : A.C)} (hu : Saturated U) :
    Saturated (U.push S.arrow) := by
  apply hu.push_mono
  rw [imageSubobject_mono, Subobject.mk_arrow]
  exact hs

theorem saturated_image_of_epi (f : X ⟶ Y) [Epi f] :
    Saturated (imageSubobject f) := by
  rw [Subobject.image_eq_top_iff.mpr inferInstance]
  exact saturated_top _

theorem saturated_pull_iff (f : X ⟶ Y) [Epi f] (U : Subobject Y) :
    Saturated (U.pull f) ↔ Saturated U := by
  refine ⟨fun h => ?_, fun h => h.pull f⟩
  have e := h.push f (saturated_image_of_epi _) (Subobject.kernel_le_pull f U)
  rwa [Subobject.push_pull_of_epi] at e

/-! ### Rational cuts -/

@[simp] theorem rational_liftCut (S : Subobject X) : Rational (liftCut S) :=
  ⟨S, rfl⟩

@[simp] theorem rational_top (X : A.C) : Rational (⊤ : Cut X) :=
  ⟨⊤, liftCut_top _⟩

@[simp] theorem rational_bot (X : A.C) : Rational (⊥ : Cut X) :=
  ⟨⊥, liftCut_bot _⟩

variable {U V : Cut X}

theorem Rational.inf (hu : Rational U) (hv : Rational V) :
    Rational (U ⊓ V) := by
  obtain ⟨U, rfl⟩ := hu; obtain ⟨V, rfl⟩ := hv
  exact ⟨_, liftCut_inf U V⟩

theorem Rational.sup (hu : Rational U) (hv : Rational V) :
    Rational (U ⊔ V) := by
  obtain ⟨U, rfl⟩ := hu; obtain ⟨V, rfl⟩ := hv
  exact ⟨_, liftCut_sup U V⟩

theorem Rational.push (hu : Rational U) (f : X ⟶ Y) :
    Rational (pushCut f U) := by
  obtain ⟨U, rfl⟩ := hu
  exact ⟨_, liftCut_push f U⟩

theorem Rational.pull {V : Cut Y} (hv : Rational V) (f : X ⟶ Y) :
    Rational (pullCut f V) := by
  obtain ⟨V, rfl⟩ := hv
  exact ⟨_, liftCut_pull f V⟩

theorem rational_push_iff (f : X ⟶ Y) [Mono (A.η.map f)] :
    Rational (pushCut f U) ↔ Rational U := by
  refine ⟨fun h => ?_, fun h => h.push f⟩
  rw [← pullCut_pushCut_of_mono f U]
  exact h.pull f

theorem rational_pull_iff {V : Cut Y} (f : X ⟶ Y) [Epi (A.η.map f)] :
    Rational (pullCut f V) ↔ Rational V := by
  refine ⟨fun h => ?_, fun h => h.pull f⟩
  rw [← pushCut_pullCut_of_epi f V]
  exact h.push f

private theorem exists_sat_bot (X : A.C) :
    ∃ T : Subobject X, liftCut T = ⊥ ∧ Saturated T := by
  obtain ⟨T, hT, h⟩ := A.largest_torsion X
  have ht := (liftCut_eq_bot T).mpr ⟨hT⟩
  refine ⟨T, ht, saturated_iff.mpr ?_⟩
  rw [ht]
  intro S hs
  exact h ((liftCut_eq_bot S).mp (le_bot_iff.mp hs)).generic_zero

theorem Rational.exists_sat (hu : Rational U) :
    ∃ S : Subobject X, liftCut S = U ∧ Saturated S := by
  obtain ⟨S, rfl⟩ := hu
  obtain ⟨T, ht, hT⟩ := exists_sat_bot S.quot
  refine ⟨_, ?_, hT.pull S.proj⟩
  rw [liftCut_pull, ht, pullCut_proj_bot]

theorem Rational.liftCut_sat (hu : Rational U) :
    liftCut (sat U) = U := by
  rw [sat, _root_.dite_eq_left hu.exists_sat]
  exact hu.exists_sat.choose_spec.1

theorem Rational.saturated (hu : Rational U) :
    Saturated (sat U) := by
  rw [sat, _root_.dite_eq_left hu.exists_sat]
  exact hu.exists_sat.choose_spec.2

theorem Rational.le_sat_iff (hu : Rational U) :
    S ≤ sat U ↔ liftCut S ≤ U := by
  rw [hu.saturated.le_iff, hu.liftCut_sat]

theorem Rational.sat_le_sat_iff (hu : Rational U) (hv : Rational V) :
    sat U ≤ sat V ↔ U ≤ V := by
  rw [hv.le_sat_iff, hu.liftCut_sat]

theorem Rational.sat_mono (hu : Rational U) (hv : Rational V) :
    U ≤ V → sat U ≤ sat V :=
  (hu.sat_le_sat_iff hv).mpr

theorem Saturated.sat_liftCut (hs : Saturated S) :
    sat (liftCut S) = S :=
  (rational_liftCut S).saturated.injective hs (rational_liftCut S).liftCut_sat

theorem Saturated.sat_eq (hs : Saturated S) (h : liftCut S = U) : sat U = S :=
  h ▸ hs.sat_liftCut

theorem le_sat_liftCut (S : Subobject X) : S ≤ sat (liftCut S) :=
  (rational_liftCut S).le_sat_iff.mpr le_rfl

@[simp] theorem sat_top (X : A.C) : sat (⊤ : Cut X) = ⊤ :=
  (saturated_top X).sat_eq (liftCut_top _)

@[simp] theorem sat_bot (X : A.C) [Bundle X] : sat (⊥ : Cut X) = ⊥ :=
  (saturated_bot X).sat_eq (liftCut_bot _)

theorem Rational.sat_inf (hu : Rational U) (hv : Rational V) :
    sat (U ⊓ V) = sat U ⊓ sat V :=
  (hu.saturated.inf hv.saturated).sat_eq (by rw [liftCut_inf, hu.liftCut_sat, hv.liftCut_sat])

theorem Rational.sup_sat_le (hu : Rational U) (hv : Rational V) :
    sat U ⊔ sat V ≤ sat (U ⊔ V) :=
  (hu.sup hv).le_sat_iff.mpr (by rw [liftCut_sup, hu.liftCut_sat, hv.liftCut_sat])

theorem Rational.sat_pull {V : Cut Y} (hv : Rational V) (f : X ⟶ Y) :
    sat (pullCut f V) = (sat V).pull f :=
  (hv.saturated.pull f).sat_eq (by rw [liftCut_pull, hv.liftCut_sat])

theorem Rational.push_sat_le (hu : Rational U) (f : X ⟶ Y) :
    (sat U).push f ≤ sat (pushCut f U) :=
  (hu.push f).le_sat_iff.mpr (by rw [liftCut_push, hu.liftCut_sat])

theorem Rational.sat_push (hu : Rational U) (f : X ⟶ Y)
    (him : Saturated (imageSubobject f)) (hk : pullCut f ⊥ ≤ U) :
    sat (pushCut f U) = (sat U).push f := by
  rw [pullCut_bot, ← hu.le_sat_iff] at hk
  exact (hu.saturated.push f him hk).sat_eq (by rw [liftCut_push, hu.liftCut_sat])

theorem Rational.sat_push_mono (hu : Rational U) (f : X ⟶ Y) [Mono (A.η.map f)]
    (him : Saturated (imageSubobject f)) :
    sat (pushCut f U) = (sat U).push f :=
  hu.sat_push f him ((pullCut_bot_of_mono f).le.trans bot_le)

theorem Rational.sat_push_iso (hu : Rational U) (f : X ⟶ Y) [IsIso f] :
    sat (pushCut f U) = (sat U).push f :=
  hu.sat_push_mono f (saturated_image_of_epi f)

theorem Rational.mass_sat (hu : Rational U) : mass (sat U : A.C) = size U := by
  rw [← size_liftCut, hu.liftCut_sat]

theorem sat_of_not_rational (hu : ¬ Rational U) : sat U = ⊥ := by
  rw [sat, _root_.dite_eq_right]
  rintro ⟨T, ht, _⟩
  exact hu ⟨T, ht⟩

theorem liftCut_sat_le (U : Cut X) : liftCut (sat U) ≤ U := by
  by_cases hu : Rational U
  · exact hu.liftCut_sat.le
  rw [sat_of_not_rational hu, liftCut_bot]
  exact bot_le

theorem saturated_sat [Bundle X] (U : Cut X) : Saturated (sat U) := by
  by_cases hu : Rational U
  · exact hu.saturated
  rw [sat_of_not_rational hu]
  exact saturated_bot _

instance [Bundle X] (U : Cut X) : Bundle (sat U).quot :=
  (saturated_sat U).bundle

instance (X : A.C) : Bundle (sat (⊥ : Cut X)).quot :=
  (rational_bot X).saturated.bundle

instance (X : A.C) : Torsion (sat (⊥ : Cut X) : A.C) :=
  (liftCut_eq_bot _).mp (rational_bot X).liftCut_sat

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H
