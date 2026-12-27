module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer.Hall

/-!
Comparing retention with interval restriction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer

open CategoryTheory Limits SharedCat

open Depth _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound Wide

variable {I : Type*} [Category* I]
    {C : Type*} [Category* C] [Preadditive C] [RankCat C]
    {T : TameSys C} [T.Law]

variable (n : ℕ) (b : Bool)

def span : Bool → Span
  | true => ⟨_,_,Poly.refl _,Moderate.int_add
      (Moderate.int_add (Poly.refl _) (.const _ (n:ℤ))) (.const _ (1:ℤ))⟩
  | false => ⟨_,_,Moderate.int_sub (Poly.refl _) (.const _ (n:ℤ)),atom.mhi⟩

lemma low (i) : ((span n false).lo i : ℝ) ≤ (span n true).lo i := by
  exact_mod_cast sub_le_self (i:ℤ) (Int.natCast_nonneg n)

lemma high (i) : ((span n false).hi i : ℝ) ≤ (span n true).hi i := by
  exact Int.cast_le.mpr (add_le_add_left (le_add_of_nonneg_right (Int.natCast_nonneg n)) _)

lemma step_low (i) (k : Idx n) : (span n b).lo i ≤ step b i k := by
  cases b <;> simp [span, step_false, step_true]
  omega

lemma step_high (i) (k : Idx n) : step b i k < (span n b).hi i := by
  cases b <;> simp [span, step_false, step_true] <;> omega

lemma step_exists (i j) (h : (span n b).lo i ≤ j) (g : j < (span n b).hi i) :
    ∃ k : Idx n, step b i k = j := by
  cases b
  · apply step_range false i j (Fin.last n) (here n) (by rw [step_false]; exact h)
    exact Int.lt_add_one_iff.mp g
  · apply step_range true i j (here n) (Fin.last n) h
    rw [step_true]
    exact Int.lt_add_one_iff.mp g

lemma step_mod (k : Idx n) : Moderate rankFuel fun i => (step b i k : ℝ) := by
  cases b
  · simp only [step_false]
    exact Moderate.int_sub (Poly.refl _) (.const _ _)
  · simp only [step_true]
    exact Moderate.int_add (Poly.refl _) (.const _ _)

namespace Hall
variable [T.RankComplete] (H : Hall I T)

abbrev shutter (X : I) : H.space (span n true) X ⟶ H.space (span n false) X :=
  ⟨_,((H.tame X (fun _ => ()) (.const _ _)).obj.tr
    (span n _).mlo (span n _).mhi (span n _).mlo (span n _).mhi
    (low n) (high n)).mono (Moderate.refl _).ell⟩

local notation "s" => span n b

abbrev send (X : I) (k : Idx n) :
    pieces n b (H.rotate.obj X) k ⟶ H.space s X :=
  ⟨_,(((H.tame X (fun _ => ()) (.const _ _)).proj (s).mlo (s).mhi).get
    (fun _ => ()) (fun i => step b i k) (.const _ (0:ℤ)) (step_mod n b k)).mono (Moderate.refl _).ell⟩

abbrev take (X : I) (k : Idx n) :
    H.space s X ⟶ pieces n b (H.rotate.obj X) k :=
  ⟨_,(((H.tame X (fun _ => ()) (.const _ _)).incl (s).mlo (s).mhi).get
    (fun i => step b i k) (fun _ => ()) (step_mod n b k) (.const _ (0:ℤ))).mono (Moderate.refl _).ell⟩

variable [Sums T]

lemma window {X Y : I} (f : X ⟶ Y) :
    biproduct.desc (H.send n b X) ≫ H.read s f ≫ biproduct.lift (H.take n b Y) =
    (win n b).map (H.rotate.map f) := by
  refine component_ext fun k l i => ?_
  rw [win_block, biproduct.components, Category.assoc, Category.assoc,
    biproduct.ι_desc_assoc, biproduct.lift_π]
  exact ((H.band.map f).laurent_apply _ _ ((H.fits f).refl _) ((H.fits f).refl _)
    (step_low n b i k) (step_high n b i l)).symm

def blinds (X : I) : (win n b).obj (H.rotate.obj X) ≅ H.space s X where
  hom := biproduct.desc (H.send n b X)
  inv := biproduct.lift (H.take n b X)
  hom_inv_id := by
    have eq : H.read s (𝟙 X) = 𝟙 _ := Dia.ext fun i => by
      suffices ∀ f : H.band.obj X ⟶ H.band.obj X, f = 𝟙 _ →
          ∀ p q : ℝ, ∀ a : f.Allows p p, ∀ b : f.Allows q q, f.app a b = 𝟙 _ from
        this _ (H.band.map_id X) _ _ _ _
      rintro _ rfl p q a b
      rw [Band.Hom.app_id _ le_rfl le_rfl, (H.band.obj X).tr_refl]
    simpa only [eq, Category.id_comp, H.rotate.map_id, (win n b).map_id] using H.window n b (𝟙 X)
  inv_hom_id := by
    rw [biproduct.lift_desc]
    refine Dia.ext fun i => ?_
    rw [Dia.val_sum]
    have e := DSeq.ent_congr ((H.co X).incl_proj ((s).lo i) ((s).hi i)) () ()
    rw [DSeq.mat_comp, Mat.comp_apply,
      tsum_eq_sum («s» := Finset.image (fun k : Idx n => step b i k) Finset.univ),
      Finset.sum_image (fun _ _ _ _ => step_inj b i)] at e
    · rw [DSeq.mat_id, Mat.id_self] at e
      exact e
    · intro j hj
      have : ((H.co X).incl ((s).lo i) ((s).hi i)) j () = 0 := by
        by_contra ne
        obtain ⟨l,u⟩ := (H.co X).incl_mid ne
        obtain ⟨k,eq⟩ := step_exists n b i j l u
        exact hj (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,eq⟩)
      rw [this,zero_comp]

lemma blinds_hom {X Y : I} (f : X ⟶ Y) :
    (win n b).map (H.rotate.map f) ≫ (H.blinds n b Y).hom =
    (H.blinds n b X).hom ≫ H.read s f := by
  rw [← cancel_mono (H.blinds n b Y).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Category.assoc]
  exact (H.window n b f).symm

lemma through (X : I) :
    (retain n).app (H.rotate.obj X) ≫ (H.blinds n false X).hom =
    (H.blinds n true X).hom ≫ H.shutter n X := by
  rw [← cancel_mono (H.blinds n false X).inv, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, Category.assoc]
  refine component_ext fun k l i => ?_
  have e := Band.Hom.laurent_apply (𝟙 _) (H.co X) (H.co X)
      (.id _ (low n i)) (.id _ (high n i))
      (step_low n true i k) (step_high n false i l)
  rw [Band.Hom.laurent_id, DSeq.mat_id, Band.Hom.app_id _ (low n i) (high n i)] at e
  simp only [biproduct.components, retain_app, blinds, Category.assoc]
  rw [biproduct.ι_desc_assoc, biproduct.lift_π, ← Category.assoc]
  refine Eq.trans ?_ e
  by_cases d : step false i l = step true i k
  · rw [step_false, step_true] at d
    obtain rfl : l = here n := Fin.ext (by change _ = 0; omega)
    obtain rfl : k = here n := Fin.ext (by change _ = 0; omega)
    erw [Mat.id_self, biproduct.ι_π_self, biproduct.ι_π_self, Category.id_comp, Dia.val_id]
    rfl
  rw [Mat.id_ne d]
  by_cases h : k = here n
  · have : here n ≠ l := by rintro rfl; subst k; exact d rfl
    rw [biproduct.ι_π_ne _ this, comp_zero, Dia.val_zero]
  rw [biproduct.ι_π_ne _ h, zero_comp, Dia.val_zero]

end Hall

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Wafer
