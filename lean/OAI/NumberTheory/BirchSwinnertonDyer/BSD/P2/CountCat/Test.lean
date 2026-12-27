module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.Subobject.Defs

/-!
# Testing subobjects on lists

An analogue of `OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM` for the jointly faithful, exact functors of tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Count

namespace CountCat

variable {σ : Scale} {X Y : CountCat σ} {I J : Index}

theorem has_retraction (f : X ⟶ Y) [Mono f] : ∃ g, f ≫ g = 𝟙 _ := by
  obtain ⟨g,h⟩ := split f
  exact ⟨g, (cancel_mono f).mp (by simpa)⟩

theorem has_section (f : X ⟶ Y) [Epi f] : ∃ g, g ≫ f = 𝟙 _ := by
  obtain ⟨g,h⟩ := split f
  exact ⟨g, (cancel_epi f).mp (by simpa)⟩

theorem app_injective (I : Index) (f : X ⟶ Y) [Mono f] :
    Function.Injective (app I f) := by
  obtain ⟨g,h⟩ := has_retraction f
  exact Function.LeftInverse.injective
    (show Function.LeftInverse (app I g) (app I f) from fun x => by rw [← app_comp,h,app_id])

theorem app_surjective (I : Index) (f : X ⟶ Y) [Epi f] :
    Function.Surjective (app I f) := by
  obtain ⟨g,h⟩ := has_section f
  exact fun x => ⟨app I g x, by rw [← app_comp,h,app_id]⟩

theorem mono_of_app {f : X ⟶ Y} (h : ∀ I, Function.Injective (app I f)) : Mono f where
  right_cancellation _ _ e := hom_ext fun I x =>
    h I (by rw [← app_comp, ← app_comp, e])

theorem epi_of_app {f : X ⟶ Y} (h : ∀ I, Function.Surjective (app I f)) : Epi f where
  left_cancellation _ _ e := hom_ext fun I x => by
    obtain ⟨y,rfl⟩ := h I x
    rw [← app_comp, ← app_comp, e]

/-- Test belongs to a subobject. -/
def In (x : X.Test I) (S : Subobject X) : Prop :=
  ∃ y, app I S.arrow y = x

variable {x y : X.Test I} {S T : Subobject X}

@[simp] theorem in_arrow (S : Subobject X) (z) : In (app I S.arrow z) S := ⟨z,rfl⟩
@[simp] theorem zero_in : In (0 : X.Test I) S := ⟨_,map_zero _⟩

namespace In

theorem add (hx : In x S) (hy : In y S) : In (x+y) S := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy; exact ⟨_,map_add _ _ _⟩

theorem sub (hx : In x S) (hy : In y S) : In (x-y) S := by
  obtain ⟨a,rfl⟩ := hx; obtain ⟨b,rfl⟩ := hy; exact ⟨_,map_sub _ _ _⟩

theorem neg (hx : In x S) : In (-x) S := by
  obtain ⟨a,rfl⟩ := hx; exact ⟨_,map_neg _ _⟩

theorem sum {α : Type*} {s : Finset α} {f : α → X.Test I}
    (h : ∀ a ∈ s, In (f a) S) : In (∑ a ∈ s, f a) S :=
  Finset.sum_induction _ (In · S) (fun _ _ => add) zero_in h

theorem mono (hx : In x S) (h : S ≤ T) : In x T := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨app I (S.ofLE T h) a, by rw [← app_comp, Subobject.ofLE_arrow]⟩

theorem reindex (hx : In x S) (p : ∀ n, J n → I n) : In (Reduced.reindex (J:=J) p x) S := by
  obtain ⟨a,rfl⟩ := hx
  rw [naturality]; exact in_arrow _ _

end In

theorem in_iff_proj : In x S ↔ app I S.proj x = 0 := by
  constructor
  · rintro ⟨a,rfl⟩
    rw [← app_comp, cokernel.condition, app_zero]
  · intro hx
    obtain ⟨r,hr⟩ := has_retraction S.arrow
    have h : S.arrow ≫ (𝟙 _ - r ≫ S.arrow) = 0 := by
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hr, Category.id_comp, sub_self]
    have : app I (𝟙 _ - r ≫ S.arrow) x = 0 := by
      rw [← cokernel.π_desc _ _ h, app_comp, hx, map_zero]
    rw [app_sub, app_id, app_comp, sub_eq_zero] at this
    exact ⟨_,this.symm⟩

theorem le_of_in (h : ∀ (I : Index) (x : X.Test I), In x S → In x T) : S ≤ T := by
  have hz : S.arrow ≫ T.proj = 0 :=
    hom_ext fun I x => by
      rw [app_comp, app_zero, ← in_iff_proj]; exact h _ _ (in_arrow _ _)
  exact Subobject.le_of_comm (Abelian.monoLift T.arrow S.arrow hz) (Abelian.monoLift_comp _ _ hz)

theorem eq_of_in (h : ∀ (I : Index) (x : X.Test I), In x S ↔ In x T) : S = T :=
  le_antisymm (le_of_in fun _ _ => (h ..).mp) (le_of_in fun _ _ => (h ..).mpr)

theorem in_mk {f : Y ⟶ X} [Mono f] :
    In x (Subobject.mk f) ↔ ∃ z, app I f z = x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨app I (Subobject.underlyingIso f).hom z, by
      rw [← app_comp, Subobject.underlyingIso_hom_comp_eq_mk]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨app I (Subobject.underlyingIso f).inv z, by
      rw [← app_comp, Subobject.underlyingIso_arrow]⟩

@[simp] theorem in_top : In x ⊤ := by
  rw [Subobject.top_eq_id, in_mk]; exact ⟨x,rfl⟩

@[simp] theorem in_bot : In x ⊥ ↔ x = 0 := by
  refine ⟨?_, fun h => h ▸ zero_in⟩
  rintro ⟨a,rfl⟩; rw [Subobject.bot_arrow, app_zero]

theorem in_image {f : Y ⟶ X} :
    In x (imageSubobject f) ↔ ∃ z, app I f z = x := by
  refine (in_mk (f := image.ι f)).trans ?_
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨y,rfl⟩ := app_surjective I (factorThruImage f) z
    exact ⟨y, by rw [← app_comp, image.fac]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨app I (factorThruImage f) z, by rw [← app_comp, image.fac]⟩

@[simp] theorem in_kernel {f : X ⟶ Y} :
    In x (kernelSubobject f) ↔ app I f x = 0 := by
  refine (in_mk (f := kernel.ι f)).trans ?_
  constructor
  · rintro ⟨z,rfl⟩; rw [← app_comp, kernel.condition, app_zero]
  · intro h
    obtain ⟨r,hr⟩ := split f
    have hz : (𝟙 _ - f ≫ r) ≫ f = 0 := by simp [Preadditive.sub_comp, hr]
    exact ⟨app I (kernel.lift _ _ hz) x, by
      rw [← app_comp, kernel.lift_ι, app_sub, app_id, app_comp, h, map_zero, sub_zero]⟩

theorem in_push {f : X ⟶ Y} {y : Y.Test I} :
    In y (S.push f) ↔ ∃ x, In x S ∧ app I f x = y := by
  rw [Subobject.push, in_image]
  constructor
  · rintro ⟨z,rfl⟩; exact ⟨_,in_arrow S z,by rw [app_comp]⟩
  · rintro ⟨_,⟨z,rfl⟩,rfl⟩; exact ⟨z,by rw [app_comp]⟩

theorem In.app (hx : In x S) (f : X ⟶ Y) : In (app I f x) (S.push f) :=
  in_push.mpr ⟨_,hx,rfl⟩

@[simp] theorem in_pull {f : X ⟶ Y} {U : Subobject Y} :
    In x (U.pull f) ↔ In (app I f x) U := by
  have pb := Subobject.isPullback f U
  rw [Subobject.pull]
  constructor
  · rintro ⟨z,rfl⟩
    rw [← app_comp, ← pb.w, app_comp]
    exact in_arrow _ _
  · intro hx
    have hz : In x (kernelSubobject (f ≫ U.proj)) := by
      rw [in_kernel, app_comp, ← in_iff_proj]
      exact hx
    obtain ⟨a,ha⟩ := (in_mk (f := kernel.ι (f ≫ U.proj))).mp hz
    have hk : (kernel.ι (f ≫ U.proj) ≫ f) ≫ U.proj = 0 := by
      rw [Category.assoc, kernel.condition]
    exact ⟨app I (pb.lift _ _ (Abelian.monoLift_comp U.arrow _ hk)) a, by
      rw [← app_comp, pb.lift_snd, ha]⟩

@[simp] theorem in_inf : In x (S ⊓ T) ↔ In x S ∧ In x T := by
  let U := (T.pull S.arrow).push S.arrow
  have h : U ≤ S ⊓ T := le_inf
    (le_of_in fun _ _ hx => by obtain ⟨_,_,rfl⟩ := in_push.mp hx; exact in_arrow _ _)
    (le_of_in fun _ _ hx => by obtain ⟨_,h,rfl⟩ := in_push.mp hx; exact in_pull.mp h)
  constructor
  · exact fun hx => ⟨hx.mono inf_le_left,hx.mono inf_le_right⟩
  · rintro ⟨⟨_,rfl⟩,ht⟩; exact ((in_pull.mpr ht).app _).mono h

theorem in_sup : In x (S ⊔ T) ↔ ∃ a b, In a S ∧ In b T ∧ a + b = x := by
  constructor
  · intro hx
    have h : S ⊔ T ≤ (T.push S.proj).pull S.proj := by
      apply sup_le
      · apply le_of_in
        intro I y hy
        rw [in_pull, in_iff_proj.mp hy]; exact zero_in
      · exact le_of_in fun _ _ ht => in_pull.mpr (ht.app _)
    obtain ⟨b,hb,e⟩ := in_push.mp (in_pull.mp (hx.mono h))
    exact ⟨x-b,b,by rw [in_iff_proj, map_sub, e, sub_self],hb,sub_add_cancel _ _⟩
  · rintro ⟨_,_,ha,hb,rfl⟩; exact (ha.mono le_sup_left).add (hb.mono le_sup_right)

theorem in_finset_sup {α : Type*} {s : Finset α} {U : α → Subobject X} :
    In x (s.sup U) ↔ ∃ y : α → X.Test I, (∀ i ∈ s, In (y i) (U i)) ∧ ∑ i ∈ s, y i = x := by
  classical
  refine ⟨?_, by
    rintro ⟨y,hy,rfl⟩; exact In.sum fun i hi => (hy i hi).mono (Finset.le_sup hi)⟩
  induction s using Finset.induction generalizing x with
  | empty =>
    rw [Finset.sup_empty, in_bot]
    rintro rfl; exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sup_insert, in_sup]
    rintro ⟨a,b,ha,hb,rfl⟩
    obtain ⟨y,hy,rfl⟩ := ih hb
    refine ⟨Function.update y i a, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]; exact hy j hj
    · rw [Finset.sum_insert hi, Function.update_self]
      exact congrArg (a + ·) (Finset.sum_congr rfl (fun j hj =>
        Function.update_of_ne (ne_of_mem_of_not_mem hj hi) ..))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.CountCat
