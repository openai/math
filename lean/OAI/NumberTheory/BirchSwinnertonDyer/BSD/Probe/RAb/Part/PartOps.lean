module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Part
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Preadditive

/-!
# Operations on pointed subsets

Images, preimages, addition, and their interaction with the lattice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Probe.RAb.Part

universe u
variable {P : Probe.{u}} {X Y Z : P.RAb} {U : P.C} {ι : Sort*}

theorem mono_mem {A B : X.Part} (h : A ≤ B) {x : X U} (hx : A x) : B x := h hx

theorem mem_iSup {A : ι → X.Part} (i : ι) {x : X U} (hx : A i x) :
    (⨆ j, A j) x :=
  mono_mem (le_iSup _ i) hx

instance : Order.Frame X.Part :=
  Order.Frame.ofMinimalAxioms <| .mk (by
    intro A S V x hx
    apply of_loc
    apply ((sSup_apply' ..).mp hx.2).mono
    rintro W a (h | ⟨B,b,h⟩)
    · rw [h]; exact zero _
    · exact mem_iSup B <| mem_iSup b ⟨A.res a hx.1, h⟩)

theorem gc (f : X ⟶ Y) : GaloisConnection (image · f) (preimage · f) :=
  fun _ _ => image_le_iff_le_preimage

@[gcongr] theorem image_mono {A B : X.Part} (f : X ⟶ Y) (h : A ≤ B) :
    A.image f ≤ B.image f :=
  (gc f).monotone_l h

@[gcongr] theorem preimage_mono {A B : Y.Part} (f : X ⟶ Y) (h : A ≤ B) :
    A.preimage f ≤ B.preimage f :=
  (gc f).monotone_u h

theorem image_le_iff {A : X.Part} {B : Y.Part} {f : X ⟶ Y} :
    A.image f ≤ B ↔ ∀ ⦃U⦄ ⦃x : X U⦄, A x → B (f x) :=
  image_le_iff_le_preimage

@[simp] theorem preimage_id (A : X.Part) : A.preimage (𝟙 _) = A := rfl

theorem preimage_comp (A : Z.Part) (f : X ⟶ Y) (g : Y ⟶ Z) :
    A.preimage (f ≫ g) = (A.preimage g).preimage f := rfl

@[simp] theorem image_id (A : X.Part) : A.image (𝟙 _) = A :=
  (gc _).l_unique GaloisConnection.id (fun _ => rfl)

theorem image_comp (A : X.Part) (f : X ⟶ Y) (g : Y ⟶ Z) :
    A.image (f ≫ g) = (A.image f).image g :=
  (gc _).l_unique ((gc f).compose (gc g)) (fun _ => rfl)

@[simp] theorem image_bot (f : X ⟶ Y) : (⊥ : X.Part).image f = ⊥ :=
  (gc f).l_bot

@[simp] theorem image_zero (f : X ⟶ Y) : (0 : X.Part).image f = 0 :=
  image_bot _

theorem image_sup (A B : X.Part) (f : X ⟶ Y) :
    (A ⊔ B).image f = A.image f ⊔ B.image f :=
  (gc f).l_sup

theorem image_iSup (A : ι → X.Part) (f : X ⟶ Y) :
    (⨆ i, A i).image f = ⨆ i, (A i).image f :=
  (gc f).l_iSup

@[simp] theorem preimage_top (f : X ⟶ Y) : (⊤ : Y.Part).preimage f = ⊤ := rfl

theorem preimage_inf (A B : Y.Part) (f : X ⟶ Y) :
    (A ⊓ B).preimage f = A.preimage f ⊓ B.preimage f := rfl

theorem preimage_iInf (A : ι → Y.Part) (f : X ⟶ Y) :
    (⨅ i, A i).preimage f = ⨅ i, (A i).preimage f :=
  (gc f).u_iInf

theorem preimage_sup (A B : Y.Part) (f : X ⟶ Y) :
    (A ⊔ B).preimage f = A.preimage f ⊔ B.preimage f := by
  ext; simp [sup_apply]

theorem preimage_iSup [Nonempty ι] (A : ι → Y.Part) (f : X ⟶ Y) :
    (⨆ i, A i).preimage f = ⨆ i, (A i).preimage f := by
  ext; simp [iSup_apply]

theorem image_inf_preimage (A : X.Part) (B : Y.Part) (f : X ⟶ Y) :
    (A ⊓ B.preimage f).image f = A.image f ⊓ B := by
  apply le_antisymm
  · exact image_le_iff.mpr fun _ _ h => ⟨mem_image _ h.1,h.2⟩
  · intro U y hy
    rw [image_apply]
    apply ((image_apply ..).mp hy.1).mono
    rintro V a ⟨x,hx,e⟩
    exact ⟨x,⟨hx,show B (f x) from e.symm ▸ B.res a hy.2⟩,e⟩

theorem image_preimage (B : Y.Part) (f : X ⟶ Y) :
    (B.preimage f).image f = (⊤ : X.Part).image f ⊓ B := by
  simpa using image_inf_preimage ⊤ B f

@[gcongr] theorem neg_mono {A B : X.Part} (h : A ≤ B) : -A ≤ -B :=
  fun _ _ hx => h hx

def negOrderIso : X.Part ≃o X.Part where
  toFun := (-·)
  invFun := (-·)
  left_inv := neg_neg
  right_inv := neg_neg
  map_rel_iff' := ⟨fun h => by simpa using neg_mono h, neg_mono⟩

theorem mem_neg {A : X.Part} {x : X U} (hx : A x) : (-A) (-x) := by simpa

@[simp] theorem neg_bot : -(⊥ : X.Part) = ⊥ := negOrderIso.map_bot
@[simp] theorem neg_top : -(⊤ : X.Part) = ⊤ := rfl

theorem neg_iSup (A : ι → X.Part) : -(⨆ i, A i) = ⨆ i, -A i := negOrderIso.map_iSup _
theorem neg_iInf (A : ι → X.Part) : -(⨅ i, A i) = ⨅ i, -A i := negOrderIso.map_iInf _

theorem preimage_neg (B : Y.Part) (f : X ⟶ Y) :
    (-B).preimage f = -B.preimage f := by ext; simp

theorem image_neg (A : X.Part) (f : X ⟶ Y) :
    (-A).image f = -A.image f := by
  have h (A : X.Part) : (-A).image f ≤ -A.image f := by
    rw [image_le_iff]
    intro U x hx
    rw [neg_apply, ←f.app_neg]
    exact mem_image f hx
  exact le_antisymm (h A) (by simpa using neg_mono (h (-A)))

@[simp] theorem image_neg_hom (A : X.Part) (f : X ⟶ Y) :
    A.image (-f) = -A.image f := by
  ext; simp [image_apply, neg_eq_iff_eq_neg]

@[simp] theorem preimage_neg_hom (A : Y.Part) (f : X ⟶ Y) :
    A.preimage (-f) = -A.preimage f := by ext; simp

theorem le_add_l (A B : X.Part) : A ≤ A + B := by
  simpa using add_le_add (le_refl A) (show 0 ≤ B from bot_le)

theorem le_add_r (A B : X.Part) : B ≤ A + B := by
  rw [add_comm]; exact le_add_l ..

@[simp] theorem add_top (A : X.Part) : A + ⊤ = ⊤ := top_unique (le_add_r ..)
@[simp] theorem top_add (A : X.Part) : ⊤ + A = ⊤ := top_unique (le_add_l ..)

@[simp] theorem add_bot (A : X.Part) : A + ⊥ = A := add_zero A
@[simp] theorem bot_add (A : X.Part) : ⊥ + A = A := zero_add A

@[simp] theorem add_eq_zero {A B : X.Part} : A + B = 0 ↔ A = 0 ∧ B = 0 :=
  ⟨fun h => ⟨bot_unique ((le_add_l A B).trans h.le),bot_unique ((le_add_r A B).trans h.le)⟩,
    by rintro ⟨rfl,rfl⟩; simp⟩

theorem image_add (A B : X.Part) (f : X ⟶ Y) :
    (A+B).image f = A.image f + B.image f := by
  apply le_antisymm
  · rw [image_le_iff_le_preimage, add_le_iff]
    intro U x y hx hy
    rw [preimage_apply, f.app_add]
    exact mem_add (mem_image f hx) (mem_image f hy)
  · rw [add_le_iff]
    intro U x y hx hy
    rw [image_apply] at hx hy ⊢
    apply (hx.and hy).mono
    rintro V a ⟨⟨u,hu,eu⟩,⟨v,hv,ev⟩⟩
    exact ⟨_,mem_add hu hv, by simp [eu,ev]⟩

instance : SubtractionCommMonoid X.Part where
  zsmul := zsmulRec
  neg_add_rev A B := by
    simpa [add_comm] using image_add A B (-(𝟙 X))
  neg_eq_of_add A B h := by
    obtain ⟨rfl,rfl⟩ := add_eq_zero.mp h
    exact neg_bot

@[simp] theorem nonneg (A : X.Part) : 0 ≤ A := bot_le

theorem sub_le_iff {A B C : X.Part} :
    A - B ≤ C ↔ ∀ ⦃U⦄ ⦃x y : X U⦄, A x → B y → C (x - y) := by
  refine ⟨fun h _ _ _ a b => h (mem_sub a b), fun h => ?_⟩
  rw [sub_eq_add_neg, add_le_iff]
  intro U x y a b
  simpa using h a (neg_apply B y |>.mp b)

@[gcongr] theorem sub_mono {A B A' B' : X.Part} (ha : A ≤ A') (hb : B ≤ B') :
    A - B ≤ A' - B' :=
  add_le_add ha (neg_mono hb)

theorem image_sub (A B : X.Part) (f : X ⟶ Y) :
    (A-B).image f = A.image f - B.image f := by
  simp only [sub_eq_add_neg, image_add, image_neg]

theorem add_iSup [Nonempty ι] (A : X.Part) (B : ι → X.Part) :
    A + (⨆ i, B i) = ⨆ i, A + B i := by
  apply le_antisymm
  · rw [add_le_iff]
    intro U x y a b
    apply of_loc
    apply ((iSup_apply ..).mp b).mono
    rintro V f ⟨i,h⟩
    rw [X.res_add]
    exact mem_iSup i (mem_add (A.res f a) h)
  · exact iSup_le fun i => add_le_add le_rfl (le_iSup _ i)

theorem iSup_add [Nonempty ι] (A : ι → X.Part) (B : X.Part) :
    (⨆ i, A i) + B = ⨆ i, A i + B := by
  simpa only [add_comm B] using add_iSup B A

theorem sub_iSup [Nonempty ι] (A : X.Part) (B : ι → X.Part) :
    A - (⨆ i, B i) = ⨆ i, A - B i := by
  simp only [sub_eq_add_neg, neg_iSup, add_iSup]

theorem iSup_sub [Nonempty ι] (A : ι → X.Part) (B : X.Part) :
    (⨆ i, A i) - B = ⨆ i, A i - B := by
  simp only [sub_eq_add_neg, iSup_add]

theorem add_sup (A B C : X.Part) : A + (B ⊔ C) = (A+B) ⊔ (A+C) := by
  simpa [iSup_bool_eq] using add_iSup A (fun b : Bool => bif b then B else C)

theorem sup_add (A B C : X.Part) : (A ⊔ B) + C = (A+C) ⊔ (B+C) := by
  simpa only [add_comm C] using add_sup C A B

theorem add_preimage_le (A B : Y.Part) (f : X ⟶ Y) :
    A.preimage f + B.preimage f ≤ (A+B).preimage f := by
  rw [add_le_iff]
  intro U x y a b
  rw [preimage_apply, f.app_add]
  exact mem_add a b

theorem preimage_image_add (A : X.Part) (B : Y.Part) (f : X ⟶ Y) :
    (A.image f + B).preimage f = A + B.preimage f := by
  apply le_antisymm
  · intro U z h
    rw [preimage_apply, add_apply] at h
    rw [add_apply]
    apply h.bind
    rintro V a ⟨x,y,hx,hy,e⟩
    apply ((image_apply ..).mp hx).mono
    rintro W b ⟨u,hu,eu⟩
    refine ⟨u,_ - u,hu,?_,add_sub_cancel ..⟩
    rw [preimage_apply, f.app_sub, eu, ←f.natural, Y.res_comp, ←e, Y.res_add, add_sub_cancel_left]
    exact B.res b hy
  · rw [add_le_iff]
    intro U x y hx hy
    rw [preimage_apply, f.app_add]
    exact mem_add (mem_image f hx) hy

theorem preimage_image (A : X.Part) (f : X ⟶ Y) :
    (A.image f).preimage f = A + (0 : Y.Part).preimage f := by
  simpa using preimage_image_add A 0 f

def imageAdd (f : X ⟶ Y) : X.Part →+ Y.Part where
  toFun A := A.image f
  map_zero' := image_zero f
  map_add' _ _ := image_add ..

theorem image_nsmul (A : X.Part) (f : X ⟶ Y) (n : ℕ) :
    (n • A).image f = n • (A.image f) :=
  map_nsmul (imageAdd f) n A

theorem mem_nsmul {A : X.Part} {x : X U} (n : ℕ) (a : A x) : (n • A) (n • x) := by
  induction n with
  | zero => simp
  | succ n ih => simpa [succ_nsmul] using mem_add ih a

theorem image_sum {ι : Type*} (s : Finset ι) (A : ι → X.Part) (f : X ⟶ Y) :
    (∑ i ∈ s, A i).image f = ∑ i ∈ s, (A i).image f :=
  map_sum (imageAdd f) A s

theorem mem_sum {ι : Type*} {s : Finset ι} {A : ι → X.Part} {x : ι → X U}
    (h : ∀ i ∈ s, A i (x i)) :
    (∑ i ∈ s, A i) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact mem_add (h _ (by simp)) (ih fun j hj => h _ (by simp [hj]))

end BSD.Probe.RAb.Part

end OAI.NumberTheory.BirchSwinnertonDyer
