module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two.Track.Limit

/-!
# Assembling a tower from the depth slots

There are two limits to prove, in different subcategories.
A Breath supplies the augmentation (top term) of the tower
in either case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two

open _root_.CategoryTheory CategoryTheory Limits SharedCat Stars _root_.HomologicalComplex HomologicalComplex _root_.CochainComplex CochainComplex
open scoped ZeroObject

attribute [local instance] Abelian.hasFiniteBiproducts

variable {A C : Type*} [Category* A] [Category* C] [Abelian A] [Abelian C]
variable {G : A ⥤ C} [G.Additive] {full : Prop}

lemma cell_good {I : Type} [Preorder I] [Finite I] (c : Cell I) (X : Track (I ⥤ C))
    (h : ∀ i, (X.post ((evaluation ..).obj i)).Good G full)
    (k) : ((X.post c.cochainFunctor).term k).Good G full :=
  Track.good_parts _ (fun i : {i // c.deg i = k} => X.post ((evaluation ..).obj i.val))
    (fun n => c.parts (X.obj n) k) (c.parts X.apex k)
    (fun n i => c.cochainMap_π (X.step n) k i.val)
    (fun n i => c.cochainMap_π (X.stem n) k i.val)
    (fun i => h i.val)

open Coast

variable {ι R : Type} [Group R] {p : Aster ι R → Prop}
variable {V : Type} {S : Sample p} {F : Coast p V C}
variable [Finite V]

structure Breath (D : F.Dive S) where
  top (v : V) : FaceIx S.block ⥤ C
  insert (v : V) : top v ⟶ S.stars ⋙ (F.tide v).L
  stem (n) (v) : top v ⟶ ((D.cut n).level v).mark.diagram
  square (n) (v) : stem n v ≫ ((D.cut n).level v).mark.arrow = insert v

namespace Breath

variable (D : F.Dive S)

def roof : Breath D where
  top v := ((⊤ : F.Cut S).level v).mark.diagram
  insert v := ((⊤ : F.Cut S).level v).mark.arrow
  stem n v := ((⊤ : F.Cut S).level v).mark.inc ((D.cut n).level v).mark
    (fun _ => (F.tide v).anti _ le_top)
  square _ _ := Mark.inc_arrow ..

def center : Breath D where
  top _ := (Functor.const _).obj 0
  insert _ := 0
  stem _ _ := 0
  square _ _ := zero_comp ..

variable {D} (b : Breath D)

def slot (v : V) : Track (FaceIx S.block ⥤ C) where
  apex := b.top v
  obj n := ((D.cut n).level v).mark.diagram
  step n := ((D.cut (n+1)).level v).mark.inc ((D.cut n).level v).mark
    (fun s => (F.tide v).anti _ (D.mono (Nat.le_succ n) v s))
  stem n := b.stem n v
  comm n := by
    apply (cancel_mono ((D.cut n).level v).mark.arrow).mp
    rw [Category.assoc,Mark.inc_arrow,b.square,b.square]

def leaf (v : V) (s : FaceIx S.block) : Track C :=
  (b.slot v).post ((evaluation ..).obj s)

def manifest : Manifest V (FaceIx S.block ⥤ C) :=
  .of b.top (S.stars ⋙ F.Y) (fun v => b.insert v ≫ Functor.whiskerLeft _ (F.arrow v))

variable [LinearOrder ι]

abbrev fold (C : Type*) [Category* C] [Abelian C] (S : Sample p) :
    (FaceIx S.block ⥤ C) ⥤ CochainComplex C ℤ :=
  ((simplex S.block).offset (-1)).cochainFunctor

def apex : Manifest V (CochainComplex C ℤ) := b.manifest.post (fold C S)

def rise (n) : b.apex.Hom (D.cut n).simplexManifest where
  left v := (fold C S).map (b.stem n v)
  right := 𝟙 _
  comm v := by
    change (fold C S).map _ ≫ (fold C S).map (_ ≫ _) = _ ≫ 𝟙 _
    erw [← Functor.map_comp,← Category.assoc,b.square,Category.comp_id]
    rfl

abbrev fall (D : F.Dive S) (n) := Cut.resHom (D.mono (Nat.le_succ n))

lemma up (n) (v) :
    (b.rise (n+1)).left v ≫ (fall D n).left v = (b.rise n).left v :=
  ((b.slot v).post (fold C S)).comm n

def sum : Track (CochainComplex C ℤ) where
  apex := b.apex.sum
  obj n := (D.cut n).simplexManifest.sum
  step n := (fall D n).total
  stem n := (b.rise n).total
  comm n := b.apex.parts.ι_ext (by simp [← b.up n])

def fiber : Track (CochainComplex C ℤ) where
  apex := b.apex.fiber
  obj n := (D.cut n).complex
  step n := Cut.res (D.mono (Nat.le_succ n))
  stem n := (b.rise n).fiber
  comm n := (b.rise (n+1)).fiber_comp (fall D n) (b.rise n) (b.up n) (Category.id_comp _)

lemma term_sum (h : ∀ v s, (b.leaf v s).Good G full) (k) :
    (b.sum.term k).Good G full :=
  Track.good_parts _ (fun v => ((b.slot v).post (fold C S)).term k)
    (fun n => (D.cut n).simplexManifest.parts.map (eval _ _ k))
    (b.apex.parts.map (eval _ _ k))
    (fun n v => congrArg (fun f => f.f k) ((fall D n).total_π v))
    (fun n v => congrArg (fun f => f.f k) ((b.rise n).total_π v))
    (fun v => cell_good _ _ (h v) k)

section

def duo (U : Bool → C) : Parts U (U false ⊞ U true) where
  π
    | false => biprod.fst
    | true => biprod.snd
  ι
    | false => biprod.inl
    | true => biprod.inr
  ι_π i := by cases i <;> simp
  ι_π_ne := by rintro (_|_) (_|_) <;> simp
  sum_id := ⟨Finset.univ, by simp [add_comm]⟩

def pair (k : ℤ) : Bool → Track C
  | false => b.sum.term k
  | true => Track.const (((S.cochain (-1)).obj F.Y).X (k-1))

open mappingFiber

lemma map_snd {X X' Y Y' : CochainComplex C ℤ} {f : X ⟶ Y} {g : X' ⟶ Y'}
    {a : X ⟶ X'} {c : Y ⟶ Y'} (e : a ≫ g = f ≫ c) (k : ℤ) :
    (map f g a c e).f k ≫ (biprod.snd : X'.X k ⊞ Y'.X (k-1) ⟶ _) =
      (biprod.snd : X.X k ⊞ Y.X (k-1) ⟶ _) ≫ c.f (k-1) := by
  have z := map_f_snd f g a c e k (k-1) (by omega)
  change _ ≫ biprod.snd ≫ 𝟙 _ = (biprod.snd ≫ 𝟙 _) ≫ _ at z
  rwa [Category.comp_id,Category.comp_id] at z

lemma good (h : ∀ v s, (b.leaf v s).Good G full)
    (y : ∀ k, G.essImage (((S.cochain (-1)).obj F.Y).X k)) (k) :
    (b.fiber.term k).Good G full := by
  refine Track.good_parts _ (b.pair k)
    (fun n => duo (fun i => (b.pair k i).obj n)) (duo (fun i => (b.pair k i).apex)) ?_ ?_ ?_
  · rintro n (_|_)
    · exact map_f_fst _ _ _ _ (fall D n).square k
    · exact map_snd (fall D n).square k
  · rintro n (_|_)
    · exact map_f_fst _ _ _ _ (b.rise n).square k
    · exact map_snd (b.rise n).square k
  · rintro (_|_)
    · exact b.term_sum h k
    · exact Track.good_const G full (y (k-1))

end

lemma expect (P : C → Prop) (k) (h : ∀ X, P X → (b.fiber.coh k).Test X)
    {Y : C} (e : Y ≅ (b.fiber.coh k).apex) (r : ∀ n, Y ⟶ (D.cut n).Q k)
    (w : ∀ n, e.hom ≫ (b.fiber.coh k).stem n = r n) :
    D.Lim P k r := by
  intro X hx f hf
  obtain ⟨u,a,i⟩ := h X hx f (fun n => hf (Nat.le_succ n))
  refine ⟨u ≫ e.inv,fun n => ?_,fun v hv => ?_⟩
  · erw [Category.assoc,← w,Iso.inv_hom_id_assoc]; exact a n
  · refine (e.eq_comp_inv).mpr (i _ (fun n => ?_))
    erw [Category.assoc,w,hv]

variable (D)

lemma roof_limit (P : C → Prop) (k) (h : ∀ X, P X → ((roof D).fiber.coh k).Test X) :
    D.Lim P k (fun _ => Cut.resQ le_top k) :=
  (roof D).expect P k h (.refl _) _ (fun _ => Category.id_comp _)

open mappingFiber

lemma iso_delta {X Y : CochainComplex C ℤ} (f : X ⟶ Y) (z : IsZero X) (i j hij) :
    IsIso (δ' f i j hij) := by
  have : Mono (δ' f i j hij) := (exact₃' f i j hij).mono_iff.mpr
    (((homologyFunctor C _ i).map_isZero z).eq_of_src _ _)
  have : Epi (δ' f i j hij) := (exact₁' f i j hij).epi_iff.mpr
    (((homologyFunctor C _ j).map_isZero z).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

lemma center_limit (P : C → Prop) (k) (h : ∀ X, P X → ((center D).fiber.coh k).Test X) :
    D.Lim P k (fun n => (D.cut n).δ k) := by
  let c := center D
  have z : IsZero c.apex.sum := c.apex.parts.isZero_iff.mpr
    (fun _ => (fold C S).map_isZero ((Functor.const _).map_isZero (isZero_zero _)))
  have edge : k-1+1=k := by omega
  have := iso_delta c.apex.arrow z (k-1) k edge
  let iso := asIso (δ' c.apex.arrow (k-1) k edge)
  refine c.expect P k h iso _ (fun n => ?_)
  refine (δ'_natural _ _ _ (𝟙 _) (c.rise n).square (k-1) k (by omega)).symm.trans ?_
  rw [homologyMap_id,Category.id_comp]
  rfl

end Breath
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stable.Two
