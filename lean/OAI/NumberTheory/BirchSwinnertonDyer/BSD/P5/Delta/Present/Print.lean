module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Present
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.OpenPort.Pull

/-!
# Read a map on formal faces through an embedding

Our faces may use limits after embedding into a pro-category.
Recurrence projection identifies their cohomology with the recorded
pair result after embedding. Thus maps such as closure can really be
read on cohomology of pairs in the smaller category, with SES and
compatibilities descending.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Present
open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex P4 Rope P3.Paired

variable {P : Config} {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Preadditive C] [Abelian D] [Abelian E]
  (F : C ⥤ D) [F.Additive] (K : D ⥤ E) [K.Additive]
  [PreservesFiniteLimits K] [PreservesFiniteColimits K]

abbrev shift (A : Pair C ℤ) (n : ℤ) :
    K.obj ((A.map F).complex.homology n) ≅ (A.map (F ⋙ K)).complex.homology n :=
  (OpenPort.cohoThrough K F n).app A

variable {X Y : Sys P C} {A B : Pair C ℤ}

lemma shift_natural (f : A ⟶ B) (n) :
    K.map (act F f n) ≫ (shift F K B n).hom =
      (shift F K A n).hom ≫ act (F ⋙ K) f n :=
  (OpenPort.cohoThrough K F n).hom.naturality f

variable [HasLimitsOfSize.{0,0} E] [K.Full]
  (x : Present X A) (y : Present Y B)

def transition (f : X ⟶ Y) (n) :
    (A.map F).complex.homology n ⟶ (B.map F).complex.homology n :=
  K.preimage ((shift F K A n).hom ≫ x.recMap y (F ⋙ K) f n ≫ (shift F K B n).inv)

@[reassoc]
lemma transition_map (f : X ⟶ Y) (n) :
    K.map (x.transition F K y f n) ≫ (shift F K B n).hom =
      (shift F K A n).hom ≫ x.recMap y (F ⋙ K) f n := by
  unfold transition
  rw [Functor.map_preimage, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [K.Full] in
abbrev receipt (n) :
    (x.map (F ⋙ K)).face.complex.homology n ≅ K.obj ((A.map F).complex.homology n) :=
  (x.map (F ⋙ K)).iso n ≪≫ (shift F K A n).symm

lemma crossing (f : X ⟶ Y) (n) :
    (x.receipt F K n).hom ≫ K.map (x.transition F K y f n) =
      homologyMap ((x.map (F ⋙ K)).cubeMap (y.map (F ⋙ K)) (f.map (F ⋙ K))) n ≫
        (y.receipt F K n).hom := by
  rw [← cancel_mono (shift F K B n).hom,Category.assoc,transition_map]
  simp only [receipt,Iso.trans_hom,Iso.symm_hom,Category.assoc,
    Iso.inv_hom_id_assoc,Iso.inv_hom_id,Category.comp_id]
  exact across _ _ _ _

variable [K.Faithful]

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

lemma transition_ses {ι : Type} [Fintype ι] {Xs : ι → Sys P C} {As : ι → Pair C ℤ}
    (xs : ∀ i, Present (Xs i) (As i))
    {f : ∀ i, Xs i ⟶ X} {g : X ⟶ Y}
    (h : ∀ a, FamilySplit (fun i => (f i).app a) (g.app a))
    (localZero : ∀ i j, j ≠ 2 → IsZero (((As i).map F).complex.homology j))
    (closedZero : IsZero ((B.map F).complex.homology 1)) (n) :
    IsSES (biproduct.desc (fun i => (xs i).transition F K x (f i) n))
      (x.transition F K y g n) := by
  rw [← isSES_map_iff K,ses_map_iff K]
  refine rebaseSes
    (recorded_ses (x.map (F ⋙ K)) (y.map (F ⋙ K)) (fun i => (xs i).map (F ⋙ K))
      (f := fun i => (f i).map (F ⋙ K)) (g := g.map (F ⋙ K))
      (fun a => (h a).map (F ⋙ K)) ?_ ?_ n)
    (fun i => (shift F K (As i) n).symm)
    (shift F K A n).symm (shift F K B n).symm ?_ ?_
  · exact fun i j hj => (K.map_isZero (localZero i j hj)).of_iso (shift F K _ _).symm
  · exact (K.map_isZero closedZero).of_iso (shift F K _ _).symm
  · intro i
    rw [Iso.symm_hom, Iso.inv_comp_eq,Iso.symm_hom,← Category.assoc,Iso.eq_comp_inv]
    exact transition_map ..
  · rw [Iso.symm_hom, Iso.inv_comp_eq,Iso.symm_hom,← Category.assoc,Iso.eq_comp_inv]
    exact transition_map ..

variable {X' Y' : Sys P C} {A' B' : Pair C ℤ}
variable {x y} {x' : Present X' A'} {y' : Present Y' B'}

private lemma squareDown {a : A ⟶ A'} {b : B ⟶ B'} {f f'} {n}
    (h : act (F ⋙ K) a n ≫ x'.recMap y' (F ⋙ K) f' n =
      x.recMap y (F ⋙ K) f n ≫ act (F ⋙ K) b n) :
    act F a n ≫ x'.transition F K y' f' n =
      x.transition F K y f n ≫ act F b n := by
  apply K.map_injective
  rw [K.map_comp,K.map_comp,← cancel_mono (shift F K B' n).hom,
    Category.assoc,transition_map,← Category.assoc,shift_natural,
    Category.assoc,h,Category.assoc,shift_natural,transition_map_assoc]

variable (x y) in
lemma transition_center (f : X ⟶ Y) (z : 𝟭 C ⟶ 𝟭 C) {a : A ⟶ A} {b : B ⟶ B}
    (ha : ∀ i, a.f i = z.app _) (hb : ∀ i, b.f i = z.app _) (n) :
    act F a n ≫ x.transition F K y f n = x.transition F K y f n ≫ act F b n :=
  squareDown F K (x.recMap_center y _ f z ha hb n)

lemma transition_scale {a b f f' j k}
    (p : x.Pairing x' j a) (q : y.Pairing y' k b)
    (w : j ≫ f' = f ≫ k)
    {R : Type*} [Semiring R] [Linear R C] (z : R) (n) :
    act F (z • a) n ≫ x'.transition F K y' f' n =
    x.transition F K y f n ≫ act F (z • b) n :=
  squareDown F K (recMap_scale _ p q w z n)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Delta.Present
