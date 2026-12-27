module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceCochain
public import Mathlib.Data.Finset.Sort

/-!
# Reading into face cochains

Given a nonnegative cochain complex, and compatible maps from each degree
to each face for every tuple of vertices in the face (and alternating
deletion formula), the map to face cochains. This uses tuples ordered by
*decreasing* vertex to match our sign convention.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat

open CategoryTheory Limits

variable {ι : Type*} {C : Type*} [Category* C] [Preadditive C]

structure FaceRead (A : CochainComplex C ℤ) (X : Finset ι ⥤ C) where
  neg {i : ℤ} : i < 0 → IsZero (A.X i)
  read (s : Finset ι) {n : ℕ} (u : Fin (n+1) → ι) (hu : ∀ j, u j ∈ s) :
    A.X n ⟶ X.obj s
  res {s t : Finset ι} (h : s ⊆ t) {n : ℕ} (u : Fin (n+1) → ι) (hu : ∀ j, u j ∈ s) :
    read s u hu ≫ X.map (homOfLE h) = read t u (fun j => h (hu j))
  d (s : Finset ι) {n : ℕ} (u : Fin (n+2) → ι) (hu : ∀ j, u j ∈ s) :
    A.d n ↑(n+1) ≫ read s u hu =
      ∑ k : Fin (n+2), ((-1 : ℤ) ^ k.val) • read s (u ∘ k.succAbove) (fun _ => hu _)

namespace FaceRead
variable [LinearOrder ι]

/-- The decreasing list of vertices. -/
def vertices (s : Finset ι) {n : ℕ} (h : s.card = n) : Fin n → ι :=
  Finset.orderEmbOfFin (α := ιᵒᵈ) s h

section vertices

variable (s : Finset ι) {n : ℕ} (h : s.card = n)

lemma mem (k : Fin n) : vertices s h k ∈ s :=
  Finset.orderEmbOfFin_mem (α := ιᵒᵈ) s h k

lemma exists_eq {x} (hx : x ∈ s) : ∃ k, vertices s h k = x := by
  obtain ⟨k, hk⟩ := (Finset.orderIsoOfFin (α := ιᵒᵈ) s h).surjective ⟨x, hx⟩
  exact ⟨k, congrArg Subtype.val hk⟩

lemma anti : StrictAnti (vertices s h) :=
  (Finset.orderEmbOfFin (α := ιᵒᵈ) s h).strictMono

lemma vertices_unique {f : Fin n → ι} (hfs : ∀ x, f x ∈ s) (hf : StrictAnti f) :
    vertices s h = f :=
  (Finset.orderEmbOfFin_unique (α := ιᵒᵈ) h hfs hf).symm

lemma injective : Function.Injective (vertices s h) := (anti s h).injective

lemma sign_erase (k : Fin n) :
    Cube.sign (vertices s h k) (s.erase (vertices s h k)) = (-1) ^ k.val := by
  unfold Cube.sign
  congr 1
  symm
  refine (show k.val = (Finset.univ : Finset (Fin k.val)).card by simp).trans ?_
  apply Finset.card_bij (fun i _ => vertices s h (i.castLE k.isLt.le))
  · intro i _
    have hi := anti s h (show i.castLE k.isLt.le < k from i.isLt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hi.ne', mem ..⟩, hi⟩
  · exact fun _ _ _ _ he => Fin.castLE_injective _ (injective s h he)
  · intro x hx
    obtain ⟨hx, hx'⟩ := Finset.mem_filter.mp hx
    obtain ⟨i, rfl⟩ := exists_eq s h (Finset.mem_erase.mp hx).2
    have hi : i < k := lt_of_not_ge fun hi => hx'.not_ge ((anti s h).antitone hi)
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩

lemma vertex_singleton (i : ι) (k : Fin 1) :
    vertices {i} (Finset.card_singleton _) k = i :=
  Finset.mem_singleton.mp (mem ..)

end vertices

section drop

variable {J : Finset ι} (s : Faces J) {n : ℕ} (h : s.val.card = n+2) (k : Fin (n+2))

lemma card_erase : (s.val.erase (vertices s.val h k)).card = n+1 := by
  rw [Finset.card_erase_of_mem (mem ..), h]
  rfl

def drop : Faces J :=
  ⟨s.val.erase (vertices s.val h k), (Finset.erase_subset _ _).trans s.property.1,
    Finset.card_pos.mp (by rw [card_erase]; omega)⟩

lemma card_drop : (drop s h k).val.card = n+1 := card_erase ..

lemma drop_le : drop s h k ≤ s := Finset.erase_subset _ _

lemma vertices_drop :
    vertices (drop s h k).val (card_drop ..) = vertices s.val h ∘ k.succAbove :=
  vertices_unique _ _ (fun i => Finset.mem_erase.mpr
    ⟨(injective s.val h).ne (k.succAbove_ne i), mem ..⟩)
    ((anti s.val h).comp_strictMono (Fin.strictMono_succAbove k))

lemma inc_drop :
    (simplex J).inc (drop s h k) s = (-1) ^ k.val := by
  have h1 := Cube.inc_insert (s.val.erase (vertices s.val h k)) (vertices s.val h k)
    (Finset.notMem_erase _ _)
  rw [Finset.insert_erase (mem ..), sign_erase] at h1
  exact h1

lemma drop_injective : Function.Injective (drop s h) := by
  intro i j e
  by_contra hi
  have : vertices s.val h i ∈ (drop s h j).val :=
    Finset.mem_erase.mpr ⟨(injective ..).ne hi, mem ..⟩
  rw [← e] at this
  exact Finset.notMem_erase _ _ this

lemma is_drop (t : Faces J) (ht : (simplex J).inc t s ≠ 0) :
    ∃ j, t = drop s h j := by
  change Cube.inc t.val s.val ≠ 0 at ht
  obtain ⟨x,hx,e⟩ := Cube.inc_ne_zero.mp ht
  obtain ⟨j,rfl⟩ := exists_eq s.val h (show x ∈ s.val by rw [← e]; exact Finset.mem_insert_self _ _)
  have g := Finset.erase_insert hx
  rw [e] at g
  exact ⟨j, Subtype.ext g.symm⟩

lemma δ (X : Faces J ⥤ C) {T : C} (f : ∀ t, T ⟶ X.obj t) :
    (simplex J).δ X f s =
      ∑ k : Fin (n+2), ((-1 : ℤ) ^ k.val) •
        (f (drop s h k) ≫ X.map (homOfLE (drop_le ..))) := by
  symm
  refine Finset.sum_bij (fun k _ => drop s h k) ?_
    (fun _ _ _ _ e => drop_injective s h e) ?_ ?_
  · intro k _
    rw [Cell.mem_faces, inc_drop]
    exact pow_ne_zero _ (by decide)
  · intro t ht
    obtain ⟨k,rfl⟩ := is_drop s h t ((simplex J).mem_faces.mp ht)
    exact ⟨k, Finset.mem_univ _, rfl⟩
  · intro k _
    rw [Cell.edge_of_le _ _ (drop_le ..), inc_drop, Preadditive.comp_zsmul]

end drop

variable [HasFiniteBiproducts C]

lemma d_π {J : Finset ι} (s : Faces J) {n : ℕ} (h : s.val.card = n+2)
    (X : Finset ι ⥤ C) (d i : ℤ) :
    ((faceCochain d J).obj X).d i (i+1) ≫ faceCochain.π d J X (i+1) s =
      ∑ k : Fin (n+2), ((-1 : ℤ) ^ k.val) •
        (faceCochain.π d J X i (drop s h k) ≫ X.map (homOfLE (drop_le ..))) :=
  (faceCochain.d_π ..).trans (δ s h _ _)

variable {A : CochainComplex C ℤ} {X : Finset ι ⥤ C} (r : FaceRead A X) (J : Finset ι)

def row : (i : ℤ) → (A.X i ⟶ ((faceCochain (-1) J).obj X).X i)
  | .ofNat n => faceCochain.lift _ _ _ (n : ℤ) fun s h =>
      r.read s.val (vertices s.val (show s.val.card = n+1 by omega)) (fun _ => mem ..)
  | .negSucc _ => 0

@[reassoc] lemma row_π (s : Faces J) {n : ℕ} (h : s.val.card = n+1) :
    r.row J n ≫ faceCochain.π (-1) J X n s =
      r.read s.val (vertices s.val h) (fun _ => mem ..) := by
  change r.row J (.ofNat n) ≫ _ = _
  rw [row, faceCochain.lift_π _ _ _ _ _ _ (by omega)]

lemma row_comm (n : ℕ) :
    r.row J n ≫ ((faceCochain (-1) J).obj X).d n ↑(n+1) =
      A.d n ↑(n+1) ≫ r.row J ↑(n+1) := by
  refine faceCochain.π_ext _ _ _ fun s hs => ?_
  have h : s.val.card = n+2 := by omega
  rw [Category.assoc, Category.assoc, row_π _ _ _ h]
  erw [d_π s h X (-1) (n : ℤ)]
  rw [Preadditive.comp_sum, r.d]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Preadditive.comp_zsmul, row_π_assoc _ _ _ (card_drop s h k), r.res]
  congr 2
  exact vertices_drop ..

/-- Evaluate on descending tuples of vertices. -/
def eval : A ⟶ (faceCochain (-1) J).obj X :=
  CochainComplex.ofHom (r.row J) (fun
    | .ofNat n => r.row_comm _ n
    | .negSucc n => (r.neg (Int.negSucc_lt_zero n)).eq_of_src _ _)

@[reassoc]
lemma eval_π (s : Faces J) {n : ℕ} (h : s.val.card = n+1) :
    (r.eval J).f n ≫ faceCochain.π (-1) J X n s =
      r.read s.val (vertices s.val h) (fun _ => mem ..) :=
  r.row_π _ _ h

@[reassoc]
lemma eval_res {J K} (h : K ⊆ J) :
    r.eval J ≫ (faceRes (-1) h).app X = r.eval K := by
  ext i
  obtain ⟨n, rfl⟩ | hi : (∃ n : ℕ, i = n) ∨ i < 0 :=
    (le_or_gt 0 i).imp (fun hi => ⟨i.toNat, (Int.toNat_of_nonneg hi).symm⟩) id
  · rw [HomologicalComplex.comp_f]
    refine faceCochain.π_ext _ _ _ fun s hs => ?_
    have ht : s.val.card = n+1 := by omega
    rw [Category.assoc, faceCochain.faceRes_π]
    exact (r.eval_π J (simplexFaceMap h s) ht).trans (r.eval_π K s ht).symm
  · exact (r.neg hi).eq_of_src ..

@[reassoc]
lemma eval_natural {B : CochainComplex C ℤ} {Y : Finset ι ⥤ C}
    (r' : FaceRead B Y) (f : A ⟶ B) (g : X ⟶ Y)
    (h : ∀ s {n : ℕ} u hu, r.read s u hu ≫ g.app s = f.f n ≫ r'.read s u hu) :
    r.eval J ≫ (faceCochain (-1) J).map g = f ≫ r'.eval J := by
  ext i
  obtain ⟨n, rfl⟩ | hi : (∃ n : ℕ, i = n) ∨ i < 0 :=
    (le_or_gt 0 i).imp (fun hi => ⟨i.toNat, (Int.toNat_of_nonneg hi).symm⟩) id
  · rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
    refine faceCochain.π_ext _ _ _ fun s hs => ?_
    have ht : s.val.card = n+1 := by omega
    rw [Category.assoc, Category.assoc, faceCochain.map_π, r.eval_π_assoc _ _ ht,
      r'.eval_π _ _ ht, h]
  · exact (r.neg hi).eq_of_src ..

end FaceRead

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat
