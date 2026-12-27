module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars.Sample
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CellParts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FaceRead
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FM.Homology
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Parts.Parts

/-!
# Low cochains

Oriented edges, vertex decomposition, signs for d in low degrees.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars

open _root_.CategoryTheory CategoryTheory Limits SharedCat FM

variable {ι G : Type} [Group G]
variable {p q : Aster ι G → Prop} {C : Type*} [Category* C]
variable {X : Subtype p ⥤ C} (F : FaceLimit X)

lemma single_le {A : Aster ι G} {i : ι} (h : i ∈ A.face) :
    Aster.single i ≤ A := by
  refine ⟨Finset.singleton_subset_iff.mpr h, fun _ hx => ⟨?_,?_⟩⟩
  · simpa [Aster.single] using hx.1 i h
  · simp [Aster.single,Aster.Leaf]

namespace FaceLimit

/-- A vertex star itself computes the face. -/
theorem proj_single (i : ι) (hi : p (.single i)) :
    IsIso (F.proj ⟨_,hi⟩ (le_refl ({i} : Finset ι))) := by
  let A : Subtype p := ⟨.single i,hi⟩
  let f (B : Subtype p) (h : B.val.face = {i}) : A ⟶ B :=
    homOfLE (single_le (by simp [h]))
  obtain ⟨l,hl⟩ := F.liftExists (fun B h => X.map (f B h)) (by
    intros; rw [← X.map_comp]; rfl)
  refine .mk ⟨l, F.hom_ext (fun B h => ?_),?_⟩
  · rw [Category.assoc,hl B h,proj_map,Category.id_comp]
  · exact (hl A rfl).trans (X.map_id _)

section
variable [LinearOrder ι] [Preadditive C] [HasFiniteBiproducts C] {J : Finset ι}

abbrev low (J : Finset ι) := (faceCochain (-1) J).obj F.diagram

def leg (i : ℤ) (s : Faces J) (A : Subtype p) (h : s.val ⊆ A.val.face) :
    (F.low J).X i ⟶ X.obj A :=
  faceCochain.π (-1) J F.diagram i s ≫ F.proj A h

@[reassoc] lemma leg_map (i : ℤ) (s : Faces J) {A B : Subtype p}
    (f : A ⟶ B) (h : s.val ⊆ A.val.face) :
    F.leg i s A h ≫ X.map f = F.leg i s B (h.trans f.le.1) := by
  rw [leg,leg,Category.assoc,F.proj_map]

lemma leg_congr (i : ℤ) {s t : Faces J} (e : s.val = t.val) (A hs ht) :
    F.leg i s A hs = F.leg i t A ht := by cases Subtype.ext e; rfl

open FaceRead in
lemma d_leg (i : ℤ) (s : Faces J) {n : ℕ} (h : s.val.card = n+2)
    (A : Subtype p) (ha : s.val ⊆ A.val.face) :
    (F.low J).d i (i+1) ≫ F.leg (i+1) s A ha =
      ∑ k : Fin (n+2), ((-1 : ℤ) ^ k.val) •
        F.leg i (drop s h k) A (Finset.Subset.trans (drop_le s h k) ha) := by
  unfold leg low
  rw [← Category.assoc, d_π s h,Preadditive.sum_comp]
  simp


/-! ## Vertices -/

abbrev tip (i : J) : Faces J :=
  ⟨{i.val}, by simp⟩

def vert (A : Subtype p) (i : J) (h : i.val ∈ A.val.face) :
    (F.low J).X 0 ⟶ X.obj A :=
  F.leg 0 (tip i) A (Finset.singleton_subset_iff.mpr h)

@[reassoc] lemma vert_map {A B : Subtype p} (f : A ⟶ B)
    (i : J) (h : i.val ∈ A.val.face) :
    F.vert A i h ≫ X.map f = F.vert B i (f.le.1 h) :=
  leg_map ..

def singleVert (i : J) (hi : p (.single i.val)) :
    (F.low J).X 0 ⟶ X.obj ⟨_,hi⟩ :=
  F.vert _ i (Finset.mem_singleton_self _)

lemma vert_eq (A : Subtype p) (i : J) (h : i.val ∈ A.val.face) (hi) :
    F.vert A i h = F.singleVert i hi ≫ X.map (homOfLE (single_le h)) :=
  (vert_map ..).symm

def tipEquiv (J : Finset ι) :
    J ≃ {s : Faces J // ((simplex J).offset (-1)).deg s = 0} :=
  Equiv.ofBijective (fun i => ⟨tip i, by
    change (({i.val} : Finset ι).card : ℤ) + -1 = 0
    simp⟩) <| by
  constructor
  · intro i j h
    replace h : ({i.val} : Finset ι) = {j.val} := congrArg (fun s => s.val.val) h
    exact Subtype.ext (by simpa using h)
  · rintro ⟨⟨s,hs⟩,e⟩
    change (s.card : ℤ) + -1 = 0 at e
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    exact ⟨⟨i,hs.1 (by simp)⟩, rfl⟩

def vertParts (J : Finset ι) (h : ∀ i : J, p (.single i.val)) :
    Parts (fun i => X.obj ⟨_,h i⟩) ((F.low J).X 0) :=
  have u := F.proj_single
  ((((simplex J).offset (-1)).parts (faceIncl J ⋙ F.diagram) 0).reindex (tipEquiv J)).replaceBy
    (fun i => @asIso _ _ _ _ _ (u _ (h i)))

lemma vertParts_π (h : ∀ i : J, p (.single i.val)) (i : J) :
    (F.vertParts J h).π i = F.singleVert i (h i) := rfl

/-! ## Oriented edges -/

abbrev pair (i j : J) : Faces J := ⟨{i.val,j.val}, by simp [Finset.insert_subset_iff]⟩

def side (A : Subtype p) (i j : J) (hi : i.val ∈ A.val.face) (hj : j.val ∈ A.val.face) :
    (F.low J).X 1 ⟶ X.obj A :=
  if j < i then F.leg 1 (pair i j) A (by simp [Finset.insert_subset_iff,hi,hj])
  else if i < j then - F.leg 1 (pair j i) A (by simp [Finset.insert_subset_iff,hi,hj])
  else 0

@[simp] lemma side_self (A) (i : J) (hi) : F.side A i i hi hi = 0 := by simp [side]

lemma side_of_gt (A) {i j : J} (h : j < i) (hi hj) :
    F.side A i j hi hj = F.leg 1 (pair i j) A (by simp [Finset.insert_subset_iff,hi,hj]) := by
  simp [side,h]

lemma side_swap (A) (i j : J) (hi hj) :
    F.side A i j hi hj = -F.side A j i hj hi := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [side,h,h.not_gt]
  · simp
  · simp [side,h,h.not_gt]

@[reassoc] lemma side_map {A B : Subtype p} (f : A ⟶ B)
    (i j : J) (hi hj) :
    F.side A i j hi hj ≫ X.map f = F.side B i j (f.le.1 hi) (f.le.1 hj) := by
  unfold side
  split_ifs <;> simp [leg_map]

/-! ## Signs -/

open FaceRead

lemma pair_card {i j : J} (h : j < i) : (pair i j).val.card = 2 := by
  simp [show i.val ≠ j.val from ne_of_gt h]

lemma vertices_pair {i j : J} (h : j < i) :
    vertices _ (pair_card h) = ![i.val,j.val] := by
  refine vertices_unique _ _ ?_ ?_
  · intro k; fin_cases k <;> simp
  · intro k l e
    fin_cases k <;> fin_cases l <;> simp_all

private lemma d_side_gt (A) {i j : J} (h : j < i) (hi hj) :
    (F.low J).d 0 1 ≫ F.side A i j hi hj =
      F.vert A j hj - F.vert A i hi := by
  rw [side_of_gt _ _ h]
  have hne : i.val ≠ j.val := ne_of_gt h
  have d0 : drop _ (pair_card h) 0 = tip j := by
    apply Subtype.ext
    simp [drop,vertices_pair h,hne]
  have d1 : drop _ (pair_card h) 1 = tip i := by
    apply Subtype.ext
    simp [drop,vertices_pair h,Finset.erase_insert_of_ne hne]
  erw [F.d_leg 0 _ (pair_card h)]
  simp [Fin.sum_univ_two,d0,d1,vert,sub_eq_add_neg]

lemma d_side (A) (i j : J) (hi hj) :
    (F.low J).d 0 1 ≫ F.side A i j hi hj =
      F.vert A j hj - F.vert A i hi := by
  rcases lt_trichotomy i j with h|rfl|h
  · rw [side_swap,Preadditive.comp_neg,d_side_gt _ _ h,neg_sub]
  · simp
  · exact d_side_gt _ _ h ..

abbrev triple (i j k : J) : Faces J :=
  ⟨{i.val,j.val,k.val}, by simp [Finset.insert_subset_iff]⟩

lemma d_triple (A) {i j k : J} (h : j < i) (h' : k < j) (hi hj hk) :
    (F.low J).d 1 2 ≫ F.leg 2 (triple i j k) A
        (by simp [Finset.insert_subset_iff,hi,hj,hk]) =
      F.side A j k hj hk - F.side A i k hi hk + F.side A i j hi hj := by
  have a : i.val ≠ j.val := ne_of_gt h
  have b : j.val ≠ k.val := ne_of_gt h'
  have c : i.val ≠ k.val := ne_of_gt (h'.trans h)
  have e : (triple i j k).val.card = 3 := by simp [a,b,c]
  have v : vertices _ e = ![i.val,j.val,k.val] := by
    refine vertices_unique _ _ ?_ ?_
    · intro l; fin_cases l <;> simp
    · intro x y lt
      fin_cases x <;> fin_cases y <;> try contradiction
      · exact h
      · exact h'.trans h
      · exact h'
  have d0 : drop _ e 0 = pair j k := by
    apply Subtype.ext; simp [drop,v,a,c]
  have d1 : drop _ e 1 = pair i k := by
    apply Subtype.ext; simp [drop,v,Finset.erase_insert_of_ne a,b]
  have d2 : drop _ e 2 = pair i j := by
    apply Subtype.ext; simp [drop,v,Finset.erase_insert_of_ne c,Finset.erase_insert_of_ne b]
  erw [F.d_leg 1 _ e]
  rw [side_of_gt _ _ h',side_of_gt _ _ (h'.trans h),side_of_gt _ _ h]
  simp [Fin.sum_univ_three,d0,d1,d2,sub_eq_add_neg]

/-! ## Naturality

For passage across blocks/stations only the common readings are needed.
-/

variable {Y : Subtype q ⥤ C} (H : FaceLimit Y)

def Preserves (A : Subtype p) (B : Subtype q) (f : F.low J ⟶ H.low J)
    (g : X.obj A ⟶ Y.obj B) :=
  ∀ (n : ℤ) (s : Faces J) ha hb, f.f n ≫ H.leg n s B hb = F.leg n s A ha ≫ g

lemma preserves_map (A : Subtype p) (B : Subtype q) (η : F.diagram ⟶ H.diagram)
    (g : X.obj A ⟶ Y.obj B)
    (e : ∀ s ha hb, η.app s ≫ H.proj B hb = F.proj A ha ≫ g) :
    F.Preserves H A B ((faceCochain (-1) J).map η) g := by
  intro n s ha hb
  rw [leg,leg,faceCochain.map_π_assoc,e _ ha,Category.assoc]

namespace Preserves

variable {F H} {A : Subtype p} {B : Subtype q} {f : F.low J ⟶ H.low J}
    {g : X.obj A ⟶ Y.obj B} (h : F.Preserves H A B f g)
include h

lemma vert (i : J) (ha hb) :
    f.f 0 ≫ H.vert B i hb = F.vert A i ha ≫ g := h ..

lemma side (i j : J) (ha ha' hb hb') :
    f.f 1 ≫ H.side B i j hb hb' = F.side A i j ha ha' ≫ g := by
  unfold FaceLimit.side
  split_ifs
  · exact h ..
  · rw [Preadditive.comp_neg,Preadditive.neg_comp]
    congr 1
    exact h ..
  · simp

end Preserves

end

/-! ## FM elements -/

private lemma add_unsort {I L : Type*} [LinearOrder I] [AddCommGroup L] (x : I → I → L)
    (refl : ∀ i, x i i = 0)
    (sym : ∀ i j, x i j = - x j i)
    (sorted : ∀ i j k, j < i → k < j → x j k - x i k + x i j = 0)
    (i j k : I) : x i j + x j k = x i k := by
  have via (a b u) (h : u ≤ b) (h' : b ≤ a) : x a b + x b u = x a u := by
    rcases h.eq_or_lt with rfl|h
    · simp [refl]
    rcases h'.eq_or_lt with rfl|h'
    · simp [refl]
    rw [← sub_eq_zero]
    convert sorted a b u h' h using 1
    abel
  have eq (a b u) (ha : u ≤ a) (hb : u ≤ b) : x a b = x a u - x b u := by
    rcases le_total b a with h|h
    · rw [← via a b u hb h, add_sub_cancel_right]
    · rw [sym a b, ← via b a u ha h]; abel
  let u := min (min i j) k
  have a : u ≤ i := min_le_of_left_le (min_le_left ..)
  have b : u ≤ j := min_le_of_left_le (min_le_right ..)
  have c : u ≤ k := min_le_right ..
  rw [eq _ _ _ a b,eq _ _ _ b c,eq _ _ _ a c]; abel

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts
variable [LinearOrder ι] [Abelian C] {J : Finset ι}

lemma vert_cycle {x : El ((F.low J).X 0)} (hx : IsCycle (F.low J) 0 x)
    (A) (i j : J) (hi hj) :
    ap (F.vert A i hi) x = ap (F.vert A j hj) x := by
  symm
  simpa [hx 1,eq_comm (a := (0 : El (X.obj A))), sub_eq_zero] using
    (ap_congr (F.d_side A i j hi hj) x)

lemma side_cycle {x : El ((F.low J).X 1)} (hx : IsCycle (F.low J) 1 x)
    (A) (i j k : J) (hi hj hk) :
    ap (F.side A i j hi hj) x + ap (F.side A j k hj hk) x =
      ap (F.side A i k hi hk) x := by
  refine add_unsort (fun a b : {a : J // a.val ∈ A.val.face} =>
    ap (F.side A a b a.prop b.prop) x) ?_ ?_ ?_ ⟨i,hi⟩ ⟨j,hj⟩ ⟨k,hk⟩
  · simp
  · intro a b
    rw [side_swap,ap_neg]
  · rintro ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ h h'
    simpa [hx 2] using (ap_congr (F.d_triple A (show b < a from h)
      (show c < b from h') ha hb hc) x).symm

lemma singleVert_ext (h : ∀ i : J, p (.single i.val)) {x y}
    (e : ∀ i, ap (F.singleVert i (h i)) x = ap (F.singleVert i (h i)) y) :
    x = y :=
  (F.vertParts J h).coord_ext e

lemma exists_singleVert (h : ∀ i : J, p (.single i.val))
    (x : ∀ i, El (X.obj ⟨_,h i⟩)) :
    ∃ y, ∀ i, ap (F.singleVert i (h i)) y = x i :=
  ⟨(F.vertParts J h).coord.symm x, fun i => (F.vertParts J h).ap_π_symm i _⟩

lemma pair_surj (s : Faces J) (h : s.val.card = 2) :
    ∃ i j : J, j < i ∧ s = pair i j := by
  obtain ⟨i,j,e,h⟩ := Finset.card_eq_two.mp h
  let a : J := ⟨i,s.prop.1 (by simp [h])⟩
  let b : J := ⟨j,s.prop.1 (by simp [h])⟩
  rcases e.lt_or_gt with h'|h'
  · exact ⟨b,a,h',Subtype.ext (h.trans (Finset.pair_comm ..))⟩
  · exact ⟨a,b,h',Subtype.ext h⟩

lemma eval_edge_zero (S : Sample p) (x : El ((F.low S.block).X 1))
    (h : ∀ (i j : S.block), j < i → ∀ hi hj,
      ap (F.side (S.stars.obj (pair i j)) i j hi hj) x = 0) :
    ap ((F.eval (-1) S).f 1) x = 0 := by
  apply (((simplex S.block).offset (-1)).parts (S.stars ⋙ X) 1).coord_ext
  rintro ⟨s,hs⟩
  change ap (S.π (-1) X 1 s) _ = ap (S.π (-1) X 1 s) _
  change (s.val.card : ℤ) + -1 = 1 at hs
  rw [map_zero,← ap_comp, S.eval_π]
  obtain ⟨i,j,h',rfl⟩ := pair_surj s (by omega)
  have he := (S.test.val.face (pair i j)).ge
  have hh := h i j h' (he (by simp)) (he (by simp))
  rw [F.side_of_gt _ h'] at hh
  exact hh

end FaceLimit

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Stars
