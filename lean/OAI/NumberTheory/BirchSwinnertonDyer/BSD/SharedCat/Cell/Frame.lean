module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.Matrices
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.DelayBasic

/-!
# Explicit frames for finite cellular cochains

The universal comparisons of `Cell.cochain` are useful, but at times
we also need explicit models with chosen (e.g., fast) coordinates.
A frame certifies such an explicit complex, using only finite
additive identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Preadditive

namespace BSD.SharedCat.Cell

variable {I : Type*} [Preorder I]
  {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]

/-- A frame: inclusions, projections and additive identities exhibiting
`K` as the cellular cochain complex. Legs are zero for mismatched degree. -/
structure Frame [Finite I] (c : Cell I) (X : I ⥤ C) (K : CochainComplex C ℤ) where
  π (n i) : K.X n ⟶ X.obj i
  ι (n i) : X.obj i ⟶ K.X n
  π_zero {n i} : c.deg i ≠ n → π n i = 0
  ι_zero {n i} : c.deg i ≠ n → ι n i = 0
  ι_π {n i} : c.deg i = n → ι n i ≫ π n i = 𝟙 _
  ι_π_ne (n) {i j} : i ≠ j → ι n i ≫ π n j = 0
  total [Fintype I] (n) : ∑ i, π n i ≫ ι n i = 𝟙 _
  matrix (n i j) : c.deg i = n →
    ι n i ≫ K.d n (n+1) ≫ π (n+1) j = c.edge X i j

namespace Frame
variable [Finite I]

variable {c : Cell I} {X Y Z : I ⥤ C} {K L M : CochainComplex C ℤ}
  (S : c.Frame X K) {n : ℤ} {A : C}

attribute [reassoc] ι_π ι_π_ne matrix

lemma π_ext {f g : A ⟶ K.X n}
    (h : ∀ i, c.deg i = n → f ≫ S.π n i = g ≫ S.π n i) : f = g := by
  let := Fintype.ofFinite I
  rw [← Category.comp_id f, ← Category.comp_id g, ← S.total, comp_sum, comp_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : c.deg i = n
  · rw [← Category.assoc, h i hi, Category.assoc]
  · rw [S.π_zero hi, zero_comp, comp_zero, comp_zero]

lemma ι_ext {f g : K.X n ⟶ A}
    (h : ∀ i, c.deg i = n → S.ι n i ≫ f = S.ι n i ≫ g) : f = g := by
  let := Fintype.ofFinite I
  rw [← Category.id_comp f, ← Category.id_comp g, ← S.total, sum_comp, sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : c.deg i = n
  · rw [Category.assoc, h i hi, Category.assoc]
  · rw [S.ι_zero hi, comp_zero, zero_comp, zero_comp]

lemma d_π (n j) :
    K.d n (n+1) ≫ S.π (n+1) j = c.δ X (S.π n) j := by
  apply S.ι_ext
  intro i hi
  rw [matrix _ _ _ _ hi, comp_δ, δ_single _ _ _ i _ (fun _ h => S.ι_π_ne _ h.symm),
      ι_π _ hi, Category.id_comp]

include S in
lemma finite_support : {n | ¬ IsZero (K.X n)}.Finite := by
  apply (Set.finite_range c.deg).subset
  intro i hi
  by_contra hr
  exact hi ((IsZero.iff_id_eq_zero _).mpr (S.π_ext (fun j hj => (hr ⟨j,hj⟩).elim)))

@[ext]
lemma ext (S' : c.Frame X K) (h : ∀ n i, c.deg i = n → S.π n i = S'.π n i) :
    S = S' := by
  have a : S.π = S'.π := by
    funext n i
    exact if hi : c.deg i = n then h n i hi else by rw [S.π_zero hi,S'.π_zero hi]
  have b : S.ι = S'.ι := by
    funext n i
    refine S.π_ext (fun j hj => ?_)
    rcases eq_or_ne i j with rfl|hne
    · rw [ι_π _ hj,a,ι_π _ hj]
    · rw [ι_π_ne _ _ hne,a,ι_π_ne _ _ hne]
  cases S; cases S'; dsimp at a b
  cases a; cases b; rfl

/-- The canonical frame. -/
def canonical (c : Cell I) (X : I ⥤ C) [c.HasCochain C] : c.Frame X (c.cochain X) where
  π := c.π X
  ι := c.ι X
  π_zero := c.π_zero X
  ι_zero := c.ι_zero X
  ι_π := c.ι_π X
  ι_π_ne := c.ι_π_ne X
  total := c.sum_π_ι X
  matrix _ _ _ hi := c.ι_d_π X hi _

/-- Map under an additive functor. -/
def map (F : C ⥤ D) [F.Additive] :
    c.Frame (X ⋙ F) ((F.mapHomologicalComplex _).obj K) where
  π n i := F.map (S.π n i)
  ι n i := F.map (S.ι n i)
  π_zero h := (congrArg F.map (S.π_zero h)).trans (F.map_zero _ _)
  ι_zero h := (congrArg F.map (S.ι_zero h)).trans (F.map_zero _ _)
  ι_π hi := by erw [← F.map_comp, ι_π _ hi]; exact F.map_id _
  ι_π_ne _ _ _ h := by erw [← F.map_comp, ι_π_ne _ _ h]; exact F.map_zero _ _
  total n := by
    change ∑ i, F.map (S.π n i) ≫ F.map (S.ι n i) = 𝟙 _
    simp only [← F.map_comp, ← F.map_sum, S.total]; exact F.map_id _
  matrix n i j h := by
    change F.map _ ≫ F.map _ ≫ F.map _ = _
    erw [← F.map_comp, ← F.map_comp, matrix _ _ _ _ h]
    unfold edge
    split_ifs
    · exact F.map_zsmul ..
    · exact F.map_zero _ _

lemma map_π (F : C ⥤ D) [F.Additive] (n i) :
    (S.map F).π n i = F.map (S.π n i) := rfl

lemma map_ι (F : C ⥤ D) [F.Additive] (n i) :
    (S.map F).ι n i = F.map (S.ι n i) := rfl

@[simps]
def change (e : X ≅ Y) : c.Frame Y K where
  π n i := S.π n i ≫ e.hom.app i
  ι n i := e.inv.app i ≫ S.ι n i
  π_zero hi := by rw [π_zero _ hi, zero_comp]
  ι_zero hi := by rw [ι_zero _ hi, comp_zero]
  ι_π hi := by rw [Category.assoc, ι_π_assoc _ hi]; simp
  ι_π_ne _ _ _ h := by rw [Category.assoc, ι_π_ne_assoc _ _ h, zero_comp, comp_zero]
  total n := by simpa using S.total n
  matrix n i j h := by
    rw [Category.assoc, ← Category.assoc (K.d ..), ← Category.assoc (S.ι ..),
      matrix _ _ _ _ h, edge_naturality]; simp

def lift (n) (f : ∀ i, A ⟶ X.obj i) : A ⟶ K.X n :=
  letI := Fintype.ofFinite I
  ∑ i, f i ≫ S.ι n i

@[reassoc]
lemma lift_π (f : ∀ i, A ⟶ X.obj i) {i} (hi : c.deg i = n) :
    S.lift n f ≫ S.π n i = f i := by
  let := Fintype.ofFinite I
  rw [lift,sum_comp,Finset.sum_eq_single i]
  · rw [Category.assoc, ι_π _ hi, Category.comp_id]
  · intro j _ ne; rw [Category.assoc, ι_π_ne _ _ ne, comp_zero]
  · simp

variable (T : c.Frame Y L) (U : c.Frame Z M)

def routeTerm (f : X ⟶ Y) (n) : K.X n ⟶ L.X n :=
  T.lift n (fun i => S.π n i ≫ f.app i)

lemma routeTerm_π (f : X ⟶ Y) (n i) :
    S.routeTerm T f n ≫ T.π n i = S.π n i ≫ f.app i := by
  by_cases h : c.deg i = n
  · exact T.lift_π _ h
  · rw [π_zero _ h, π_zero _ h, comp_zero, zero_comp]

/-- Transport along a diagram morphism. -/
def route (f : X ⟶ Y) : K ⟶ L where
  f := S.routeTerm T f
  comm' := by
    rintro n _ rfl
    apply T.π_ext; intro i _
    rw [Category.assoc, d_π, comp_δ, Category.assoc, routeTerm_π,
      ← Category.assoc, d_π, δ_naturality]
    simp only [routeTerm_π]

@[reassoc]
lemma route_π (f : X ⟶ Y) (n i) :
    (S.route T f).f n ≫ T.π n i = S.π n i ≫ f.app i :=
  S.routeTerm_π ..

@[reassoc]
lemma ι_route (f : X ⟶ Y) (n i) :
    S.ι n i ≫ (S.route T f).f n = f.app i ≫ T.ι n i := by
  apply T.π_ext; intro j hj
  rw [Category.assoc, route_π, Category.assoc]
  rcases eq_or_ne i j with rfl|hne
  · rw [ι_π_assoc _ hj, ι_π _ hj, Category.comp_id]
  · rw [ι_π_ne_assoc _ _ hne, zero_comp, ι_π_ne _ _ hne, comp_zero]

lemma route_id : S.route S (𝟙 _) = 𝟙 _ := by
  ext n
  apply S.π_ext; intro i _
  simp [route_π]

lemma route_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    S.route U (f ≫ g) = S.route T f ≫ T.route U g := by
  ext n
  apply U.π_ext; intro i _
  rw [route_π, HomologicalComplex.comp_f, Category.assoc, route_π, route_π_assoc]
  rfl


def routeIso (e : X ≅ Y) : K ≅ L where
  hom := S.route T e.hom
  inv := T.route S e.inv
  hom_inv_id := by rw [← route_comp, e.hom_inv_id, route_id]
  inv_hom_id := by rw [← route_comp, e.inv_hom_id, route_id]

variable [c.HasCochain C]

/-- Comparison with canonical cellular cochains. -/
def comparison : K ≅ c.cochain X :=
  S.routeIso (canonical c X) (.refl _)

@[reassoc]
lemma comparison_hom_π (n i) :
    S.comparison.hom.f n ≫ c.π X n i = S.π n i := by
  exact (S.route_π (canonical c X) (𝟙 _) n i).trans (Category.comp_id _)

@[reassoc]
lemma comparison_inv_π (n i) :
    S.comparison.inv.f n ≫ S.π n i = c.π X n i := by
  exact ((canonical c X).route_π S (𝟙 _) n i).trans (Category.comp_id _)

@[reassoc]
lemma ι_comparison_hom (n i) :
    S.ι n i ≫ S.comparison.hom.f n = c.ι X n i := by
  exact (S.ι_route (canonical c X) (𝟙 _) n i).trans (Category.id_comp _)

@[reassoc]
lemma ι_comparison_inv (n i) :
    c.ι X n i ≫ S.comparison.inv.f n = S.ι n i := by
  exact ((canonical c X).ι_route S (𝟙 _) n i).trans (Category.id_comp _)

end Frame


variable [FDel C]

/-- Choice of fast sums, one per degree. -/
structure Sums (c : Cell I) (X : I ⥤ C) where
  app (n : ℤ) : FastSum (fun i : {i // c.deg i = n} => X.obj i.1)

namespace Sums

variable {c : Cell I} {X : I ⥤ C} (S : c.Sums X)

def π (n i) : (S.app n).obj ⟶ X.obj i :=
  if h : c.deg i = n then (S.app n).π ⟨i,h⟩ else 0

def ι (n i) : X.obj i ⟶ (S.app n).obj :=
  if h : c.deg i = n then (S.app n).ι ⟨i,h⟩ else 0

lemma ι_π {n i} (hi : c.deg i = n) : S.ι n i ≫ S.π n i = 𝟙 _ := by
  simp [ι,π,hi]

lemma ι_π_ne (n) {i j} (h : i ≠ j) : S.ι n i ≫ S.π n j = 0 := by
  rw [ι,π]
  split_ifs <;> try simp
  exact FastSum.ι_π_ne _ (mt (congrArg Subtype.val) h)

variable [Finite I]

def d (n) : (S.app n).obj ⟶ (S.app (n+1)).obj :=
  (S.app (n+1)).lift (fun i => c.δ X (S.π n) i.1)

lemma d_π (n i) : S.d n ≫ S.π (n+1) i = c.δ X (S.π n) i := by
  rw [π]; split
  · exact FastSum.lift_π ..
  next h =>
    rw [comp_zero]
    refine (c.δ_zero _ _ _ (fun j e => ?_)).symm
    exact _root_.dite_eq_right (by have := c.step e; omega)

lemma dd (n) : S.d n ≫ S.d (n+1) = 0 := by
  apply (S.app _).ext_to
  rintro ⟨i,hi⟩
  rw [← show S.π _ i = _ from _root_.dite_eq_left hi]
  simp only [Category.assoc, d_π, comp_δ, δ_δ, zero_comp]

def complex : CochainComplex C ℤ :=
  .of (fun n => (S.app n).obj) S.d S.dd

lemma complex_d (n) : S.complex.d n (n+1) = S.d n :=
  CochainComplex.of_d (fun n => (S.app n).obj) S.d n

def frame : c.Frame X S.complex where
  π := S.π
  ι := S.ι
  π_zero h := _root_.dite_eq_right h
  ι_zero h := _root_.dite_eq_right h
  ι_π := S.ι_π
  ι_π_ne := S.ι_π_ne
  total n := by
    change ∑ i, S.π n i ≫ S.ι n i = 𝟙 _
    symm
    refine (S.app n).total.symm.trans (Finset.sum_of_injOn Subtype.val
      Subtype.val_injective.injOn (fun _ _ => Finset.mem_univ _) ?_ ?_)
    · intro i _ hn
      rw [π, _root_.dite_eq_right (fun h => hn ⟨⟨i,h⟩,Finset.mem_univ _,rfl⟩), zero_comp]
    · intro i _
      rw [π,ι,_root_.dite_eq_left i.2,_root_.dite_eq_left i.2]
  matrix n i j hi := by
    erw [S.complex_d, d_π, comp_δ,
      δ_single _ _ _ i _ (fun _ h => S.ι_π_ne _ h.symm),
      ι_π _ hi, Category.id_comp]

lemma frame_π (n i) : S.frame.π n i = S.π n i := rfl
lemma frame_ι (n i) : S.frame.ι n i = S.ι n i := rfl

end Sums

namespace Frame

variable [Finite I]
  {c : Cell I} {X : I ⥤ C} {K : CochainComplex C ℤ}

structure Quick (S : c.Frame X K) : Prop where
  π (n i) : Del 0 (S.π n i)
  ι (n i) : Del 0 (S.ι n i)

lemma quick (S : c.Sums X) : S.frame.Quick where
  π n i := by
    erw [S.frame_π, Sums.π]; split
    · exact FastSum.π_del ..
    · exact Del.zero
  ι n i := by
    erw [S.frame_ι, Sums.ι]; split
    · exact FastSum.ι_del ..
    · exact Del.zero

namespace Quick

variable {S : c.Frame X K} (h : S.Quick)
  {a : ℝ} {m n : ℤ} {A : C}

include h

lemma map [FDel D] (F : C ⥤ D) [F.Additive] [PreservesDel F] :
    (S.map F).Quick := ⟨fun n i => (h.π n i).map F, fun n i => (h.ι n i).map F⟩

lemma change {Y : I ⥤ C} (e : X ≅ Y)
    (u : ∀ i, Del 0 (e.hom.app i)) (v : ∀ i, Del 0 (e.inv.app i)) :
    (S.change e).Quick :=
  ⟨fun n i => (h.π n i).zero_comp (u i), fun n i => (v i).zero_comp (h.ι n i)⟩

lemma to_iff {f : A ⟶ K.X n} :
    Del a f ↔ ∀ i, Del a (f ≫ S.π n i) := by
  refine ⟨fun hf i => hf.comp_zero (h.π n i), fun hf => ?_⟩
  let := Fintype.ofFinite I
  rw [← Category.comp_id f, ← S.total, comp_sum]
  refine Del.sum (fun i _ => ?_)
  rw [← Category.assoc]
  exact (hf i).comp_zero (h.ι n i)

lemma from_iff {f : K.X n ⟶ A} :
    Del a f ↔ ∀ i, Del a (S.ι n i ≫ f) := by
  refine ⟨fun hf i => (h.ι n i).zero_comp hf, fun hf => ?_⟩
  let := Fintype.ofFinite I
  rw [← Category.id_comp f, ← S.total, sum_comp]
  refine Del.sum (fun i _ => ?_)
  rw [Category.assoc]
  exact (h.π n i).zero_comp (hf i)

lemma entry_iff {J : Type*} [Finite J] [Preorder J] {d : Cell J}
    {Y : J ⥤ C} {L : CochainComplex C ℤ} {T : d.Frame Y L} (ht : T.Quick)
    {f : K.X m ⟶ L.X n} :
    Del a f ↔ ∀ i j, Del a (S.ι m i ≫ f ≫ T.π n j) := by
  rw [h.from_iff]
  simp only [ht.to_iff, Category.assoc]

end Quick
end Frame

end BSD.SharedCat.Cell

end OAI.NumberTheory.BirchSwinnertonDyer
