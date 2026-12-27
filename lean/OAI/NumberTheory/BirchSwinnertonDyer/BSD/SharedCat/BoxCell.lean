module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Cell.CellParts
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd.BoxBasic

/-!
# Exterior product with a cellular total complex

If Z is cellwise the box of X with a fixed complex Y, the same
holds after taking cellular totals. We use order with X first
(to avoid a Koszul sign); the other case follows by flipping.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Category Limits Preadditive HomologicalComplex

namespace BSD.SharedCat

namespace Parts
variable {I : Type*} {C : Type*} [Category* C] [Preadditive C]
  {X : I → C} {A B : C}

/-- Transport sum object. -/
@[simps]
def across (p : Parts X A) (e : A ≅ B) : Parts X B where
  ι i := p.ι i ≫ e.hom
  π i := e.inv ≫ p.π i
  ι_π i := by simp
  ι_π_ne h := by simp [p.ι_π_ne h]
  sum_id := by
    refine ⟨p.support, ?_⟩
    simp only [assoc, ← comp_sum]
    simp only [← assoc, ← sum_comp, total_support, id_comp, Iso.inv_hom_id]
end Parts

namespace Cell

variable {I : Type*} [Preorder I] [Finite I] (c : Cell I)
  {A : Type*} [Category* A] [Preadditive A]
  [HasLimitsOfShape (Discrete I) A] (X : ChDiagram I A)

instance [∀ i, CochainLower (X.obj i)] : CochainLower (c.total X) := by
  choose n hn using (fun i => CochainLower.bound (X := X.obj i))
  obtain ⟨m, hm⟩ := Set.finite_range (fun i => n i + c.deg i) |>.bddBelow
  refine ⟨m, (CochainComplex.isStrictlyGE_iff ..).mpr (fun k hk =>
    c.isZero_total_X X k (fun q i hi => ?_))⟩
  have h : m ≤ n i + c.deg i := hm ⟨i,rfl⟩
  exact (X.obj i).isZero_of_isStrictlyGE (n i) q (by omega)

instance [∀ i, CochainUpper (X.obj i)] : CochainUpper (c.total X) := by
  choose n hn using (fun i => CochainUpper.bound (X := X.obj i))
  obtain ⟨m, hm⟩ := Set.finite_range (fun i => n i + c.deg i) |>.bddAbove
  refine ⟨m, (CochainComplex.isStrictlyLE_iff ..).mpr (fun k hk =>
    c.isZero_total_X X k (fun q i hi => ?_))⟩
  have h : n i + c.deg i ≤ m := hm ⟨i,rfl⟩
  exact (X.obj i).isZero_of_isStrictlyLE (n i) q (by omega)

end Cell

namespace BiAdd

open Bichain
variable {I : Type*} [Preorder I]

/-- Identify the index sets for two orders of summation. -/
def boxTermEquiv (c : Cell I) (n : ℤ) :
    (Σ t : Ind n, c.Term t.1.1) ≃ (Σ t : c.Term n, Ind t.q) where
  toFun
    | ⟨⟨(m,b),h⟩,⟨i,a,k⟩⟩ =>
      ⟨⟨i,a+b, by dsimp at *; omega⟩,⟨(a,b),rfl⟩⟩
  invFun
    | ⟨⟨i,s,k⟩,⟨(a,b),h⟩⟩ =>
      ⟨⟨(c.deg i+a,b), by dsimp at *; omega⟩,⟨i,a, by dsimp; omega⟩⟩
  left_inv := by
    rintro ⟨⟨⟨m,b⟩,h⟩,⟨i,a,k⟩⟩
    obtain rfl : m = c.deg i + a := by dsimp at k; omega
    rfl
  right_inv := by
    rintro ⟨⟨i,s,k⟩,⟨⟨a,b⟩,h⟩⟩
    obtain rfl : s = a+b := h.symm
    rfl

variable [Finite I]
  {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Preadditive A] [Preadditive B] [Preadditive C]
  [HasFiniteBiproducts A] [HasFiniteBiproducts C]
  (F : BiAdd A B C) (c : Cell I)
  (X : ChDiagram I A) (Y : CochainComplex B ℤ) (Z : ChDiagram I C)
  [∀ i, CochainLower (X.obj i)] [CochainLower Y]

def cellParts (n) :
    Parts (fun t : (Σ u : Ind n, c.Term u.1.1) =>
        F.obj ((X.obj t.2.i).X t.2.q) (Y.X t.1.1.2))
      ((F.box (c.total X) Y).X n) :=
  (F.boxParts _ _ n).nest (fun _ => (c.totalParts X _).map (F.right _))

/-- Inclusion into a box of a total (zero unless m−deg(i)=a). -/
def cellι (i : I) (a b m n : ℤ) (h : m+b=n) :
    F.obj ((X.obj i).X a) (Y.X b) ⟶ (F.box (c.total X) Y).X n :=
  F.map (c.totalι X m a i) (𝟙 _) ≫ F.boxι _ Y m b n h

lemma cellι_ext {n P} {f g : (F.box (c.total X) Y).X n ⟶ P}
    (h : ∀ i a b m k, m - c.deg i = a →
      F.cellι c X Y i a b m n k ≫ f = F.cellι c X Y i a b m n k ≫ g) :
    f = g :=
  (F.cellParts c X Y n).ι_ext (fun t => h _ _ _ _ _ t.2.ok)

lemma cellι_zero (i a b m n h) (hi : m - c.deg i ≠ a) :
    F.cellι c X Y i a b m n h = 0 := by
  simp [cellι, Cell.totalι_zero _ _ hi]

omit [Preorder I] [Finite I] [HasFiniteBiproducts A] [HasFiniteBiproducts C] in
lemma map_sum₁ {P P' : A} {Q Q' : B}
    (f : I → (P ⟶ P')) (s : Finset I) (g : Q ⟶ Q') :
    F.map (∑ i ∈ s, f i) g = ∑ i ∈ s, F.map (f i) g :=
  map_sum (F.mapAdd₁ g) ..

/-- Total differential formula explicitly. -/
lemma cellι_d [Fintype I] (i a b m n h) (hi : m - c.deg i = a) :
    F.cellι c X Y i a b m n h ≫ (F.box (c.total X) Y).d n (n+1) =
      ∑ j, F.map ((c.edge X i j).f a) (𝟙 _) ≫
        F.cellι c X Y j a b (m+1) (n+1) (by omega) +
      ((c.deg i).negOnePow : ℤ) • (F.map ((X.obj i).d a _) (𝟙 _) ≫
        F.cellι c X Y i (a+1) b (m+1) (n+1) (by omega)) +
      (m.negOnePow : ℤ) • (F.map (𝟙 _) (Y.d b _) ≫
        F.cellι c X Y i a (b+1) m (n+1) (by omega)) := by
  unfold cellι
  rw [assoc, boxι_d, comp_add, comp_zsmul, comp_map_assoc, c.totalι_d_sum X hi,
    map_add₁, map_zsmul₁, map_sum₁, add_comp, sum_comp, zsmul_comp]
  simp only [comp_map_assoc, id_comp, comp_id]

/-- Cellwise box identification. -/
structure CellBox where
  localIso (i) : F.box (X.obj i) Y ≅ Z.obj i
  edge (i j) :
    F.boxMap (c.edge X i j) (𝟙 Y) ≫ (localIso j).hom =
      (localIso i).hom ≫ c.edge Z i j

namespace CellBox

variable {F c X Y Z} (e : F.CellBox c X Y Z)

def term (n) : (F.box (c.total X) Y).X n ≅ (c.total Z).X n :=
  (F.cellParts c X Y n).diagIso
    (((c.totalParts Z n).nest (fun t =>
      (F.boxParts (X.obj t.i) Y t.q).across
        ((eval _ _ t.q).mapIso (e.localIso t.i)))).reindex (boxTermEquiv c n))
    (fun _ => Iso.refl _)

/-- Inclusion into a cell of Z. -/
def ι (i) (a b s : ℤ) (h : a+b=s) :
    F.obj ((X.obj i).X a) (Y.X b) ⟶ (Z.obj i).X s :=
  F.boxι _ _ _ _ _ h ≫ (e.localIso i).hom.f s

@[reassoc]
lemma cellι_term (i a b m n h) (s : ℤ) (hs : a+b=s) :
    F.cellι c X Y i a b m n h ≫ (e.term n).hom =
      e.ι i a b s hs ≫ c.totalι Z n s i := by
  by_cases hi : m - c.deg i = a
  · subst s
    unfold term
    rw [Parts.diagIso_hom]
    change (F.cellParts c X Y n).ι ⟨⟨(m,b),h⟩,⟨i,a,hi⟩⟩ ≫ _ = _
    rw [Parts.ι_diag, Iso.refl_hom]
    exact id_comp _
  rw [cellι_zero _ _ _ _ _ _ _ _ _ _ hi,
    c.totalι_zero Z (show n - c.deg i ≠ s by omega), zero_comp, comp_zero]

omit [Finite I] [HasFiniteBiproducts A] in
@[reassoc]
lemma ι_edge (i j a b s h) :
    e.ι i a b s h ≫ (c.edge Z i j).f s =
      F.map ((c.edge X i j).f a) (𝟙 _) ≫ e.ι j a b s h := by
  rw [ι, assoc, ← comp_f, ← e.edge, comp_f, boxι_map_assoc, id_f, ι]

omit [Finite I] [HasFiniteBiproducts A] in
@[reassoc]
lemma ι_d (i a b s h) :
    e.ι i a b s h ≫ (Z.obj i).d s (s+1) =
      F.map ((X.obj i).d a _) (𝟙 _) ≫ e.ι i (a+1) b _ (by omega) +
      (a.negOnePow : ℤ) •
        (F.map (𝟙 _) (Y.d b _) ≫ e.ι i a (b+1) _ (by omega)) := by
  rw [ι, assoc, Hom.comm, boxι_d_assoc, add_comp, zsmul_comp, assoc, assoc]
  rfl

def interchange : F.box (c.total X) Y ≅ c.total Z :=
  HomologicalComplex.Hom.isoOfComponents e.term (by
    let := Fintype.ofFinite I
    rintro n _ rfl
    refine cellι_ext _ _ _ _ (fun i a b m h hi => ?_)
    rw [e.cellι_term_assoc _ _ _ _ _ _ _ rfl, c.totalι_d_sum Z (by omega),
      ← assoc (F.cellι ..), cellι_d _ _ _ _ _ _ _ _ _ _ hi,
      comp_add, comp_sum, comp_zsmul, ι_d_assoc, add_comp, zsmul_comp,
      add_comp, add_comp, zsmul_comp, zsmul_comp, smul_add, ← add_assoc,
      smul_smul, sum_comp]
    simp only [assoc]
    rw [e.cellι_term i (a+1) b _ _ _ (a+b+1) (by omega),
      e.cellι_term i a (b+1) _ _ _ (a+b+1) (by omega),
      ← Units.val_mul, ← Int.negOnePow_add, show c.deg i + a = m by omega]
    have aux (j : I) (k : m+1+b=n+1) :=
      e.cellι_term j a b (m+1) (n+1) k (a+b) rfl
    simp only [ι_edge_assoc, aux])

@[reassoc]
lemma cellι_interchange (i a b m n h) (s : ℤ) (hs : a+b=s) :
    F.cellι c X Y i a b m n h ≫ e.interchange.hom.f n =
      e.ι i a b s hs ≫ c.totalι Z n s i :=
  e.cellι_term ..

/-- Projection formula on the image of a pure tensor: cells project in
X while Y remains intact. -/
@[reassoc]
lemma boxι_interchange_totalπ (m b n h) (i : I) (a s : ℤ) (hs : a+b=s) :
    F.boxι (c.total X) Y m b n h ≫ e.interchange.hom.f n ≫ c.totalπ Z n s i =
      F.map (c.totalπ X m a i) (𝟙 _) ≫ e.ι i a b s hs := by
  by_cases hi : m - c.deg i = a
  · apply ((c.totalParts X m).map (F.right (Y.X b))).ι_ext
    rintro ⟨j,r,hj⟩
    change F.map (c.totalι X m r j) (𝟙 _) ≫ _ =
      F.map (c.totalι X m r j) (𝟙 _) ≫ F.map _ _ ≫ _
    rw [← assoc, ← cellι, comp_map_assoc, id_comp]
    by_cases w : j = i
    · subst j; obtain rfl : r = a := by omega
      rw [cellι_interchange_assoc _ _ _ _ _ _ _ _ hs,
        c.totalι_totalπ Z (by omega), c.totalι_totalπ X hi,
        comp_id, map_id, id_comp]
    rw [cellι_interchange_assoc _ _ _ _ _ _ _ _ rfl,
      c.totalι_totalπ_ne Z _ _ _ w, c.totalι_totalπ_ne X _ _ _ w,
      map_zero₁, zero_comp, comp_zero]
  rw [c.totalπ_zero X hi, c.totalπ_zero Z (by omega)]
  simp

end CellBox
end BiAdd
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
