module
public import OAI.NumberTheory.BirchSwinnertonDyer.FiberSES
public import Mathlib.Algebra.Homology.QuasiIso

/-!
# Long exact sequence for the mapping fiber

For `φ : X ⟶ Y`, exactness of the natural long sequence
`… → Hⁱ(fiber φ) → Hⁱ(X) → Hⁱ(Y) → Hⁱ⁺¹(fiber φ) → …`.
We take the boundary with plus sign for the second inclusion on
cochains. Constructed by applying the usual connecting homomorphism
to the short exact sequence
`loop Y → fiber (id Y) → Y`, then mapping `loop Y → fiber φ`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open _root_.CochainComplex

open _root_.CategoryTheory CategoryTheory Limits _root_.HomologicalComplex HomologicalComplex

variable {C : Type*} [Category* C] [Abelian C]
  {X Y X' Y' : CochainComplex C ℤ}

open scoped ZeroObject

lemma acyclic_id (X : CochainComplex C ℤ) :
    (mappingFiber (𝟙 X)).Acyclic := by
  intro i
  let j := i-1
  have hj : j+1=i := by dsimp [j]; omega
  let M := mappingFiber (𝟙 X)
  have h : M.d i (i+1) ≫ snd (𝟙 X) (i+1) i rfl ≫ inl (𝟙 X) i +
      snd (𝟙 X) i j hj ≫ inl (𝟙 X) j ≫ M.d j i = 𝟙 _ := by
    unfold M
    rw [d_snd_assoc _ i _ j rfl hj, inl_d _ j i hj]
    simp only [id_f, Category.comp_id, Category.id_comp, Preadditive.sub_comp,
      Category.assoc, Preadditive.comp_add, ← add_assoc, sub_add_cancel]
    exact total _ _ _ _
  have e : ExactPair (M.d j i) (M.d i (i+1)) := by
    apply ExactPair.of_comp_eq_zero (M.d_comp_d ..)
    intro A B a b ha hb
    rw [← Category.id_comp b, ← h, Preadditive.add_comp]
    simp only [Category.assoc, hb, comp_zero, add_zero]
    rw [← Category.assoc, ha, zero_comp]
  exact (M.exactAt_iff' j i (i+1)
    ((ComplexShape.up ℤ).prev_eq' hj) ((ComplexShape.up ℤ).next_eq' rfl)).mpr e.exact

/-- Model of `Y[-1]` used in constructing the boundary. -/
abbrev loop (Y : CochainComplex C ℤ) := mappingFiber (0 : (0 : CochainComplex C ℤ) ⟶ Y)

variable (φ : X ⟶ Y)

/-- Second inclusion of the loop into the fiber. -/
def ι : loop Y ⟶ mappingFiber φ :=
  map _ _ 0 (𝟙 Y) (by simp)

@[reassoc (attr := simp)]
lemma ι_f_fst (i : ℤ) : (ι φ).f i ≫ fst φ i = 0 := by simp [ι]

@[reassoc (attr := simp)]
lemma ι_f_snd (i j : ℤ) (h : j + 1 = i) :
    (ι φ).f i ≫ snd φ i j h = snd _ i j h := by simp [ι]

@[reassoc (attr := simp)]
lemma inr_ι_f (i j : ℤ) (h : j + 1 = i) :
    inr _ i j h ≫ (ι φ).f i = inr φ i j h := by
  rw [ι, inr_map_f, id_f, Category.id_comp]

private lemma ses_of_split {A B D : C}
    (f : A ⟶ B) (g : B ⟶ D) (r : B ⟶ A) (s : D ⟶ B)
    (z : f ≫ g = 0) (fr : f ≫ r = 𝟙 _) (sg : s ≫ g = 𝟙 _)
    (id : r ≫ f + g ≫ s = 𝟙 _) :
    IsSES f g :=
  let split : (ShortComplex.mk f g z).Splitting := ⟨r,s,fr,sg,id⟩
  split.shortExact.ses

lemma ses : IsSES (ι φ) (π φ) := by
  apply IsSES.of_f
  intro i
  let j := i-1
  have hj : j+1=i := by dsimp [j]; omega
  rw [π_f]
  apply ses_of_split _ _ (snd φ i j hj ≫ inr _ i j hj) (inl φ i) (ι_f_fst ..)
  · apply hom_ext _ j hj
    · exact ((eval C (ComplexShape.up ℤ) i).map_isZero (isZero_zero _)).eq_of_tgt _ _
    · simp
  · exact inl_fst ..
  · rw [Category.assoc, inr_ι_f, add_comm, total]

section
variable (ψ : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y') (h : a ≫ ψ = φ ≫ b)

/-- Induced map between loops. -/
abbrev loopMap : loop Y ⟶ loop Y' :=
  map _ _ (𝟙 _) b (by simp)

@[reassoc]
lemma loopMap_ι :
    loopMap b ≫ ι ψ = ι φ ≫ map φ ψ a b h := by
  simp only [ι, loopMap, ← map_comp, Category.id_comp, zero_comp, Category.comp_id]

include h in
lemma sesδ_natural (i j : ℤ) (hij : i + 1 = j) :
    homologyMap a i ≫ (ses ψ).δ' i j hij =
      (ses φ).δ' i j hij ≫ homologyMap (loopMap b) j :=
  (ses φ).δ'_natural (ses ψ) _ _ _ (loopMap_ι φ ψ a b h) (map_π ..) i j hij

end

/-- The isomorphism with cohomology of the loop. -/
def loopH (Y : CochainComplex C ℤ) (i j : ℤ) (hij : i + 1 = j) :
    Y.homology i ⟶ (loop Y).homology j :=
  (ses (𝟙 Y)).δ' i j hij

instance (Y : CochainComplex C ℤ) (i j : ℤ) (hij : i + 1 = j) :
    IsIso (loopH Y i j hij) := by
  have : Mono (loopH Y i j hij) :=
    ((ses (𝟙 Y)).exact₃' i j hij).mono_iff.mpr
      ((acyclic_id Y i).isZero_homology.eq_of_src _ _)
  have : Epi (loopH Y i j hij) :=
    ((ses (𝟙 Y)).exact₁' i j hij).epi_iff.mpr
      ((acyclic_id Y j).isZero_homology.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

@[reassoc]
lemma loopH_natural (b : Y ⟶ Y') (i j : ℤ) (hij : i + 1 = j) :
    homologyMap b i ≫ loopH Y' i j hij =
      loopH Y i j hij ≫ homologyMap (loopMap b) j :=
  sesδ_natural (𝟙 Y) (𝟙 Y') b b (by simp) i j hij

@[reassoc]
lemma homologyMap_loopH (i j : ℤ) (hij : i + 1 = j) :
    homologyMap φ i ≫ loopH Y i j hij =
      (ses φ).δ' i j hij := by
  unfold loopH
  rw [sesδ_natural φ (𝟙 Y) φ (𝟙 Y) rfl, loopMap, map_id, homologyMap_id,
    Category.comp_id]

/-- Boundary in the fiber long exact sequence. Flexible indices. -/
def δ' (i j : ℤ) (hij : i + 1 = j) :
    Y.homology i ⟶ (mappingFiber φ).homology j :=
  loopH Y i j hij ≫ homologyMap (ι φ) j

/-- Boundary in the fiber long exact sequence. -/
abbrev δ (i : ℤ) := δ' φ i (i+1) rfl

lemma exact₁' (i j : ℤ) (hij : i + 1 = j) :
    ExactPair (δ' φ i j hij) (homologyMap (π φ) j) :=
  (exactPair_epi_comp_iff _).mpr ((ses φ).exact₂ j)

lemma exact₂ (i : ℤ) :
    ExactPair (homologyMap (π φ) i) (homologyMap φ i) := by
  rw [← exactPair_comp_mono_iff (loopH Y i _ rfl), homologyMap_loopH]
  exact (ses φ).exact₃ i

lemma exact₃' (i j : ℤ) (hij : i + 1 = j) :
    ExactPair (homologyMap φ i) (δ' φ i j hij) :=
  (exactPair_iff (𝟙 _) (loopH Y i j hij) (𝟙 _)
    (by rw [Category.id_comp, homologyMap_loopH])
    (by rw [Category.comp_id]; rfl)).mpr ((ses φ).exact₁' i j hij)

lemma exact₁ (i : ℤ) :
    ExactPair (δ φ i) (homologyMap (π φ) (i+1)) := exact₁' _ _ _ _

lemma exact₃ (i : ℤ) :
    ExactPair (homologyMap φ i) (δ φ i) := exact₃' _ _ _ _

section
variable (ψ : X' ⟶ Y') (a : X ⟶ X') (b : Y ⟶ Y') (h : a ≫ ψ = φ ≫ b)

@[reassoc]
lemma π_natural (i : ℤ) :
    homologyMap (map φ ψ a b h) i ≫ homologyMap (π ψ) i =
      homologyMap (π φ) i ≫ homologyMap a i :=
  homologyMap_square (map_π ..) i

@[reassoc]
lemma δ'_natural (i j : ℤ) (hij : i + 1 = j) :
    homologyMap b i ≫ δ' ψ i j hij =
      δ' φ i j hij ≫ homologyMap (map φ ψ a b h) j := by
  unfold δ'
  rw [loopH_natural_assoc, homologyMap_square (loopMap_ι φ ψ a b h), Category.assoc]

@[reassoc]
lemma δ_natural (i : ℤ) :
    homologyMap b i ≫ δ ψ i =
      δ φ i ≫ homologyMap (map φ ψ a b h) (i+1) :=
  δ'_natural _ _ _ _ _ _ _ _

instance quasiIso_map [QuasiIso a] [QuasiIso b] :
    QuasiIso (map φ ψ a b h) := by
  constructor
  intro j
  let i := j-1
  have hij : i+1 = j := by dsimp [i]; omega
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (exact₃' φ i j hij).five (exact₁' φ i j hij) (exact₂ φ j)
    (exact₃' ψ i j hij) (exact₁' ψ i j hij) (exact₂ ψ j)
    _ _ _ _ _
    (homologyMap_square h i) (δ'_natural _ _ _ _ _ _ _ _) (π_natural _ _ _ _ _ _)
    (homologyMap_square h j) inferInstance inferInstance inferInstance inferInstance

lemma quasiIso_left (hm : QuasiIso (map φ ψ a b h)) (hb : QuasiIso b) :
    QuasiIso a := by
  constructor
  intro j
  let i := j-1
  have hij : i+1 = j := by dsimp [i]; omega
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (exact₁' φ i j hij).five (exact₂ φ j) (exact₃ φ j)
    (exact₁' ψ i j hij) (exact₂ ψ j) (exact₃ ψ j) _ _ _ _ _
    (δ'_natural φ ψ a b h i j hij) (π_natural φ ψ a b h j)
    (homologyMap_square h j) (δ_natural φ ψ a b h j)
    inferInstance inferInstance inferInstance inferInstance

lemma quasiIso_right (hm : QuasiIso (map φ ψ a b h)) (ha : QuasiIso a) :
    QuasiIso b := by
  constructor
  intro j
  rw [quasiIsoAt_iff_isIso_homologyMap]
  exact (exact₂ φ j).five (exact₃ φ j) (exact₁ φ j)
    (exact₂ ψ j) (exact₃ ψ j) (exact₁ ψ j) _ _ _ _ _
    (π_natural φ ψ a b h j)
    (homologyMap_square h j) (δ_natural φ ψ a b h j)
    (π_natural φ ψ a b h (j+1))
    inferInstance inferInstance inferInstance inferInstance

end

lemma exactAt_iff (i j : ℤ) (hij : i + 1 = j) :
    (mappingFiber φ).ExactAt j ↔
      Epi (homologyMap φ i) ∧ Mono (homologyMap φ j) := by
  rw [exactAt_iff_isZero_homology, (exact₁' φ i j hij).isZero_iff,
    (exact₃' φ i j hij).epi_iff, (exact₂ φ j).mono_iff]

lemma acyclic_iff :
    (mappingFiber φ).Acyclic ↔ QuasiIso φ := by
  constructor
  · intro h
    constructor
    intro i
    have := ((exactAt_iff φ (i-1) i (by omega)).mp (h i)).2
    have := ((exactAt_iff φ i (i+1) rfl).mp (h (i+1))).1
    exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (isIso_of_mono_of_epi _)
  · intro h i
    exact (exactAt_iff φ (i-1) i (by omega)).mpr ⟨inferInstance, inferInstance⟩

lemma quasiIso_π (h : Y.Acyclic) : QuasiIso (π φ) := by
  constructor
  intro i
  have := (exact₁' φ (i-1) i (by omega)).mono_iff.mpr
    ((h (i-1)).isZero_homology.eq_of_src _ _)
  have := (exact₂ φ i).epi_iff.mpr ((h i).isZero_homology.eq_of_tgt _ _)
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mpr (isIso_of_mono_of_epi _)

end OAI.NumberTheory.BirchSwinnertonDyer.CochainComplex.mappingFiber
