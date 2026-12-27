module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPTensor


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

namespace BSD.Log

variable {R : Type*} [Ring R]

/-- Raw tensor coordinate maps, not imposing any conditions yet. See
`Tight` for the main condition; `Label` for the special case of a mere
relabeling of the evident tensor coordinates. -/
@[ext] structure Knot (X Y Z : Raw R) where
  hom : standard R (X.shape * Y.shape) ⟶ Z
  inv : Z ⟶ standard R (X.shape * Y.shape)

namespace Knot
open Proj
variable {X Y Z X' Y' Z' X'' Y'' Z'' : Raw R} {S T U : Subring R}

instance : Zero (Knot X Y Z) := ⟨⟨0,0⟩⟩
instance : Inhabited (Knot X Y Z) := ⟨0⟩

def grid (f : X ⟶ X') (g : Y ⟶ Y') :
    standard R (X.shape * Y.shape) ⟶ standard R (X'.shape * Y'.shape) :=
  Raw.hom (mkron f.matrix g.matrix) (Matrix.mul_one _) (Matrix.one_mul _)

@[simp] theorem grid_matrix (f : X ⟶ X') (g : Y ⟶ Y') :
    (grid f g).matrix = mkron f.matrix g.matrix := rfl

theorem grid_over {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : f.over S) (hg : g.over S) :
    (grid f g).over S :=
  fun _ _ => S.mul_mem (hf _ _) (hg _ _)

@[reassoc] theorem grid_comp {f : X ⟶ X'} (g : Y ⟶ Y') (f' : X' ⟶ X'') {g' : Y' ⟶ Y''}
    (h : Cross S T U) (hf : f.over S) (hg : g'.over T) :
    grid f g ≫ grid f' g' = grid (f ≫ f') (g ≫ g') :=
  Hom.ext_matrix (h.mul _ _ _ _ hf hg)

variable (K : Knot X Y Z) (K' : Knot X' Y' Z') (K'' : Knot X'' Y'' Z'')

/-- The maps exhibit a tensor product. -/
structure Tight : Prop where
  inv_hom : K.inv ≫ K.hom = 𝟙 _
  hom_inv : K.hom ≫ K.inv = grid (𝟙 X) (𝟙 Y)

/-- Both coordinate maps are supported. -/
structure Over (S : Subring R) : Prop where
  hom : K.hom.over S
  inv : K.inv.over S

/-- Product of maps using the knot coordinates to interpret inputs and outputs.
No support or tightness assumptions required. -/
def map (f : X ⟶ X') (g : Y ⟶ Y') : Z ⟶ Z' :=
  K.inv ≫ grid f g ≫ K'.hom

theorem map_matrix (f : X ⟶ X') (g : Y ⟶ Y') :
    (K.map K' f g).matrix = K'.hom.matrix * mkron f.matrix g.matrix * K.inv.matrix := rfl

@[simp] theorem map_add₁ (f f' : X ⟶ X') (g : Y ⟶ Y') :
    K.map K' (f+f') g = K.map K' f g + K.map K' f' g := by
  have e : grid (f+f') g = grid f g + grid f' g :=
    Hom.ext_matrix (Matrix.ext fun _ _ => add_mul _ _ _)
  simp [map, e]

@[simp] theorem map_add₂ (f : X ⟶ X') (g g' : Y ⟶ Y') :
    K.map K' f (g+g') = K.map K' f g + K.map K' f g' := by
  have e : grid f (g+g') = grid f g + grid f g' :=
    Hom.ext_matrix (Matrix.ext fun _ _ => mul_add _ _ _)
  simp [map, e]

@[simp] theorem map_zero₁ (g : Y ⟶ Y') :
    K.map K' 0 g = 0 := by
  simpa using (K.map_add₁ K' 0 0 g).symm

@[simp] theorem map_zero₂ (f : X ⟶ X') :
    K.map K' f 0 = 0 := by
  simpa using (K.map_add₂ K' f 0 0).symm

variable {K K' K''}

theorem Over.map (h : K.Over S) (h' : K'.Over S) {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : f.over S) (hg : g.over S) :
    (K.map K' f g).over S :=
  h.inv.comp ((grid_over hf hg).comp h'.hom)

theorem Over.mono (h : K.Over S) (le : S ≤ T) : K.Over T :=
  ⟨fun i j => le (h.hom i j), fun i j => le (h.inv i j)⟩

attribute [reassoc] Tight.inv_hom Tight.hom_inv

namespace Tight
variable (h : K.Tight)
include h

@[reassoc] theorem grid_hom : grid (𝟙 X) (𝟙 Y) ≫ K.hom = K.hom := by
  rw [← h.hom_inv, Category.assoc, h.inv_hom, Category.comp_id]

@[reassoc] theorem inv_grid : K.inv ≫ grid (𝟙 X) (𝟙 Y) = K.inv := by
  rw [← h.hom_inv, h.inv_hom_assoc]

theorem map_id : K.map K (𝟙 X) (𝟙 Y) = 𝟙 Z := by rw [map, h.grid_hom, h.inv_hom]

@[reassoc] theorem hom_map (K' : Knot X' Y' Z')
    (hc : Cross S T U) (hx : X.over S) (f : X ⟶ X') {g : Y ⟶ Y'} (hg : g.over T) :
    K.hom ≫ K.map K' f g = grid f g ≫ K'.hom := by
  rw [map, h.hom_inv_assoc, grid_comp_assoc _ _ hc hx.id hg, Category.id_comp, Category.id_comp]

@[reassoc] theorem map_inv (K' : Knot X' Y' Z')
    (hc : Cross S T U) (hy : Y.over T) {f : X' ⟶ X} (hf : f.over S) (g : Y' ⟶ Y) :
    K'.map K f g ≫ K.inv = K'.inv ≫ grid f g := by
  rw [map, Category.assoc, Category.assoc, h.hom_inv, grid_comp _ _ hc hf hy.id,
    Category.comp_id, Category.comp_id]

theorem epi_hom : Epi K.hom := epi_of_epi_fac h.inv_hom
theorem mono_inv : Mono K.inv := mono_of_mono_fac h.inv_hom

theorem ext {L : Knot X Y Z} (h' : L.Tight) (e : K.hom = L.hom) : K = L := by
  have := h.epi_hom
  exact Knot.ext e ((cancel_epi K.hom).mp (by rw [h.hom_inv,e,h'.hom_inv]))

end Tight

@[reassoc] theorem Tight.map_comp (h : K'.Tight) (K : Knot X Y Z) (K'' : Knot X'' Y'' Z'')
    (hc : Cross S T U) (hx : X'.over S)
    {f : X ⟶ X'} (hf : f.over S) {g : Y ⟶ Y'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''} (hg : g'.over T) :
    K.map K' f g ≫ K'.map K'' f' g' = K.map K'' (f ≫ f') (g ≫ g') := by
  rw [map, Category.assoc, Category.assoc, h.hom_map K'' hc hx f' hg, grid_comp_assoc _ _ hc hf hg]
  rfl

@[reassoc] theorem Tight.map_comp' (h : K'.Tight) (K : Knot X Y Z) (K'' : Knot X'' Y'' Z'')
    (hc : Cross S T U) (hy : Y'.over T)
    {f : X ⟶ X'} (hf : f.over S) {g : Y ⟶ Y'} {f' : X' ⟶ X''} {g' : Y' ⟶ Y''} (hg : g'.over T) :
    K.map K' f g ≫ K'.map K'' f' g' = K.map K'' (f ≫ f') (g ≫ g') := by
  change _ ≫ K'.inv ≫ _ = _
  rw [h.map_inv_assoc K hc hy hf, grid_comp_assoc _ _ hc hf hg]
  rfl


namespace Tight

variable (h : K.Tight)
include h

/-- Tensor of inputs. Definitionally Kronecker in any crossed supports.
Can recover it even without support assumptions. -/
@[instance_reducible] def prod : Raw R :=
  Raw.mk (X.shape * Y.shape) (mkron X.proj Y.proj) (by
    have e := h.grid_hom_assoc K.inv
    rw [h.hom_inv] at e
    exact congrArg Hom.matrix e)

/-- Isomorphism given literally by the coordinate matrices. -/
def iso : h.prod ≅ Z where
  hom := Raw.hom K.hom.matrix (congrArg Hom.matrix h.grid_hom) K.hom.left_matrix
  inv := Raw.hom K.inv.matrix K.inv.right_matrix (congrArg Hom.matrix h.inv_grid)
  hom_inv_id := Hom.ext_matrix (by have a := congrArg Hom.matrix h.hom_inv; exact a)
  inv_hom_id := Hom.ext_matrix (congrArg Hom.matrix h.inv_hom)

@[simp] theorem iso_hom_matrix : h.iso.hom.matrix = K.hom.matrix := rfl
@[simp] theorem iso_inv_matrix : h.iso.inv.matrix = K.inv.matrix := rfl

end Tight

/-- Postcompose (normally with an iso). -/
def post (K : Knot X Y Z) (f : Z ⟶ Z') (g : Z' ⟶ Z) : Knot X Y Z' :=
  ⟨K.hom ≫ f, g ≫ K.inv⟩

theorem Tight.post (h : K.Tight) {f : Z ⟶ Z'} {g : Z' ⟶ Z}
    (e : f ≫ g = 𝟙 _) (e' : g ≫ f = 𝟙 _) :
    (K.post f g).Tight := by constructor <;> simp [Knot.post,e',h.inv_hom_assoc,
      reassoc_of% e,h.hom_inv]


theorem Over.post (h : K.Over S) {f : Z ⟶ Z'} {g : Z' ⟶ Z}
    (hf : f.over S) (hg : g.over S) :
    (K.post f g).Over S := ⟨h.hom.comp hf, hg.comp h.inv⟩

/-- Special case: the knot merely relabels coordinates. -/
structure Label (K : Knot X Y Z) where
  tight : K.Tight
  e : (X.shape * Y.shape : Shape) ≃ Z.shape
  hom (z p) : K.hom.matrix z p = Z.proj z (e p)
  inv (p z) : K.inv.matrix p z = Z.proj (e p) z

namespace Label
variable (l : K.Label) (l' : K'.Label)

theorem proj (p q) :
    Z.proj (l.e p) (l.e q) = X.proj p.1 q.1 * Y.proj p.2 q.2 := by
  rw [← Z.proj_idem]
  have e := congrArg (fun f => Hom.matrix f p q) l.tight.hom_inv
  simpa only [Hom.matrix_comp, Matrix.mul_apply, l.hom, l.inv] using! e

include l
theorem over (h : Z.over S) : K.Over S :=
  ⟨fun _ _ => by rw [l.hom]; apply h, fun _ _ => by rw [l.inv]; apply h⟩


theorem proj_over (hx : X.over S) (hy : Y.over S) : Z.over S := by
  intro i j
  obtain ⟨p,rfl⟩ := l.e.surjective i
  obtain ⟨q,rfl⟩ := l.e.surjective j
  rw [proj]
  exact S.mul_mem (hx ..) (hy ..)

theorem comp_hom (f : Z ⟶ Z') (z p) :
    (K.hom ≫ f).matrix z p = f.matrix z (l.e p) := by
  simpa only [Hom.matrix_comp, Matrix.mul_apply, l.hom] using
    congrArg (fun a => a z (l.e p)) f.right_matrix

theorem comp_inv (f : Z' ⟶ Z) (p z) :
    (f ≫ K.inv).matrix p z = f.matrix (l.e p) z := by
  simpa only [Hom.matrix_comp, Matrix.mul_apply, l.inv] using
    congrArg (fun a => a (l.e p) z) f.left_matrix

theorem map (hc : Cross S T U) (hx : X.over S) (hy : Y'.over T)
    {f : X ⟶ X'} {g : Y ⟶ Y'} (hf : f.over S) (hg : g.over T) (p q) :
    (K.map K' f g).matrix (l'.e p) (l.e q) = f.matrix p.1 q.1 * g.matrix p.2 q.2 := by
  rw [← l'.comp_inv, ← l.comp_hom,
    l.tight.hom_map_assoc K' hc hx _ hg, l'.tight.hom_inv, grid_comp _ _ hc hf hy.id,
    Category.comp_id, Category.comp_id]
  rfl

end Label

section RawOver

variable {A : RawOver S} {B : RawOver T}
variable (hc : Cross S T U)

/-- Knot from an actual Kronecker isomorphism. -/
def ofIso (e : (hc.kron.obj A B).raw ≅ Z) : Knot A.raw B.raw Z where
  hom := Raw.hom e.hom.matrix (Matrix.mul_one _) e.hom.left_matrix
  inv := Raw.hom e.inv.matrix e.inv.right_matrix (Matrix.one_mul _)

theorem tight_ofIso (e : (hc.kron.obj A B).raw ≅ Z) : (ofIso hc e).Tight where
  inv_hom := by have a := congrArg Hom.matrix e.inv_hom_id; exact Hom.ext_matrix a
  hom_inv := by have a := congrArg Hom.matrix e.hom_inv_id; exact Hom.ext_matrix a

def label_refl (A : RawOver S) (B : RawOver T) :
    (ofIso hc (A := A) (B := B) (Iso.refl _)).Label where
  tight := tight_ofIso ..
  e := Equiv.refl _
  hom _ _ := rfl
  inv _ _ := rfl

variable {A' : RawOver S} {B' : RawOver T}

theorem map_ofIso (e : (hc.kron.obj A B).raw ≅ Z) (e' : (hc.kron.obj A' B').raw ≅ Z')
    (f : A ⟶ A') (g : B ⟶ B') :
    (ofIso hc e).map (ofIso hc e') f.raw g.raw =
      e.inv ≫ (hc.kron.map f g).raw ≫ e'.hom := rfl

end RawOver

end Knot

namespace Knot

variable {I : Type} (L : Plot R) (b : Budget I)
variable {X Y Z X' Y' Z' : I → Raw R}
variable (K : ∀ i, Knot (X i) (Y i) (Z i))
variable (K' : ∀ i, Knot (X' i) (Y' i) (Z' i))

structure Tame : Prop where
  hom : L.Good b (VP.matrices fun i => (K i).hom)
  inv : L.Good b (VP.matrices fun i => (K i).inv)

variable {K K' L b}

theorem Tame.reindex (h : Tame L b K) {J : Type} (r : J → I) {c} (hle : (b.comp r).Le c) :
    Tame L c (fun j => K (r j)) :=
  ⟨h.hom.reindex r hle, h.inv.reindex r hle⟩

theorem Tame.cover {α : Type*} [Finite α] (s : α → Set I) (hc : ∀ i, ∃ a, i ∈ s a)
    (h : ∀ a, Tame L (b.comp Subtype.val) (fun i : s a => K i)) :
    Tame L b K :=
  ⟨.cover s hc (fun a => (h a).hom), .cover s hc (fun a => (h a).inv)⟩

theorem Tame.map (h : Tame L b K) (h' : Tame L b K')
    {f : ∀ i, X i ⟶ X' i} {g : ∀ i, Y i ⟶ Y' i}
    (hf : L.Good b (VP.matrices f)) (hg : L.Good b (VP.matrices g)) :
    L.Good b (VP.matrices fun i => (K i).map (K' i) (f i) (g i)) :=
  (h'.hom.mul (hf.kron hg)).mul h.inv

theorem Tame.proj (h : Tame L b K) (ht : ∀ i, (K i).Tight) :
    L.Good b (VP.pmatrix Z) :=
  (h.hom.mul h.inv).congr (fun i => congrArg Proj.Hom.matrix (ht i).inv_hom)

theorem Tame.post (h : Tame L b K) {f : ∀ i, Z i ⟶ Z' i} {g : ∀ i, Z' i ⟶ Z i}
    (hf : L.Good b (VP.matrices f)) (hg : L.Good b (VP.matrices g)) :
    Tame L b (fun i => (K i).post (f i) (g i)) :=
  ⟨hf.mul h.hom,h.inv.mul hg⟩

theorem Tame.of_label (l : ∀ i, (K i).Label)
    (hz : L.Good b (VP.pmatrix Z)) :
    Tame L b K := by
  constructor
  · refine .test hz.row (hz.col.of_le fun i => (Fintype.card_congr (l i).e).le) ?_
    intro J r u v
    exact (hz.entry_reindex r .rfl u (fun i => (l _).e (v i))).congr (fun _ => ((l _).hom ..).symm)
  · refine .test (hz.row.of_le fun i => (Fintype.card_congr (l i).e).le) hz.col ?_
    intro J r u v
    exact (hz.entry_reindex r .rfl (fun i => (l _).e (u i)) v).congr (fun _ => ((l _).inv ..).symm)

theorem Label.good (l : ∀ i, (K i).Label)
    (hx : L.Good b (VP.pmatrix X)) (hy : L.Good b (VP.pmatrix Y)) :
    L.Good b (VP.pmatrix Z) := by
  have d : b.Fits (fun i => (Z i).shape) :=
    (hx.kron hy).row.of_le fun i => (Fintype.card_congr (l i).e).ge
  refine .test d d ?_
  intro J r u v
  refine ((hx.kron hy).entry_reindex r .rfl (fun i => (l _).e.symm (u i))
    (fun i => (l _).e.symm (v i))).congr (fun i => ?_)
  have := (l (r i)).proj ((l _).e.symm (u i)) ((l _).e.symm (v i))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  exact this.symm

end Knot
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
