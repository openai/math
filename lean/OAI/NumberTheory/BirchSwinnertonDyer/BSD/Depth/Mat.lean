module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Depth.Shape
public import OAI.NumberTheory.BirchSwinnertonDyer.TopCat
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v u

namespace BSD.Depth

/-!
# Depth matrices

`Mat X Y` is the matrix of arrows from the sequence `X` to `Y`;
the **first coordinate is output**, as for column-vector linear algebra.
Use `Mat.of` to construct (keeps `Mat` as head type). Composition is
`F.comp G` in diagrammatic order first `F`, then `G`, with entries
`∑' k, F k j ≫ G i k`. Composition laws need summability.

Apart from composition, these are ordinary pointwise additive groups,
modules and topological spaces, independent of depth control predicates.
-/

variable {C : Type u} [Category.{v} C]

structure Mat (X Y : DSeq C) : Type v where
  of ::
  ent : ∀ (i : Y.ι) (j : X.ι), X.obj j ⟶ Y.obj i

namespace Mat

variable {X Y Z W : DSeq C} {R I : Type*}

instance : CoeFun (Mat X Y) (fun _ => ∀ (i : Y.ι) (j : X.ι), X.obj j ⟶ Y.obj i) :=
  ⟨ent⟩

theorem ent_injective : Function.Injective (ent (X:=X) (Y:=Y)) := by
  rintro ⟨f⟩ ⟨g⟩ h; cases h; rfl

@[simp] theorem of_apply (f : ∀ (i : Y.ι) (j : X.ι), X.obj j ⟶ Y.obj i) (i j) :
    of f i j = f i j := rfl

@[ext] theorem ext {F G : Mat X Y} (h : ∀ i j, F i j = G i j) : F = G :=
  ent_injective (funext fun i => funext (h i))

variable [Preadditive C]

instance : AddCommGroup (Mat X Y) := by
  letI : Zero (Mat X Y) := ⟨⟨0⟩⟩
  letI : Add (Mat X Y) := ⟨fun f g => ⟨f.ent + g.ent⟩⟩
  letI : Neg (Mat X Y) := ⟨fun f => ⟨-f.ent⟩⟩
  letI : Sub (Mat X Y) := ⟨fun f g => ⟨f.ent - g.ent⟩⟩
  letI : SMul ℕ (Mat X Y) := ⟨fun n f => ⟨n • f.ent⟩⟩
  letI : SMul ℤ (Mat X Y) := ⟨fun n f => ⟨n • f.ent⟩⟩
  exact Function.Injective.addCommGroup ent ent_injective
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

def entAddHom : Mat X Y →+ (∀ i j, X.obj j ⟶ Y.obj i) :=
  ⟨⟨ent,rfl⟩, fun _ _ => rfl⟩

instance [Semiring R] [Linear R C] : Module R (Mat X Y) := by
  letI : SMul R (Mat X Y) := ⟨fun r f => ⟨r • f.ent⟩⟩
  exact Function.Injective.module R entAddHom ent_injective (fun _ _ => rfl)

@[simp] theorem zero_apply (i j) : (0 : Mat X Y) i j = 0 := rfl

@[simp] theorem add_apply (F G : Mat X Y) (i j) : (F + G) i j = F i j + G i j := rfl

@[simp] theorem neg_apply (F : Mat X Y) (i j) : (-F) i j = -F i j := rfl

@[simp] theorem sub_apply (F G : Mat X Y) (i j) : (F - G) i j = F i j - G i j := rfl

@[simp] theorem smul_apply [Semiring R] [Linear R C] (r : R) (F : Mat X Y) (i j) :
    (r • F) i j = r • F i j := rfl

@[simp] theorem nsmul_apply (n : ℕ) (F : Mat X Y) (i j) : (n • F) i j = n • F i j := rfl

@[simp] theorem zsmul_apply (n : ℤ) (F : Mat X Y) (i j) : (n • F) i j = n • F i j := rfl

def entry (i : Y.ι) (j : X.ι) : Mat X Y →+ (X.obj j ⟶ Y.obj i) where
  toFun F := F i j
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem entry_apply (i j) (F : Mat X Y) : entry i j F = F i j := rfl

@[simp] theorem sum_apply (s : Finset I) (F : I → Mat X Y) (i j) :
    (∑ a ∈ s, F a) i j = ∑ a ∈ s, F a i j :=
  map_sum (entry i j) F s

section diag

variable {S : Shape} {x y : S.ι → C}

open Classical in
def diag (f : ∀ i, x i ⟶ y i) : Mat ⟨S,x⟩ ⟨S,y⟩ :=
  of fun i j => if h : i = j then h ▸ f i else 0

@[simp] theorem diag_self (f : ∀ i, x i ⟶ y i) (i : S.ι) : diag f i i = f i := by
  simp [diag]

@[simp] theorem diag_ne (f : ∀ i, x i ⟶ y i) {i j : S.ι} (h : i ≠ j) : diag f i j = 0 := by
  simp [diag, h]

end diag

def id (X : DSeq C) : Mat X X := diag fun i => 𝟙 (X.obj i)

@[simp] theorem id_self (i : X.ι) : id X i i = 𝟙 (X.obj i) := diag_self _ _

@[simp] theorem id_ne {i j : X.ι} (h : i ≠ j) : id X i j = 0 := diag_ne _ h

variable [∀ a b : C, TopologicalSpace (a ⟶ b)]

instance : TopologicalSpace (Mat X Y) := TopologicalSpace.induced ent inferInstance

open Filter Topology

omit [Preadditive C] in
theorem embedding_ent : IsEmbedding (ent (X:=X) (Y:=Y)) :=
  ⟨⟨rfl⟩, ent_injective⟩

omit [Preadditive C] in
theorem tendsto_iff {F : I → Mat X Y} {G : Mat X Y} {l : Filter I} :
    Tendsto F l (𝓝 G) ↔ ∀ i j, Tendsto (fun a => F a i j) l (𝓝 (G i j)) :=
  embedding_ent.tendsto_nhds_iff.trans
    (tendsto_pi_nhds.trans (forall_congr' (fun _ => tendsto_pi_nhds)))

theorem hasSum_iff {F : I → Mat X Y} {G : Mat X Y} {L : SummationFilter I} :
    HasSum F G L ↔ ∀ i j, HasSum (fun a => F a i j) (G i j) L := by
  simp only [HasSum, tendsto_iff, sum_apply]

theorem summable_iff {F : I → Mat X Y} {L : SummationFilter I} :
    Summable F L ↔ ∀ i j, Summable (fun a => F a i j) L :=
  ⟨by rintro ⟨G,h⟩ i j; exact (hasSum_iff.mp h i j).summable, by
    intro h
    exact ⟨of fun i j => ∑'[L] a, F a i j, hasSum_iff.mpr fun i j => (h i j).hasSum⟩⟩

instance [IsTopCat C] : T2Space (Mat X Y) :=
  embedding_ent.t2Space

instance [IsTopCat C] : IsTopologicalAddGroup (Mat X Y) :=
  _root_.Topology.IsInducing.isTopologicalAddGroup entAddHom embedding_ent.isInducing

/-- Infinite matrix composition (used under `Pair`). -/
def comp (F : Mat X Y) (G : Mat Y Z) : Mat X Z :=
  of fun i j => ∑' k, F k j ≫ G i k

theorem comp_apply (F : Mat X Y) (G : Mat Y Z) (i j) :
    F.comp G i j = ∑' k, F k j ≫ G i k := rfl

/-- Summability for a matrix composition. -/
def Pair (F : Mat X Y) (G : Mat Y Z) : Prop :=
  ∀ i j, Summable (fun k => F k j ≫ G i k)

/-- Evidence for the value of a matrix composition. -/
def HasComp (F : Mat X Y) (G : Mat Y Z) (K : Mat X Z) : Prop :=
  ∀ i j, HasSum (fun k => F k j ≫ G i k) (K i j)

/-- Triple summability. Middle indices ordered input to output. -/
def Triple (F : Mat X Y) (G : Mat Y Z) (H : Mat Z W) : Prop :=
  ∀ i j, Summable (fun p : Y.ι × Z.ι => F p.1 j ≫ G p.2 p.1 ≫ H i p.2)

variable {F F' : Mat X Y} {G G' : Mat Y Z} {K K' : Mat X Z} {H : Mat Z W}

theorem Pair.hasComp (h : F.Pair G) : F.HasComp G (F.comp G) :=
  fun i j => (h i j).hasSum

theorem HasComp.pair (h : F.HasComp G K) : F.Pair G :=
  fun i j => (h i j).summable

theorem HasComp.eq [IsTopCat C] (h : F.HasComp G K) : F.comp G = K :=
  ext fun i j => (h i j).tsum_eq

@[simp] theorem zero_comp (G : Mat Y Z) : (0 : Mat X Y).comp G = 0 := by
  ext; simp [comp_apply]

@[simp] theorem comp_zero (F : Mat X Y) : F.comp (0 : Mat Y Z) = 0 := by
  ext; simp [comp_apply]

section diag

variable {S : Shape} {x y : S.ι → C}

@[simp] theorem diag_comp_apply (f : ∀ i, x i ⟶ y i) (G : Mat ⟨S,y⟩ Z) (i j) :
    (diag f).comp G i j = f j ≫ G i j := by
  rw [comp_apply, tsum_eq_single j, diag_self]
  intro k h
  rw [diag_ne _ h, Limits.zero_comp]

@[simp] theorem comp_diag_apply (F : Mat X ⟨S,x⟩) (g : ∀ i, x i ⟶ y i) (i j) :
    F.comp (diag g) i j = F i j ≫ g i := by
  rw [comp_apply, tsum_eq_single i, diag_self]
  intro k h
  rw [diag_ne _ h.symm, Limits.comp_zero]

theorem pair_diag_left (f : ∀ i, x i ⟶ y i) (G : Mat ⟨S,y⟩ Z) :
    (diag f).Pair G := by
  intro i j
  apply (hasSum_single j _).summable
  intro k h
  rw [diag_ne _ h, Limits.zero_comp]

theorem pair_diag_right (F : Mat X ⟨S,x⟩) (g : ∀ i, x i ⟶ y i) :
    F.Pair (diag g) := by
  intro i j
  apply (hasSum_single i _).summable
  intro k h
  rw [diag_ne _ h.symm, Limits.comp_zero]

end diag

@[simp] theorem id_comp (F : Mat X Y) : (id X).comp F = F := by
  apply ext; intro i j
  rw [id, diag_comp_apply, Category.id_comp]

@[simp] theorem comp_id (F : Mat X Y) : F.comp (id Y) = F := by
  apply ext; intro i j
  rw [id, comp_diag_apply, Category.comp_id]

theorem pair_id_left (F : Mat X Y) : (id X).Pair F := pair_diag_left _ _

theorem pair_id_right (F : Mat X Y) : F.Pair (id Y) := pair_diag_right _ _

variable [IsTopCat C]

theorem tsum_apply {F : I → Mat X Y} (h : Summable F) (i j) :
    (∑' a, F a) i j = ∑' a, F a i j :=
  (hasSum_iff.mp h.hasSum i j).tsum_eq.symm

@[simp] theorem neg_comp (F : Mat X Y) (G : Mat Y Z) :
    (-F).comp G = -(F.comp G) := by
  ext; simp [comp_apply, tsum_neg]

@[simp] theorem comp_neg (F : Mat X Y) (G : Mat Y Z) :
    F.comp (-G) = -(F.comp G) := by
  ext; simp [comp_apply, tsum_neg]

theorem add_comp (h : F.Pair G) (h' : F'.Pair G) :
    (F + F').comp G = F.comp G + F'.comp G := by
  ext i j
  simp only [comp_apply, add_apply, Preadditive.add_comp, (h i j).tsum_add (h' i j)]

theorem comp_add (h : F.Pair G) (h' : F.Pair G') :
    F.comp (G + G') = F.comp G + F.comp G' := by
  ext i j
  simp only [comp_apply, add_apply, Preadditive.comp_add, (h i j).tsum_add (h' i j)]

theorem smul_comp [Semiring R] [Linear R C] (r : R) (h : F.Pair G) :
    (r • F).comp G = r • F.comp G := by
  ext i j
  simp only [comp_apply, smul_apply, Linear.smul_comp]
  exact ((h i j).hasSum.const_smul r).tsum_eq

theorem comp_smul [Semiring R] [Linear R C] (r : R) (h : F.Pair G) :
    F.comp (r • G) = r • F.comp G := by
  ext i j
  simp only [comp_apply, smul_apply, Linear.comp_smul]
  exact ((h i j).hasSum.const_smul r).tsum_eq

def comp₃ (F : Mat X Y) (G : Mat Y Z) (H : Mat Z W) : Mat X W :=
  of fun i j => ∑' p : Y.ι × Z.ι, F p.1 j ≫ G p.2 p.1 ≫ H i p.2

theorem Triple.right (t : F.Triple G H) (h : G.Pair H) :
    F.HasComp (G.comp H) (comp₃ F G H) :=
  fun i j => (t i j).hasSum.prod_fiberwise (fun k => (h.hasComp i k).pre _)

theorem Triple.left (t : F.Triple G H) (h : F.Pair G) :
    (F.comp G).HasComp H (comp₃ F G H) := by
  intro i j
  apply ((Equiv.prodComm _ _).hasSum_iff.mpr (t i j).hasSum).prod_fiberwise
  intro k
  simpa only [Category.assoc] using! (h.hasComp k j).post (H i k)

theorem Triple.assoc (t : F.Triple G H) (h : F.Pair G) (h' : G.Pair H) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  (t.left h).eq.trans (t.right h').eq.symm

end Mat

end BSD.Depth

end OAI.NumberTheory.BirchSwinnertonDyer
