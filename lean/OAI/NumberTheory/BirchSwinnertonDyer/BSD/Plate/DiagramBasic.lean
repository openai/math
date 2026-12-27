module
public import Mathlib.Algebra.Module.NatInt
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.DMat
public import Mathlib.Algebra.Ring.Int.Parity

/-!
# Integral chain diagrams

A finite family of objects in a category, with integer degrees, and a differential
given by formal integral combinations of arrows. Think of a cochain complex after
contravariant realization: the differential's arrows in the category go from
degree `n+1` to degree `n`.

Morphisms are closed homogeneous formal matrices. In degree zero this gives
a category (we give the elementary category laws directly rather than
installing a category instance). We write `D ⟶ᵈ E` for degree zero and `D.Hom E k` in general.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory

universe v v' v'' u u' u''

namespace BSD.Plate

namespace Dia

namespace Index

/-- Tag allowing optimization for singleton and pair diagrams: evaluations can compute
strictly to the single component or the fiber of an arrow, respectively. -/
inductive Mode : {I : Type} → (I → ℤ) → Type 1
| unit : Mode (fun _ : Unit => 0)
| pair : Mode (Sum.elim (fun _ : Unit => 1) (fun _ : Unit => 0))
| many {I : Type} {deg : I → ℤ} : Mode deg

end Index

/-- Finite degree index. -/
structure Index where
  I : Type
  [finite : Finite I]
  deg : I → ℤ
  mode : Index.Mode deg

attribute [instance] Index.finite

@[instance_reducible] def Index.unit : Index where
  I := Unit
  deg _ := 0
  mode := .unit

@[instance_reducible] def Index.many (I : Type) [Finite I] (deg : I → ℤ) : Index where
  I := I
  deg := deg
  mode := .many

/-- Sign as an integer (useful for scalar multiplication with strict formulas on words). -/
def sg (k : ℤ) : ℤ := if Even k then 1 else -1

@[simp] lemma sg_zero : sg 0 = 1 := by simp [sg]
@[simp] lemma sg_one : sg 1 = -1 := by simp [sg]
@[simp] lemma sg_neg (k : ℤ) : sg (-k) = sg k := by simp [sg]

lemma sg_add (k l : ℤ) : sg (k+l) = sg k * sg l := by
  by_cases h : Even k <;> by_cases h' : Even l <;> simp [sg, Int.even_add, h, h']

lemma sg_sub (k l : ℤ) : sg (k-l) = sg k * sg l := by
  rw [sub_eq_add_neg, sg_add, sg_neg]

@[simp] lemma sg_add_one (k : ℤ) : sg (k+1) = -sg k := by simp [sg_add]

@[simp] lemma sg_mul_self (k : ℤ) : sg k * sg k = 1 := by
  rw [← sg_sub, sub_self, sg_zero]

lemma sg_smul {M : Type*} [AddCommGroup M] (k : ℤ) (x : M) :
    sg k • x = if Even k then x else -x := by
  by_cases h : Even k <;> simp [sg,h]

@[simp] lemma sg_smul_sg {M : Type*} [AddCommGroup M] (k : ℤ) (x : M) :
    sg k • sg k • x = x := by rw [← mul_smul, sg_mul_self, one_smul]

end Dia

/-- Formal integral chain diagram in a category. -/
structure Dia (C : Type u) [Category.{v} C] where
  shape : Dia.Index
  X : shape.I → C
  δ : DMat X X
  δ_deg : δ.Deg shape.deg shape.deg 1
  δδ : δ ≫ₘ δ = 0

variable {C : Type u} {C' : Type u'} {C'' : Type u''}
  [Category.{v} C] [Category.{v'} C'] [Category.{v''} C'']

namespace Dia

abbrev I (D : Dia C) := D.shape.I
abbrev deg (D : Dia C) : D.I → ℤ := D.shape.deg

/-- Closed homogeneous morphism. The degree is that induced on cochains via pullback. -/
structure Hom (D E : Dia C) (k : ℤ) where
  mat : DMat D.X E.X
  deg : mat.Deg D.deg E.deg k
  closed : D.δ ≫ₘ mat = sg k • mat ≫ₘ E.δ

end Dia

scoped notation:10 D:11 " ⟶ᵈ " E:10 => Dia.Hom D E 0

variable {D E K L : Dia C} {k l m n : ℤ}

namespace Dia

/-- Trivial abbreviation. -/
abbrev ProofField (p : Prop) := p

/-- The same proof with an abbrev at the head of its type.
A defeq performance hint when constructing a structure:
in a later defeq check between structures, the proof fields go via proof irrelevance
and then a delta step comparing wrapped types. May increase the chance that
memoization kicks in for repeating comparisons on the data fields. -/
theorem proofField (p : Prop) (hp : p) : ProofField p := hp

abbrev quick (s : Index) (X : s.I → C)
    (δ : DMat X X) (dg : δ.Deg s.deg s.deg 1) (dd : δ ≫ₘ δ = 0) : Dia C :=
  ⟨s, X, δ, proofField _ dg, proofField _ dd⟩

abbrev Hom.quick {D E : Dia C} {k : ℤ}
    (m : DMat D.X E.X) (dg : m.Deg D.deg E.deg k)
    (cl : D.δ ≫ₘ m = sg k • m ≫ₘ E.δ) : D.Hom E k :=
  ⟨m, proofField _ dg, proofField _ cl⟩

namespace Hom

@[ext] lemma ext {f g : D.Hom E k} (h : f.mat = g.mat) : f = g := by
  cases f; cases g; congr

/-- Recast a morphism in an equal degree, keeping its matrix definitionally. -/
@[instance_reducible] def rez (f : D.Hom E k) (l : ℤ) (h : k = l) : D.Hom E l :=
  .quick f.mat (f.deg.of_eq h) (by rw [← h, f.closed])

lemma closed₀ (f : D.Hom E 0) : D.δ ≫ₘ f.mat = f.mat ≫ₘ E.δ := by
  simpa using f.closed

lemma closed' (f : D.Hom E k) : f.mat ≫ₘ E.δ = sg k • D.δ ≫ₘ f.mat := by
  rw [f.closed, sg_smul_sg]

/-- Composition (first `f`, then `g`). -/
@[instance_reducible] def seq (f : D.Hom E k) (g : E.Hom K l) : D.Hom K (k+l) :=
  .quick (f.mat ≫ₘ g.mat) (f.deg.seq g.deg) <| by
    rw [← DMat.seq_assoc, f.closed, DMat.zsmul_seq, DMat.seq_assoc, g.closed,
      DMat.seq_zsmul, DMat.seq_assoc, sg_add, mul_smul]

end Hom

@[instance_reducible] def id (D : Dia C) : D.Hom D 0 :=
  .quick (DMat.id D.X) .id (by simp)

namespace Hom

@[simp] lemma mat_rez (f : D.Hom E k) (l) (h : k = l) :
    (f.rez l h).mat = f.mat := rfl

@[simp] lemma mat_seq (f : D.Hom E k) (g : E.Hom K l) :
    (f.seq g).mat = f.mat ≫ₘ g.mat := rfl

@[simp] lemma mat_id (D : Dia C) : D.id.mat = DMat.id _ := rfl

@[instance_reducible] def pre (g : E.Hom K k) (f : D ⟶ᵈ E) : D.Hom K k :=
  (f.seq g).rez k (zero_add k)

@[instance_reducible] def post (f : D.Hom E k) (g : E ⟶ᵈ K) : D.Hom K k :=
  (f.seq g).rez k (add_zero k)

end Hom
end Dia

/-- Composition with a degree-zero map on the right. -/
scoped infixr:80 " ≫ᵈ " => Dia.Hom.post

namespace Dia
namespace Hom

@[simp] lemma mat_pre (g : E.Hom K k) (f : D ⟶ᵈ E) :
    (g.pre f).mat = f.mat ≫ₘ g.mat := rfl

@[simp] lemma mat_post (f : D.Hom E k) (g : E ⟶ᵈ K) :
    (f.post g).mat = f.mat ≫ₘ g.mat := rfl

@[simp] lemma pre_id (g : E.Hom K k) : g.pre E.id = g := by apply ext; simp
@[simp] lemma post_id (f : D.Hom E k) : f.post E.id = f := by apply ext; simp

lemma seq_assoc (f : D.Hom E k) (g : E.Hom K l) (h : K.Hom L m) :
    ((f.seq g).seq h).rez _ (add_assoc ..) = f.seq (g.seq h) := by apply ext; simp

/-- Construct a degree-zero morphism. -/
abbrev quick₀ (mat : DMat D.X E.X) (deg : mat.Deg D.deg E.deg 0)
    (closed : D.δ ≫ₘ mat = mat ≫ₘ E.δ) : D ⟶ᵈ E :=
  .quick mat deg (by simpa)

@[instance_reducible] def mk₀ (mat : DMat D.X E.X) (deg : mat.Deg D.deg E.deg 0)
    (closed : D.δ ≫ₘ mat = mat ≫ₘ E.δ) : D ⟶ᵈ E := quick₀ mat deg closed

section Add

lemma mat_injective : Function.Injective (fun f : D.Hom E k => f.mat) :=
  fun _ _ h => ext h

instance : Zero (D.Hom E k) :=
  ⟨⟨0, .zero, by simp⟩⟩

instance : Add (D.Hom E k) :=
  ⟨fun f g => ⟨f.mat + g.mat, f.deg.add g.deg, by simp [f.closed, g.closed, smul_add]⟩⟩

instance : Neg (D.Hom E k) :=
  ⟨fun f => ⟨-f.mat, f.deg.neg, by simp [f.closed]⟩⟩

instance : Sub (D.Hom E k) :=
  ⟨fun f g => ⟨f.mat - g.mat, f.deg.sub g.deg, by simp [f.closed, g.closed, smul_sub]⟩⟩

instance : SMul ℕ (D.Hom E k) :=
  ⟨fun n f => ⟨n • f.mat, f.deg.nsmul n, by rw [DMat.seq_nsmul, DMat.nsmul_seq,
    f.closed, smul_comm n]⟩⟩

instance : SMul ℤ (D.Hom E k) :=
  ⟨fun n f => ⟨n • f.mat, f.deg.zsmul n, by rw [DMat.seq_zsmul, DMat.zsmul_seq,
    f.closed, smul_comm n]⟩⟩

instance : AddCommGroup (D.Hom E k) :=
  mat_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

@[simp] lemma mat_zero :
    (0 : D.Hom E k).mat = 0 := rfl

@[simp] lemma mat_add (x y : D.Hom E k) :
    (x + y).mat = x.mat + y.mat := rfl

@[simp] lemma mat_neg (x : D.Hom E k) :
    (-x).mat = -x.mat := rfl

@[simp] lemma mat_sub (x y : D.Hom E k) :
    (x - y).mat = x.mat - y.mat := rfl

@[simp] lemma mat_nsmul (n : ℕ) (x : D.Hom E k) :
    (n • x).mat = n • x.mat := rfl

@[simp] lemma mat_zsmul (n : ℤ) (x : D.Hom E k) :
    (n • x).mat = n • x.mat := rfl

@[simp] lemma mat_sum {α : Type*} (s : Finset α) (f : α → D.Hom E k) :
    (∑ a ∈ s, f a).mat = ∑ a ∈ s, (f a).mat :=
  map_sum (AddMonoidHom.mk' mat mat_add) f s


@[simp] lemma zero_post (g : E ⟶ᵈ K) :
    (0 : D.Hom E k) ≫ᵈ g = 0 := rfl

@[simp] lemma add_post (x y : D.Hom E k) (g : E ⟶ᵈ K) :
    (x + y) ≫ᵈ g = x ≫ᵈ g + y ≫ᵈ g := rfl

@[simp] lemma neg_post (x : D.Hom E k) (g : E ⟶ᵈ K) :
    (-x) ≫ᵈ g = -(x ≫ᵈ g) := rfl

@[simp] lemma sub_post (x y : D.Hom E k) (g : E ⟶ᵈ K) :
    (x - y) ≫ᵈ g = x ≫ᵈ g - y ≫ᵈ g := rfl

@[simp] lemma nsmul_post (n : ℕ) (x : D.Hom E k) (g : E ⟶ᵈ K) :
    (n • x) ≫ᵈ g = n • x ≫ᵈ g := rfl

@[simp] lemma zsmul_post (n : ℤ) (x : D.Hom E k) (g : E ⟶ᵈ K) :
    (n • x) ≫ᵈ g = n • x ≫ᵈ g := rfl

@[simp] lemma post_zero (f : D.Hom E k) :
    f ≫ᵈ (0 : E ⟶ᵈ K) = 0 := by apply ext; simp

@[simp] lemma post_add (f : D.Hom E k) (x y : E ⟶ᵈ K) :
    f ≫ᵈ (x + y) = f ≫ᵈ x + f ≫ᵈ y := by apply ext; simp

@[simp] lemma post_neg (f : D.Hom E k) (x : E ⟶ᵈ K) :
    f ≫ᵈ (-x) = -(f ≫ᵈ x) := by apply ext; simp

@[simp] lemma post_sub (f : D.Hom E k) (x y : E ⟶ᵈ K) :
    f ≫ᵈ (x - y) = f ≫ᵈ x - f ≫ᵈ y := by apply ext; simp

@[simp] lemma post_nsmul (f : D.Hom E k) (n : ℕ) (x : E ⟶ᵈ K) :
    f ≫ᵈ (n • x) = n • f ≫ᵈ x := by apply ext; simp

@[simp] lemma post_zsmul (f : D.Hom E k) (n : ℤ) (x : E ⟶ᵈ K) :
    f ≫ᵈ (n • x) = n • f ≫ᵈ x := by apply ext; simp

lemma seq_add (f : D.Hom E k) (g h : E.Hom K l) :
    f.seq (g+h) = f.seq g + f.seq h := by apply ext; simp

lemma add_seq (f g : D.Hom E k) (h : E.Hom K l) :
    (f + g).seq h = f.seq h + g.seq h := rfl

end Add

@[simp] lemma id_post (f : D ⟶ᵈ E) : D.id ≫ᵈ f = f := by apply ext; simp

@[simp] lemma post_assoc (f : D.Hom E k) (g : E ⟶ᵈ K) (h : K ⟶ᵈ L) :
    (f ≫ᵈ g) ≫ᵈ h = f ≫ᵈ g ≫ᵈ h := by apply ext; simp

end Hom

/-- Isomorphism of diagrams. -/
structure Iso (D E : Dia C) where
  hom : D ⟶ᵈ E
  inv : E ⟶ᵈ D
  hom_inv : hom ≫ᵈ inv = D.id
  inv_hom : inv ≫ᵈ hom = E.id

namespace Iso

attribute [simp] hom_inv inv_hom

@[simp] lemma hom_inv_assoc (e : D.Iso E) (f : D ⟶ᵈ K) :
    e.hom ≫ᵈ e.inv ≫ᵈ f = f := by rw [← Hom.post_assoc, hom_inv, Hom.id_post]

@[simp] lemma inv_hom_assoc (e : D.Iso E) (f : E ⟶ᵈ K) :
    e.inv ≫ᵈ e.hom ≫ᵈ f = f := by rw [← Hom.post_assoc, inv_hom, Hom.id_post]

@[instance_reducible] def refl (D : Dia C) : D.Iso D :=
  ⟨D.id, D.id, by simp, by simp⟩

@[instance_reducible] def symm (e : D.Iso E) : E.Iso D :=
  ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

@[instance_reducible] def trans (e : D.Iso E) (e' : E.Iso K) : D.Iso K :=
  ⟨e.hom ≫ᵈ e'.hom, e'.inv ≫ᵈ e.inv, by simp, by simp⟩

@[ext] lemma ext {e e' : D.Iso E} (h : e.hom = e'.hom) : e = e' := by
  have : e.inv = e'.inv := by
    rw [← Hom.post_id e.inv, ← e'.hom_inv, ← h, inv_hom_assoc]
  cases e; cases e'; congr

@[simp] lemma hom_refl (D : Dia C) : (refl D).hom = D.id := rfl
@[simp] lemma inv_refl (D : Dia C) : (refl D).inv = D.id := rfl
@[simp] lemma hom_symm (e : D.Iso E) : e.symm.hom = e.inv := rfl
@[simp] lemma inv_symm (e : D.Iso E) : e.symm.inv = e.hom := rfl
@[simp] lemma hom_trans (e : D.Iso E) (e' : E.Iso K) :
    (e.trans e').hom = e.hom ≫ᵈ e'.hom := rfl
@[simp] lemma inv_trans (e : D.Iso E) (e' : E.Iso K) :
    (e.trans e').inv = e'.inv ≫ᵈ e.inv := rfl

abbrev quick (f : D ⟶ᵈ E) (g : E ⟶ᵈ D) (h₁ : f ≫ᵈ g = D.id) (h₂ : g ≫ᵈ f = E.id) :
    D.Iso E :=
  ⟨f, g, proofField _ h₁, proofField _ h₂⟩

@[instance_reducible] def ofMat (f : D ⟶ᵈ E) (g : DMat E.X D.X) (hg : g.Deg E.deg D.deg 0)
    (fg : f.mat ≫ₘ g = DMat.id _) (gf : g ≫ₘ f.mat = DMat.id _) : D.Iso E :=
  .quick f (.quick₀ g hg (by
    calc E.δ ≫ₘ g
        = g ≫ₘ f.mat ≫ₘ E.δ ≫ₘ g := by rw [← DMat.seq_assoc, gf, DMat.id_seq]
      _ = g ≫ₘ D.δ ≫ₘ f.mat ≫ₘ g := by rw [← DMat.seq_assoc f.mat, ← f.closed₀, DMat.seq_assoc]
      _ = g ≫ₘ D.δ := by rw [fg, DMat.seq_id])) (Hom.ext fg) (Hom.ext gf)

end Iso

section Map

/-- Apply a functor to a diagram. Repeated application agrees with applying a
composite functor **definitionally**. -/
@[instance_reducible] def map (D : Dia C) (F : C ⥤ C') : Dia C' :=
  quick D.shape (fun i => F.obj (D.X i)) (D.δ.map F)
    (D.δ_deg.map F)
    (by rw [← DMat.map_seq, D.δδ, DMat.map_zero])

@[instance_reducible] def Hom.map (f : D.Hom E k) (F : C ⥤ C') :
    (D.map F).Hom (E.map F) k :=
  .quick (f.mat.map F) (f.deg.map F) (by
    simpa only [DMat.map_seq, DMat.map_zsmul] using!
      congrArg (fun m => DMat.map m F) f.closed)

lemma X_map (D : Dia C) (F : C ⥤ C') (i) : (D.map F).X i = F.obj (D.X i) := rfl
lemma δ_map (D : Dia C) (F : C ⥤ C') : (D.map F).δ = D.δ.map F := rfl

lemma map_map (D : Dia C) (F : C ⥤ C') (G : C' ⥤ C'') :
    (D.map F).map G = D.map (F ⋙ G) := rfl

lemma map_identity (D : Dia C) : D.map (𝟭 _) = D := rfl

namespace Hom

lemma map_map (f : D.Hom E k) (F : C ⥤ C') (G : C' ⥤ C'') :
    (f.map F).map G = f.map (F ⋙ G) := rfl

lemma map_identity (f : D.Hom E k) : f.map (𝟭 _) = f := rfl

@[simp] lemma mat_map (f : D.Hom E k) (F : C ⥤ C') : (f.map F).mat = f.mat.map F := rfl

@[simp] lemma map_id (D : Dia C) (F : C ⥤ C') : D.id.map F = (D.map F).id :=
  ext (DMat.map_id ..)

@[simp] lemma map_seq (f : D.Hom E k) (g : E.Hom K l) (F : C ⥤ C') :
    (f.seq g).map F = (f.map F).seq (g.map F) :=
  ext (DMat.map_seq ..)

@[simp] lemma map_post (f : D.Hom E k) (g : E ⟶ᵈ K) (F : C ⥤ C') :
    (f ≫ᵈ g).map F = f.map F ≫ᵈ g.map F :=
  ext (DMat.map_seq ..)

lemma map_injective (F : C ⥤ C') [F.Faithful] :
    Function.Injective (fun f : D.Hom E k => f.map F) :=
  fun _ _ h => ext (DMat.map_injective F (congrArg Hom.mat h))

@[simp] lemma map_zero (F : C ⥤ C') :
    (0 : D.Hom E k).map F = 0 := rfl

@[simp] lemma map_add (x y : D.Hom E k) (F : C ⥤ C') :
    (x + y).map F = x.map F + y.map F := rfl

@[simp] lemma map_neg (x : D.Hom E k) (F : C ⥤ C') :
    (-x).map F = -x.map F := rfl

@[simp] lemma map_sub (x y : D.Hom E k) (F : C ⥤ C') :
    (x - y).map F = x.map F - y.map F := rfl

@[simp] lemma map_nsmul (n : ℕ) (x : D.Hom E k) (F : C ⥤ C') :
    (n • x).map F = n • x.map F := rfl

@[simp] lemma map_zsmul (n : ℤ) (x : D.Hom E k) (F : C ⥤ C') :
    (n • x).map F = n • x.map F := rfl

end Hom

@[instance_reducible] def Iso.map (e : D.Iso E) (F : C ⥤ C') :
    (D.map F).Iso (E.map F) :=
  .quick (e.hom.map F) (e.inv.map F)
    (by rw [← Hom.map_post, e.hom_inv, Hom.map_id])
    (by rw [← Hom.map_post, e.inv_hom, Hom.map_id])

variable {F G H : C ⥤ C'}

/-- Evaluate a natural transformation on a diagram. -/
@[instance_reducible] def nat (D : Dia C) (η : F ⟶ G) : D.map F ⟶ᵈ D.map G :=
  .quick₀ (DMat.nat D.X η) DMat.Deg.nat (DMat.naturality ..)

@[simp] lemma mat_nat (D : Dia C) (η : F ⟶ G) :
    (D.nat η).mat = DMat.nat D.X η := rfl

lemma naturality (f : D.Hom E k) (η : F ⟶ G) :
    f.map F ≫ᵈ E.nat η = (f.map G).pre (D.nat η) :=
  Hom.ext (DMat.naturality ..)

lemma naturality₀ (f : D ⟶ᵈ E) (η : F ⟶ G) :
    f.map F ≫ᵈ E.nat η = D.nat η ≫ᵈ f.map G :=
  naturality f η

lemma nat_id (D : Dia C) (F : C ⥤ C') : D.nat (𝟙 F) = (D.map F).id := rfl

lemma nat_comp (D : Dia C) (η : F ⟶ G) (θ : G ⟶ H) :
    D.nat (η ≫ θ) = D.nat η ≫ᵈ D.nat θ := rfl

@[instance_reducible] def natIso (D : Dia C) (η : F ≅ G) : (D.map F).Iso (D.map G) :=
  .quick (D.nat η.hom) (D.nat η.inv)
    (by rw [← nat_comp, η.hom_inv_id, nat_id])
    (by rw [← nat_comp, η.inv_hom_id, nat_id])

end Map

section Of

/-- A diagram with zero differential. -/
@[instance_reducible] def discrete (s : Index) (X : s.I → C) : Dia C where
  shape := s
  X := X
  δ := 0
  δ_deg := .zero
  δδ := by simp

@[instance_reducible] def discreteHom {s t : Index} {X : s.I → C} {Y : t.I → C}
    (m : DMat X Y) (h : m.Deg s.deg t.deg k) : (discrete s X).Hom (discrete t Y) k where
  mat := m
  deg := h
  closed := by simp [discrete]

/-- Singleton diagram in degree zero. -/
@[instance_reducible] def of (X : C) : Dia C := discrete .unit (fun _ => X)

variable {X Y Z : C}

@[instance_reducible] def ofHom (f : X ⟶ Y) : of X ⟶ᵈ of Y :=
  discreteHom (DMat.diag fun _ => f) DMat.Deg.diag

@[simp] lemma ofHom_id (X : C) : ofHom (𝟙 X) = (of X).id := rfl

lemma ofHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    ofHom (f ≫ g) = ofHom f ≫ᵈ ofHom g := rfl

lemma mat_ofHom (f : X ⟶ Y) : (ofHom f).mat = DMat.diag (fun _ => f) := rfl

lemma map_of (X : C) (F : C ⥤ C') : (of X).map F = of (F.obj X) := rfl

lemma map_ofHom (f : X ⟶ Y) (F : C ⥤ C') :
    (ofHom f).map F = ofHom (F.map f) := rfl

@[instance_reducible] def ofIso (e : X ≅ Y) : (of X).Iso (of Y) where
  hom := ofHom e.hom
  inv := ofHom e.inv
  hom_inv := by rw [← ofHom_comp, e.hom_inv_id, ofHom_id]
  inv_hom := by rw [← ofHom_comp, e.inv_hom_id, ofHom_id]

end Of

section Raise

/-- Raise degrees, negating the differential if the shift is odd. -/
@[instance_reducible] def raise (D : Dia C) (s : ℤ) : Dia C where
  shape := .many D.I (fun i => D.deg i + s)
  X := D.X
  δ := sg s • D.δ
  δ_deg := by
    refine DMat.Deg.adjust (D.δ_deg.zsmul (sg s)) ?_
    intro i j h
    change D.deg i + s = D.deg j + s + 1
    change D.deg i = D.deg j + 1 at h
    omega
  δδ := by
    change (sg s • D.δ) ≫ₘ (sg s • D.δ) = 0
    rw [DMat.zsmul_seq, DMat.seq_zsmul, sg_smul_sg, D.δδ]

lemma deg_raise (D : Dia C) (s : ℤ) (i) : (D.raise s).deg i = D.deg i + s := rfl

lemma δ_raise (D : Dia C) (s : ℤ) : (D.raise s).δ = sg s • D.δ := rfl

@[instance_reducible] def up (D : Dia C) (s : ℤ) : (D.raise s).Hom D s where
  mat := DMat.id D.X
  deg := DMat.Deg.single fun i => deg_raise D s i
  closed := by rw (config := {transparency := .instances}) [δ_raise, DMat.seq_id, DMat.id_seq]

@[instance_reducible] def down (D : Dia C) (s : ℤ) : D.Hom (D.raise s) (-s) where
  mat := DMat.id D.X
  deg := DMat.Deg.single fun i => by rw [deg_raise]; simp
  closed := by
    change D.δ ≫ₘ DMat.id D.X = sg (-s) • DMat.id D.X ≫ₘ (sg s • D.δ)
    rw [DMat.seq_id, DMat.id_seq, sg_neg, sg_smul_sg]

/-- Raise a morphism, with no sign. -/
@[instance_reducible] def Hom.raise (f : D.Hom E k) (s : ℤ) : (D.raise s).Hom (E.raise s) k where
  mat := f.mat
  deg := f.deg.adjust (fun i j h => by rw [deg_raise, deg_raise, h, add_right_comm])
  closed := by
    change (sg s • D.δ) ≫ₘ f.mat = sg k • f.mat ≫ₘ (sg s • E.δ)
    rw [DMat.zsmul_seq, DMat.seq_zsmul, f.closed, smul_comm]

@[simp] lemma mat_up (D : Dia C) (s : ℤ) : (D.up s).mat = DMat.id D.X := rfl

@[simp] lemma mat_down (D : Dia C) (s : ℤ) : (D.down s).mat = DMat.id D.X := rfl

@[simp] lemma Hom.mat_raise (f : D.Hom E k) (s : ℤ) : (f.raise s).mat = f.mat := rfl

lemma up_down (D : Dia C) (s : ℤ) :
    ((D.up s).seq (D.down s)).rez 0 (by simp) = (D.raise s).id :=
  Hom.ext (DMat.id_seq _)

lemma down_up (D : Dia C) (s : ℤ) :
    ((D.down s).seq (D.up s)).rez 0 (by simp) = D.id :=
  Hom.ext (DMat.id_seq _)

lemma map_raise (D : Dia C) (s : ℤ) (F : C ⥤ C') :
    (D.raise s).map F = (D.map F).raise s := rfl

lemma Hom.map_raise (f : D.Hom E k) (s : ℤ) (F : C ⥤ C') :
    (f.raise s).map F = (f.map F).raise s := rfl

end Raise

end Dia
end BSD.Plate

end OAI.NumberTheory.BirchSwinnertonDyer
