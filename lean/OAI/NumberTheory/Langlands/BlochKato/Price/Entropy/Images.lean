module

public import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Cash
import OAI.NumberTheory.Langlands.BlochKato.Price.Entropy.Provision
import OAI.NumberTheory.Langlands.TensorFunctorComposition

/-!
# Extension to scalars with image objects

One application of the arrow category suffices: not only does each
original arrow get an image object, but so does each square.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.Price.Entropy

open scoped Ac

/-- Each arrow has a rank-preserving factorization matching the
intermediate dimension. -/
@[expose] public def HasImages {C : Ac.{0}} [Tensor C] (r : Rank C) : Prop :=
  ∀ {X Y : C} (f : Mor X Y),
    ∃ (Z : C) (p : Mor X Z) (i : Mor Z Y),
      p ≫ₐ i = f ∧ r.val p = r.val f ∧ r.val i = r.val f ∧ r.dim Z = r.val f

namespace ImageSquare

variable {C : Ac.{0}}

structure Obj (C : Ac.{0}) where
  X : C
  Y : C
  f : Mor X Y

variable {A B D : Obj C}

def hom (A B : Obj C) : AddSubgroup (Mor A.X B.X × Mor A.Y B.Y) where
  carrier := {p | A.f ≫ₐ p.2 = p.1 ≫ₐ B.f}
  zero_mem' := by simp
  add_mem' := by simp [Mor.seq_add, Mor.add_seq]; intros; congr 1
  neg_mem' := by simp

abbrev Hom (A B : Obj C) := ↥(hom A B)

lemma comm (p : Hom A B) : A.f ≫ₐ p.1.2 = p.1.1 ≫ₐ B.f := p.2

def mk (g : Mor A.X B.X) (h : Mor A.Y B.Y) (e : A.f ≫ₐ h = g ≫ₐ B.f) : Hom A B :=
  ⟨(g, h), e⟩

lemma test {p q : Hom A B} (h : p.1.1 = q.1.1) (k : p.1.2 = q.1.2) :
    p = q := Subtype.ext (Prod.ext h k)

def plus (A B : Obj C) : Obj C :=
  ⟨_, _, bip.map A.f B.f⟩

def arrow (C : Ac.{0}) : Ac.{0} where
  Carrier := Obj C
  Hom := Hom
  id A := mk (aid _) (aid _) (by simp)
  seq p q := mk (p.1.1 ≫ₐ q.1.1) (p.1.2 ≫ₐ q.1.2) (by
    rw [← Mor.seq_assoc, comm, Mor.seq_assoc, comm, Mor.seq_assoc])
  id_seq p := test (Mor.aid_seq p.1.1) (Mor.aid_seq p.1.2)
  seq_id p := test (Mor.seq_aid p.1.1) (Mor.seq_aid p.1.2)
  seq_assoc p q s := test (Mor.seq_assoc ..) (Mor.seq_assoc ..)
  add_seq p q s := test (Mor.add_seq ..) (Mor.add_seq ..)
  seq_add p q s := test (Mor.seq_add ..) (Mor.seq_add ..)
  zero := ⟨0, 0, 0⟩
  id_zero := test (Mor.aid_zero C) (Mor.aid_zero C)
  plus := plus
  fst {A B} := mk bip.fst bip.fst (bip.map_fst A.f B.f)
  snd {A B} := mk bip.snd bip.snd (bip.map_snd A.f B.f)
  inl {A B} := mk bip.inl bip.inl (bip.inl_map A.f B.f).symm
  inr {A B} := mk bip.inr bip.inr (bip.inr_map A.f B.f).symm
  inl_fst A B := test (bip.inl_fst A.X B.X) (bip.inl_fst A.Y B.Y)
  inl_snd A B := test (bip.inl_snd A.X B.X) (bip.inl_snd A.Y B.Y)
  inr_fst A B := test (bip.inr_fst A.X B.X) (bip.inr_fst A.Y B.Y)
  inr_snd A B := test (bip.inr_snd A.X B.X) (bip.inr_snd A.Y B.Y)
  total A B := test (bip.total A.X B.X) (bip.total A.Y B.Y)

variable {P Q R : arrow C}

def data (P : arrow C) : Obj C := P
def raw (g : Mor P Q) : Hom (data P) (data Q) := g
def x (P : arrow C) := (data P).X
def y (P : arrow C) := (data P).Y
def face (P : arrow C) : Mor (x P) (y P) := (data P).f
def l (g : Mor P Q) : Mor (x P) (x Q) := (raw g).1.1
def r (g : Mor P Q) : Mor (y P) (y Q) := (raw g).1.2

lemma through (g : Mor P Q) : face P ≫ₐ r g = l g ≫ₐ face Q := comm (raw g)
lemma ext {g h : Mor P Q} (e : l g = l h) (e' : r g = r h) : g = h :=
  test (p := raw g) (q := raw h) e e'

def build (g : Mor (x P) (x Q)) (h : Mor (y P) (y Q)) (e : face P ≫ₐ h = g ≫ₐ face Q) :
    Mor P Q := mk (A := data P) (B := data Q) g h e

def iso (a : IsoA (x P) (x Q)) (b : IsoA (y P) (y Q))
    (e : face P ≫ₐ b.hom = a.hom ≫ₐ face Q) : IsoA P Q where
  hom := build _ _ e
  inv := build a.inv b.inv (by
    apply a.hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ←e];simp)
  hom_inv := ext a.hom_inv b.hom_inv
  inv_hom := ext a.inv_hom b.inv_hom

def const (X : C) : arrow C := (⟨X, X, aid _⟩ : Obj C)

variable [Tensor C]

def pair (P Q : arrow C) : arrow C := (⟨_, _, face P ⊗ₐ face Q⟩ : Obj C)

instance : Tensor (arrow C) where
  tObj := pair
  tMap {P P' Q Q'} g h := build (l g ⊗ₐ l h) (r g ⊗ₐ r h) (by
    change face P ⊗ₐ face Q ≫ₐ r g ⊗ₐ r h = l g ⊗ₐ l h ≫ₐ face P' ⊗ₐ face Q'
    rw [tMap_seq_tMap, tMap_seq_tMap, through, through])
  tAssoc P Q R :=
    iso (tAssoc (x P) (x Q) (x R)) (tAssoc (y P) (y Q) (y R))
      (tAssoc_nat (face P) (face Q) (face R))
  tBraid P Q := iso (tBraid (x P) (x Q)) (tBraid (y P) (y Q)) (tBraid_nat (face P) (face Q))
  tUnit := const (tUnit C)
  tLUnit P := iso (tLUnit (x P)) (tLUnit (y P)) (tLUnit_nat (face P))
  tRUnit P := iso (tRUnit (x P)) (tRUnit (y P)) (tRUnit_nat (face P))
  tMap_aid P Q :=
    ext (tMap_aid (x P) (x Q)) (tMap_aid (y P) (y Q))
  tMap_seq a b c d :=
    ext (tMap_seq (l a) (l b) (l c) (l d)) (tMap_seq (r a) (r b) (r c) (r d))
  add_tMap a b c :=
    ext (add_tMap (l a) (l b) (l c)) (add_tMap (r a) (r b) (r c))
  tMap_add a b c :=
    ext (tMap_add (l a) (l b) (l c)) (tMap_add (r a) (r b) (r c))
  tAssoc_nat a b c :=
    ext (tAssoc_nat (l a) (l b) (l c)) (tAssoc_nat (r a) (r b) (r c))
  tBraid_nat a b :=
    ext (tBraid_nat (l a) (l b)) (tBraid_nat (r a) (r b))
  tLUnit_nat a :=
    ext (tLUnit_nat (l a)) (tLUnit_nat (r a))
  tRUnit_nat a :=
    ext (tRUnit_nat (l a)) (tRUnit_nat (r a))
  tPentagon P Q R S :=
    ext (tPentagon (x P) (x Q) (x R) (x S)) (tPentagon (y P) (y Q) (y R) (y S))
  tSymmetry P Q :=
    ext (tSymmetry (x P) (x Q)) (tSymmetry (y P) (y Q))
  tHexagon P Q R :=
    ext (tHexagon (x P) (x Q) (x R)) (tHexagon (y P) (y Q) (y R))
  tTriangle P Q :=
    ext (tTriangle (x P) (x Q)) (tTriangle (y P) (y Q))

def enter (C : Ac.{0}) [Tensor C] : TFun C (arrow C) where
  obj := const
  map {X Y} f := build f f (show aid X ≫ₐ f = f ≫ₐ aid Y by simp)
  map_seq _ _ := ext rfl rfl
  map_aid _ := ext rfl rfl
  map_add _ _ := ext rfl rfl
  mul X Y := iso (.refl (X ⊗ₒ Y)) (.refl (X ⊗ₒ Y))
    (show aid X ⊗ₐ aid Y ≫ₐ aid _ = aid (X ⊗ₒ Y) ≫ₐ aid _ by simp)
  unit := .refl _
  mul_nat f g := ext ((TFun.id C).mul_nat f g) ((TFun.id C).mul_nat f g)
  assoc X Y Z := ext ((TFun.id C).assoc X Y Z) ((TFun.id C).assoc X Y Z)
  braid X Y := ext ((TFun.id C).braid X Y) ((TFun.id C).braid X Y)
  lunit X := ext ((TFun.id C).lunit X) ((TFun.id C).lunit X)
  runit X := ext ((TFun.id C).runit X) ((TFun.id C).runit X)

omit [Tensor C] in
def cross (g : Mor P Q) : Mor (x P) (y Q) := face P ≫ₐ r g

omit [Tensor C] in
lemma cross_id (P : arrow C) : cross (aid P) = face P := Mor.seq_aid _

omit [Tensor C] in
lemma cross_seq (g : Mor P Q) (h : Mor Q R) :
    cross (g ≫ₐ h) = cross g ≫ₐ r h := (Mor.seq_assoc ..).symm

omit [Tensor C] in
lemma cross_seq' (g : Mor P Q) (h : Mor Q R) :
    cross (g ≫ₐ h) = l g ≫ₐ cross h := by rw [cross_seq, cross, through, Mor.seq_assoc];rfl

def extension (q : Rank C) : Rank (arrow C) where
  val g := q.val (cross g)
  zero P Q := by
    change q.val (face P ≫ₐ (0 : Mor (y P) (y Q))) = 0
    rw [Mor.seq_zero, q.zero]
  seq_left g h := by rw [cross_seq]; exact q.seq_left ..
  seq_right g h := by rw [cross_seq']; exact q.seq_right ..
  block {P Q R S} g h := by
    change q.val (bip.map (face P) (face R) ≫ₐ bip.map (r g) (r h)) = _
    rw [bip.map_seq_map, q.block]
    rfl
  unit := by rw [cross_id]; exact q.unit
  mul {P Q R S} g h := by
    change q.val (face P ⊗ₐ face R ≫ₐ r g ⊗ₐ r h) = _
    rw [tMap_seq_tMap, q.mul]
    rfl

lemma keeps (q : Rank C) : q.Keeps (extension q) (enter C) := by
  intro X Y f
  change q.val (aid X ≫ₐ f) = _
  rw [Mor.aid_seq]

lemma images (q : Rank C) : HasImages (extension q) := by
  intro P Q g
  let R : arrow C := (⟨_, _, cross g⟩ : Obj C)
  let p : Mor P R := build (aid (x P)) (r (Q := Q) g) (Mor.aid_seq (cross g)).symm
  let i : Mor R Q := build (l (P := P) g) (aid (y Q)) ((Mor.seq_aid (cross g)).trans (through g))
  refine ⟨R, p, i, ext (Mor.aid_seq (l g)) (Mor.seq_aid (r g)), rfl, ?_, ?_⟩
  · exact congrArg q.val (Mor.seq_aid (cross g))
  · exact congrArg q.val (cross_id R)

end ImageSquare

open ImageSquare in
/-- Rank-preserving extension with scalars of prescribed costs
and generically exact factorizations. -/
public theorem scalar_images {C : Ac.{0}} [Tensor C] (q : Rank C) :
    ∃ (D : Ac.{0}) (_ : Tensor D) (s : Rank D) (F : TFun C D),
      q.Keeps s F ∧ Nonempty (Stock s) ∧ HasImages s := by
  obtain ⟨B, _, p, G, k, ⟨S⟩⟩ := provision q
  refine ⟨_, _, extension p, G.seq (enter B), ?_, ⟨S.map (keeps p)⟩, images p⟩
  intro X Y f
  exact (keeps p _).trans (k f)

/-- Same with a ground scalar action. -/
public theorem venue_scalar_images {O : Type} [CommRing O] (C : Venue O) (q : Rank C) :
    ∃ (D : Venue O) (s : Rank D) (F : TFun C D),
      q.Keeps s F ∧ Nonempty (Stock s) ∧ HasImages s ∧ VLinear F ∧
        ∀ a : O, s.val (D.scalar a) = q.val (C.scalar a) := by
  obtain ⟨_, _, s, F, k, n, h⟩ := scalar_images q
  exact ⟨onward C F, s, F, k, n, h, linear_onward C F, cost_onward k⟩

end OAI.NumberTheory.Langlands.BlochKato.Price.Entropy
