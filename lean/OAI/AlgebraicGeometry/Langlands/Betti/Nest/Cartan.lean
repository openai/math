module

public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.Germ.Fine
public import OAI.AlgebraicGeometry.Langlands.Betti.Nest.T

/-! # A Cartan model from germs -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Betti.Nest

open EtaleTheory Filter Topology
open Function hiding const
open Germ (const)

structure Cartan (X : Type) [TopologicalSpace X] (A : Ab) (p : A →+ A →+ A) where
  F : Cx
  prod : F.Pair F F
  inc : A →+ F.X 0
  d_inc : ∀ a, F.d 0 (inc a) = 0
  inc_mul : ∀ a b, inc (p a b) = prod.cup rfl (inc a) (inc b)
  ker (i) : X → AddSubgroup (F.X i)
  loose : ∀ i u x, u ∈ ker i x → ∀ᶠ y in 𝓝 x, u ∈ ker i y
  ker_d (i x u) : u ∈ ker i x → F.d i u ∈ ker (i+1) x
  ker_left {i j k} (e : i+j=k) (x u v) : u ∈ ker i x → prod.cup e u v ∈ ker k x
  ker_right {i j k} (e : i+j=k) (x u v) : v ∈ ker j x → prod.cup e u v ∈ ker k x

namespace Cartan

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Ab} {p : A →+ A →+ A} {i j k m n : ℕ} (C : Cartan X A p)

@[instance_reducible]
def G (i : ℕ) : Germ X where
  A := C.F.X i
  ker := C.ker i
  loose := C.loose i

@[instance_reducible]
def differential (i) : (C.G i).Arrow (C.G (i+1)) id where
  cont := continuous_id
  a := C.F.d i
  mem := C.ker_d i

@[instance_reducible]
def product (e : i+j=k) : Germ.Pair (C.G i) (C.G j) (C.G k) where
  mul := C.prod.cup e
  left := C.ker_left e
  right := C.ker_right e

abbrev row (i) := (C.G i).co Set.univ
def q (n i) : ((Fin n → X) → C.F.X i) →+ (C.row i).X n := (C.G i).π _ _
lemma surj : Surjective (C.q n i) := (C.G i).surj _
lemma zero (u) : C.q n i u = 0 ↔ Often (fun t x => u t ∈ C.ker i x) :=
  (C.G i).zero_global _

def d (n i) : (C.row i).X n →+ (C.row (i+1)).X n :=
  (C.differential i).map (Set.mapsTo_univ ..) n

lemma d_q (u) :
    C.d n i (C.q n i u) = C.q n (i+1) (fun t => C.F.d i (u t)) := rfl

@[instance_reducible]
def col (n : ℕ) : Cx where
  X i := (C.row i).X n
  d := C.d n
  d_d i u := by
    obtain ⟨_,rfl⟩ := C.surj u
    rw [d_q,d_q]
    simp only [Cx.d_d]
    exact map_zero _

def face (d : Δ m n) : (C.col m).Hom (C.col n) where
  f i := (C.row i).map d
  comm _ u := by obtain ⟨_,rfl⟩ := C.surj u; rfl

@[instance_reducible]
def co : CoCx where
  c := C.col
  map := C.face
  map_id n i := (C.row i).map_id n
  map_comp _ _ i := (C.row i).map_comp _ _

def mul (n) (e : i+j=k) :
    (C.col n).X i →+ (C.col n).X j →+ (C.col n).X k :=
  (C.product e).prod Set.univ n

lemma mul_q (e : i+j=k) (u v) :
    C.mul n e (C.q n i u) (C.q n j v) = C.q n k (fun t => C.prod.cup e (u t) (v t)) := rfl

def colPair (n) : (C.col n).Pair (C.col n) (C.col n) where
  cup := C.mul n
  d_cup e u v := by
    obtain ⟨_,rfl⟩ := C.surj u
    obtain ⟨_,rfl⟩ := C.surj v
    simp only [col]
    rw [mul_q,d_q,d_q,d_q,mul_q,mul_q,← map_zsmul, ← map_add]
    exact congrArg _ (funext fun t => C.prod.d_cup e _ _)

def coPair : C.co.Pair C.co C.co where
  pair := C.colPair
  natural _ _ _ _ _ u v := by
    obtain ⟨_,rfl⟩ := C.surj u
    obtain ⟨_,rfl⟩ := C.surj v
    rfl

abbrev bix := C.co.bix
abbrev total := C.bix.total
abbrev pair := C.coPair.total

def horizontal : Bix.Augment C.F C.bix where
  map :=
    { f := fun i => (C.G i).cst Set.univ 1
      comm := fun _ _ => rfl }
  d i := (C.G i).d_cst _

abbrev left : C.F.Hom C.total := C.horizontal.total

lemma left_pair : C.prod.Comm C.pair C.left C.left C.left :=
  C.coPair.bix.total_aug _ _ _ _ (fun _ _ _ _ _ _ => rfl)

@[instance_reducible]
def arrow : (const X A).Arrow (C.G 0) id where
  cont := continuous_id
  a := C.inc
  mem x a (h : a = 0) := by rw [h,map_zero]; exact (C.ker 0 x).zero_mem

def bottom : (T X A).Hom (C.bix.row 0) :=
  C.arrow.chain (Set.mapsTo_univ ..)

lemma bottom_q (u) :
    C.bottom.f n (T.q n u) = C.q (n+1) 0 (fun t => C.inc (u t)) := rfl

def vertical : Bix.Augment (T X A) C.bix.flip where
  map := C.bottom
  d n u := by
    obtain ⟨_,rfl⟩ := T.surj u
    rw [bottom_q]
    change C.d (n+1) 0 _ = _
    rw [d_q]
    simp only [d_inc]
    exact map_zero _

def right : (T X A).Hom C.total :=
  C.bix.flip.swap.comp C.vertical.total

lemma right_f (u) :
    C.right.f n u = C.bix.single (Nat.add_zero n) (C.bottom.f n u) := by
  change C.bix.flip.swapX n (C.vertical.total.f n u) = _
  rw [Bix.Augment.total_f,Bix.swapX_single,zero_mul,sgn_zero,one_smul]; rfl

lemma right_pair : (T.pair X p).Comm C.pair C.right C.right C.right := by
  intro i j k e u v
  rw [right_f,right_f,right_f,C.coPair.bix.total_single _ _ _ e rfl,zero_mul,sgn_zero,one_smul]
  apply congrArg
  obtain ⟨u,rfl⟩ := T.surj u
  obtain ⟨v,rfl⟩ := T.surj v
  rw [T.cup_q,bottom_q]
  simp only [inc_mul]
  rfl

lemma inc_right (a) :
    C.left.H 0 (C.F.cls (C.inc a) (C.d_inc a)) = C.right.H 0 (T.unit X A a) := by
  rw [T.unit,Germ.unit_apply,Cx.Hom.H_cls,Cx.Hom.H_cls]
  apply C.total.cls_congr
  rw [right_f]
  rfl

structure Good : Prop where
  separated (i : ℕ) : (C.G i).Separated
  fine (i : ℕ) : (C.G i).Fine
  inj (x a) : C.inc a ∈ C.ker 0 x → a = 0
  constants (x u) : C.F.d 0 u ∈ C.ker 1 x → ∃ a, C.inc a - u ∈ C.ker 0 x
  exact (x) (i : ℕ) (u) : C.F.d (i+1) u ∈ C.ker _ x → ∃ v, C.F.d i v - u ∈ C.ker _ x

namespace Good

variable {C} (h : C.Good)
include h

lemma left_qi [CompactSpace X] : C.left.QI :=
  C.horizontal.total_qi fun i => (C.G i).fine_qi (h.fine _) (h.separated _)

lemma bottom_inj : Injective (C.bottom.f n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro u
  obtain ⟨_,rfl⟩ := T.surj u
  rw [bottom_q,zero,T.zero]
  exact fun e => e.mono fun _ _ => h.inj _ _

lemma col_constants (u) (hu : C.d (n+1) 0 u = 0) :
    ∃ v, C.bottom.f n v = u := by
  obtain ⟨u,rfl⟩ := C.surj u
  rw [d_q,zero] at hu
  obtain ⟨v,e⟩ := Often.choose (fun a t x => C.inc a - u t ∈ C.ker 0 x)
    (hu.mono fun _ _ => h.constants _ _)
  exact ⟨T.q _ v, by rw [bottom_q,← sub_eq_zero, ← map_sub,zero]; exact e⟩

lemma col_exact (u) (hu : C.d (n+1) (i+1) u = 0) :
    ∃ v, C.d (n+1) i v = u := by
  obtain ⟨u,rfl⟩ := C.surj u
  rw [d_q,zero] at hu
  obtain ⟨v,e⟩ := Often.choose (fun a t x => C.F.d i a - u t ∈ C.ker _ x)
    (hu.mono fun _ _ => h.exact _ _ _)
  exact ⟨C.q _ _ v, by rw [d_q,← sub_eq_zero, ← map_sub,zero]; exact e⟩

lemma right_qi : C.right.QI :=
  C.bix.flip.swap_qi.comp (C.vertical.total_qi fun n =>
    Cx.qi_augment _ (h.bottom_inj (n := n)) h.col_constants fun _ => h.col_exact)

variable [CompactSpace X]

/-- Comparison into a Cartan model on a compact space. -/
def compare (n : ℕ) : (T X A).H n ≃+ C.F.H n :=
  (AddEquiv.ofBijective _ (h.right_qi n)).trans
    (AddEquiv.ofBijective _ (h.left_qi n)).symm

lemma left_compare (u) :
    C.left.H n (h.compare n u) = C.right.H n u :=
  (AddEquiv.ofBijective _ (h.left_qi n)).apply_symm_apply _

lemma unit (a) :
    h.compare 0 (T.unit X A a) = C.F.cls _ (C.d_inc a) :=
  (h.left_qi 0).1 (by rw [left_compare,inc_right])

lemma product (e : i+j=k) (u v) :
    h.compare k ((T.pair X p).H e u v) = C.prod.H e (h.compare i u) (h.compare j v) :=
  (h.left_qi _).1 (by rw [left_compare,C.right_pair.H,C.left_pair.H,left_compare,left_compare])

end Good

structure Map (D : Cartan Y A p) (f : Y → X) where
  cont : Continuous f
  map : C.F.Hom D.F
  ker (i : ℕ) (y u) : u ∈ C.ker i (f y) → map.f i u ∈ D.ker i y
  inc (a) : map.f 0 (C.inc a) = D.inc a

namespace Map

variable {C} {D : Cartan Y A p} {f : Y → X} (g : C.Map D f)

@[instance_reducible]
def ar (i) : (C.G i).Arrow (D.G i) f where
  cont := g.cont
  a := g.map.f i
  mem := g.ker i

def col (n i) : (C.col n).X i →+ (D.col n).X i :=
  (g.ar i).map (Set.mapsTo_univ ..) n

lemma col_q (u) :
    g.col n i (C.q n i u) = D.q n i (fun t => g.map.f i (u (f ∘ t))) := rfl

@[instance_reducible]
def hom : C.co.Hom D.co where
  hom n :=
    { f := g.col n
      comm := by
        intro i u
        obtain ⟨_,rfl⟩ := C.surj u
        change D.d _ _ _ = g.col _ _ (C.d _ _ _)
        rw [col_q,d_q,d_q,col_q]
        simp only [g.map.comm] }
  comm _ _ u := by obtain ⟨_,rfl⟩ := C.surj u; rfl

abbrev total : C.total.Hom D.total := g.hom.total

lemma left (u) :
    g.total.H i (C.left.H i u) = D.left.H i (g.map.H i u) := by
  induction u using Cx.induction with
  | cls u hu =>
    simp only [Cx.Hom.H_cls]
    exact D.total.cls_congr (C.horizontal.naturality D.horizontal g.map g.hom.bix
      (fun _ _ => rfl) i u)

lemma right (u) :
    g.total.H i (C.right.H i u) = D.right.H i ((T.pull A g.cont).H i u) := by
  induction u using Cx.induction with
  | cls u hu =>
    obtain ⟨_,rfl⟩ := T.surj u
    simp only [Cx.Hom.H_cls]
    apply D.total.cls_congr
    rw [right_f,right_f,g.hom.bix.total_single,T.pull_q,bottom_q,bottom_q]
    apply congrArg
    change g.col _ 0 _ = _
    rw [col_q]
    simp only [g.inc]

lemma natural [CompactSpace X] [CompactSpace Y] (h : C.Good) (k : D.Good) (u) :
    g.map.H i (h.compare i u) = k.compare i ((T.pull A g.cont).H i u) :=
  (k.left_qi _).1 (by rw [Good.left_compare,← g.left,Good.left_compare,g.right])

end Map
end Cartan
end OAI.AlgebraicGeometry.Langlands.Betti.Nest
