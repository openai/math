module

public import OAI.NumberTheory.Langlands.AG.GrassBasic
public import OAI.NumberTheory.Langlands.AG.WordTensor
public import OAI.NumberTheory.Langlands.QCProd
public import OAI.NumberTheory.Langlands.AG.QC.QSum
public import OAI.NumberTheory.Langlands.AG.Subsp.Subspace

public import OAI.NumberTheory.Langlands.AG.QC.Line.Basic
public import OAI.NumberTheory.Langlands.AG.QC.Sec

/-!
# Weighted projective bundle

Coordinates U of weight one and v_i (vector Grass coordinates) of
weight b_i. Convention: E_i the linear forms. We use a Veronese of
large divisible degree D. For convenience of translations we use a
whole block (U^{b_i}, v_i) in place of v_i in forming tensors.
The homogeneous line of degree D is built in.

We cut out the image through a criterion very useful later:
over **any** local ring, after *injective* ring extension the point
is represented by coordinates. On pivot charts this amounts to the
split inclusion of the invariant (degree divisible) subring and
explains why we need no surjectivity clauses in the criterion over
nonlocal rings.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.AG.WP

/-- Weights and a large enough divisible degree. -/
structure Weights (I : Type) where
  b : I → ℕ
  D : ℕ
  pos : ∀ i, 0 < b i
  posD : 0 < D
  dvd : ∀ i, b i ∣ D
  large : ∀ i j, b i * b j ≤ D

variable {k : Type} [CommRing k] {X Y : Space k}
  {I : Type} {A B C : CommAlgCat.{0} k}

namespace Weights
variable (w : Weights I)

lemma le (i) : w.b i ≤ w.D := Nat.le_of_dvd w.posD (w.dvd i)

def wt (l : List I) : ℕ := (l.map w.b).sum

/-- Tensor words. Remaining weight supplied by U. -/
abbrev Word := {l // w.wt l ≤ w.D}

def slack (t : w.Word) : ℕ := w.D - w.wt t.val

private theorem finite_word [Finite I] : Finite w.Word := by
  suffices ∀ d, Finite {l // w.wt l ≤ d} from this _
  intro d
  induction d with
  | zero =>
    have h {l} (hl : w.wt l ≤ 0) : l = [] := by
      cases l with
      | nil => rfl
      | cons i l =>
        have := w.pos i
        simp only [wt,List.map_cons,List.sum_cons] at hl
        omega
    refine Finite.of_injective (fun _ => ()) ?_
    intro l l' _
    exact Subtype.ext ((h l.property).trans (h l'.property).symm)
  | succ d ih =>
    let f : {l // w.wt l ≤ d+1} → Option (I × {l // w.wt l ≤ d})
      | ⟨[],_⟩ => none
      | ⟨i::l,h⟩ => some (i,⟨l, by
          have := w.pos i
          simp only [wt,List.map_cons,List.sum_cons] at *
          omega⟩)
    refine Finite.of_injective f ?_
    rintro ⟨_|⟨i,l⟩,_⟩ ⟨_|⟨i',l'⟩,_⟩ <;> simp [f]

instance [Finite I] : Finite w.Word := finite_word w
instance [Finite I] : Fintype w.Word := Fintype.ofFinite _

def empty : w.Word := ⟨[], Nat.zero_le _⟩

def power (i : I) : w.Word :=
  ⟨List.replicate (w.D / w.b i) i, by
    simp [wt, Nat.div_mul_cancel (w.dvd i)]⟩

end Weights

/-- Cone coordinates at a point. -/
@[ext] structure Vec (E : I → QC X) (x : X A) where
  u : A
  v (i : I) : (E i).obj x →ₗ[A] A

@[instance_reducible]
def block (M : QC X) := QC.prod (QC.unit X) M

def Vec.coord (w : Weights I) {E : I → QC X} {x : X A} (z : Vec E x) (i) :
    (block (E i)).obj x →ₗ[A] A :=
  (LinearMap.lsmul A A (z.u ^ w.b i)).coprod (z.v i)

variable [Finite I] (w : Weights I) (E : I → QC X)

/-- Ambient linear forms. -/
@[instance_reducible]
def forms : QC X :=
  QC.qsum fun t : w.Word => QC.word (fun i => block (E i)) t.val

def part (t : w.Word) :
    QC.word (fun i => block (E i)) t.val ⟶ forms w E :=
  QC.incl (fun u : w.Word => QC.word (fun i => block (E i)) u.val) t

def U : QC.unit X ⟶ forms w E := part w E w.empty

abbrev Ambient := ProjB (forms w E)

variable {E}

def Vec.eval {x : X A} (z : Vec E x) : (forms w E).obj x →ₗ[A] A :=
  ∑ t : w.Word, (z.u ^ w.slack t) •
    ((WordTensor.eval (z.coord w) t.val).comp (LinearMap.proj t))

lemma Vec.eval_part {x : X A} (z : Vec E x) (t : w.Word) (a) :
    z.eval w ((part w E t).app x a) =
      z.u ^ w.slack t * WordTensor.eval (z.coord w) t.val a := by
  classical
  rw [eval, LinearMap.sum_apply, part, QC.incl_app, Finset.sum_eq_single t]
  · rw [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,Pi.single_eq_same]; rfl
  · intro s _ h
    rw [LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
      Pi.single_eq_of_ne h,map_zero,smul_zero]
  · simp

lemma Vec.eval_U {x : X A} (z : Vec E x) (a : A) :
    z.eval w ((U w E).app x a) = z.u ^ w.D * a := by
  erw [U,z.eval_part]
  simp only [Weights.slack,Weights.empty,Weights.wt,List.map_nil,List.sum_nil,Nat.sub_zero]
  rfl

def Vec.Regular {x : X A} (z : Vec E x) : Prop :=
  Function.Surjective (z.eval w)

def Rep (x : Ambient w E A) (z : Vec E x.base) : Prop :=
  z.Regular w ∧ LinearMap.ker (z.eval w) = x.pt.kernel

/-- Representability by coordinates after injection. -/
def HasRep (x : Ambient w E A) : Prop :=
  ∃ (B : CommAlgCat.{0} k) (φ : A ⟶ B), Function.Injective φ ∧
    ∃ z, Rep w ((Ambient w E).map φ x) z

variable (E)

def locus : Subsp (Ambient w E) where
  mem {A} x := ∀ (B : CommAlgCat.{0} k) [IsLocalRing B] (φ : A ⟶ B),
    HasRep w ((Ambient w E).map φ x)
  map φ _ h B _ ψ := by rw [← Space.map_comp]; apply h

/-- Weighted projective bundle. -/
def space : Space k := (locus w E).space

def embed : space w E ⟶ Ambient w E := (locus w E).ι

instance : Mono (embed w E) := inferInstanceAs (Mono (locus w E).ι)

def π : space w E ⟶ X := embed w E ≫ Grass.π _ _

/-- O(D). -/
def line : QC.Line (space w E) where
  sheaf := (QC.pull (embed w E)).obj (Grass.Q _ _)
  isLine := (Grass.hasRank_Q .. |>.pull (embed w E))

def q : (QC.pull (π w E)).obj (forms w E) ⟶ (line w E).sheaf :=
  (QC.pull (embed w E)).map (Grass.q _ _)

/-- U^D. -/
def boundary : (line w E).sheaf.Sec :=
  QC.Sec.ofHom ((QC.pull (π w E)).map (U w E) ≫ q w E)

/-- v_i^{D/b_i} using pure E powers. -/
def edge (i) :
    (QC.pull (π w E)).obj (QC.word E (w.power i).val) ⟶ (line w E).sheaf :=
  (QC.pull (π w E)).map
    (QC.wordHom (fun i => QC.inr _ (E i) : ∀ i, E i ⟶ block (E i)) _ ≫
      part w E (w.power i)) ≫ q w E

end OAI.NumberTheory.Langlands.AG.WP
