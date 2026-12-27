module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.BiAdd

/-!
# External products of tame projectives

For supported families with commuting supports, we construct
their external product. This is pointwise the Kronecker product
of projectives. The construction is definitionally compatible with
admissible reindexing (including enlarging supports).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory BSD.SharedCat
namespace BSD.Log

universe v

variable {I J : Type} {R : Type v} [Ring R]

structure Cross (S T U : Subring R) : Prop where
  left : S ≤ U
  right : T ≤ U
  commute : ∀ x ∈ S, ∀ y ∈ T, Commute x y

lemma Cross.swap {S T U : Subring R} (h : Cross S T U) : Cross T S U :=
  ⟨h.right, h.left, fun _ hx _ hy => (h.commute _ hy _ hx).symm⟩

lemma Cross.kron {S T U : Subring R} (h : Cross S T U) :
    Kronecker (RawOver.ctrl S) (RawOver.ctrl T) (RawOver.ctrl U) :=
  RawOver.kronecker h.left h.right h.commute

section Matrix

variable {m n p m' n' p' : Shape}

/-- Kronecker on matrices indexed by `Shape`. -/
def mkron (a : Matrix m n R) (b : Matrix m' n' R) : Matrix (m*m' : Shape) (n*n' : Shape) R :=
  Matrix.of fun i j => a i.1 j.1 * b i.2 j.2

@[simp] lemma mkron_apply (a : Matrix m n R) (b : Matrix m' n' R) (i j) :
    mkron a b i j = a i.1 j.1 * b i.2 j.2 := rfl

lemma Cross.mul {S T U : Subring R} (h : Cross S T U)
    (a : Matrix m n R) (b : Matrix m' n' R) (c : Matrix n p R) (d : Matrix n' p' R)
    (hc : ∀ i j, c i j ∈ S) (hb : ∀ i j, b i j ∈ T) :
    mkron a b * mkron c d = mkron (a*c) (b*d) := by
  let bas := fun {n k : Shape} (a : Matrix n k R) =>
    (fun _ => a : CMat R (fun _ : Unit => n) (fun _ => k))
  exact congrArg (fun x => x ()) (MF.kron_mul (bas a) (bas b) (bas c) (bas d)
    (fun _ i j k l => h.commute _ (hc i j) _ (hb k l)))

end Matrix

namespace Presentation

variable {S T U : Subring R} (h : Cross S T U)
  {X X' : RawOver S} {Y Y' : RawOver T}
  (a : Presentation X.raw) (b : Presentation Y.raw)

include h

/-- Product of supported presentations. -/
@[instance_reducible]
def tensor (ha : a.over S) (hb : b.over T) :
    Presentation (h.kron.obj X Y).raw where
  n := a.n * b.n
  i := Raw.hom (mkron a.i.matrix b.i.matrix) (by
      change mkron a.i.matrix b.i.matrix * mkron X.raw.proj Y.raw.proj = _
      rw [h.mul _ _ _ _ X.raw_over hb.1, a.i.right_matrix, b.i.right_matrix])
      (Matrix.one_mul _)
  p := Raw.hom (mkron a.p.matrix b.p.matrix) (Matrix.mul_one _) (by
      change mkron X.raw.proj Y.raw.proj * mkron a.p.matrix b.p.matrix = _
      rw [h.mul _ _ _ _ ha.2 Y.raw_over, a.p.left_matrix, b.p.left_matrix])
  ip := by
    apply Proj.Hom.ext_matrix
    rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_hom, Proj.Hom.matrix_hom]
    rw [h.mul _ _ _ _ ha.1 hb.2, ← Proj.Hom.matrix_comp, ← Proj.Hom.matrix_comp, a.ip, b.ip]
    rfl

lemma tensor_over (ha hb) : (tensor h a b ha hb).over U :=
  ⟨fun _ _ => U.mul_mem (h.left (ha.1 _ _)) (h.right (hb.1 _ _)),
   fun _ _ => U.mul_mem (h.left (ha.2 _ _)) (h.right (hb.2 _ _))⟩

lemma tensor_i_matrix (ha hb) : (tensor h a b ha hb).i.matrix = mkron a.i.matrix b.i.matrix := rfl
lemma tensor_p_matrix (ha hb) : (tensor h a b ha hb).p.matrix = mkron a.p.matrix b.p.matrix := rfl

lemma tensor_taut {ha hb} :
    tensor h (taut X.raw) (taut Y.raw) ha hb = taut (h.kron.obj X Y).raw := rfl

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Cross.raw_matrix_map (f : X ⟶ X') (g : Y ⟶ Y') :
    (h.kron.map f g).raw.matrix = mkron f.raw.matrix g.raw.matrix := rfl

lemma encode_tensor (a' : Presentation X'.raw) (b' : Presentation Y'.raw)
    (ha hb ha' hb') (f : X ⟶ X') (g : Y ⟶ Y') :
    (tensor h a b ha hb).encode (tensor h a' b' ha' hb') (h.kron.map f g).raw =
      mkron (a.encode a' f.raw) (b.encode b' g.raw) := by
  unfold encode
  rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_comp, tensor_i_matrix h, tensor_p_matrix h,
    h.raw_matrix_map, h.mul _ _ _ _ f.raw_over hb'.1,
    ← Proj.Hom.matrix_comp, ← Proj.Hom.matrix_comp, h.mul _ _ _ _ ha.2 (g.raw_over.comp hb'.1)]
  rw [← Proj.Hom.matrix_comp, ← Proj.Hom.matrix_comp]

end Presentation

variable {L : Plot R} {b : Budget I} {S T U : I → Subring R}

lemma Plot.Good.kron {m n m' n' : I → Shape} {x : CMat R m n} {y : CMat R m' n'}
    (hx : L.Good b x) (hy : L.Good b y) : L.Good b (x.kron y) := by
  apply test (hx.row.mul hy.row) (hx.col.mul hy.col)
  intro K r u v
  exact (hx.entry_reindex r .rfl (fun k => (u k).1) (fun k => (v k).1)).mul
    (hy.entry_reindex r .rfl (fun k => (u k).2) (fun k => (v k).2))

namespace VP

/-- Evaluate with support. -/
@[instance_reducible]
def evalOver (i : I) : VP L b S ⥤ RawOver (S i) :=
  RawOver.liftFunctor (eval i) (fun f => f.over i)

instance (i : I) : (evalOver (L := L) (b := b) (S := S) i).Additive := by
  unfold evalOver
  infer_instance

abbrev overObj (X : VP L b S) (i : I) : RawOver (S i) := (evalOver i).obj X

@[simp] lemma raw_evalOver_obj (X : VP L b S) (i : I) :
    ((evalOver i).obj X).raw = X.raw i := rfl

@[simp] lemma raw_evalOver_map {X X' : VP L b S} (f : X ⟶ X') (i : I) :
    ((evalOver i).map f).raw = f.raw i := rfl

variable (h : ∀ i, Cross (S i) (T i) (U i))

include h

@[instance_reducible]
def tensorObj (X : VP L b S) (Y : VP L b T) : VP L b U where
  -- Give the raw data directly (cheaper defeq in reindexing computations
  -- than via evalOver and Kronecker), similarly for tensorMap.
  raw i :=
    { n := (X.raw i).n * (Y.raw i).n
      e := (X.raw i).e.kron (Y.raw i).e
      good := trivial
      idem := ((h i).kron.obj (X.overObj i) (Y.overObj i)).raw.idem }
  over i := ((h i).kron.obj (X.overObj i) (Y.overObj i)).raw_over
  license r c le t := ∃ p q, ∃ hp : X.license r c le p, ∃ hq : Y.license r c le q,
    t = fun j => Presentation.tensor (X := X.overObj _) (Y := Y.overObj _)
      (h (r j)) (p j) (q j) (X.supported hp j) (Y.supported hq j)
  has := by
    obtain ⟨p, hp⟩ := X.has
    obtain ⟨q, hq⟩ := Y.has
    exact ⟨_, p, q, hp, hq, rfl⟩
  supported := by
    rintro J r c le _ ⟨p, q, hp, hq, rfl⟩ j
    exact Presentation.tensor_over ..
  license_pull := by
    rintro J K r c le _ ⟨p, q, hp, hq, rfl⟩ s d le'
    exact ⟨_, _, X.license_pull hp s le', Y.license_pull hq s le', rfl⟩
  compare := by
    rintro J r c le _ _ ⟨p, q, hp, hq, rfl⟩ ⟨p', q', hp', hq', rfl⟩
    refine ((X.compare hp hp').kron (Y.compare hq hq')).congr (fun j => ?_)
    have e := Presentation.encode_tensor (h (r j))
      (p j) (q j) (p' j) (q' j) (X.supported hp j) (Y.supported hq j)
      (X.supported hp' j) (Y.supported hq' j) (𝟙 (X.overObj _)) (𝟙 (Y.overObj _))
    rw [Kronecker.map_id, Proj.Hom.raw_id, Proj.Hom.raw_id, Proj.Hom.raw_id] at e
    exact e.symm

variable {X X' : VP L b S} {Y Y' : VP L b T}

def tensorMap (f : X ⟶ X') (g : Y ⟶ Y') :
    tensorObj h X Y ⟶ tensorObj h X' Y' where
  raw i := Proj.Hom.mk ((f.raw i).mat.kron (g.raw i).mat) trivial
    ((h i).kron.map ((evalOver i).map f) ((evalOver i).map g)).raw.right
    ((h i).kron.map ((evalOver i).map f) ((evalOver i).map g)).raw.left
  over i := ((h i).kron.map ((evalOver i).map f) ((evalOver i).map g)).raw_over
  good := by
    rintro _ _ ⟨p, q, hp, hq, rfl⟩ ⟨p', q', hp', hq', rfl⟩
    refine ((f.good hp hp').kron (g.good hq hq')).congr (fun i => ?_)
    exact (Presentation.encode_tensor (h i)
      (p i) (q i) (p' i) (q' i) (X.supported hp i) (Y.supported hq i)
      (X'.supported hp' i) (Y'.supported hq' i)
      ((evalOver i).map f) ((evalOver i).map g)).symm

lemma raw_tensorMap (f : X ⟶ X') (g : Y ⟶ Y') (i : I) :
    (tensorMap h f g).raw i = ((h i).kron.map ((evalOver i).map f) ((evalOver i).map g)).raw := rfl

/-- External product for tame projectives.

Computed pointwise by `(h i).kron`. Definitional compatibility with
`VP.pull`. License: tensors of licensed presentations. -/
@[instance_reducible]
def tensor : BiAdd (VP L b S) (VP L b T) (VP L b U) where
  obj := tensorObj h
  map := tensorMap h
  map_id _ _ := Hom.ext fun i => by
    rw [raw_tensorMap h, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
      Kronecker.map_id, Proj.Hom.raw_id, Hom.raw_id]
    rfl
  map_comp _ _ _ _ := Hom.ext fun i => by
    rw [Hom.raw_comp, raw_tensorMap h, raw_tensorMap h, raw_tensorMap h,
      Functor.map_comp, Functor.map_comp,
      Kronecker.map_comp, Proj.Hom.raw_comp]
  map_add₁ _ _ _ := Hom.ext fun i => by
    rw [Hom.raw_add, raw_tensorMap h, raw_tensorMap h, raw_tensorMap h, Functor.map_add,
      Kronecker.map_add₁, Proj.Hom.raw_add]
  map_add₂ _ _ _ := Hom.ext fun i => by
    rw [Hom.raw_add, raw_tensorMap h, raw_tensorMap h, raw_tensorMap h, Functor.map_add,
      Kronecker.map_add₂, Proj.Hom.raw_add]

@[simp] lemma evalOver_tensor_obj (X : VP L b S) (Y : VP L b T) (i : I) :
    (evalOver i).obj ((tensor h).obj X Y) =
      (h i).kron.obj ((evalOver i).obj X) ((evalOver i).obj Y) := rfl

@[simp] lemma evalOver_tensor_map (f : X ⟶ X') (g : Y ⟶ Y') (i : I) :
    (evalOver i).map ((tensor h).map f g) =
      (h i).kron.map ((evalOver i).map f) ((evalOver i).map g) := rfl

@[simp] lemma raw_tensor_obj (X : VP L b S) (Y : VP L b T) (i : I) :
    ((tensor h).obj X Y).raw i =
      ((h i).kron.obj ((evalOver i).obj X) ((evalOver i).obj Y)).raw := rfl

@[simp] lemma raw_tensor_map (f : X ⟶ X') (g : Y ⟶ Y') (i : I) :
    ((tensor h).map f g).raw i =
      ((h i).kron.map ((evalOver i).map f) ((evalOver i).map g)).raw := rfl

lemma tensor_licensed {p q} (hp : X.Licensed p) (hq : Y.Licensed q) :
    ((tensor h).obj X Y).Licensed (fun i =>
      Presentation.tensor (X := X.overObj i) (Y := Y.overObj i)
        (h i) (p i) (q i) (X.supported hp i) (Y.supported hq i)) :=
  ⟨p, q, hp, hq, rfl⟩

lemma IsConcrete.tensor (hx : X.IsConcrete) (hy : Y.IsConcrete) :
    ((VP.tensor h).obj X Y).IsConcrete :=
  tensor_licensed h hx hy

variable (r : J → I) {c : Budget J} (le : (b.comp r).Le c)
    {S' T' U' : J → Subring R}
    (h' : ∀ j, Cross (S' j) (T' j) (U' j))
    (s : ∀ j, S (r j) ≤ S' j) (t : ∀ j, T (r j) ≤ T' j) (u : ∀ j, U (r j) ≤ U' j)

lemma pull_tensor_obj (X : VP L b S) (Y : VP L b T) :
    (pull r le u).obj ((tensor h).obj X Y) =
      (tensor h').obj ((pull r le s).obj X) ((pull r le t).obj Y) := rfl

lemma pull_tensor_map (f : X ⟶ X') (g : Y ⟶ Y') :
    (pull r le u).map ((tensor h).map f g) =
      (tensor h').map ((pull r le s).map f) ((pull r le t).map g) := rfl

end VP
end BSD.Log

end OAI.NumberTheory.BirchSwinnertonDyer
