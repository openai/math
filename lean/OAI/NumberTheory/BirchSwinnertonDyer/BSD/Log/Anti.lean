module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VP
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver
public import Mathlib.CategoryTheory.Preadditive.Opposite

/-!
# Transposition to an opposite ring

Matrix API including projectives and presentations. When the
anti-equivalence used is `op`, double transposition is definitionally
the identity.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log
open CategoryTheory

structure Anti (R S : Type*) [Ring R] [Ring S] where
  e : R ≃+ S
  one : e 1 = 1
  mul (x y) : e (x*y) = e y * e x

namespace Anti

variable {R S : Type*} [Ring R] [Ring S]
variable (a : Anti R S)

@[instance_reducible] def op (R : Type*) [Ring R] : Anti R Rᵐᵒᵖ where
  e := MulOpposite.opAddEquiv
  one := rfl
  mul _ _ := rfl

@[instance_reducible] def symm : Anti S R where
  e := a.e.symm
  one := a.e.injective (by simp [a.one])
  mul _ _ := a.e.injective (by simp [a.mul])

lemma cancel (x) : a.symm.e (a.e x) = x := a.e.symm_apply_apply x
lemma cancel' (x) : a.e (a.symm.e x) = x := a.e.apply_symm_apply x

def Maps (U : Subring R) (V : Subring S) : Prop :=
  ∀ x, a.e x ∈ V ↔ x ∈ U

lemma Maps.symm {U V} {a : Anti R S} (h : a.Maps U V) : a.symm.Maps V U := by
  intro x
  rw [← h, a.cancel']


variable {m n k : Type}

/-- Transposition. -/
def tr (x : Matrix m n R) : Matrix n m S := Matrix.of fun i j => a.e (x j i)

lemma tr_apply (x : Matrix m n R) (i j) : a.tr x i j = a.e (x j i) := rfl

lemma tr_tr (x : Matrix m n R) : a.symm.tr (a.tr x) = x :=
  Matrix.ext fun _ _ => a.cancel _

lemma tr_tr' (x : Matrix m n S) : a.tr (a.symm.tr x) = x :=
  Matrix.ext fun _ _ => a.cancel' _

lemma tr_injective : Function.Injective (a.tr : Matrix m n R → _) :=
  Function.LeftInverse.injective (g := a.symm.tr) (a.tr_tr)

lemma tr_zero : a.tr (0 : Matrix m n R) = 0 :=
  Matrix.ext fun _ _ => map_zero a.e

lemma tr_add (x y : Matrix m n R) : a.tr (x+y) = a.tr x + a.tr y :=
  Matrix.ext fun i j => map_add a.e (x j i) (y j i)

lemma tr_one [DecidableEq m] : a.tr (1 : Matrix m m R) = 1 := by
  ext i j
  simp [tr_apply, Matrix.one_apply, eq_comm, apply_ite a.e, a.one]

lemma tr_mul [Fintype n] (x : Matrix m n R) (y : Matrix n k R) :
    a.tr (x*y) = a.tr y * a.tr x := by
  ext i j
  simp only [tr_apply, Matrix.mul_apply, map_sum, a.mul]


variable {X Y : Raw R}

@[instance_reducible] def rawObj (X : Raw R) : Raw S :=
  Raw.mk X.shape (a.tr X.proj) (by rw [← a.tr_mul, X.proj_idem])

def rawMap (f : X ⟶ Y) : a.rawObj Y ⟶ a.rawObj X :=
  Raw.hom (a.tr f.matrix)
    (show a.tr f.matrix * a.tr Y.proj = _ by rw [← a.tr_mul, f.left_matrix])
    (show a.tr X.proj * a.tr f.matrix = _ by rw [← a.tr_mul, f.right_matrix])

lemma rawProj (X : Raw R) : (a.rawObj X).proj = a.tr X.proj := rfl
lemma rawMatrix (f : X ⟶ Y) : (a.rawMap f).matrix = a.tr f.matrix := rfl

@[instance_reducible] def raw : (Raw R)ᵒᵖ ⥤ Raw S where
  obj X := a.rawObj X.unop
  map f := a.rawMap f.unop
  map_id _ := rfl
  map_comp _ _ := Proj.Hom.ext_matrix (a.tr_mul ..)

instance : a.raw.Additive where
  map_add := Proj.Hom.ext_matrix (a.tr_add ..)

instance : a.raw.Faithful where
  map_injective h := congrArg Quiver.Hom.op (Proj.Hom.ext_matrix
    (a.tr_injective (congrArg (fun f => f.matrix) h)))

def preimage (g : a.rawObj Y ⟶ a.rawObj X) : X ⟶ Y :=
  Raw.hom (a.symm.tr g.matrix)
    (a.tr_injective (by rw [tr_mul, tr_tr', ← a.rawProj X, g.left_matrix]))
    (a.tr_injective (by rw [tr_mul, tr_tr', ← a.rawProj Y, g.right_matrix]))


lemma rawMap_preimage (g : a.rawObj Y ⟶ a.rawObj X) :
    a.rawMap (a.preimage g) = g := Proj.Hom.ext_matrix (a.tr_tr' _)

instance : a.raw.Full where
  map_surjective g := ⟨(a.preimage g).op, a.rawMap_preimage g⟩

section

variable {U : Subring R} {V : Subring S} (h : a.Maps U V)
include h

lemma over_iff (X : Raw R) : (a.rawObj X).over V ↔ X.over U :=
  ⟨fun hf i j => (h _).mp (hf j i), fun hf i j => (h _).mpr (hf j i)⟩

lemma map_over_iff (f : X ⟶ Y) : (a.rawMap f).over V ↔ f.over U :=
  ⟨fun hf i j => (h _).mp (hf j i), fun hf i j => (h _).mpr (hf j i)⟩

@[instance_reducible] def rawOver : (RawOver U)ᵒᵖ ⥤ RawOver V :=
  RawOver.liftFunctor ((RawOver.forget U).op ⋙ a.raw)
    (fun f => (a.map_over_iff h _).mpr f.unop.raw_over)

instance : (a.rawOver h).Additive := by unfold rawOver; infer_instance

instance : (a.rawOver h).Faithful where
  map_injective e :=
    ((RawOver.forget U).op ⋙ a.raw).map_injective (congrArg (fun f => f.raw) e)


instance : (a.rawOver h).Full where
  map_surjective {X Y} g := by
    have hov : (a.preimage (X := Y.unop.raw) (Y := X.unop.raw) g.raw).over U :=
      (a.map_over_iff h (a.preimage (X := Y.unop.raw) (Y := X.unop.raw) g.raw)).mp (by rw [rawMap_preimage]; exact g.raw_over)
    exact ⟨(RawOver.liftHom _ hov).op, Proj.Hom.raw_ext (a.rawMap_preimage _)⟩

end

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Raw.mk_proj (X : Raw R) {p : Matrix X.shape X.shape R} (e : p = X.proj)
    (hp : p*p=p) : Raw.mk X.shape p hp = X := by subst p; rfl

lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.RawOver.eq_of_raw {U : Subring R} (X Y : RawOver U) (e : X.raw = Y.raw) :
    X = Y := by
  have : ∀ {Z W : Raw R}, Z = W → ∀ (h : Z.over U) (h' : W.over U), RawOver.lift Z h = RawOver.lift W h' := by
    rintro _ _ rfl _ _
    rfl
  exact this e X.raw_over Y.raw_over

lemma inverse_obj (X : Raw R) : a.symm.rawObj (a.rawObj X) = X :=
  Raw.mk_proj X (a.tr_tr _) _

instance : a.raw.EssSurj where
  mem_essImage X := ⟨Opposite.op (a.symm.rawObj X), ⟨eqToIso (a.symm.inverse_obj X)⟩⟩

instance {U V} (h : a.Maps U V) : (a.rawOver h).EssSurj where
  mem_essImage X := ⟨Opposite.op ((a.symm.rawOver h.symm).obj (Opposite.op X)),
    ⟨eqToIso (RawOver.eq_of_raw _ _ (a.symm.inverse_obj X.raw))⟩⟩


instance : a.raw.IsEquivalence where

instance {U V} (h : a.Maps U V) : (a.rawOver h).IsEquivalence where

@[instance_reducible] def pres (p : Presentation X) : Presentation (a.rawObj X) where
  n := p.n
  i := Raw.hom (a.tr p.p.matrix)
    (by rw [a.rawProj, ← tr_mul, p.p.left_matrix]) (Matrix.one_mul _)
  p := Raw.hom (a.tr p.i.matrix) (Matrix.mul_one _)
    (by rw [a.rawProj, ← tr_mul, p.i.right_matrix])
  ip := by
    apply Proj.Hom.ext_matrix
    rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_hom, Proj.Hom.matrix_hom,
      ← tr_mul, ← Proj.Hom.matrix_comp, p.ip]
    rfl

@[instance_reducible] def unpres (p : Presentation (a.rawObj X)) : Presentation X where
  n := p.n
  i := Raw.hom (a.symm.tr p.p.matrix)
    (a.tr_injective (by rw [tr_mul, tr_tr', ← a.rawProj, p.p.left_matrix]))
    (Matrix.one_mul _)
  p := Raw.hom (a.symm.tr p.i.matrix) (Matrix.mul_one _)
    (a.tr_injective (by rw [tr_mul, tr_tr', ← a.rawProj, p.i.right_matrix]))
  ip := by
    apply Proj.Hom.ext_matrix
    apply a.tr_injective
    rw [Proj.Hom.matrix_comp, Proj.Hom.matrix_hom, Proj.Hom.matrix_hom,
      tr_mul, tr_tr', tr_tr', ← Proj.Hom.matrix_comp, p.ip]
    rfl


lemma _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Presentation.mk_self (p : Presentation X)
    {j : X ⟶ standard R p.n} {g} (h : j ≫ g = 𝟙 _)
    (hi : j.matrix = p.i.matrix) (hp : g.matrix = p.p.matrix) :
    Presentation.mk p.n j g h = p := by
  obtain rfl := Proj.Hom.ext_matrix hi
  obtain rfl := Proj.Hom.ext_matrix hp
  rfl

lemma unpres_pres (p : Presentation X) : a.unpres (a.pres p) = p :=
  Presentation.mk_self p _ (a.tr_tr _) (a.tr_tr _)

lemma pres_unpres (p : Presentation (a.rawObj X)) : a.pres (a.unpres p) = p :=
  Presentation.mk_self p _ (a.tr_tr' _) (a.tr_tr' _)

lemma pres_taut (X : Raw R) :
    a.pres (.taut X) = .taut (a.rawObj X) := rfl

lemma pres_i (p : Presentation X) : (a.pres p).i.matrix = a.tr p.p.matrix := rfl

lemma pres_p (p : Presentation X) : (a.pres p).p.matrix = a.tr p.i.matrix := rfl

lemma unpres_i (p : Presentation (a.rawObj X)) : (a.unpres p).i.matrix = a.symm.tr p.p.matrix := rfl

lemma unpres_p (p : Presentation (a.rawObj X)) : (a.unpres p).p.matrix = a.symm.tr p.i.matrix := rfl

lemma pres_encode (p : Presentation X) (q : Presentation Y) (f : X ⟶ Y) :
    (a.pres q).encode (a.pres p) (a.rawMap f) = a.tr (p.encode q f) := by
  simp only [Presentation.encode, Proj.Hom.matrix_comp, pres_i, pres_p, rawMatrix,
    tr_mul, Matrix.mul_assoc]


lemma encode_unpres (p : Presentation (a.rawObj X)) (q : Presentation (a.rawObj Y)) (f : X ⟶ Y) :
    q.encode p (a.rawMap f) = a.tr ((a.unpres p).encode (a.unpres q) f) := by
  simp only [Presentation.encode, Proj.Hom.matrix_comp, rawMatrix, unpres_i, unpres_p,
    tr_mul, tr_tr', Matrix.mul_assoc]

lemma pres_over {U V} (h : a.Maps U V) {p : Presentation X} (hp : p.over U) :
    (a.pres p).over V :=
  ⟨fun i j => (h _).mpr (hp.2 j i), fun i j => (h _).mpr (hp.1 j i)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Anti
