module
public import OAI.NumberTheory.BSD.AG.VB.Line
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Algebra.Exact.Basic

/-!
# Vector bundles in pointwise AG

Constant finite rank. As in `Line`, regularity given by local frames
inside a trivial ambient family. Morphisms have a fiberwise linear map
and are required to have regular matrices relative to local frames.
Composition is strictly associative; pullback is also strict.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AG
open Filter Topology
open scoped Matrix

variable {X Y Z : Space}

section Mat

variable {p : Point X}

theorem regAt_sum_aux {ι : Type*} {s : Finset ι} {a : ι → Val X}
    (h : ∀ i, RegAt p (a i)) : RegAt p (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact RegAt.zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

variable {m n k : Type}

/-- Matrix entrywise regular. -/
def MatReg (p : Point X) (M : Matrix m n (Val X)) : Prop :=
  ∀ i j, RegAt p (M i j)

namespace MatReg
variable {M N : Matrix m n (Val X)}

theorem mul [Fintype n] (h : MatReg p M) {N : Matrix n k (Val X)} (h' : MatReg p N) :
    MatReg p (M * N) :=
  fun _ _ => regAt_sum_aux (fun _ => (h _ _).mul (h' _ _))

theorem mulVec [Fintype n] (h : MatReg p M) {s : n → Val X} (hs : ∀ j, RegAt p (s j)) :
    ∀ i, RegAt p ((M *ᵥ s) i) :=
  fun _ => regAt_sum_aux (fun _ => (h _ _).mul (hs _))

theorem one [DecidableEq m] : MatReg p (1 : Matrix m m (Val X)) := by
  intro i j
  rw [Matrix.one_apply]
  split
  · exact RegAt.one
  · exact RegAt.zero

theorem zero : MatReg p (0 : Matrix m n (Val X)) := fun _ _ => RegAt.zero

theorem add (h : MatReg p M) (h' : MatReg p N) : MatReg p (M + N) :=
  fun _ _ => (h _ _).add (h' _ _)

theorem neg (h : MatReg p M) : MatReg p (-M) := fun _ _ => (h _ _).neg

theorem smul {s : Val X} (h : MatReg p M) (hs : RegAt p s) : MatReg p (s • M) :=
  fun _ _ => hs.mul (h _ _)

theorem pull {q : Point Y} {f : Hom Y X} (h : MatReg (f.point q) M) :
    MatReg q (M.map f.val) := fun _ _ => (h _ _).pull

end MatReg
end Mat

/-- Vector bundle (constant finite rank). -/
structure VB (X : Space) where
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  frame (p : Point X) : (Matrix ι ι (Val X))ˣ
  coherence (p : Point X) : ∀ᶠ q in 𝓝 p,
    MatReg q (((frame q)⁻¹).val * (frame p).val) ∧
    MatReg q (((frame p)⁻¹).val * (frame q).val)

attribute [instance] VB.fin VB.dec

namespace VB
variable {E F G H : VB X}

def rank (E : VB X) : ℕ := Fintype.card E.ι

abbrev Raw (E : VB X) := E.ι → Val X
abbrev Fiber (E : VB X) (p : Point X) := E.ι → p.R

section
variable {ι κ : Type}

/-- Assemble matrix from pointwise matrices. Used below to give strict
compatibility with pullback to bundle operations whose formula may
involve cases on indices. -/
def assemble (f : ∀ p : Point X, Matrix ι κ p.R) : Matrix ι κ (Val X) :=
  Matrix.of fun i j => .ofFun (fun x => f ⟨_, x⟩ i j)

theorem mat_ext {M N : Matrix κ ι (Val X)}
    (h : ∀ p : Point X, M.map (Val.eval p.x) = N.map (Val.eval p.x)) : M = N := by
  ext i j R x
  exact congrFun (congrFun (h ⟨R, x⟩) i) j

@[simp] theorem assemble_eval (f : ∀ p : Point X, Matrix ι κ p.R) (p : Point X) :
    (assemble f).map (Val.eval p.x) = f p := rfl

variable [Fintype ι] [DecidableEq ι]

def assembleUnit (f : ∀ p : Point X, (Matrix ι ι p.R)ˣ) : (Matrix ι ι (Val X))ˣ where
  val := assemble (fun p => (f p).val)
  inv := assemble (fun p => ((f p)⁻¹).val)
  val_inv := mat_ext fun _ => by simp
  inv_val := mat_ext fun _ => by simp

theorem assembleUnit_one : assembleUnit (X := X) (ι := ι) (fun _ => 1) = 1 :=
  Units.ext (mat_ext fun _ => by simp [assembleUnit])

end

@[implicit_reducible] def triv (X : Space) (ι : Type) [Fintype ι] [DecidableEq ι] : VB X where
  ι := ι
  frame _ := assembleUnit (fun _ => 1)
  coherence _ := Eventually.of_forall (by
    intro p
    simp only [assembleUnit_one, inv_one, Units.val_one, mul_one]
    exact ⟨MatReg.one, MatReg.one⟩)

@[implicit_reducible] def pull (E : VB X) (f : Hom Y X) : VB Y where
  ι := E.ι
  frame p := Units.map f.val.mapMatrix.toMonoidHom (E.frame (f.point p))
  coherence p := by
    filter_upwards [f.continuous_point.continuousAt.eventually (E.coherence (f.point p))] with q h
    exact ⟨by simpa only [Matrix.map_mul] using! h.1.pull,
      by simpa only [Matrix.map_mul] using! h.2.pull⟩

@[simp] theorem pull_id (E : VB X) : E.pull (.id X) = E := rfl
theorem pull_comp (E : VB X) (f : Hom Y X) (g : Hom Z Y) :
    E.pull (f.comp g) = (E.pull f).pull g := rfl

theorem triv_frame (X : Space) (ι : Type) [Fintype ι] [DecidableEq ι] (p) :
    (triv X ι).frame p = 1 := assembleUnit_one

theorem triv_pull (ι : Type) [Fintype ι] [DecidableEq ι] (f : Hom Y X) :
    (triv X ι).pull f = triv Y ι := rfl


@[simp] theorem rank_triv (X : Space) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (triv X ι).rank = Fintype.card ι := rfl

@[simp] theorem rank_pull (E : VB X) (f : Hom Y X) : (E.pull f).rank = E.rank := rfl

def RegAt (E : VB X) (p : Point X) (s : E.Raw) : Prop :=
  ∀ i, AG.RegAt p ((((E.frame p)⁻¹).val *ᵥ s) i)

def Section (E : VB X) (s : E.Raw) : Prop := ∀ p, E.RegAt p s

/-! ## Morphisms -/

def IsMatAt (E F : VB X) (p : Point X) (M : Matrix F.ι E.ι (Val X)) : Prop :=
  MatReg p (((F.frame p)⁻¹).val * M * (E.frame p).val)

def IsMat (E F : VB X) (M : Matrix F.ι E.ι (Val X)) : Prop :=
  ∀ p, IsMatAt E F p M

namespace IsMatAt
variable {p : Point X} {M N : Matrix F.ι E.ι (Val X)}

theorem one : IsMatAt E E p 1 := by
  rw [IsMatAt, mul_one, Units.inv_mul]
  exact MatReg.one

theorem zero : IsMatAt E F p 0 := by
  rw [IsMatAt, Matrix.mul_zero, Matrix.zero_mul]
  exact MatReg.zero

theorem add (h : IsMatAt E F p M) (h' : IsMatAt E F p N) :
    IsMatAt E F p (M + N) := by
  rw [IsMatAt, Matrix.mul_add, Matrix.add_mul]
  exact MatReg.add h h'

theorem neg (h : IsMatAt E F p M) : IsMatAt E F p (-M) := by
  rw [IsMatAt, Matrix.mul_neg, Matrix.neg_mul]
  exact MatReg.neg h

theorem smul {s : Val X} (h : IsMatAt E F p M) (hs : AG.RegAt p s) :
    IsMatAt E F p (s • M) := by
  rw [IsMatAt, Matrix.mul_smul, Matrix.smul_mul]
  exact MatReg.smul h hs

theorem comp {N : Matrix G.ι F.ι (Val X)} (h : IsMatAt F G p N) (h' : IsMatAt E F p M) :
    IsMatAt E G p (N * M) := by
  have := MatReg.mul h h'
  simp only [Matrix.mul_assoc] at this
  rw [← Matrix.mul_assoc (F.frame p).val, Units.mul_inv, Matrix.one_mul] at this
  simpa only [IsMatAt, Matrix.mul_assoc] using this

theorem pull {f : Hom Y X} {q : Point Y} (h : IsMatAt E F (f.point q) M) :
    IsMatAt (E.pull f) (F.pull f) q (M.map f.val) := by
  have := MatReg.pull h
  simp only [Matrix.map_mul] at this
  exact this

end IsMatAt

abbrev RawLin (E F : VB X) := ∀ p, E.Fiber p →ₗ[p.R] F.Fiber p

def matrix (f : E.RawLin F) : Matrix F.ι E.ι (Val X) :=
  Matrix.of fun i j => .ofFun <| fun {R} x => LinearMap.toMatrix' (f ⟨R, x⟩) i j

theorem matrix_eval (f : E.RawLin F) (p : Point X) :
    (matrix f).map (Val.eval p.x) = LinearMap.toMatrix' (f p) := rfl

structure Hom (E F : VB X) where
  fiber : E.RawLin F
  regular : IsMat E F (matrix fiber)

end VB

scoped infixr:25 " ⟶ᵥ " => VB.Hom

namespace VB
variable {E F G H : VB X}

namespace Hom

@[ext] theorem ext {f g : E ⟶ᵥ F} (h : ∀ p, f.fiber p = g.fiber p) : f = g := by
  cases f; cases g; cases funext h; rfl

def mat (f : E ⟶ᵥ F) : Matrix F.ι E.ι (Val X) := matrix f.fiber

theorem isMat (f : E ⟶ᵥ F) : IsMat E F f.mat := f.regular

theorem mat_eval (f : E ⟶ᵥ F) (p : Point X) :
    f.mat.map (Val.eval p.x) = LinearMap.toMatrix' (f.fiber p) := rfl

theorem mat_injective : Function.Injective (mat (E := E) (F := F)) := by
  intro f g h
  exact ext fun p => LinearMap.toMatrix'.injective <| by rw [← mat_eval, ← mat_eval, h]

end Hom

def IsMat.hom {M : Matrix F.ι E.ι (Val X)} (h : IsMat E F M) : E ⟶ᵥ F where
  fiber p := Matrix.toLin' (M.map (Val.eval p.x))
  regular := by
    convert h using 1
    apply mat_ext
    intro p
    rw [matrix_eval]
    exact LinearMap.toMatrix'_toLin' _

@[simp] theorem IsMat.hom_mat {M : Matrix F.ι E.ι (Val X)} (h : IsMat E F M) :
    h.hom.mat = M :=
  mat_ext fun p => by rw [Hom.mat_eval]; exact LinearMap.toMatrix'_toLin' _

theorem matrix_id (E : VB X) :
    matrix (E := E) (F := E) (fun _ => LinearMap.id) = 1 :=
  mat_ext fun _ => by rw [matrix_eval]; simp

protected def id (E : VB X) : E ⟶ᵥ E :=
  ⟨fun _ => LinearMap.id, by rw [matrix_id]; exact fun _ => IsMatAt.one⟩

@[simp] theorem id_fiber (E : VB X) (p) : E.id.fiber p = LinearMap.id := rfl

@[simp] theorem id_mat (E : VB X) : E.id.mat = 1 := matrix_id E

theorem matrix_comp (g : F.RawLin G) (f : E.RawLin F) :
    matrix (E := E) (F := G) (fun p => (g p).comp (f p)) = matrix g * matrix f :=
  mat_ext fun p => by
    rw [matrix_eval, Matrix.map_mul, matrix_eval, matrix_eval, LinearMap.toMatrix'_comp]

namespace Hom

def comp (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) : E ⟶ᵥ G :=
  ⟨fun p => (g.fiber p).comp (f.fiber p), by
    rw [matrix_comp]
    exact fun p => (g.regular p).comp (f.regular p)⟩

@[simp] theorem comp_fiber (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) (p : Point X) :
    (g.comp f).fiber p = (g.fiber p).comp (f.fiber p) := rfl

@[simp] theorem comp_mat (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (g.comp f).mat = g.mat * f.mat := matrix_comp ..

@[simp] theorem id_comp (f : E ⟶ᵥ F) : F.id.comp f = f := rfl
@[simp] theorem comp_id (f : E ⟶ᵥ F) : f.comp E.id = f := rfl
theorem assoc (h : G ⟶ᵥ H) (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

def pull (m : E ⟶ᵥ F) (f : AG.Hom Y X) : E.pull f ⟶ᵥ F.pull f :=
  ⟨fun p => m.fiber (f.point p), fun _ => (m.regular _).pull⟩

theorem pull_mat (m : E ⟶ᵥ F) (f : AG.Hom Y X) :
    (m.pull f).mat = m.mat.map f.val := rfl

theorem pull_fiber (m : E ⟶ᵥ F) (f : AG.Hom Y X) (p : Point Y) :
    (m.pull f).fiber p = m.fiber (f.point p) := rfl

@[simp] theorem id_pull (E : VB X) (f : AG.Hom Y X) :
    E.id.pull f = (E.pull f).id := rfl
theorem comp_pull (g : F ⟶ᵥ G) (f : E ⟶ᵥ F) (k : AG.Hom Y X) :
    (g.comp f).pull k = (g.pull k).comp (f.pull k) := rfl
theorem pull_comp (m : E ⟶ᵥ F) (f : AG.Hom Y X) (g : AG.Hom Z Y) :
    m.pull (f.comp g) = (m.pull f).pull g := rfl

/-! ## Module structure -/

theorem matrix_zero : matrix (0 : E.RawLin F) = 0 :=
  mat_ext fun _ => by rw [matrix_eval]; simp

theorem matrix_add (f g : E.RawLin F) : matrix (f + g) = matrix f + matrix g :=
  mat_ext fun _ => by rw [matrix_eval, Matrix.map_add, matrix_eval, matrix_eval] <;> simp

theorem matrix_neg (f : E.RawLin F) : matrix (-f) = -matrix f :=
  mat_ext fun _ => by rw [matrix_eval, Matrix.map_neg, matrix_eval] <;> simp

def additive (E F : VB X) : AddSubgroup (E.RawLin F) where
  carrier := {f | IsMat E F (matrix f)}
  zero_mem' := by
    change IsMat ..
    rw [matrix_zero]; exact fun _ => IsMatAt.zero
  add_mem' {f g} h k := by
    change IsMat ..
    rw [matrix_add]; exact fun p => IsMatAt.add (h p) (k p)
  neg_mem' {f} h := by
    change IsMat ..
    rw [matrix_neg]; exact fun p => IsMatAt.neg (h p)

def additiveEquiv (E F : VB X) : (E ⟶ᵥ F) ≃ additive E F where
  toFun m := ⟨m.fiber, m.regular⟩
  invFun m := ⟨m.val, m.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (E ⟶ᵥ F) := (additiveEquiv E F).addCommGroup

@[simp] theorem zero_fiber (p) : (0 : E ⟶ᵥ F).fiber p = 0 := rfl

@[simp] theorem add_fiber (f g : E ⟶ᵥ F) (p) : (f + g).fiber p = f.fiber p + g.fiber p := rfl

@[simp] theorem neg_fiber (f : E ⟶ᵥ F) (p) : (-f).fiber p = -f.fiber p := rfl

@[simp] theorem sub_fiber (f g : E ⟶ᵥ F) (p) : (f - g).fiber p = f.fiber p - g.fiber p := rfl

@[simp] theorem zero_mat : (0 : E ⟶ᵥ F).mat = 0 := matrix_zero

@[simp] theorem add_mat (f g : E ⟶ᵥ F) : (f + g).mat = f.mat + g.mat := matrix_add ..

@[simp] theorem neg_mat (f : E ⟶ᵥ F) : (-f).mat = -f.mat := matrix_neg ..

@[simp] theorem sub_mat (f g : E ⟶ᵥ F) : (f - g).mat = f.mat - g.mat := by
  simp only [sub_eq_add_neg, add_mat, neg_mat]

theorem matrix_smul (f : E.RawLin F) (a : Val X) :
    matrix (E := E) (F := F) (fun p => a p.x • f p) = a • matrix f := by
  ext i j R x
  exact congrFun (congrFun (map_smul LinearMap.toMatrix' _ _) i) j

instance : SMul (O X) (E ⟶ᵥ F) where
  smul a f :=
    ⟨fun p => a.val p.x • f.fiber p, by
      rw [matrix_smul]
      exact fun p => (f.regular p).smul (a.reg.regAt p)⟩

@[simp] theorem osmul_fiber (a : O X) (f : E ⟶ᵥ F) (p) :
    (a • f).fiber p = a.val p.x • f.fiber p := rfl

@[simp] theorem osmul_mat (a : O X) (f : E ⟶ᵥ F) :
    (a • f).mat = a • f.mat := matrix_smul ..

instance : Module (O X) (E ⟶ᵥ F) :=
  Function.Injective.module (O X)
    (⟨⟨mat,zero_mat⟩,add_mat⟩ : (E ⟶ᵥ F) →+ Matrix F.ι E.ι (Val X))
    mat_injective osmul_mat

section
variable {A : Type} [CommRing A] [Over A X]
instance : Module A (E ⟶ᵥ F) := Module.compHom _ (algebraMap A (O X))
instance : IsScalarTower A (O X) (E ⟶ᵥ F) where
  smul_assoc a s m := mul_smul (algebraMap A (O X) a) s m

@[simp] theorem smul_mat (a : A) (f : E ⟶ᵥ F) :
    (a • f).mat = a • f.mat := osmul_mat (algebraMap A (O X) a) f
end

@[simp] theorem add_comp (g g' : F ⟶ᵥ G) (f : E ⟶ᵥ F) :
    (g + g').comp f = g.comp f + g'.comp f := rfl

@[simp] theorem comp_add (g : F ⟶ᵥ G) (f f' : E ⟶ᵥ F) :
    g.comp (f + f') = g.comp f + g.comp f' := by
  ext; simp

@[simp] theorem zero_comp (f : E ⟶ᵥ F) :
    (0 : F ⟶ᵥ G).comp f = 0 := rfl

@[simp] theorem comp_zero (g : F ⟶ᵥ G) :
    g.comp (0 : E ⟶ᵥ F) = 0 := by
  ext; simp

/-! ## Isomorphisms and exact sequences -/

def Inj (f : E ⟶ᵥ F) : Prop := ∀ p, Function.Injective (f.fiber p)
def Surj (f : E ⟶ᵥ F) : Prop := ∀ p, Function.Surjective (f.fiber p)
def Bij (f : E ⟶ᵥ F) : Prop := ∀ p, Function.Bijective (f.fiber p)
def Exact (f : E ⟶ᵥ F) (g : F ⟶ᵥ G) : Prop :=
  ∀ p, Function.Exact (f.fiber p) (g.fiber p)

end Hom

structure SES (f : E ⟶ᵥ F) (g : F ⟶ᵥ G) : Prop where
  inj : f.Inj
  exact : f.Exact g
  surj : g.Surj

theorem SES.pull {f : E ⟶ᵥ F} {g : F ⟶ᵥ G} (h : SES f g) (k : AG.Hom Y X) :
    SES (f.pull k) (g.pull k) :=
  ⟨fun p => h.inj (k.point p), fun p => h.exact (k.point p), fun p => h.surj (k.point p)⟩

structure Iso (E F : VB X) where
  hom : E ⟶ᵥ F
  inv : F ⟶ᵥ E
  inv_hom : inv.comp hom = E.id
  hom_inv : hom.comp inv = F.id

attribute [simp] Iso.inv_hom Iso.hom_inv

end VB

scoped infix:25 " ≃ᵥ " => VB.Iso

namespace VB
variable {E F G : VB X}

namespace Iso

@[ext] theorem ext {f g : E ≃ᵥ F} (h : f.hom = g.hom) : f = g := by
  have : f.inv = g.inv := by
    calc f.inv = f.inv.comp (g.hom.comp g.inv) := by simp
        _ = (f.inv.comp f.hom).comp g.inv := by rw [h,Hom.assoc]
        _ = g.inv := by simp
  cases f; cases g; cases h; cases this; rfl

def refl (E : VB X) : E ≃ᵥ E := ⟨E.id, E.id, rfl, rfl⟩

def symm (f : E ≃ᵥ F) : F ≃ᵥ E := ⟨f.inv, f.hom, f.hom_inv, f.inv_hom⟩

@[simp] theorem symm_symm (f : E ≃ᵥ F) : f.symm.symm = f := rfl

def trans (f : E ≃ᵥ F) (g : F ≃ᵥ G) : E ≃ᵥ G where
  hom := g.hom.comp f.hom
  inv := f.inv.comp g.inv
  inv_hom := by rw [Hom.assoc, ← Hom.assoc g.inv, g.inv_hom, Hom.id_comp, f.inv_hom]
  hom_inv := by rw [Hom.assoc, ← Hom.assoc f.hom, f.hom_inv, Hom.id_comp, g.hom_inv]

def pull (e : E ≃ᵥ F) (k : AG.Hom Y X) : E.pull k ≃ᵥ F.pull k where
  hom := e.hom.pull k
  inv := e.inv.pull k
  inv_hom := by rw [← Hom.comp_pull, e.inv_hom, Hom.id_pull]
  hom_inv := by rw [← Hom.comp_pull, e.hom_inv, Hom.id_pull]

def fiber (e : E ≃ᵥ F) (p : Point X) : E.Fiber p ≃ₗ[p.R] F.Fiber p :=
  LinearEquiv.ofLinearMap (e.hom.fiber p) (e.inv.fiber p)
    (congrArg (fun m => m.fiber p) e.hom_inv)
    (congrArg (fun m => m.fiber p) e.inv_hom)

theorem bij (e : E ≃ᵥ F) : e.hom.Bij := fun p => (e.fiber p).bijective

end Iso

/-! ## Sections -/

variable {p : Point X} {s t : E.Raw}

theorem RegAt.add (h : E.RegAt p s) (k : E.RegAt p t) : E.RegAt p (s + t) := by
  intro i
  rw [Matrix.mulVec_add, Pi.add_apply]
  exact (h i).add (k i)

theorem RegAt.neg (h : E.RegAt p s) : E.RegAt p (-s) := by
  intro i
  rw [Matrix.mulVec_neg, Pi.neg_apply]
  exact (h i).neg

theorem RegAt.smul_val {a : Val X} (h : E.RegAt p s) (ha : AG.RegAt p a) : E.RegAt p (a • s) := by
  intro i
  rw [Matrix.mulVec_smul, Pi.smul_apply]
  exact ha.mul (h i)

theorem RegAt.osmul (h : E.RegAt p s) (a : O X) : E.RegAt p (a • s) :=
  h.smul_val (a.reg.regAt p)

@[simp] theorem regAt_zero (E : VB X) (p) : E.RegAt p 0 := by
  intro i
  rw [Matrix.mulVec_zero, Pi.zero_apply]
  exact AG.RegAt.zero

theorem IsMatAt.mulVec {M : Matrix F.ι E.ι (Val X)} (h : IsMatAt E F p M) (k : E.RegAt p s) :
    F.RegAt p (M *ᵥ s) := by
  have := MatReg.mulVec h k
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc] at this
  rw [Units.mul_inv, Matrix.mul_one] at this
  simpa only [RegAt, Matrix.mulVec_mulVec] using this

def sections (E : VB X) : Submodule (O X) E.Raw where
  carrier := {s | E.Section s}
  zero_mem' := E.regAt_zero
  add_mem' h k p := (h p).add (k p)
  smul_mem' a _ h p := (h p).osmul a

abbrev Γ (E : VB X) : Type 1 := E.sections

theorem Γ.isSection (u : E.Γ) : E.Section u.val := u.property

def Hom.Γ (f : E ⟶ᵥ F) : E.Γ →ₗ[O X] F.Γ where
  toFun u := ⟨f.mat *ᵥ u.val, fun p => (f.isMat p).mulVec (u.isSection p)⟩
  map_add' _ _ := Subtype.ext (Matrix.mulVec_add ..)
  map_smul' _ _ := Subtype.ext (Matrix.mulVec_smul ..)

end VB

namespace Line

/-! ## Lines as vector bundles -/

def m₁ (a : Val X) : Matrix Unit Unit (Val X) := Matrix.of (fun _ _ => a)

theorem m₁_one : m₁ (1 : Val X) = 1 := by ext; simp [m₁]

theorem m₁_mul (a b : Val X) : m₁ (a * b) = m₁ a * m₁ b := by
  ext; simp [Matrix.mul_apply, m₁]

def u₁ (a : (Val X)ˣ) : (Matrix Unit Unit (Val X))ˣ where
  val := m₁ a.val
  inv := m₁ ((a⁻¹).val)
  val_inv := by rw [← m₁_mul, Units.mul_inv, m₁_one]
  inv_val := by rw [← m₁_mul, Units.inv_mul, m₁_one]

@[implicit_reducible] def vb (L : Line X) : VB X where
  ι := Unit
  frame p := u₁ (L.frame p)
  coherence p := by
    filter_upwards [L.coherence p] with q h
    change MatReg q (m₁ _ * m₁ _) ∧ MatReg q (m₁ _ * m₁ _)
    rw [← m₁_mul, ← m₁_mul]
    exact ⟨fun _ _ => h.1, fun _ _ => h.2⟩

@[simp] theorem rank_vb (L : Line X) : L.vb.rank = 1 := Fintype.card_unit

theorem zero_vb (X : Space) : (0 : Line X).vb = VB.triv X Unit := rfl

theorem pull_vb (L : Line X) (f : Hom Y X) :
    (L.pull f).vb = L.vb.pull f := rfl

theorem vb_regAt (L : Line X) (p) (s : L.vb.Raw) :
    L.vb.RegAt p s ↔ L.RegAt p (s ()) := by
  change (∀ i : Unit, AG.RegAt p ((m₁ _ *ᵥ (show Unit → Val X from s)) i)) ↔ _
  simp [Matrix.mulVec, dotProduct, m₁, RegAt]

theorem vb_section (L : Line X) (s : L.vb.Raw) :
    L.vb.Section s ↔ L.Section (s ()) :=
  forall_congr' fun p => L.vb_regAt p s

theorem isMatAt_m₁ (L M : Line X) (p : Point X) (s : Val X) :
    VB.IsMatAt L.vb M.vb p (m₁ s) ↔ (M - L).RegAt p s := by
  change MatReg p (m₁ ((M.frame p)⁻¹).val * m₁ s * m₁ (L.frame p).val) ↔ _
  rw [← m₁_mul, ← m₁_mul, RegAt, sub_eq_add_neg, add_frame, neg_frame, mul_inv, inv_inv,
      Units.val_mul, mul_right_comm _ s]
  exact ⟨fun h => h () (), fun h _ _ => h⟩

theorem isMat_m₁ (L M : Line X) (s : Val X) :
    VB.IsMat L.vb M.vb (m₁ s) ↔ (M - L).Section s :=
  forall_congr' fun p => L.isMatAt_m₁ M p s

def hom {L M : Line X} {s : Val X} (h : (M - L).Section s) : L.vb ⟶ᵥ M.vb :=
  ((L.isMat_m₁ M s).mpr h).hom

@[simp] theorem hom_mat {L M : Line X} {s : Val X} (h : (M - L).Section s) :
    (hom h).mat = m₁ s := VB.IsMat.hom_mat _

theorem section_mat {L M : Line X} (f : L.vb ⟶ᵥ M.vb) :
    (M - L).Section (f.mat () ()) :=
  (L.isMat_m₁ M _).mp f.isMat

end Line

end OAI.NumberTheory.BSD.AG
