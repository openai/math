module

public import OAI.NumberTheory.BSD.RADCOM.EC.AG.Line
public import Mathlib.Data.Matrix.Basic

/-! # Matrix bundles

Frames are chosen at every point; a bundle is its transition cocycle
on grid tests, and bundle maps are raw matrices satisfying naturality. -/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.AG

open CategoryTheory

variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
variable {X Y Z : Space A}

open Space

variable {m n p : Type}

namespace Mat

section
variable {R S : Type*} [CommRing R] [CommRing S] {F : Type*}
  [FunLike F R S] [RingHomClass F R S] (φ : F)

lemma map_zero : (0 : Matrix m n R).map φ = 0 :=
  Matrix.map_zero _ (_root_.map_zero φ)

lemma map_one [DecidableEq m] : (1 : Matrix m m R).map φ = 1 :=
  Matrix.map_one _ (_root_.map_zero φ) (_root_.map_one φ)

lemma map_add (x y : Matrix m n R) : (x + y).map φ = x.map φ + y.map φ :=
  Matrix.map_add _ (_root_.map_add φ) _ _

lemma map_smul (r : R) (x : Matrix m n R) : (r • x).map φ = φ r • x.map φ := by
  ext
  exact map_mul φ _ _

end

lemma fn_ext {f g : Matrix m n X.Fn}
    (h : ∀ {R} (x : X R), f.map (Fn.eval x) = g.map (Fn.eval x)) : f = g := by
  ext i j R x
  exact Matrix.ext_iff.mpr (h x) i j

def fn (f : ∀ {R}, X R → Matrix m n R) : Matrix m n X.Fn :=
  Matrix.of fun i j => fun _ x => f x i j

@[simp] lemma fn_eval (f : ∀ {R}, X R → Matrix m n R) {R} (x : X R) :
    (fn f).map (Fn.eval x) = f x := rfl

end Mat

namespace Grid

variable {ι : Type} {R : ι → LR A} {S : LR A} (g : Grid R S)

def mat (M : ∀ i, Matrix m n (R i)) : Matrix m n S :=
  Matrix.of fun j k => g fun i => M i j k

lemma mat_apply (M : ∀ i, Matrix m n (R i)) (j k) :
    g.mat M j k = g (fun i => M i j k) := rfl

@[simp] lemma mat_one [DecidableEq m] :
    g.mat (fun _ => (1 : Matrix m m _)) = 1 := by
  ext j k
  simp only [mat_apply, Matrix.one_apply]
  split
  · exact map_one g
  · exact map_zero g

lemma mat_mul [Fintype n] (M : ∀ i, Matrix m n (R i)) (N : ∀ i, Matrix n p (R i)) :
    g.mat (fun i => M i * N i) = g.mat M * g.mat N := by
  ext j k
  simp only [mat_apply, Matrix.mul_apply]
  simp_rw [← map_mul, ← map_sum]
  congr 1
  ext
  simp

lemma mat_smul (r : ∀ i, R i) (M : ∀ i, Matrix m n (R i)) :
    g.mat (fun i => r i • M i) = g r • g.mat M := by
  ext j k
  exact map_mul g r _

end Grid

structure Bundle (X : Space A) (m : Type) [Fintype m] [DecidableEq m] where
  act : ∀ {S} (_ : X.Test S), Matrix m m S
  unit {S} (t : X.Test S) : IsUnit (act t)
  proj {ι : Type} (R : ι → LR A) (i : ι) (x) :
    act ⟨.proj R i,x⟩ = 1
  comp {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x) :
    act ⟨.thenMap f g,x⟩ =
      act ⟨g,fun j => X.map (f j) x⟩ * g.mat (fun j => act ⟨f j,x⟩)

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]

namespace Bundle

@[ext] lemma ext {V W : Bundle X m}
    (h : ∀ {S} (t : X.Test S), V.act t = W.act t) : V = W := by
  cases V; cases W; congr; funext S t; exact h _

def free (X : Space A) (m : Type) [Fintype m] [DecidableEq m] : Bundle X m where
  act _ := 1
  unit _ := isUnit_one
  proj _ _ _ := rfl
  comp _ _ _ := by simp

@[simp] lemma free_act {S} (t : X.Test S) : (free X m).act t = 1 := rfl

variable (V : Bundle X m) (W : Bundle X n) (P : Bundle X p)

def hom : Submodule X.Reg (Matrix n m X.Fn) where
  carrier := {f | ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt * V.act t = W.act t * f.map t.src}
  zero_mem' _ t := by rw [Mat.map_zero, Mat.map_zero, Matrix.zero_mul, Matrix.mul_zero]
  add_mem' h k _ t := by
    rw [Mat.map_add, Mat.map_add, Matrix.add_mul, Matrix.mul_add, h t, k t]
  smul_mem' r f h _ t := by
    change (r.val • f).map t.tgt * _ = _ * (r.val • f).map t.src
    rw [Mat.map_smul, Mat.map_smul, Matrix.smul_mul, Matrix.mul_smul, h t, r.property t]

abbrev sects : Submodule X.Reg (Matrix m Unit X.Fn) := (free X Unit).hom V

lemma one_mem : 1 ∈ V.hom V := by
  intro S t
  rw [Mat.map_one, Mat.map_one, Matrix.one_mul, Matrix.mul_one]

variable {V W P} {f : Matrix n m X.Fn}

/-- Regularity condition for a raw matrix. -/
lemma mem_hom : f ∈ V.hom W ↔
    ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt * V.act t = W.act t * f.map t.src := Iff.rfl

lemma mem_hom_grid : f ∈ V.hom W ↔
    ∀ {ι : Type} {R : ι → LR A} {S} (g : Grid R S) (x),
      f.map (Fn.eval (X.map g x)) * V.act ⟨g,x⟩ =
        W.act ⟨g,x⟩ * g.mat (fun i => f.map (Fn.eval (x i))) :=
  ⟨fun h _ _ _ g x => h ⟨g,x⟩, fun h _ t => h t.grid t.x⟩

lemma mem_from_free : f ∈ (free X m).hom W ↔
    ∀ ⦃S⦄ (t : X.Test S), f.map t.tgt = W.act t * f.map t.src := by
  simp [mem_hom]

lemma mem_sects {s : Matrix m Unit X.Fn} : s ∈ V.sects ↔
    ∀ ⦃S⦄ (t : X.Test S), s.map t.tgt = V.act t * s.map t.src := mem_from_free

lemma mem_free_free : f ∈ (free X m).hom (free X n) ↔ ∀ i j, f i j ∈ X.Reg := by
  simp only [mem_from_free, free_act, Matrix.one_mul]
  exact ⟨fun h i j _ t => Matrix.ext_iff.mpr (h t) i j,
    fun h _ t => Matrix.ext fun i j => h i j t⟩

lemma mul_mem {g : Matrix p n X.Fn} (hg : g ∈ W.hom P) (hf : f ∈ V.hom W) :
    g * f ∈ V.hom P := by
  intro S t
  rw [Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, hf t,
    ← Matrix.mul_assoc, hg t, Matrix.mul_assoc]

lemma inv_mem (hf : f ∈ V.hom W) {g : Matrix m n X.Fn}
    (h : g * f = 1) (k : f * g = 1) : g ∈ W.hom V := by
  intro S t
  calc
    _ = (g.map t.tgt * W.act t) * (f * g).map t.src := by rw [k, Mat.map_one, Matrix.mul_one]
    _ = _ := by
      rw [Matrix.map_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (W.act t),
        ← hf t, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.map_mul, h,
        Mat.map_one, Matrix.one_mul]

variable (V)

def pull (u : Y ⟶ X) : Bundle Y m where
  act t := V.act (t.post u)
  unit _ := V.unit _
  proj _ _ _ := V.proj ..
  comp {ι κ R S T} g h x := by
    change V.act ⟨.thenMap g h, fun i => u (x i)⟩ =
      V.act ⟨h,fun j => u (Y.map (g j) x)⟩ * _
    rw [V.comp]
    simp_rw [u.natural]

section

variable (act : ∀ {S} (_ : X.Test S), Matrix m m S)

def UnitLaw : Prop := ∀ {S} (t : X.Test S), IsUnit (act t)

def ProjLaw : Prop := ∀ {ι : Type} (R : ι → LR A) (i : ι) (x),
    act ⟨.proj R i,x⟩ = 1

def CompLaw : Prop := ∀ {ι κ : Type} {R : ι → LR A} {S : κ → LR A} {T : LR A}
    (f : ∀ j, Grid R (S j)) (g : Grid S T) (x),
    act ⟨.thenMap f g,x⟩ =
      act ⟨g,fun j => X.map (f j) x⟩ * g.mat (fun j => act ⟨f j,x⟩)

/-- Constructor with proof fields factored as in `Space.mkFast`. -/
abbrev mkFast (h : UnitLaw act) (k : ProjLaw act) (l : CompLaw act) : Bundle X m :=
  @Bundle.mk _ _ _ _ _ _ @act
    (@id (UnitLaw act) @h) (@id (ProjLaw act) @k) (@id (CompLaw act) @l)

end

def base (φ : A →+* B) : Bundle (X.base φ) m :=
  mkFast (fun t => V.act t.restrict) (fun _ => V.unit _) (fun _ _ _ => V.proj ..)
    (fun g h x => V.comp (fun j => (g j).restrict φ) (h.restrict φ) x)

@[simp] lemma pull_act (u : Y ⟶ X) {S} (t : Y.Test S) :
    (V.pull u).act t = V.act (t.post u) := rfl

lemma base_act (φ : A →+* B) {S} (t : (X.base φ).Test S) :
    (V.base φ).act t = V.act t.restrict := rfl

lemma pull_free (u : Y ⟶ X) : (free X m).pull u = free Y m := rfl

lemma base_free (φ : A →+* B) : (free X m).base φ = free (X.base φ) m := rfl

variable {V}

lemma comap_mem (u : Y ⟶ X) (hf : f ∈ V.hom W) :
    f.map u.comap ∈ (V.pull u).hom (W.pull u) := by
  intro S t
  rw [show (f.map u.comap).map t.tgt = f.map (t.post u).tgt from
    Matrix.ext (fun _ _ => (t.tgt_post u _).symm)]
  exact hf _

lemma extend_mem (φ : A →+* B) (hf : f ∈ V.hom W) :
    f.map (X.extend φ) ∈ (V.base φ).hom (W.base φ) :=
  fun _ t => hf t.restrict

def mulLeft (hf : f ∈ V.hom W) (P : Bundle X p) :
    P.hom V →ₗ[X.Reg] P.hom W where
  toFun s := ⟨f * s.val, mul_mem hf s.property⟩
  map_add' _ _ := Subtype.ext (Matrix.mul_add ..)
  map_smul' _ _ := Subtype.ext (Matrix.mul_smul ..)

def mulRight (hf : f ∈ V.hom W) (P : Bundle X p) :
    W.hom P →ₗ[X.Reg] V.hom P where
  toFun s := ⟨s.val * f, mul_mem s.property hf⟩
  map_add' _ _ := Subtype.ext (Matrix.add_mul ..)
  map_smul' _ _ := Subtype.ext (Matrix.smul_mul ..)

variable (V W)

def homPull (u : Y ⟶ X) : V.hom W →ₗ[A] (V.pull u).hom (W.pull u) where
  toFun s := ⟨s.val.map u.comap, comap_mem u s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def homBase (φ : A →+* B) : V.hom W →ₛₗ[φ] (V.base φ).hom (W.base φ) where
  toFun s := ⟨s.val.map (X.extend φ), extend_mem φ s.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Γpull (u : Y ⟶ X) : V.sects →ₗ[A] (V.pull u).sects :=
  homPull (free X Unit) V u

def Γbase (φ : A →+* B) : V.sects →ₛₗ[φ] (V.base φ).sects :=
  homBase (free X Unit) V φ

variable {V W}

def Γmap (hf : f ∈ V.hom W) : V.sects →ₗ[A] W.sects :=
  (mulLeft hf (free X Unit)).restrictScalars A

@[simp] lemma mulLeft_val (hf : f ∈ V.hom W) (s : P.hom V) :
    (mulLeft hf P s).val = f * s.val := rfl

@[simp] lemma mulRight_val (hf : f ∈ V.hom W) (s : W.hom P) :
    (mulRight hf P s).val = s.val * f := rfl

@[simp] lemma homPull_val (u : Y ⟶ X) (s : V.hom W) :
    (homPull V W u s).val = s.val.map u.comap := rfl

@[simp] lemma homBase_val (φ : A →+* B) (s : V.hom W) :
    (homBase V W φ s).val = s.val.map (X.extend φ) := rfl

@[simp] lemma Γpull_val (u : Y ⟶ X) (s : V.sects) :
    (Γpull V u s).val = s.val.map u.comap := rfl

@[simp] lemma Γbase_val (φ : A →+* B) (s : V.sects) :
    (Γbase V φ s).val = s.val.map (X.extend φ) := rfl

@[simp] lemma Γmap_val (hf : f ∈ V.hom W) (s : V.sects) :
    (Γmap hf s).val = f * s.val := rfl

variable (V)

/-- Tensor with a line, keeping the index type. -/
def twist (L : Line X) : Bundle X m where
  act {S} t := (L.act t : S) • V.act t
  unit {S} t := by
    rw [Algebra.smul_def]
    exact ((L.act t).isUnit.map (algebraMap S _)).mul (V.unit t)
  proj R i x := by rw [V.proj, L.proj, one_smul]
  comp g h x := by
    rw [V.comp, L.comp, Grid.mat_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

@[simp] lemma twist_act (L : Line X) {S} (t : X.Test S) :
    (V.twist L).act t = (L.act t : S) • V.act t := rfl

lemma twist_zero : V.twist 0 = V := ext fun _ => one_smul _ _

lemma twist_twist (L M : Line X) : (V.twist L).twist M = V.twist (L+M) := by
  apply ext
  intro S t
  rw [twist_act, twist_act, twist_act, smul_smul, mul_comm]
  rfl

lemma pull_twist (L : Line X) (u : Y ⟶ X) :
    (V.twist L).pull u = (V.pull u).twist (L.pull u) := rfl

lemma base_twist (L : Line X) (φ : A →+* B) :
    (V.twist L).base φ = (V.base φ).twist (L.base φ) := rfl

variable {V}

lemma twist_mem (L : Line X) (hf : f ∈ V.hom W) :
    f ∈ (V.twist L).hom (W.twist L) := by
  intro S t
  rw [twist_act, twist_act, Matrix.mul_smul, Matrix.smul_mul, hf t]

lemma hom_twist_twist (V : Bundle X m) (W : Bundle X n) (L : Line X) :
    (V.twist L).hom (W.twist L) = V.hom W := by
  apply le_antisymm
  · intro f hf
    simpa only [twist_twist, add_neg_cancel, twist_zero] using twist_mem (-L) hf
  · exact fun _ hf => twist_mem L hf

lemma smul_mem {L : Line X} {s : X.Fn} (hs : s ∈ L.sects) (hf : f ∈ V.hom W) :
    s • f ∈ V.hom (W.twist L) := by
  intro S t
  rw [Mat.map_smul, Mat.map_smul, twist_act, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hf t, hs t]

lemma twist_left (V : Bundle X m) (W : Bundle X n) (L : Line X) :
    (V.twist L).hom W = V.hom (W.twist (-L)) := by
  rw [← hom_twist_twist (V.twist L) W (-L), twist_twist, add_neg_cancel, twist_zero]

end Bundle

namespace Line

open Bundle

variable (L M : Line X)

def bundle : Bundle X Unit where
  act t := Matrix.of fun _ _ => (L.act t).val
  unit t := by
    rw [show Matrix.of (fun (_ _ : Unit) => (L.act t).val) =
      (L.act t).val • 1 by ext; simp]
    exact ((free X Unit).twist L).unit t
  proj _ _ _ := Matrix.ext fun _ _ => L.proj ..
  comp _ _ _ := by
    ext
    simp [Matrix.mul_apply]
    exact L.comp ..

@[simp] lemma bundle_act {S} (t : X.Test S) (i j : Unit) :
    L.bundle.act t i j = (L.act t : S) := rfl

lemma bundle_zero : (0 : Line X).bundle = free X Unit := rfl

lemma pull_bundle (u : Y ⟶ X) :
    L.bundle.pull u = (L.pull u).bundle := rfl

lemma base_bundle (φ : A →+* B) :
    L.bundle.base φ = (L.base φ).bundle := rfl

lemma twist_bundle : L.bundle.twist M = (M+L).bundle := rfl

lemma mem_bundle_sects {s : Matrix Unit Unit X.Fn} :
    s ∈ L.bundle.sects ↔ s () () ∈ L.sects := by
  simp [Bundle.mem_sects, mem_sects, ← Matrix.ext_iff, Matrix.mul_apply]
  exact ⟨fun h _ t => h t (), fun h _ t _ => h t⟩

lemma free_twist : (free X Unit).twist L = L.bundle := by
  rw [← bundle_zero, twist_bundle, add_zero]

lemma hom_bundle_left (V : Bundle X m) :
    L.bundle.hom V = (V.twist (-L)).sects := by
  rw [← free_twist, twist_left]

lemma mem_bundle_hom {s : Matrix Unit Unit X.Fn} :
    s ∈ L.bundle.hom M.bundle ↔ s () () ∈ (M-L).sects := by
  rw [hom_bundle_left, twist_bundle, mem_bundle_sects, sub_eq_add_neg, add_comm]

def sectsEquivReg : L.sects ≃ₗ[X.Reg] L.bundle.sects where
  toFun s := ⟨Matrix.of fun _ _ => s.val, (mem_bundle_sects L).mpr s.property⟩
  invFun s := ⟨s.val () (), (mem_bundle_sects L).mp s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def sectsEquiv : L.sects ≃ₗ[A] L.bundle.sects :=
  L.sectsEquivReg.restrictScalars A

@[simp] lemma sectsEquiv_val (s : L.sects) :
    (L.sectsEquiv s).val = Matrix.of fun _ _ => s.val := rfl

@[simp] lemma sectsEquiv_symm_val (s : L.bundle.sects) :
    (L.sectsEquiv.symm s).val = s.val () () := rfl

end Line

end OAI.NumberTheory.BSD.RADCOM.AG
