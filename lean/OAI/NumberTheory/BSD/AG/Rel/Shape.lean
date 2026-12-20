module
public import OAI.NumberTheory.BSD.AG.Space.Open
public import OAI.NumberTheory.BSD.AG.Stage.Product
public import OAI.NumberTheory.BSD.Base
public import OAI.NumberTheory.BSD.AuxCurve
public import OAI.NumberTheory.BSD.C11.Tors

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C11

open AG

local notation "k" => Kalg
local notation "𝕜" => LR.of k

namespace Tors

def PtSpec (f : Tors →+ Curve auxCurve 𝕜) : Prop :=
  Function.Injective f ∧ ∀ x, x ∈ f.range ↔ IsOfFinAddOrder x

/-- We may choose any identification of the torsion with the finite-order
points of the auxiliary curve. Fallback while existence is an obligation. -/
@[irreducible]
def pt : Tors →+ Curve auxCurve 𝕜 :=
  Classical.epsilon PtSpec

class PtAPI : Prop where
  spec : PtSpec pt

theorem ptAPI (h : ∃ f, PtSpec f) : PtAPI := by
  constructor
  unfold pt
  exact Classical.epsilon_spec h

theorem pt_injective [PtAPI] : Function.Injective pt :=
  PtAPI.spec.1

theorem mem_range_pt [PtAPI] (x) : x ∈ pt.range ↔ IsOfFinAddOrder x :=
  PtAPI.spec.2 x

end Tors
namespace AuxGeom

structure Shape where
  bare : Space
  [addBare : AddSpace bare]
  T : Type
  [addT : AddCommGroup T]
  pt : T →+ bare 𝕜

attribute [instance] Shape.addBare Shape.addT

namespace Shape

/-- Rational points over the ground field -/
abbrev K (X : Shape) := X.bare 𝕜

@[implicit_reducible] def sp (X : Shape) := (Spec k).prod X.bare

instance (X : Shape) : Over k X.sp :=
  inferInstanceAs (Over k ((Spec k).prod X.bare))

@[implicit_reducible] def val (X : Shape) (x : X.K) : X.sp 𝕜 :=
  (RingHom.id k, x)

@[instance_reducible] def point (X : Shape) (x : X.K) : Point X.sp :=
  ⟨𝕜, X.val x⟩

@[simp] theorem point_x (X : Shape) (x : X.K) : (X.point x).x = X.val x := rfl

/-- The hom from Spec k, strict on first coordinate. -/
@[implicit_reducible] def inc (X : Shape) (x : X.K) : Hom (Spec k) X.sp :=
  (Hom.id _).pair (test x)

@[simp] theorem inc_id (X : Shape) (x : X.K) :
    X.inc x (RingHom.id k : Spec k 𝕜) = X.val x := Prod.ext rfl (test_id x)

/-- Product over the field. -/
@[implicit_reducible] def prod (X Y : Shape) : Shape where
  bare := X.bare.prod Y.bare
  T := X.T × Y.T
  pt :=
    { toFun := fun p => (X.pt p.1, Y.pt p.2)
      map_zero' := Prod.ext (map_zero _) (map_zero _)
      map_add' := fun _ _ => Prod.ext (map_add ..) (map_add ..) }

end Shape

scoped infixr:35 " ×ₛ " => Shape.prod

abbrev M : Shape where
  bare := Curve auxCurve
  T := Tors
  pt := Tors.pt

abbrev pow (ι : Type) : Shape where
  bare := Space.pi (fun _ : ι => M.bare)
  T := ι → Tors
  pt :=
    { toFun := fun t i => Tors.pt (t i)
      map_zero' := funext fun _ => map_zero _
      map_add' := fun _ _ => funext fun _ => map_add .. }

abbrev surf := pow (Fin 2)

/-- Closure under products, finite powers. -/
class inductive Good : Shape → Prop
  | curve : Good M
  | pow (ι : Type) [Finite ι] : Good (pow ι)
  | prod {X Y : Shape} (hx : Good X) (hy : Good Y) : Good (X ×ₛ Y)

attribute [instance] Good.curve Good.pow
instance (X Y : Shape) [hx : Good X] [hy : Good Y] : Good (X ×ₛ Y) := .prod hx hy

variable {X Y Z W : Shape} {ι : Type}

@[simp] theorem M_pt : M.pt = Tors.pt := rfl

@[simp] theorem pow_pt (t : ι → Tors) (i) : (pow ι).pt t i = (t i).pt := rfl

@[simp] theorem prod_pt (t : X.T × Y.T) :
    (X ×ₛ Y).pt t = (X.pt t.1, Y.pt t.2) := rfl

/-- Hom over the field -/
structure Map (X Y : Shape) where
  raw : Hom X.sp Y.bare

namespace Map

@[implicit_reducible] def hom (f : Map X Y) : Hom X.sp Y.sp :=
  (Hom.fst _ _).pair f.raw

theorem isOver (f : Map X Y) : f.hom.IsOver k := fun _ => rfl

@[implicit_reducible] def app (f : Map X Y) (x : X.K) : Y.K := f.raw (X.val x)
instance : CoeFun (Map X Y) (fun _ => X.K → Y.K) := ⟨app⟩

theorem ext_raw {f g : Map X Y} (e : f.raw = g.raw) : f = g :=
  congrArg mk e

theorem hom_injective : Function.Injective (hom (X := X) (Y := Y)) :=
  fun _ _ e => ext_raw (congrArg (Hom.snd _ _).comp e)

@[simp] theorem raw_val (f : Map X Y) (x : X.K) :
    f.raw (X.val x) = f x := rfl

@[simp] theorem hom_val (f : Map X Y) (x : X.K) :
    f.hom (X.val x) = Y.val (f x) := rfl

@[simp] theorem hom_point (f : Map X Y) (x : X.K) :
    f.hom.point (X.point x) = Y.point (f x) := rfl

@[simp] theorem hom_comp_inc (f : Map X Y) (x : X.K) :
    f.hom.comp (X.inc x) = Y.inc (f x) :=
  test_ext (R := 𝕜) _ _ (by simp)

@[implicit_reducible] protected def id : Map X X := ⟨Hom.snd _ _⟩

@[implicit_reducible] def comp (f : Map Y Z) (g : Map X Y) : Map X Z :=
  ⟨f.raw.comp g.hom⟩

@[simp] theorem id_hom : (Map.id : Map X X).hom = Hom.id X.sp := rfl
theorem comp_hom (f : Map Y Z) (g : Map X Y) : (f.comp g).hom = f.hom.comp g.hom := rfl

@[simp] theorem id_apply (x : X.K) : Map.id x = x := rfl
@[simp] theorem comp_apply (f : Map Y Z) (g : Map X Y) (x : X.K) :
    f.comp g x = f (g x) := rfl

@[simp] theorem id_comp (f : Map X Y) : Map.id.comp f = f := rfl
@[simp] theorem comp_id (f : Map X Y) : f.comp Map.id = f := rfl
theorem comp_assoc (f : Map Z W) (g : Map Y Z) (h : Map X Y) :
    (f.comp g).comp h = f.comp (g.comp h) := rfl

@[implicit_reducible] def const (y : Y.K) : Map X Y :=
  ⟨(test y).comp (Hom.fst _ _)⟩

theorem const_hom (y : Y.K) :
    (const (X := X) y).hom = (Y.inc y).comp (base k X.sp) := rfl

@[simp] theorem const_apply (y : Y.K) (x : X.K) :
    const y x = y := test_id y

@[simp] theorem const_comp (z : Z.K) (g : Map X Y) :
    (const z).comp g = const z := rfl

@[simp] theorem comp_const (f : Map X Y) (x : X.K) :
    f.comp (const (X := Z) x) = const (f x) :=
  hom_injective (congrArg (·.comp (base k Z.sp)) (hom_comp_inc f x))

@[implicit_reducible] def fst : Map (X ×ₛ Y) X :=
  ⟨(Hom.fst _ _).comp (Hom.snd _ _)⟩

@[implicit_reducible] def snd : Map (X ×ₛ Y) Y :=
  ⟨(Hom.snd _ _).comp (Hom.snd _ _)⟩

@[implicit_reducible] def pair (f : Map Z X) (g : Map Z Y) : Map Z (X ×ₛ Y) :=
  ⟨f.raw.pair g.raw⟩

@[implicit_reducible] def prod (f : Map X Z) (g : Map Y W) : Map (X ×ₛ Y) (Z ×ₛ W) :=
  (f.comp fst).pair (g.comp snd)

@[simp] theorem fst_apply (p : (X ×ₛ Y).K) : fst p = p.1 := rfl
@[simp] theorem snd_apply (p : (X ×ₛ Y).K) : snd p = p.2 := rfl
@[simp] theorem pair_apply (f : Map Z X) (g : Map Z Y) (z : Z.K) :
    f.pair g z = (f z, g z) := rfl
@[simp] theorem prod_apply (f : Map X Z) (g : Map Y W) (p : (X ×ₛ Y).K) :
    f.prod g p = (f p.1, g p.2) := rfl

@[simp] theorem fst_pair (f : Map Z X) (g : Map Z Y) :
    fst.comp (f.pair g) = f := rfl
@[simp] theorem snd_pair (f : Map Z X) (g : Map Z Y) :
    snd.comp (f.pair g) = g := rfl
theorem pair_comp (f : Map Z X) (g : Map Z Y) (h : Map W Z) :
    (f.pair g).comp h = (f.comp h).pair (g.comp h) := rfl
@[simp] theorem pair_fst_snd :
    fst.pair snd = (Map.id : Map (X ×ₛ Y) _) := rfl

@[implicit_reducible] def pi (f : ι → Map X M) : Map X (pow ι) :=
  ⟨Hom.pi (fun i => (f i).raw)⟩

@[implicit_reducible] def proj (i : ι) : Map (pow ι) M :=
  ⟨(Hom.proj _ i).comp (Hom.snd _ _)⟩

@[simp] theorem pi_apply (f : ι → Map X M) (x : X.K) (i : ι) :
    pi f x i = f i x := rfl

@[simp] theorem proj_apply (i : ι) (x : (pow ι).K) : proj i x = x i := rfl
@[simp] theorem proj_pi (i : ι) (f : ι → Map X M) :
    (proj i).comp (pi f) = f i := rfl
theorem pi_comp (f : ι → Map X M) (g : Map Y X) :
    (pi f).comp g = pi (fun i => (f i).comp g) := rfl
@[simp] theorem pi_proj : pi proj = (Map.id : Map (pow ι) _) := rfl

theorem ext_proj {f g : Map X (pow ι)}
    (e : ∀ i, (proj i).comp f = (proj i).comp g) : f = g :=
  congrArg pi (funext e)

@[implicit_reducible] def equivRaw : Map X Y ≃ Hom X.sp Y.bare where
  toFun := raw
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup (Map X Y) := equivRaw.addCommGroup

@[simp] theorem zero_apply (x : X.K) : (0 : Map X Y) x = 0 := rfl
@[simp] theorem add_apply (f g : Map X Y) (x : X.K) : (f + g) x = f x + g x := rfl
@[simp] theorem neg_apply (f : Map X Y) (x : X.K) : (-f) x = -f x := rfl
@[simp] theorem sub_apply (f g : Map X Y) (x : X.K) : (f - g) x = f x - g x := rfl
@[simp] theorem nsmul_apply (n : ℕ) (f : Map X Y) (x : X.K) :
    (n • f) x = n • f x := rfl
@[simp] theorem zsmul_apply (n : ℤ) (f : Map X Y) (x : X.K) :
    (n • f) x = n • f x := rfl

def eval (x : X.K) : Map X Y →+ Y.K where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem eval_apply (x : X.K) (f : Map X Y) : eval x f = f x := rfl

@[simp] theorem sum_apply {J : Type*} (s : Finset J) (f : J → Map X Y) (x : X.K) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := map_sum (eval x) _ _

def precomp (g : Map X Y) : Map Y Z →+ Map X Z where
  toFun f := f.comp g
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem precomp_apply (g : Map X Y) (f : Map Y Z) :
    precomp g f = f.comp g := rfl

@[simp] theorem zero_comp (g : Map X Y) : (0 : Map Y Z).comp g = 0 := rfl
theorem add_comp (f f' : Map Y Z) (g : Map X Y) :
    (f + f').comp g = f.comp g + f'.comp g := rfl
theorem neg_comp (f : Map Y Z) (g : Map X Y) :
    (-f).comp g = -f.comp g := rfl
theorem sub_comp (f f' : Map Y Z) (g : Map X Y) :
    (f - f').comp g = f.comp g - f'.comp g := rfl
theorem nsmul_comp (n : ℕ) (f : Map Y Z) (g : Map X Y) :
    (n • f).comp g = n • f.comp g := rfl
theorem zsmul_comp (n : ℤ) (f : Map Y Z) (g : Map X Y) :
    (n • f).comp g = n • f.comp g := rfl
theorem sum_comp {J : Type*} (s : Finset J) (f : J → Map Y Z) (g : Map X Y) :
    (∑ i ∈ s, f i).comp g = ∑ i ∈ s, (f i).comp g := map_sum (precomp g) _ _

@[simp] theorem const_zero : const 0 = (0 : Map X Y) := by
  apply ext_raw
  have : test (0 : Y.K) = (0 : Hom (Spec k) Y.bare) :=
    test_ext (R := 𝕜) _ _ (test_id _)
  change (test (0 : Y.K)).comp _ = _
  rw [this]; rfl

theorem const_add (y z : Y.K) :
    const (X := X) (y + z) = const y + const z := by
  apply ext_raw
  have : test (y + z) = test y + test z :=
    test_ext (R := 𝕜) _ _ (by rw [Hom.add_apply, test_id, test_id, test_id])
  change (test (y + z)).comp _ = _
  rw [this]; rfl

def constHom : Y.K →+ Map X Y where
  toFun := const
  map_zero' := const_zero
  map_add' := const_add

@[simp] theorem constHom_apply (y : Y.K) :
    constHom (X := X) y = const y := rfl

theorem const_neg (y : Y.K) : const (X := X) (-y) = -const y :=
  map_neg constHom y
theorem const_sub (y z : Y.K) : const (X := X) (y - z) = const y - const z :=
  map_sub constHom y z
theorem const_nsmul (n : ℕ) (y : Y.K) : const (X := X) (n • y) = n • const y :=
  map_nsmul constHom n y
theorem const_zsmul (n : ℤ) (y : Y.K) : const (X := X) (n • y) = n • const y :=
  map_zsmul constHom n y

/-- Action on the samples. -/
def Acts (f : Map X Y) (σ : X.T → Y.T) : Prop :=
  ∀ t, f (X.pt t) = Y.pt (σ t)

namespace Acts

protected theorem id : (Map.id (X := X)).Acts _root_.id := fun _ => rfl
theorem comp {f : Map Y Z} {g : Map X Y} {σ τ}
    (h : f.Acts σ) (h' : g.Acts τ) : (f.comp g).Acts (σ ∘ τ) := by
  intro t; rw [comp_apply, h', h]; rfl

protected theorem const (t : Y.T) :
    (const (X := X) (Y.pt t)).Acts (fun _ => t) := fun _ => const_apply _ _

protected theorem fst : (fst (X := X) (Y := Y)).Acts Prod.fst := fun _ => rfl
protected theorem snd : (snd (X := X) (Y := Y)).Acts Prod.snd := fun _ => rfl
theorem pair {f : Map Z X} {g : Map Z Y} {σ τ}
    (h : f.Acts σ) (h' : g.Acts τ) : (f.pair g).Acts (fun t => (σ t, τ t)) :=
  fun t => Prod.ext (h t) (h' t)
theorem prod {f : Map X Z} {g : Map Y W} {σ τ}
    (h : f.Acts σ) (h' : g.Acts τ) : (f.prod g).Acts (Prod.map σ τ) :=
  fun t => Prod.ext (h t.1) (h' t.2)

protected theorem proj (i : ι) : (proj i).Acts (fun t => t i) := fun _ => rfl
protected theorem pi {f : ι → Map X M} {σ : ι → X.T → Tors}
    (h : ∀ i, (f i).Acts (σ i)) : (pi f).Acts (fun t i => σ i t) :=
  fun t => funext fun i => h i t

variable {f g : Map X Y} {σ τ : X.T → Y.T}

protected theorem zero : (0 : Map X Y).Acts (fun _ => 0) :=
  fun _ => (map_zero _).symm

theorem add (h : f.Acts σ) (h' : g.Acts τ) :
    (f + g).Acts (fun t => σ t + τ t) := by
  intro t; rw [add_apply, h, h', map_add]

theorem neg (h : f.Acts σ) : (-f).Acts (fun t => -σ t) := by
  intro t; rw [neg_apply, h, map_neg]
theorem sub (h : f.Acts σ) (h' : g.Acts τ) :
    (f - g).Acts (fun t => σ t - τ t) := by
  intro t; rw [sub_apply, h, h', map_sub]
theorem nsmul (h : f.Acts σ) (n : ℕ) : (n • f).Acts (fun t => n • σ t) := by
  intro t; rw [nsmul_apply, h, map_nsmul]
theorem zsmul (h : f.Acts σ) (n : ℤ) : (n • f).Acts (fun t => n • σ t) := by
  intro t; rw [zsmul_apply, h, map_zsmul]
theorem sum {J : Type*} (s : Finset J) {f : J → Map X Y} {σ : J → X.T → Y.T}
    (h : ∀ i ∈ s, (f i).Acts (σ i)) :
    (∑ i ∈ s, f i).Acts (fun t => ∑ i ∈ s, σ i t) := by
  intro t; rw [sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi t

end Acts

/-- Affine map from the curve with offset t, coefficient column w. -/
@[implicit_reducible] def col (t : ι → M.K) (w : ι → ℤ) : Map M (pow ι) :=
  pi fun i => const (t i) + w i • Map.id

@[simp] theorem col_apply (t : ι → M.K) (w : ι → ℤ) (x : M.K) (i : ι) :
    col t w x i = t i + w i • x := by simp [col]

@[simp] theorem proj_col (t : ι → M.K) (w : ι → ℤ) (i : ι) :
    (proj i).comp (col t w) = const (t i) + w i • Map.id := rfl

protected theorem Acts.col (t : ι → Tors) (w : ι → ℤ) :
    (col (fun i => (t i).pt) w).Acts (fun x i => t i + w i • x) := by
  intro x; funext i; rw [col_apply, pow_pt, M_pt, map_add, map_zsmul]

variable [Fintype ι] {κ : Type}

/-- Linear map into the curve with coefficient row w. -/
@[implicit_reducible] def row (w : ι → ℤ) : Map (pow ι) M :=
  ∑ i, w i • proj i

@[simp] theorem row_apply (w : ι → ℤ) (x : (pow ι).K) :
    row w x = ∑ i, w i • x i := by simp [row]

protected theorem Acts.row (w : ι → ℤ) :
    (row w).Acts (fun x => ∑ i, w i • x i) :=
  Acts.sum _ fun i _ => (Acts.proj i).zsmul (w i)

/-- Integer matrix as a linear map. -/
@[implicit_reducible] def lin (B : Matrix κ ι ℤ) : Map (pow ι) (pow κ) :=
  pi (fun j => row (B j))

@[simp] theorem lin_apply (B : Matrix κ ι ℤ) (x : (pow ι).K) (j : κ) :
    lin B x j = ∑ i, B j i • x i := row_apply _ _

@[simp] theorem proj_lin (B : Matrix κ ι ℤ) (j : κ) :
    (proj j).comp (lin B) = row (B j) := rfl

protected theorem Acts.lin (B : Matrix κ ι ℤ) :
    (lin B).Acts (fun x j => ∑ i, B j i • x i) :=
  Acts.pi fun j => Acts.row (B j)

end Map

end AuxGeom
end OAI.NumberTheory.BSD.C11
