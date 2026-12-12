import OAI.CategoryTheory.BigradedDG.Morita.Representability
import OAI.Geometry.Skein.SewingOperations

/-!
Tensor words specify the basis, degree and group action for annular matrix coefficients.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace AnnularWords
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG

open Skein.EnhancedSewing

/-- Words and tensor indices. -/
structure Signs where
  n : ℕ
  sign : Fin n → Bool

def chargeSign (b : Bool) : ℤ := if b then 1 else -1

def Signs.weight (w : Signs) : ℤ := ∑ i, chargeSign (w.sign i)

def Signs.append (x y : Signs) : Signs := ⟨_, Fin.append x.sign y.sign⟩

lemma Signs.weight_append (x y : Signs) :
    (x.append y).weight = x.weight + y.weight := by
  change ∑ i : Fin (x.n + y.n), chargeSign (Fin.append x.sign y.sign i) = _
  simp [weight, Fin.sum_univ_add]

abbrev BasisIndex := Fin 2

abbrev Mat2 := Matrix BasisIndex BasisIndex ℂ

abbrev GL₂ := Mat2ˣ

structure Word (h : PhaseMode) extends Signs where
  balanced : h = .lifted → toSigns.weight = 0

variable {h : PhaseMode}
open scoped OAI.CategoryTheory.BigradedDG.Morita

def Word.nil : Word h := ⟨⟨0, Fin.elim0⟩, by simp [Signs.weight]⟩

def Word.append (x y : Word h) : Word h :=
  ⟨x.toSigns.append y.toSigns, fun e => by rw [Signs.weight_append, x.balanced e, y.balanced e, add_zero]⟩

abbrev Word.cols (x : Word h) := Fin x.n → BasisIndex

abbrev RepHom (x y : Word h) := Matrix y.cols x.cols ℂ

def act (x : Word h) (g : GL₂) : RepHom x x :=
  Matrix.of fun i j => ∏ a,
    if x.sign a then g.val (i a) (j a) else g.inv (j a) (i a)

def Intertwines (x y : Word h) (f : RepHom x y) : Prop :=
  ∀ g, f * act x g = act y g * f

/-- A choice making blank word strictly empty. -/
structure WordRealization (h : PhaseMode) (Y : Manifold.Collars.OrientedManifold 2) where
  wire : Word h → PhasedTangle (nil h Y.cylinder)

variable {Y : Manifold.Collars.OrientedManifold 2}

def WordRealization.obj (c : WordRealization h Y) (x : Word h) :=
  if x.n = 0 then emptyTangle else c.wire x

variable (R : PhasedCategories) (b : CylinderOps) (c : WordRealization h Y)

abbrev SurfaceCategory (R : PhasedCategories) (h : PhaseMode)
    (Y : Manifold.Collars.OrientedManifold 2) :=
  (R.emptyBoundaryCategory h Y.cylinder).bundled

abbrev WordRealization.hom (c : WordRealization h Y) (R : PhasedCategories) (x y : Word h) :=
  (SurfaceCategory R h Y).cohomology (c.obj x) (c.obj y)

def stackingOperation (b : CylinderOps) (Y : Manifold.Collars.OrientedManifold 2) (h : PhaseMode) :
    BinaryOp (nil h Y.cylinder) (nil h Y.cylinder) (nil h Y.cylinder) :=
  b.stack (Y := Y) 0 0 0

structure TensorIso where
  app (x y : Word h) :
    (SurfaceCategory R h Y).Iso ((stackingOperation b Y h).obj (c.obj x) (c.obj y))
      (c.obj (x.append y))

variable {R b c}

def TensorIso.tensorHom (p : TensorIso R b c) {x x' y y' : Word h}
    (f : c.hom R x x') (g : c.hom R y y') :
    c.hom R (x.append y) (x'.append y') :=
  (p.app x' y').val ⋄ (R.binaryOp (stackingOperation b Y h)).mapCohomology₂ f g ⋄ (p.app x y).inv

structure MatrixModel (p : TensorIso R b c) where
  map {x y} : c.hom R x y →ₗ[ℂ] RepHom x y
  mul {x y z} (v : c.hom R y z) (u : c.hom R x y) :
    map (v ⋄ u) = map v * map u
  one (x) : map ((SurfaceCategory R h Y).one (c.obj x)) = (1 : RepHom x x)
  map_eq_zero_of_degree_ne {x y} (u : c.hom R x y) {d} : d ≠ 0 → Morita.Homogeneous d u → map u = 0
  map_tensor {x x' y y'} (f : c.hom R x x') (g : c.hom R y y') (i j k l) :
    map (p.tensorHom f g) (Fin.append i k) (Fin.append j l) =
      map f i j * map g k l

def WordDegreeBound (R : PhasedCategories) (c : WordRealization h Y) : Prop :=
  ∀ x y d (u : c.hom R x y), Morita.Homogeneous d u → u ≠ 0 →
    d.1 ≤ 0 ∧ 0 ≤ d.2 ∧ (d.2 = 0 → d.1 = 0)

end AnnularWords

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

/-! ## Elementary words -/

namespace AnnularWords
open Skein.EnhancedSewing
variable {h : PhaseMode}

namespace Signs

def list (x : Signs) : List Bool := List.ofFn x.sign

theorem length_list (x : Signs) : x.list.length = x.n :=
  List.length_ofFn

theorem list_injective : Function.Injective list := by
  rintro ⟨a, x⟩ ⟨b, y⟩ H
  change List.ofFn x = List.ofFn y at H
  have hab : a = b := by simpa using congrArg List.length H
  cases hab
  cases List.ofFn_injective H
  rfl

theorem list_append (x y : Signs) : (x.append y).list = x.list ++ y.list :=
  List.ofFn_fin_append x.sign y.sign

theorem weight_eq_sum (x : Signs) : x.weight = (x.list.map chargeSign).sum := by
  rw [list, List.map_ofFn, List.sum_ofFn]
  rfl

theorem parity (x : Signs) : (x.n : ℤ) % 2 = x.weight % 2 := by
  rw [weight_eq_sum, ← length_list]
  induction x.list with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons]
    cases b <;> simp only [chargeSign, Bool.false_eq_true, ↓reduceIte] <;> omega

end Signs

namespace Word

theorem signs_injective : Function.Injective (toSigns (h := h)) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h'
  cases h'
  rfl

theorem list_injective : Function.Injective (fun x : Word h => x.list) :=
  fun _ _ h => signs_injective (Signs.list_injective h)

theorem list_nil : (Word.nil (h := h)).list = [] := rfl

theorem weight_nil : (Word.nil (h := h)).weight = 0 := by
  rw [Signs.weight_eq_sum, list_nil]
  rfl

theorem list_append (x y : Word h) : (x.append y).list = x.list ++ y.list :=
  Signs.list_append ..

theorem n_append (x y : Word h) : (x.append y).n = x.n + y.n := rfl

theorem weight_append (x y : Word h) :
    (x.append y).weight = x.weight + y.weight :=
  Signs.weight_append ..

theorem append_nil (x : Word h) : x.append Word.nil = x := by
  apply list_injective
  simp [list_append, list_nil]

theorem n_eq_zero_iff (x : Word h) : x.n = 0 ↔ x = nil := by
  rw [← Signs.length_list, List.length_eq_zero_iff, ← list_nil (h := h)]
  exact list_injective.eq_iff

def ofSigns (x : Signs) : Word .bare := ⟨x, by intro; contradiction⟩

def erase (x : Word h) : Word .bare := ofSigns x.toSigns

def letter (s : Bool) : Word .bare := ofSigns ⟨1, fun _ => s⟩

def twoLetters (s t : Bool) : Word .bare := (letter s).append (letter t)

theorem list_letter (s : Bool) : (letter s).list = [s] := by
  change List.ofFn (n := 1) (fun _ => s) = _
  simp

theorem list_pair (s t : Bool) : (twoLetters s t).list = [s, t] := by
  simp [twoLetters, list_append, list_letter]

theorem weight_letter (s : Bool) : (letter s).weight = chargeSign s := by
  simp [Signs.weight_eq_sum, list_letter]

theorem weight_pair (s t : Bool) : (twoLetters s t).weight = chargeSign s + chargeSign t := by
  simp [Signs.weight_eq_sum, list_pair]

theorem pair_weight_zero (s : Bool) : (twoLetters s (!s)).weight = 0 := by
  cases s <;> simp [weight_pair, chargeSign]

def appendCol {x y : Word h} (i : x.cols) (j : y.cols) :
    (x.append y).cols := Fin.append i j

def castCol {x y : Word h} (e : x = y) : x.cols ≃ y.cols :=
  Eq.rec (motive := fun y _ => x.cols ≃ y.cols) (Equiv.refl _) e

theorem list_appendCol {x y : Word h} (i : x.cols) (j : y.cols) :
    List.ofFn (appendCol i j) = List.ofFn i ++ List.ofFn j :=
  List.ofFn_fin_append ..

end Word
end AnnularWords

end

end OAI.Geometry.ExoticSphere
