module
public import OAI.NumberTheory.BSD.RADCOM.EC.Tower.Width
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.Poincare
public import OAI.NumberTheory.BSD.RADCOM.EC.Width.PowX

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space
open scoped Quaternion

/-- Integer parts for Gaussian coefficients. -/
def gaussRe (q : ℍ) : ℤ := ⌊q.re⌋

def gaussIm (q : ℍ) : ℤ := ⌊q.imI⌋

namespace Curve

variable (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
variable {ι κ : Type}

/-! ## Color-aware scalar maps and linear substitutions -/

/-- Identity padding across colors (zero on mismatch). From b to a. -/
def colorId (A : Type) [CommRing A] [E.Smooth A] (a b : Color) :
    (b.curve E).X A ⟶ (a.curve E).X A :=
  if h : b = a then h ▸ 𝟙 _ else 0

/-- Like `axis`, padded to project to the given color. -/
def axisAt (A : Type) [CommRing A] [E.Smooth A] (a : Color) (c : ι → Color) (i : ι) :
    E.powX A c ⟶ (a.curve E).X A :=
  E.axis A c i ≫ E.colorId A a (c i)

variable (I : OptI A)

open scoped Classical in
/-- Imaginary-unit action in color M when chosen; zero otherwise. -/
def colorI (a : Color) : (a.curve E).X A ⟶ (a.curve E).X A :=
  match a with
  | .E => 0
  | .M => if h : I.isSome then (I.get h).hom else 0

/-- Scalar action, padded from b to a. -/
def scalar (a b : Color) (q : ℍ) : (b.curve E).X A ⟶ (a.curve E).X A :=
  gaussRe q • E.colorId A a b + gaussIm q • (E.colorId A a b ≫ E.colorI I a)

section

variable (c : ι → Color) (d : κ → Color) (B : QMat ι κ)

/-- Matrix as a space map. -/
@[no_expose]
def lin : E.powX A d ⟶ E.powX A c :=
  Hom.pi fun i => ∑ᶠ j, E.axis A d j ≫ E.scalar I (c i) (d j) (B i j)

theorem lin_axis (i : ι) :
    E.lin I c d B ≫ E.axis A c i =
      ∑ᶠ j, E.axis A d j ≫ E.scalar I (c i) (d j) (B i j) := by unfold lin; rfl

end

section

variable (a : Color) (c : ι → Color) (v : QRow ι)

/-- Row as a space map. -/
def row : E.powX A c ⟶ (a.curve E).X A :=
  E.lin I (fun _ => a) c v ≫ E.axis A (fun _ => a) ()

theorem row_eq :
    E.row I a c v = ∑ᶠ j, E.axis A c j ≫ E.scalar I a (c j) (v () j) :=
  E.lin_axis ..

end

/-! ## Standard lines -/

/-- Strictly additive expansion of Poincaré(x, q·y) for Gaussian q. -/
def cross (a b : Color) {Y : Space A}
    (x : Y ⟶ (a.curve E).X A) (y : Y ⟶ (b.curve E).X A) (q : ℍ) : Line Y :=
  gaussRe q • (a.curve E).poincare x (y ≫ E.colorId A a b) +
  gaussIm q • (a.curve E).poincare x ((y ≫ E.colorId A a b) ≫ E.colorI I a)

variable (c : ι → Color)

open scoped Classical in
def widthTerm (W : HMat ι) (i j : ι) : Line (E.powX A c) :=
  if i = j then gaussRe (W i j) • E.axisLine A c i
  else E.cross I (c i) (c j) (E.axis A c i) (E.axis A c j) ((2 : ℝ)⁻¹ • W i j)

/-- The standard line of width W. Summing half-contributions over
*ordered* pairs gives strict symmetry under relabeling. -/
@[no_expose]
def width (W : HMat ι) : Line (E.powX A c) :=
  ∑ᶠ i, ∑ᶠ j, E.widthTerm I c W i j

theorem width_def (W : HMat ι) :
    E.width I c W = ∑ᶠ i, ∑ᶠ j, E.widthTerm I c W i j := by
  unfold width; rfl

/-! ## Width predicates -/

/-- General width by generation from theta pulled along affine rows.
No uniqueness needed. -/
inductive HasWidth : Line (E.powX A c) → HMat ι → Prop where
  | zero : HasWidth 0 0
  | theta_affine {a : Color} {v : QRow ι}
      (hv : v.Integral I.isSome (fun _ => a) c)
      (t : pt A ⟶ (a.curve E).X A) :
      HasWidth (((a.curve E).theta A).pull (E.row I a c v ≫ translate t)) v.sq
  | add {L M W V} : HasWidth L W → HasWidth M V → HasWidth (L+M) (W+V)
  | neg {L W} : HasWidth L W → HasWidth (-L) (-W)
  | of_pic {L M W} : HasWidth L W → L.pic = M.pic → HasWidth M W

/-- Strict width. -/
structure StrictWidth (L : Line (E.powX A c)) (W : HMat ι) : Prop where
  integral : W.Integral I.isSome c
  rigidified : L.pull (0 : pt A ⟶ E.powX A c) = 0
  double : (L.pull ((2:ℕ) • 𝟙 _)).pic = (E.width I c ((4:ℕ) • W)).pic

/-! ## Standard section pullback

For general lines and substitutions simply use `Line.cpull` with
base point `0`. Here are shorthands for standard widths. Hypotheses
given refer to typical later usage, not needed for the definitions.
-/

/-- Width pull along a scalar multiplication. Use when W standard. -/
def widthPullN (W : HMat ι) (n : ℕ) :
    (E.powX A c).Fn →ₗ[A] (E.powX A c).Fn :=
  (E.width I c W).cpull (n • 𝟙 _) (E.width I c ((n ^ 2) • W)) 0

/-- Width pull along a matrix. Use when W doubled, B integral. -/
def widthPull (d : κ → Color) (W : HMat ι) (B : QMat ι κ) :
    (E.powX A c).Fn →ₗ[A] (E.powX A d).Fn :=
  (E.width I c W).cpull (E.lin I c d B) (E.width I d (W.pull B)) 0

end Curve
end OAI.NumberTheory.BSD.RADCOM
