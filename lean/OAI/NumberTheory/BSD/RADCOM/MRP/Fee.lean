module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Amp
public import OAI.NumberTheory.BSD.RADCOM.MRP.Catalytic
public import OAI.NumberTheory.BSD.RADCOM.Cat.ProjectorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length.ProductDefs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet OAI.NumberTheory.HeckeWeil.AR

universe u
variable {C : Sheet} [C.Tensor] {I : Type u}
open Pack

/-- Arrays of automorphisms on all pair objects of a pack. -/
structure Pack.Auto (P : Pack C I) (x : I → I → C.Arr) : Prop where
  typed (i j : I) : x i j :ₒ P.obj i j ⟶ P.obj i j
  iso (i j : I) : (x i j).Iso

variable [C.Length]

/-- Properties of the array fee with communication bound b. -/
structure Fee (C : Sheet) [C.Tensor] [C.Length] (I : Type u) [Fintype I] (b : ℝ) where
  val : Pack C I → (I → I → C.Arr) → ℝ
  nonneg {P : Pack C I} {x} : P.Live → P.Auto x → 0 ≤ val P x
  triangle {P : Pack C I} {x y} : P.Live → P.Auto x → P.Auto y →
    val P (fun i j => x i j ⊚ y i j) ≤ val P x + val P y
  left {P : Pack C I} {u : I → C.Arr} : P.Live →
    (∀ i, u i :ₒ P.l i ⟶ P.l i) → (∀ i, (u i).Iso) →
    val P (fun i j => u i * (P.r j).id) = 0
  quadr {P : Pack C I} {x y y'} : P.Live → P.Auto x → P.Auto y → P.Auto y' →
    (∀ i j, y i j ⊚ x i j = x i j ⊚ y i j) →
    (∀ i j, y' i j ⊚ y i j = (P.obj i j).id) →
    (val P (fun i j => x i j ⊚ y i j)) ^ 2 +
      (val P (fun i j => x i j ⊚ y' i j)) ^ 2 ≤
      2 * (val P x ^ 2 + val P y ^ 2)
  amplify {P Q : Pack C I} {x y} : P.Live → Q.Live → P.Auto x → (P*Q).Auto y →
    (∀ i j, y i j ⊚ P.link Q i j = P.link Q i j ⊚ x i j * (Q.obj i j).id) →
    val (P*Q) y = val P x
  transport {P Q : Pack C I} {x y} (u v : I → C.Arr) : P.Live → Q.Live → P.Auto x → Q.Auto y →
    (∀ i, u i :ₒ P.l i ⟶ Q.l i) → (∀ i, (u i).Iso) →
    (∀ j, v j :ₒ P.r j ⟶ Q.r j) → (∀ j, (v j).Iso) →
    (∀ i j, y i j ⊚ u i * v j = u i * v j ⊚ x i j) →
    val Q y = val P x
  triangular {P : Pack C I} {x y} : P.Live → P.Auto x → (P*bit).Auto y →
    (∀ i j, y i j ⊚ P.i0 i j = P.i0 i j ⊚ x i j) →
    (∀ i j, P.p1 i j ⊚ y i j = x i j ⊚ P.p1 i j) →
    val P x ≤ val (P*bit) y
  row {P : Pack C I} {x} (i₀ : I) {δ : ℝ} : P.Live → P.Auto x → 0 ≤ δ →
    (∀ i, i ≠ i₀ → ∀ j, x i j = (P.obj i j).id) →
    (∀ j, len (x i₀ j - (P.obj i₀ j).id) ≤ δ * (P.obj i₀ j).rk) →
    val P x ^ 2 ≤ δ / Fintype.card I
  controlled {P : Pack C I} {p q : I → C.Arr} : P.Live →
    (∀ i, (p i).Proj (P.l i)) → (∀ j, (q j).Proj (P.r j)) →
    val P (fun i j => (p i * q j).sign) ≤ b

namespace Fee

/-- Sign fees for masking a projector by arbitrary bits on either side. -/
structure Light [Fintype I] {b : ℝ} (F : Fee C I b)
    (P : Pack C I) (p : I → I → C.Arr) (ε : ℝ) : Prop where
  l (u : I → Bool) :
    F.val P (fun i j => if u i then (p i j).sign else (P.obj i j).id) ≤ ε
  r (u : I → Bool) :
    F.val P (fun i j => if u j then (p i j).sign else (P.obj i j).id) ≤ ε

end Fee

/-- Invertibility of two. -/
class Halves (C : Sheet) : Prop where
  exists_half (X : C.Ob) : ∃ h, (h :ₒ X ⟶ X) ∧ h + h = X.id

/--
Record projector sign estimate. The approximation tolerance is chosen *before*
rectangle count m; the fee smallness threshold is chosen after m. Both are uniform
in category, site count, pack, cuts, and fee data.
-/
def Projection : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ δ : ℝ, 0 < δ ∧ ∀ m : ℕ,
      ∃ b : ℝ, 0 < b ∧
      ∀ {C : Sheet} [C.Ab] [C.Tensor] [C.Rectangle] [C.Biexact]
        [C.Length] [C.Ranked] [C.ProductLength] [C.Catalytic] [Halves C]
        {I : Type u} [Fintype I] [Nonempty I]
        (F : Fee C I b) {P : Pack C I} {U V : I → I → C.Cut},
        P.Live → U ≤ V → P.Approx m δ U → P.Approx m δ V →
        ∃ Q : Pack C I, Q.Live ∧
          ∃ p q : I → I → C.Arr,
            (∀ i j, (p i j).ProjOn ((P*Q).obj i j) (P.amp Q U i j)) ∧
            (∀ i j, (q i j).ProjOn ((P*Q).obj i j) (P.amp Q V i j)) ∧
            (∀ i j, p i j ⊚ q i j = p i j) ∧
            F.Light (P*Q) p ε ∧ F.Light (P*Q) q ε

end OAI.NumberTheory.BSD.RADCOM.MRP
