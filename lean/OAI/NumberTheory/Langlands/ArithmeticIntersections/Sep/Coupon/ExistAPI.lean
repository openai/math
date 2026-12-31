module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon.Compare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.HasPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Bulk
public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Fabric.Pull
public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Coupon voucher for pressure

Requires symmetrization with Etch-power promises (Bulk) touching a given
page.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon

open Filter Real Tensor

section

variable {F : Type} [Field F]
variable {B : Type} {a : Assay F B} {p : B → ℕ+} {S₀ : Sheet F}
variable (N : Fabric a.C)

/-- Gaussian (or other) upper bound, required only on small pages liftable to the fabric. -/
def DyadBound {h : S₀.Sym a p} (r : h.volume.Realization)
    (s : ℝ) (ts : Set ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ (Z : Row N.C) (x y : a.Page p (N.drop Z)), x.Small → y.Small →
    ∀ e : (N.drop Z).Iso (N.drop Z),
    h.volume.W.Iso x e y → h.volume.W.Iso y e x →
    ∀ t ∈ ts, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ k : ℕ in atTop,
      h.volume.gap ((a.charts p).sq y k)
        ((a.charts p).shift ((a.charts p).sq x k) (s*√(2^k)*t)) ≤
        s*√(2^k) * (G (dist (r.point x) (r.point y) / s) t + ε)

end

section

variable {F S D R C I B : Type} [Field F] [CharZero F]
variable [Fintype D] [Fintype R] [Nonempty R] [Fintype C]
variable (u : RawX F S) (fmt : Format S D)
variable (A : Tri F R D C) (σ : I → Equiv.Perm R) (Gates : Finset (MatIso R R))
variable (M s H δ μ : ℝ)

/-- There is a small coupon page on this grade, such that in any symmetrization with
the promises, we obtain the comparison in any suitably rich sub-LMS. -/
def Redeem
    (a : Assay F B) (N : Fabric a.C) [QLinear N.C]
    (p : B → ℕ+) (l : Layout S p) (b : B) (z : N.State (a.bath b)) : Prop :=
  ∃ (Z : Row a.C) (x : a.Page p Z), Z.Same (a.bath b) ∧ x.Small ∧
    ∀ (S₀ : Sheet F) (h : S₀.Sym a p), Bulk l u h → Touch l u h x →
    ∀ (r : h.volume.Realization) (T : LMS N.C) (e : T.Embedding (N.pull r.S)),
    (∀ (W : Row N.C) (y : a.Page p (N.drop W)), y.Small → ∃ w : T W, N.view (e w) = r.point y) →
    ∀ ts G, Gentle G → DyadBound N r s ts G →
    ∃ w y : T ((N.pack z).reps R), Hits u fmt A σ Gates M s H δ μ ts G w y

end

/-- For a bound on the number of gates, and positive errors δ ≤ 1 and μ, once M
is sufficiently large the comparison is realizable from the abstract input data. -/
class VoucherAPI : Prop where
  supply : ∀ (t : ℕ) {δ μ : ℝ}, 0 < δ → δ ≤ 1 → 0 < μ →
    ∀ᶠ M : ℝ in atTop,
    ∀ {F S D R C I : Type} [Field F] [NumberField F]
      [Fintype D] [Nonempty D] [Fintype R] [Nonempty R] [Fintype C] [Fintype I] [Nonempty I]
      {u : RawX F S} {fmt : Format S D}
      {A : Tri F R D C} {σ : I → Equiv.Perm R} {s H : ℝ},
    Fits u fmt A σ M s H δ →
    ∀ {Gates : Finset (MatIso R R)}, Gates.card ≤ t →
    ∀ {k : ℝ} {pool}, u.Law .trivial → u.Reserve pool k → u.HasPG →
      ↑fmt.support ⊆ pool → k ≤ s/√M →
    ∀ {B : Type} (a : Assay F B) (N : Fabric a.C) [QLinear N.C]
      (p : B → ℕ+) (l : Layout S p) (b : B) (z : N.State (a.bath b)),
      (∃ e, FitTape fmt (l.book b) e) →
      Redeem u fmt A σ Gates M s H δ μ a N p l b z

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Coupon
