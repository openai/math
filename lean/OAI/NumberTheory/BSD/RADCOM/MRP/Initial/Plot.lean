module
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Service
public import OAI.NumberTheory.BSD.RADCOM.MRP.Initial.Backdrop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.MRP.Initial

open C05 Post Energy Sheet OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

/-- Left positions (and also right positions). -/
abbrev Pos (R : ℕ) := Bool × Fin R

/-- Site count. -/
def count (R : ℕ) : ℕ := 4 * R

def scale (R : ℕ) : ℝ := (Real.sqrt R)⁻¹

variable {R : ℕ}

def matchOf (σ : Equiv.Perm (Fin R)) : Equiv.Perm (Pos R) :=
  Equiv.prodCongr (.refl _) σ

def keeps (r : Record (Pos R)) (σ : Equiv.Perm (Fin R)) : Prop :=
  r.Fits (matchOf σ) ∧ ∀ i, r.l i ≠ 0

def lanes {Λ : Type} (π : Λ → Equiv.Perm (Fin R)) (r : Record (Pos R)) (s : Λ) : Prop :=
  keeps r (π s)

def sign (i : Fin 3) : ℝ := if i = 1 then -1 else 1

def correction (r : Record (Pos R)) : ℝ :=
  scale R / 2 * ((∑ i, sign (r.l i)) + (∑ j, sign (r.r j)))

def plain {C : Sheet} (A : C.Ob) : Lane C := ⟨A, ∅, 0⟩

/-- Plot data, independent of input permutation flag. -/
structure Plot (C : Sheet) (R : ℕ) where
  work : Set ℕ
  coords : ProbeCoords (launchDims R)
  test : ℝ → Test C (Pos R)
  midst : Record (Pos R) → Equiv.Perm (Fin R) → C.Ob → Lane C
  lane : Record (Pos R) → Equiv.Perm (Fin R) → C.Ob → Lane C
  cross : Record (Pos R) → QMat ℕ ℕ
  corner : Record (Pos R) → HMat ℕ

variable {C : Sheet} {T : Tower}

namespace Plot

variable (M : Plot C R)

abbrev axes : Finset ℕ := M.coords.axes

def center (w : ℝ) : HMat ℕ := w • HMat.diagId M.axes

def border (r : Record (Pos R)) (μ : ℝ) : Border where
  A := M.center 4
  C := M.cross r
  D := M.corner r
  μ := μ

def sample {α : Type*} (w : ℝ) (f : Ev α) : α :=
  f M.axes ∅ (M.center w)

def intermediate {Λ : Type} [Fintype Λ] (X : C.Stack Λ)
    (π : Λ → Equiv.Perm (Fin R)) (r : Record (Pos R)) : Carrier C :=
  .family (fun s : {s // lanes π r s} => M.midst r (π s) (X.part s))

def carrier {Λ : Type} [Fintype Λ] (X : C.Stack Λ)
    (π : Λ → Equiv.Perm (Fin R)) (r : Record (Pos R)) : Carrier C :=
  .family (fun s : {s // lanes π r s} => M.lane r (π s) (X.part s))

variable (W : World T C)

structure Space : Prop where
  lower : 2 ≤ R
  sub : M.work ⊆ W.pool
  infinite (b : Bool) : {i ∈ M.work | W.k i = b}.Infinite
  fits : M.coords.Fits W.k
  within : ↑M.axes ⊆ M.work

structure Testing [C.Tensor] [C.Length] : Prop where
  host {w} (hw : 2 < w) :
    (M.test w).Z = M.sample w W.X
  size {w} (hw : 2 < w) :
    (M.test w).Z.rk = w ^ count R
  live : (M.test 4).Live
  weight (σ : Equiv.Perm (Fin R)) (i : Pos R) (b : Fin 3) :
    (M.test 4).weight i (matchOf σ i) b = if b = 0 then 0 else 8

structure Design : Prop where
  valid (r μ) : (M.border r μ).Valid W.k M.axes M.axes
  strict (r) : (HMat.diagId M.axes).Strict (M.corner r)
  slope (r σ) (h : keeps r σ) (A μ i x y) :
    (Form.sq (launchDims R) i (Sum.elim x y)).dot
      ((M.border r μ).slopeForm M.coords M.axes (M.lane r σ A)) =
        PermCharge.slope σ x y
  push (r) :
    (M.coords.lift 1).push (M.cross r) = M.center (4 * scale R)
  trace (r) :
    ((M.coords.lift 1).mat * (M.corner r).mat).tr =
      scale R * count R - correction r

end Plot

variable {Λ : Type} [Fintype Λ]

/-- Families of candidate matrix arrows (with phantom parameters indicating context). -/
structure Tape (M : Plot C R) (W : World T C)
    (X : C.Stack Λ) (π : Λ → Equiv.Perm (Fin R)) where
  u : Record (Pos R) → Ev C.Arr
  v : Record (Pos R) → Ev C.Arr

namespace Tape

variable [C.Tensor] {M : Plot C R} {W : World T C}
  {X : C.Stack Λ} {π : Λ → Equiv.Perm (Fin R)}
  (a : Tape M W X π)

def backdrop (w : ℝ) : Backdrop C (lanes π) where
  mid r := M.sample w ((M.intermediate X π r).stack W)
  stack r := M.sample w ((M.carrier X π r).stack W)
  u r := M.sample w (a.u r)
  v r := M.sample w (a.v r)

def display (w : ℝ) : Display (M.test w) X (stretch Bool π) :=
  (a.backdrop w).display _ _ _

structure Valid [C.Rectangle] : Prop where
  u (r) : Mat W M.axes (M.intermediate X π r) (plain X.total).single (a.u r)
  v (r) : Mat W M.axes (M.intermediate X π r) (M.carrier X π r) (a.v r)
  backdrop {w} (hw : 2 < w) : (a.backdrop w).Valid (M.test w) X (stretch Bool π)

/-- Lift a coefficient cut to a term. Uses the backdrop formula; final
intersection to clamp into the carrier also away from valid evaluations. -/
def lift [C.Rectangle] (r : Record (Pos R)) (U : C.Cut) : Ev C.Cut :=
  fun s F A =>
    (a.v r s F A).map ((a.u r s F A).comap
      (((Finset.univ.filter fun q => q < r).sup fun q => (a.u q s F A).im) ⊔
        U * (W.X s F A).full)) ⊓ (M.carrier X π r).full W s F A

theorem lift_le [C.Rectangle] (r : Record (Pos R)) (U : C.Cut) :
    a.lift r U ≤ (M.carrier X π r).full W :=
  fun _ _ _ => inf_le_right

end Tape

structure Plot.Valid [C.Tensor] [C.Rectangle] [C.Length]
    (M : Plot C R) (W : World T C) : Prop
    extends M.Space W, M.Testing W, M.Design W where
  taped {Λ : Type} [Fintype Λ] (X : C.Stack Λ) (π : Λ → Equiv.Perm (Fin R)) :
    ∃ a : Tape M W X π, a.Valid

/-- Construction of the plot. Site count (thus permutation size) is allowed to be
specified only after choosing a uniform rectangle count. -/
class Plotting : Prop where
  create {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Complete]
    [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength]
    [C.Linear KB] [C.Compatible KB] {W : World T C} [W.Good]
    (hbase : W.base.IsTwo W.k W.pool true)
    (htri : TensorTriangles W.empty W.k W.pool)
    {work : Set ℕ} (hwork : work ⊆ W.pool)
    (hinf : ∀ b : Bool, {i ∈ work | W.k i = b}.Infinite)
    {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, ∀ R ≥ 2, ∃ M : Plot C R,
      M.work = work ∧ M.Valid W ∧ (M.test 4).Approx m η

/-- The lift formula gives PP terms. -/
class TapeTerms : Prop where
  fresh {T : Tower} [T.Laws] {C : Sheet} [C.Ab] [C.Length] [C.Complete]
    [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength]
    [C.Linear KB] [C.Compatible KB] {W : World T C} [W.Good]
    {Λ : Type} [Fintype Λ] {R : ℕ} {M : Plot C R}
    {X : C.Stack Λ} {π : Λ → Equiv.Perm (Fin R)}
    {a : Tape M W X π} (h : a.Valid) (r) {U} (hu : U ≤ X.total.full) :
    Term W M.axes (M.carrier X π r) (a.lift r U)

end OAI.NumberTheory.BSD.RADCOM.MRP.Initial
