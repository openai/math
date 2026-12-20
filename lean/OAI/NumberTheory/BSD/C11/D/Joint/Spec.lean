module

public import OAI.NumberTheory.BSD.C11.D.Joint.Extract
public import OAI.NumberTheory.BSD.C11.D.Joint.Duo
public import OAI.NumberTheory.BSD.C11.D.Joint.Part
public import OAI.NumberTheory.BSD.C11.D.Display.Degree
public import OAI.NumberTheory.BSD.C05.Energy.EI
public import OAI.NumberTheory.BSD.C09.Chart.Column

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C11.D

open Paints HeckeWeil.AR ShaFiniteness

variable {ι S : Type} [Fintype ι]

namespace Lines

/-- The lane slope as a swatch (for computing Euler prices). -/
def rate (L : Lines ι S) (s : S) : (inkD ι).Swatch :=
  fun _ => by
    let m : Matrix ι ι ℝ := Matrix.of fun i j =>
      ((L.slope s i j : ℝ) + (L.slope s j i : ℝ)) / 2
    refine ⟨m, Matrix.ext fun i j => ?_⟩
    simp only [m, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
    rw [add_comm]

namespace Good
variable {L : Lines ι S} (h : L.Good)
include h

theorem rate_apply (s i j) :
    L.rate s () i j = L.slope s i j := by
  change (_ + _) / (2:ℝ) = _
  rw [(h s).symm.apply i j, add_self_div_two]

theorem mix_dot_rate (s x y) :
    (inkD ι).mix () (rvec x) (rvec y) ⬝ₘ L.rate s =
    ((x ⬝ᵥ ((L.slope s).mulVec y) : ℤ) : ℝ) := by
  rw [Paint.mix_dot]
  change rvec x ⬝ᵥ ((L.rate s ()).mat.mulVec (rvec y)) = _
  simp only [rvec, dotProduct, Matrix.mulVec, h.rate_apply,
    Int.cast_sum, Int.cast_mul]

theorem latticeProbe_dot_rate (s x) :
    latticeProbe x ⬝ₘ L.rate s = L.q s x := by
  rw [latticeProbe, ← Paint.mix_self, h.mix_dot_rate]
  rfl

end Good
end Lines

variable [Fintype S]

namespace Display

variable {C : Stage} [C.Full] {V : C.Obj} (g : Display V ι S)

/-- Section degree. Cut regularity means regularity for every
integer direction. -/
def matrix (L : Lines ι S) : MatrixDegree (inkD ι) V.Cut :=
  Lattice.extract (g.degree L)

def laneWeight (s : S) : ℝ := len (g.blocks.block s)

structure ValidMatrix (L : Lines ι S) : Prop where
  captures : Lattice.Captures (g.degree L) (g.matrix L)
  block : (g.matrix L).BlockSemistable g.blocks L.rate
  closed : (g.matrix L).Closed
  ei : (g.matrix L).EI ((inkD ι).bill g.laneWeight L.rate)
  call (x) : ((g.matrix L).view (latticeProbe x)).CallPart (g.degree L x)

theorem reg_matrix (L : Lines ι S) (A) :
    (g.matrix L).reg A ↔ ∀ x, (g.degree L x).reg A := Iff.rfl

theorem degree_blockSemistable [AtlasGap] {L : Lines ι S} (h : L.Good) (x) :
    (g.degree L x).BlockSemistable g.blocks (fun s => latticeProbe x ⬝ₘ L.rate s) where
  toSplitsBlocks := g.degree_splitsBlocks h x
  rate s := by
    rw [h.latticeProbe_dot_rate, g.blocks_block, g.degree_d_singleton h, mul_comm]
  upper {s A} hA hle := by
    rw [h.latticeProbe_dot_rate, mul_comm]
    rw [g.degree_eq h] at hA ⊢
    exact (g.atlas h).d_le_hi (g.isBand_singleton h s x) hA hle

variable {κ : Type} [Fintype κ] {k : Set.Ioc (0:ℝ) 1}
variable (H : MatrixDegree (Paint.mono κ k) V.Cut) (e : (Paint.mono κ k).Euler)
  (r : S → (Paint.mono κ k).Swatch)

/-- Compatible column actions over tests. -/
def Acts : Prop :=
  ∀ X, 0 ≤ X → ∃ D : ColumnChart V, D.base = H.view X ∧
    (∀ a, D.Integral (g.ρ a)) ∧ ∀ b, D.Integral (g.shift b)

/-- Hypothesis on the existing degree H. -/
structure Host : Prop where
  closed : H.Closed
  ei : H.EI e
  block : H.BlockRates g.blocks r
  acts : g.Acts H

local notation "P" => Paint.duo κ ι k 1

structure Joined (L : Lines ι S) : Prop where
  ei : (H.duo (g.matrix L)).EI (Paint.jointEuler e g.laneWeight r L.rate)
  call_left (X : (Paint.mono κ k).Swatch) : 0 ≤ X →
    ((H.duo (g.matrix L)).view ((P).pour false X)).CallPart (H.view X)
  call_right (Y : (inkD ι).Swatch) : 0 ≤ Y →
    ((H.duo (g.matrix L)).view ((P).pour true Y)).CallPart ((g.matrix L).view Y)

end Display

class MatrixGap : Prop where
  valid {ι S : Type} [Fintype ι] [Fintype S] {C : Stage} [C.Full] {V : C.Obj}
    (g : Display V ι S) {L : Lines ι S} : L.Good → g.ValidMatrix L

class JoinGap : Prop where
  joined {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ]
    {k : Set.Ioc (0:ℝ) 1} {C : Stage} [C.Full] {V : C.Obj}
    {g : Display V ι S} {H : MatrixDegree (Paint.mono κ k) V.Cut} {e r} :
    g.Host H e r → ∀ {L : Lines ι S}, L.Good → g.Joined H e r L

end OAI.NumberTheory.BSD.C11.D
