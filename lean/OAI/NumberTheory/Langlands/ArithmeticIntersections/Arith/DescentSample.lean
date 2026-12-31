module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DescendsWindows.Window

/-! The integrated replica realization criterion for windows. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
open Topology Filter

variable {R : Arith}

namespace Place

/-- Sample with neutral spectator, on the window. -/
structure Stamp (v : R.Place) (a b : ℝ) (X : R.B) where
  Y : R.B
  neutral : Bundle.Neutral Y
  pos : 0 < R.rank (R.gen Y)
  p : (v.redPP a b).pred (X ⊗ₒ Y)

namespace Stamp
variable {v : R.Place} {a b : ℝ} {X : R.B}

/-- Put two stamps in independent positions and compare lengths,
normalized by spectator masses. -/
def replica (s t : v.Stamp a b X) (l : (v.redPP a b).toRawPP.Length) : ℝ :=
  l.dist ((v.redTensor a b).cyl12 t.Y s.p) ((v.redTensor a b).cyl13 s.Y t.p) /
    (R.rank (R.gen s.Y) * R.rank (R.gen t.Y))

def err (s : v.Stamp a b X) (x : (v.redPP a b).pred X) (l : (v.redPP a b).toRawPP.Length) : ℝ :=
  l.dist ((v.redTensor a b).cyl s.Y x) s.p / R.rank (R.gen s.Y)

end Stamp
end Place

def RealizesStamps (R : Arith) : Prop :=
  ∀ (v : R.Place) (a b : ℝ), a < b →
    ∀ (X : R.B) (s : ℕ → v.Stamp a b X),
      Tendsto (fun n : ℕ × ℕ => (s n.1).replica (s n.2) (v.redLen a b)) atTop (𝓝 0) →
        ∃ x : (v.redPP a b).pred X,
          Tendsto (fun n => (s n).err x (v.redLen a b)) atTop (𝓝 0)

def WindowExact (R : Arith) : Prop :=
  ∀ (v : R.Place) (a b : ℝ), a < b →
    ∀ X Y : R.B, Bundle.Neutral Y → 0 < R.rank (R.gen Y) →
      ∀ p : (v.redPP a b).pred (X ⊗ₒ Y),
        (v.redTensor a b).cyl12 Y p = (v.redTensor a b).cyl13 Y p →
          ∃ x, (v.redTensor a b).cyl Y x = p

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
