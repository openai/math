module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.DualAbelianFamily
public import OAI.AlgebraicGeometry.FunctionFieldBSD.GlobalFunctionFields.Line
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.NeronTateHeight
public import OAI.AlgebraicGeometry.FunctionFieldBSD.Heights.Reg
public import OAI.AlgebraicGeometry.FunctionFieldBSD.LFunctions.L
public import OAI.AlgebraicGeometry.FunctionFieldBSD.NeronModels.Volume
public import OAI.AlgebraicGeometry.FunctionFieldBSD.TateShafarevich.Definition
public import Mathlib.GroupTheory.Torsion


@[expose] public section
noncomputable section
open _root_.AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace OAI.AlgebraicGeometry.FunctionFieldBSD

variable {B : Base} {w : Window B}

def Family.leading (f : Family w) (d : ℚ) : ℚ :=
  d * (Nat.card (B.Sha f.Aη) : ℚ) * B.volume f.N.G w.ends /
  ((torOrd f.Aη.ratPt : ℚ) * (torOrd f.Dη.ratPt : ℚ))

def Family.KT (f : Family w) : Prop :=
  (∃ ℓ : ℕ, ℓ.Prime ∧ Finite (AddCommGroup.primaryComponent (B.Sha f.Aη) ℓ)) →
  Module.Finite ℤ f.Aη.ratPt → Module.Finite ℤ f.Dη.ratPt →
  ∀ h, IsHeight B f.Aη f.Dη f.Pη h →
  ∀ d : ℚ, IsRegulator h d → 0 < d →
    Finite (B.Sha f.Aη) ∧
    ∃ L, IsL B.p f.A L ∧ L.IsLead (Module.finrank ℤ f.Aη.ratPt : ℤ) (f.leading d)

class GmKT : Prop where
  holds (p : ℕ) [Fact p.Prime] (f : Family (Line.win p)) : f.KT

/-- Existence of a family with prescribed generic data (in elimination form). -/
class SpreadKT : Prop where
  spread (B : Base)
    (motive : (A D : AGp (Sp B.K)) → A.Bi D →
      NeronModel B.η.hom A → NeronModel B.η.hom D → Prop)
    (step : ∀ (w : Window B) (f : Family w),
      f.KT → motive f.Aη f.Dη f.Pη f.N f.M)
    (A D : AGp (Sp B.K)) (P : A.Bi D) (dual : A.IsDual D P)
    (N : NeronModel B.η.hom A) (M : NeronModel B.η.hom D) :
    motive A D P N M

end OAI.AlgebraicGeometry.FunctionFieldBSD
