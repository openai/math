module
public import OAI.NumberTheory.BSD.RADCOM.C14.Beacon.Lit
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.EC.Local.Grid

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14.Beacon

/-- Lamp from horizontal packets, grid labels. -/
def jetLamp (W : Coh) [W.Coords] (E : Curve) (D : ℕ) (t w : ℝ) :
    Lamp W (E.grid D) where
  host := W.unary t w
  packet g a := (W.η.ob (W.unary t w)).perp (W.jet E t w g.val a)

class JetBeacon : Prop where
  lamps (W : Coh) [W.Coords] (E : Curve) :
    ∃ J : ℝ, 1 ≤ J ∧ ∀ D : ℕ, [NeZero D] → E.grid D ≤ E.dyadic →
      ∃ (σ : Type) (_ : Fintype σ) (_ : Nonempty σ) (Z : σ → Zone none)
          (c : σ → Chart (E.grid D) D),
        Pairwise (Function.onFun Disjoint Z) ∧ Finset.univ.sup Z = ⊤ ∧
        ∀ t w : ℝ, 1 ≤ w → Shines J Z c w (jetLamp W E D t w)

end OAI.NumberTheory.BSD.RADCOM.C14.Beacon
