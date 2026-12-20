module

public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Zed
public import OAI.NumberTheory.BSD.RADCOM.C14.Stage.Spark
public import OAI.NumberTheory.BSD.RADCOM.C14.Escarp.Defs
public import OAI.NumberTheory.BSD.RADCOM.C04.Horizontal.Jet
public import OAI.NumberTheory.BSD.RADCOM.C13.Translation
public import OAI.NumberTheory.BSD.RADCOM.Mix.Core
public import OAI.NumberTheory.BSD.RADCOM.Mix.EnergySpec
public import OAI.NumberTheory.BSD.RADCOM.Mix.Transfer
public import OAI.NumberTheory.BSD.RADCOM.IsoSat.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C14
open Sheet OAI.NumberTheory.ShaFiniteness Filter Mix

namespace Stage
variable {T : Tower} {W : Coh} [W.Coords]

/-- Detector property on literal unary bundles. -/
def Rays (E : Curve) {p : Param} (g : Gadget W p (E.grid p.D)) {B : ℕ}
    (b : g.book.Enc (ZMod B)) (f : ℕ) (h₀ : ℚ) : Prop :=
  ∀ t : ℝ, g.Detects b (W.unary t f) (fun r =>
    (W.η.ob (W.unary t f)).perp (W.jet E t f r.val (2*(h₀:ℝ))))

/-- Geometric supply at all configurations. -/
def Ranges {a : ℕ} (M : Mix T W a) (pr : Nat.Primes) (p : Param)
    (g : Gadget W p (T.E.grid p.D)) : Prop :=
  ∀ ⦃i : Fin a⦄ ⦃k : Fin p.d → Post a⦄, Translation.PostsOK k i →
    ∀ t, (g.lodge (M.stageZ p k t)).Escarp p pr

end Stage

class StageExit : Prop where
  exit {T : Tower} [T.Laws] [T.Levels] [T.Bridge] {W : Coh} [W.Coords]
    {a : ℕ} (M : Mix T W a) [M.Core] [M.Energy] [M.Transfer]
    (Ps : GoodSet) [M.Translates Ps]
    (sat : W.IsoSat W.place) (book : W.Bookable) (good : ∀ pr ∈ Ps, T.E.Good pr)
    (pr : Nat.Primes) (mem : pr ∈ Ps) :
    ∃ (B f : ℕ) (h₀ : ℚ), 0 < B ∧ 0 < f ∧ h₀ ∈ Set.Ioo 0 0.01 ∧
      ∀ᶠ p : Param in large, ∃ (g : Gadget W p (T.E.grid p.D))
        (b : g.book.Enc (ZMod B)), g.Spark b ∧
          Stage.Rays T.E g b f h₀ ∧ Stage.Ranges M pr p g

end OAI.NumberTheory.BSD.RADCOM.C14
