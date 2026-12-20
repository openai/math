module
public import OAI.NumberTheory.BSD.RADCOM.Pressure.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C10
open OAI.NumberTheory.HeckeWeil.AR

/-- With `m` the extra distance-penalty weight, against `c`,
there is a visible target `d` matching at least
the average-pressure comparison up to ε. -/
def CanReplay {X ι : Type*} [Min X] [Len X] [Fintype ι]
    (vis : X → Prop) (h v : Deg X ℝ) (p : Pens ι X) (t m : ℝ) (c : X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d, vis d ∧
    h.clamped p t c c m + v.clamped p t c c m -
      (v.P p (t+m) + v.P p (t-m)) / 2 - ε ≤
    h.clamped p t d d m

/-- Replay inequality for any outer `c`, with visible penalty targets. -/
def Replay {X : Type*} [Min X] [Len X] (vis out : X → Prop)
    (h v : Deg X ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] {p : Pens ι X}, p.Nonneg → (∀ i, vis (p.tgt i)) →
    ∀ (t : ℝ) {m : ℝ}, 0 < m → ∀ {c}, out c → CanReplay vis h v p t m c

end OAI.NumberTheory.BSD.RADCOM.C10
