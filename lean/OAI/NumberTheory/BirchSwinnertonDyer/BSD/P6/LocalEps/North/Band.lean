module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Wire
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North.Mode
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.Coord.ET

/-!
# Moving between the center and target frames
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North

open Common Common.Hodge Module
open scoped BSD.ModuleTop

variable {p : Nat.Primes}

/-- Étale candles along a column. -/
structure Clasp (D : Lens p) (V : Hue p) where
  I : Tracks
  col : Candle I (V.live D.X D.Xsmall)
  bot : Candle I (V.live (0 : ℚ_[p]) (by simp))
  top : Candle I (V.live D.w D.small)
  low : Nonempty (col.Map bot
    (V.c.etMap D.bot.toAlgHom D.bot.cont _ _ D.bot_X))
  high : Nonempty (col.Map top
    (V.c.etMap D.top.toAlgHom D.top.cont _ _ D.top_X))

section
variable (V : Hue p) {F : Type} [NormedField F] [NormedAlgebra ℚ_[p] F]
  [IsUltrametricDist F] [CompleteSpace F]

abbrev Hue.FrameAt (w : F) (hw : ‖w‖ < 1) := Basis (Fin 2) F (V.live w hw).H1

def Hue.upper {w : F} (h : V.Bright w) (e : V.Edge w) (hw : ‖w‖ < 1) :
    V.FrameAt w hw := (V.high h e 1).map (V.c.etEquiv w hw)

end

def jets (p : Nat.Primes) (n : ℤ) (t : ℕ) {R : Type} [NormedCommRing R]
    [NormedAlgebra ℚ_[p] R] (w : R) : R :=
  ∏ i : Fin 2 × Fin t, (ell p w + ((wt n i.1 : R) + i.2.val))

def baseJets (p : Nat.Primes) (n : ℤ) (t : ℕ) : ℚ_[p] :=
  ∏ i : Fin 2 × Fin t,
    let k : ℤ := wt n i.1 + i.2.val
    if k = 0 then 1 else (k : ℚ_[p])

section
variable {T : Finset ℕ}

/-- One column of the screen job.
Vertical comparison from the center (the bottom unit value
`l` has already absorbed the Euler ratio there; the top unit value
`r` is just the top cost using the center edge frame `e`).
Uses integer n in either regular range, and t=m-n positive with m the
positive center weight. -/
def Meet (D : Lens p) (n : ℤ) (t : ℕ) (V : Hue p)
    (e : (V.atT ↑t).Edge D.w) (l : ℚ_[p]) (r : D.F) : Prop :=
  IsDR (base p) V.V → V.c.Integral → Regular V.V 1 →
  jets p n t D.w ≠ 0 →
  ∀ (x : V.Frame), V.BK n x → ∀ (h : V.Bright D.w) (z : V.Edge D.w) (Y : Clasp D V),
    ∃ u : D.Rˣ,
      cost Y.bot (x.map V.c.etHere) * ratio V 1 = l * D.bot u * baseJets p n t ∧
      cost Y.top (V.upper h z D.small) * z.det (fun i => V.c.toneVert t D.w le_rfl (e i)) =
        r * D.top u * jets p n t D.w

def Thread (S : Stage p T) (m : ℤ) (W : Hue p) (e : W.Edge S.D.w)
    (l : S.L.Rˣ) (r : S.H.Rˣ) : Prop :=
  ∀ (t : ℕ) (ht : t ∈ T), 1 ≤ t → ∀ n : ℤ, Reg n → n+t=m →
    ∀ (V : Hue p) (h : W = V.atT t),
      Meet S.D n t V (h ▸ e) (S.L.spec t ht l) (S.H.spec t ht r)

end

/-- Produce matching units on bottom and top annuli at given center. -/
def BandLaw (p : Nat.Primes) : Prop :=
  ∀ {T : Finset ℕ} (S : Stage p T) (m : ℤ), 2 ≤ m →
    ∀ W : Hue p, Positive W.V → W.c.Integral → W.Adapt m → Regular W.V 1 →
      W.Bright S.D.w → ∀ e : W.Edge S.D.w, ∃ l r, Thread S m W e l r

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.LocalEps.North
