module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.BornWindow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadFan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.RadGal

/-!
# Model for reference radiative evolution

The scalar evolution in the optical variable U. Coordinates (U,t,Y),
t longitudinal, Y two transverse coordinates. See `Born.Window` for the
parameters and scale assumptions (Scene). The coefficients here are on the
torus, representing extensions of the actual, host, or intermediate
coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window

set_option autoImplicit false

open Torus

/-- One longitudinal Galerkin cutoff works for the whole argument (including broad Born
frequencies). -/
def gal (W : Window) : Gal where
  τ := W.τ
  u := |W.τ| * (W.deck.ℓ ^ 3 * W.deck.w ^ 2)⁻¹
  t := |W.τ| * W.deck.w ^ (0.0025 : ℝ)
  y := max |W.τ| (W.loss / W.deck.ℓ) * W.deck.w ^ (-0.1 : ℝ)

/-- Coefficients of the scalar principal operator. Modeled on
(beta, shift, v, lapse, gamma) on a Box. -/
structure Principal where
  β : Fin 2 → X 4 → ℝ
  c : Fin 2 → X 4 → ℝ
  v : X 4 → ℝ
  b : X 4 → ℝ
  γ : Fin 2 → Fin 2 → X 4 → ℝ
  deriving Inhabited

namespace Principal

def metric (P : Principal) (i j : Fin 2) : X 4 → ℝ :=
  P.b * P.γ i j

def lap (P : Principal) (f : X 4 → ℂ) : X 4 → ℂ :=
  ∑ i, ∑ j, cx (P.γ i j) * pd i.succ.succ (pd j.succ.succ f)

/-- Reference generator in the optical variable U. -/
def gen (P : Principal) (W : Window) (f : X 4 → ℂ) : X 4 → ℂ :=
  -(∑ i, cx (P.c i) * pd i.succ.succ f) - cx P.v * transport P.β f +
  (1/2 : ℂ) • (cx P.b * W.gal.inv P.β (P.lap f))

/-- Frequency formula simplified by omitting β-terms. -/
def freq (P : Principal) (x : X 4) (p : X 3) : ℝ :=
  -(∑ i, P.c i x * p i.succ) - P.v x * p 0 +
  (∑ i, ∑ j, P.metric i j x * p i.succ * p j.succ) / (2 * p 0)

end Principal

/-- Slowly differentiable stand-in for the velocity coefficients
(c and bγ). -/
structure Proxy where
  c : Fin 2 → X 4 → ℝ
  g : Fin 2 → Fin 2 → X 4 → ℝ

namespace Scene

variable {W : ℋ Window} (s : Scene W)

/-- Common coefficient bounds, allowing a higher price for a first
transverse derivative. -/
structure Lead (y : ℝ) (a : ℋ (X 4 → ℝ)) : Prop where
  reg : s.K.RegT (cx a)
  sup : s.K.SupT 0 (cx a)
  t : s.K.SupT 0 (pd 1 (cx a))
  trans (i : Fin 2) : s.K.SupT y (pd i.succ.succ (cx a))
  space (k : ℋ (Z 4)) : s.K.Spec (cx a) k →
    s.K.Bd (s.m - 100 * s.δ) (X.tail (lat k))
  time (k : ℋ (Z 4)) : s.K.Spec (cx a) k →
    s.K.Bd s.strip.w (lat k 0)
  slow (k : ℋ (Z 4)) : Ev W.Born → s.K.Spec (cx a) k →
    s.K.Bd (s.m - 100 * s.δ) (lat k 0)

/-- Good proxy estimates for velocity. `diag` is a weak form of
ellipticity. `force` says that if v has power-large transverse derivative,
then m is large enough and (at this point) we are in the strong set
with proxy coefficients agreeing with the host. -/
structure ProxyGood (P : ℋ Principal) (V : ℋ Proxy) : Prop where
  c (i : Fin 2) : s.Lead 0 (V.c i)
  g (i j : Fin 2) : s.Lead 0 (V.g i j)
  c_u (i : Fin 2) : s.K.SupT (0.001 * s.h) (pd 0 (cx (V.c i)))
  g_u (i j : Fin 2) : s.K.SupT (0.001 * s.h) (pd 0 (cx (V.g i j)))
  c_error (i : Fin 2) : s.K.SupT (-0.95 * s.h) (cx (P.c i) - cx (V.c i))
  g_error (i j : Fin 2) : s.K.SupT (-0.95 * s.h) (cx (P.metric i j) - cx (V.g i j))
  diag (x : ℋ (X 4)) (i : Fin 2) : s.K.Lo 0 (V.g i i x)
  force (x : ℋ (X 4)) (hx : Ev (x ∈ cube 4)) (a : Fin 2) :
    ¬ s.K.Bd 0 (pd a.succ.succ (cx P.v) x) →
    0.997 * s.h ≤ s.m ∧ Ev (x ∈ W.deck.strong) ∧
      Ev (∀ i, V.c i x = W.deck.host.shift i x) ∧
      Ev (∀ i j, V.g i j x = W.deck.host.lapse x * W.deck.host.gamma i j x)

/-- Coefficient assumptions for the radiative solver.

Only v is allowed a large first transverse derivative ("force"), with
price δ to match window length, and constrained as in `ProxyGood.force`.
Temporal derivatives may be large; for velocity estimates we use proxy
coefficients with a separate bound through one temporal derivative. -/
structure Model (P : ℋ Principal) : Prop where
  β (i : Fin 2) : s.Lead 0 (P.β i)
  c (i : Fin 2) : s.Lead 0 (P.c i)
  v : s.Lead s.δ P.v
  b : s.Lead 0 P.b
  γ (i j : Fin 2) : s.Lead 0 (P.γ i j)
  small (i : Fin 2) : s.K.SupT (-(s.h - s.σ)) (cx (P.β i))
  symm (i j : Fin 2) : Ev (P.γ i j = P.γ j i)
  proxy : ∃ V : ℋ Proxy, s.ProxyGood P V

/-- Radiative fields are in the strip and spatially in-band at scale m. -/
structure Radiative (f : ℋ (X 4 → ℂ)) : Prop where
  band : s.strip.Band f
  space (k : ℋ (Z 4)) : s.K.Spec f k →
    s.K.Bd s.m (X.tail (lat k))

end Scene

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fourth.Window
