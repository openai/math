module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray.Gift
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Spot
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Emission station normalization

An array of stations is processed simultaneously. Before receiving the Hamiltonian,
we return two pilot coefficients per station. The arithmetic hypothesis is formulated
in terms of detunings of sums of the primary returns, with pairwise clearing and a sign
test (to handle the contribution of an action Hessian).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

open T.Glide Ultra

section
variable [Zoom] [Request] [Design] [Forecast]

/-- Array of stations. -/
structure Emission extends Scene where
  index : Tablet
  p : index → K

namespace Emission

abbrev kappa : ℝ := 1 / 10^7
abbrev eta : ℝ := 1 / 10^8

variable (e : Emission)

/-- Unit for prices in this station normalization (log of `g`). -/
abbrev unit := e.weight * Spot.γ e.m

abbrev gy (r : ℝ) := e.unit * r

def scale : K := mon (e.gy 0.5)

def frame (i : e.index) : Frame := e.b.frame (e.p i) e.scale

structure Valid : Prop where
  scene : e.toScene.Ready
  linked : ∃ r : Hy (Spine ℝ), e.b.Link r
  center_price : Price (e.gy 0.274) e.center
  center_low : Low (e.gy 0.276) e.center
  lifts : Lifts e.p
  close (i) : |e.ann.x (e.p i) - e.center| ≤ 0.0001 * e.center
  spaced {i j} : i ≠ j → Low (e.gy (0.4 - 0.97*kappa)) (e.ann.x (e.p i) - e.ann.x (e.p j))
  gap (i) : ∃ z : Spot K, z.EOK e.b e.m e.weight (e.p i)
  healthy (i) : e.HealthyAt (e.p i)

/-! ## Arithmetic -/

/-- Frequencies, spin count, return integer. -/
abbrev Word := Freq × K × K

abbrev Word.freq (n : Word) := n.1
abbrev Word.spin (n : Word) := n.2.1
abbrev Word.j (n : Word) := n.2.2

section
variable (i : e.index)

def lab (n : Word) : Label := (e.frame i).lab n.freq

def detune (σ : K) (n : Word) : K :=
  (e.lab i n).ell + n.j + n.spin * (σ * (e.frame i).Ω + (e.frame i).Φ / 2)

def U (σ : K) (n : Word) : K :=
  (-e.detune i σ n / (e.frame i).c) / (e.lab i n).q * mon (e.gy (-0.76))

def T (n : Word) : K :=
  (e.lab i n).pitch * mon (e.gy (-0.38))

structure Solo (σ C : K) (n : Word) : Prop where
  q_price : Price (e.gy (-eta)) (e.lab i n).q
  q_low : Low (e.gy eta) (e.lab i n).q
  spin_int : IntK n.spin
  spin_price : Price (e.gy (-eta)) n.spin
  j_int : IntK n.j
  u_limited : Limited (e.U i σ n)
  t_limited : Limited (e.T i n)
  structural : n.spin = 0 →
    Shadows (e.U i σ n - C) 0 ∧ ¬ Shadows (e.T i n ^ 2 - C) 0

/-- Clearing a pair approximately aligns axial frequencies. Unless exact proportionality,
the rescaled pitches are distinguishable. -/
def Pair (n m : Word) : Prop :=
  ∃ a b, IntK a ∧ IntK b ∧ a ≠ 0 ∧ b ≠ 0 ∧
    Price (e.gy (-eta)) a ∧ Price (e.gy (-eta)) b ∧
    Price (e.gy 0.487) (a * (e.lab i n).q - b * (e.lab i m).q) ∧
    (a • n = b • m ∨ ¬ Shadows (e.T i n - e.T i m) 0)

def signTest (A : K × K) (C : K) : Prop :=
  -mon (e.gy 10) ≤ C * ((A.2 - A.1 ^ 2 / (e.frame i).c) / (e.frame i).c)

structure Arithmetic (A : K × K) (W : ℕ → Set Word) (σ C M : K) : Prop where
  orientation : σ = 1 ∨ σ = -1
  sign : C = 1 ∨ C = -1
  test : e.signTest i A C
  clock_int : IntK M
  clock_pos : 0 < M
  clock_price : Price (e.gy (-eta)) M
  mono : Monotone W
  zero : 0 ∈ W 0
  add {r s n m} : n ∈ W r → m ∈ W s → n + m ∈ W (r + s)
  solo {n} : n ∈ W (e.m.v 242.1) → n ≠ 0 → e.Solo i σ C n
  pair {n m} : n ∈ W (e.m.v 242.1) → n ≠ 0 →
    m ∈ W (e.m.v 242.1) → m ≠ 0 → e.Pair i n m

end

/-- Frequencies allowed at the input to the normalization. -/
def Allowed (W : ℕ → Set Word) (M : K) (f : Freq) : Prop :=
  ∃ n ∈ W (e.m.v 241.95), f.2 = n.freq.2 ∧
    ∃ t, IntK t ∧ Price (e.gy (-eta)) t ∧ Price (e.gy 100) (f.1 - n.freq.1 - t / M)

/-! ## Incoming Hamiltonian -/

def Close (z : Point) (i : e.index) : Prop :=
  Price (e.gy (0.4 - 0.81*kappa))
    (z.1 2 - e.p i, (z.2 0)⁻¹ • z.2 - gl e.b z.1)

abbrev Test := X4 × KV 2

def probe (i : e.index) (x : Test) : Point :=
  let q := pen e.b (e.p i) e.scale x.1
  (q, gl e.b q + e.scale • Fin.cons 0 x.2)

def region : Set Test :=
  {x | Price (e.gy (-0.1 - 0.95*kappa)) (x.1 2, x.2)}

def window (x : Test) : Set Test :=
  box ![e.gy 0.0001, e.gy 0.0001, e.gy 0.1002, e.gy 0.2004] x.1 ×ˢ disc (e.gy 0.1002) x.2

structure Priced (A : e.index → K × K) : Prop where
  lifts : Lifts A
  cross (i) : Price (e.gy (-0.0013)) (A i).1
  last (i) : Price (e.gy (-0.0026)) (A i).2

structure Input (A : e.index → K × K) (t : Tempo) (H : Graph) : Prop where
  valid : t.Valid e.toParams
  conic : Plate.Conic H
  periodic : t.Periodic H
  support (z) : e.On z → z.2 ≠ 0 → Hard H z → 0 < z.2 0 ∧ ∃ i, e.Close z i
  paid (i x) : x ∈ e.region → Price e.fund (H (e.probe i x) - pil e.b (e.probe i x))
  hol (i x) : x ∈ e.region → Hol (fun y => H (e.probe i y)) (e.window x)
  lifts : LiftsOn (fun y => H (e.probe y.1 y.2)) (Set.univ ×ˢ e.region)
  spectrum (i) : ∃ W σ C M, e.Arithmetic i (A i) W σ C M ∧
    ∀ x ∈ e.region, ∀ f, t.Active H (e.probe i x) f → e.Allowed W M f

end Emission

end

class EmissionTheory [Rule] : Prop where
  normalize [Zoom] [Request] [Design] [Forecast] (e : Emission) : e.Valid →
    ∃ A, e.Priced A ∧
      ∀ t H, e.Input A t H →
        ∃ H', Route e.toScene t H H' ∧ Gift e.toScene t H'

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Ray
