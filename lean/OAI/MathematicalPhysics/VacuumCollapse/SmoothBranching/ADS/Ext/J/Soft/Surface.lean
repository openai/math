module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Ledger

/-!
# Surface calculus for soft fields

We record some consequences of the EE variation and hypersurface
identities. These realize the constraint, adjoint and Green rules for
the Darboux trace (F E2b; ADS jbelt), also when working in a changed
gauge in a warp collar. In particular:

* The `xx` coefficient in `L` on Gaussian-normal fields, with a
  minus sign, is also the coefficient of the first normal derivative
  in `dmom`. These are invertible on tangential tensors.
* Torque (row `row` includes a factor two):
  `mean(row(h) · Z) = omega(track h, track (lie Z))`.
* The normal equation of Green:
  `D omega = mean(Lh:k - Lk:h)`.
* At the beacon we also use torque on fields with a lattice.

See also `Edge` for the basic rules on `track`. In first-order jet
rules note that equality **on the edge** includes equality of
tangential derivatives.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd

section
variable [Zoom]

/-! ## Normal principal part -/

local notation "Block" => Matrix (Fin 4) (Fin 4) KC

def flat (M : Block) : Block :=
  keepOff 2 (fun _ => M) 0

/-- Tangential block matrix. -/
def Tan (M : Block) : Prop :=
  M.IsSymm ∧ ∀ i, M 2 i = 0

/-- Momentum coefficient. The `xx` coefficient in the equation
is **minus** this. -/
def brick (G : Rest) (X : K4) (M : Block) : Block :=
  let P := flat ((G.gc X)⁻¹)
  G.mu X • (P * M * P - EE.pair P M • P)

def unbrick (G : Rest) (X : K4) (M : Block) : Block :=
  let g := flat (G.gc X)
  (G.mu X)⁻¹ • (g * M * g - (EE.pair g M / 2) • g)

def bump22 (x : K) (M : Block) : MF :=
  fun X => ((X 2 - x) ^ 2 / 2) • M

structure Brick (G : Rest) : Prop where
  brick_unbrick {M} (X) : Tan M →
    brick G X (unbrick G X M) = M
  unbrick_brick {M} (X) : Tan M →
    unbrick G X (brick G X M) = M
  tan_brick {M} (X) : Tan M → Tan (brick G X M)
  tan_unbrick {M} (X) : Tan M → Tan (unbrick G X M)
  add (X M N) :
    unbrick G X (M + N) = unbrick G X M + unbrick G X N
  smul (X M) (c : KC) : unbrick G X (c • M) = c • unbrick G X M

  bump {M} (X : K4) : Tan M →
    G.L (bump22 (X 2) M) X = -brick G X M

  dmom_eq {h} : Reg h → NormalF h → ∀ X,
    dmom G h X = dmom G (fun _ => h X) X + brick G X (Cal.D 2 h X)

/-! ## Jet and constraint propagation -/

def JetEq (x : K) (h k : MF) :=
  ∀ X, X 2 = x → h X = k X ∧ Cal.D 2 h X = Cal.D 2 k X

/-- Star-shaped normal set with disc neighborhoods. -/
structure Slab (D : Set K) : Prop where
  zero : 0 ∈ D
  disc (x) : x ∈ D → ∃ p, disc p x ⊆ D
  star (x) : x ∈ D → ∀ a, 0 ≤ a → a ≤ 1 → a*x ∈ D

def mixed (G : Rest) (f : MF) (X : K4) (j : Fin 4) : KC :=
  2 * ((f X * G.gc X) 2 j)

/-- Nonlinear Euler density, complexified. -/
def dense (G : Rest) : MF :=
  EE.Spot.density (G.lam : KC) G.mu G.gc

structure RowFacts (G : Rest) : Prop where
  eq_of {X} {f h : MF} :
    (f X).IsSymm → (h X).IsSymm →
    keepOff 2 f X = keepOff 2 h X →
    mixed G f X = mixed G h X → f X = h X

  jet_row {h k x} : Reg h → Reg k → NormalF h → NormalF k → JetEq x h k →
    ∀ X, X 2 = x → row G h X = row G k X

  jet_track {h k x} : Reg h → Reg k → JetEq x h k →
    ∀ l, track l G x h = track l G x k

  propagate {D} : Slab D →
    (∀ X, X 2 ∈ D → keepOff 2 (dense G) X = 0) →
    (∀ X, X 2 = 0 → dense G X = 0) →
    ∀ X, X 2 ∈ D → dense G X = 0

  linear {D h} : Slab D → (∀ X, X 2 ∈ D → G.Vacuum X) →
    Reg h → SymF h → (∀ X, X 2 ∈ D → keepOff 2 (G.L h) X = 0) →
    (∀ X, X 2 = 0 → row G h X = 0) → ∀ X, X 2 ∈ D → G.L h X = 0

  translate {D h} : Slab D → (∀ X, X 2 ∈ D → G.Vacuum X) →
    Reg h → SymF h → (∀ X, X 2 ∈ D → keepOff 2 (G.L h) X = 0) →
    ∀ X, X 2 ∈ D → ∀ j,
      (j ≠ 2 ∨ (∀ Y, Y 2 = 0 → ∀ k, k ≠ 2 → row G h Y k = 0)) →
      row G h X j = row G h (Function.update X 2 0) j

/-! ## Green and torque -/

def flux (G : Rest) (h k : MF) (X : K4) : KC :=
  EE.pair (dmom G k X) (h X) - EE.pair (dmom G h X) (k X)

def trackFlux (G : Rest) (l : Label) (h k : MF) (x : K) : KC :=
  omega (track l G x h) (track (-l) G x k)

structure TrackFluxLaw (G : Rest) (l : Label) (h k : MF) : Prop where
  mean_flux (x : K) :
    mean (fun u => flux G h k (section4 x u)) = trackFlux G l h k x

  green : Reg (trackFlux G l h k) ∧
    ∀ x, HasDifZ (trackFlux G l h k) x 1
      (mean (fun u =>
        let X := section4 x u
        EE.pair (G.L h X) (k X) - EE.pair (G.L k X) (h X)))

  constant_on {D} : Slab D →
    (∀ X, X 2 ∈ D → G.L h X = 0) → (∀ X, X 2 ∈ D → G.L k X = 0) →
    ∀ x ∈ D, trackFlux G l h k x = trackFlux G l h k 0

structure TorqueLaw (G : Rest) : Prop where
  torque {l} {h : MF} {Z : K4 → Fin 4 → KC} {p x} :
    Reg h → Reg Z → SymF h → Flo l h → Flo (-l) Z →
    (∀ X, X 2 ∈ disc p x → G.Vacuum X) →
    mean (fun u => let X := section4 x u; row G h X ⬝ᵥ Z X) =
      trackFlux G l h (EE.Spot.lieCov Z G.gc) x

  toric_mean {h : MF} {p x} :
    Reg h → SymF h → Still h →
    (∀ X, X 2 ∈ disc p x → G.Vacuum X) →
    ∀ j, j = 0 ∨ j = 1 → mean (fun u => tuneRow G x h u j) = 0

/-! ## Lattice version -/

/-- Axial invariance; periodic in fast coordinate
`a Y + b s` with turns of `s` preserving that coordinate. -/
def Fast {A : Type} (a b : K) (f : K4 → A) : Prop :=
  ∀ X y u k, IntK k → IntK (a*y / (2*K.pi) + b*k) → f (X + shift4 y u k) = f X

/-- Mean over angle of the zeroth fast Fourier mode. -/
def meanFast (a x : K) (f : K4 → KC) : KC :=
  mean fun u => mean fun y => f (Function.update (section4 x u) 0 (y/a))

structure FastTorque (G : Rest) : Prop where
  torque {a b h p x} :
    a ≠ 0 → Fast a b G.gc → Reg h → SymF h → Fast a b h →
    (∀ X, X 2 ∈ disc p x → G.Vacuum X) →
    meanFast a x (fun X => row G h X 0) =
      meanFast a x (flux G h (Cal.D 0 G.gc))

/-! ## Half seam -/

variable [Request] [Design] [Forecast]

structure HalfGreen (s : Stage) (G : Rest) : Prop where
  green {i h f n o} {p q : ℝ} :
    Tick s (-i) →
    Band s (-i) f → NormalF f → Price q f →
    (∀ X, f X ≠ 0 → Price (-collar s) (X 2)) →
    pins s (-i) (mid s G (-i) f) = 0 →
    (∀ X ∈ core s, (pen s G).L f X = 0) →
    Belt s i h → SymF h →
    Price p (pins s i (mid s G i h)) →
    Sign o → Reg n → Flo (lab s i) n →
    (∀ X, o * X 2 < 0 → n X = 0) →
    (∀ X, 0 ≤ o * X 2 →
      Price p (keepOff 2 ((pen s G).L h + n) X)) →
    Price (p+q - fee s / 2)
      (o • omega (keep s i (mid s G i h)) (sight s (-i) (mid s G (-i) f)) - couple f n)

end

section
variable [Zoom]

/-- Metric assumptions at the surface. Allows nonstationary
backgrounds for the fast-lattice use. -/
structure Face (G : Rest) : Prop where
  reg : Reg G.g
  sym : SymF G.g
  neg : ∀ X, (G.g X).det < 0
  det : ∀ X, ExactPrice 0 (G.g X).det
  gaussian : G.Gaussian

/-! ## Valuation estimates -/

/-- Price on an edge strip. -/
def along {A : Type} [Prices A] (p b : ℝ) (x : K) (f : K4 → A) : Prop :=
  ∀ X, X 2 ∈ disc b x → Price p (f X)

structure Marked (G : Rest) (b : ℝ) (x : K) : Prop where
  paid : along (-b) b x G.g
  hol (X) : X 2 = x → Hol G.g (disc b X)

structure Momentum (G : Rest) : Prop where
  normal {h} : Reg h → SymF h → NormalF (dmom G h)
  reg {h} : Reg h → Reg (dmom G h)
  add {h k} : Reg h → Reg k → dmom G (h+k) = dmom G h + dmom G k
  smul {h} (c : KC) : Reg h → dmom G (c • h) = c • dmom G h
  flo {l h} : Still G.g → Reg h → Flo l h → Flo l (dmom G h)

  price {h x b p} : Reg h → 0 ≤ b → Marked G b x →
    Around b x h → along p b x h →
    along (p - 100*b) b x (dmom G h) ∧
    ∀ l, Price (p - 100*b) (track l G x h)

  uniform {h w} : UniformZ w G.g → UniformZ w h → UniformZ w (dmom G h)

  around {h w} : UniformZ w G.g → Reg h → Around w 0 h → Around w 0 (dmom G h)

  price_local {h b p} {X : K4} : Reg h → 0 ≤ b → Marked G b 0 → X 2 = 0 →
    Around b 0 h → (∀ Y ∈ disc b X, Price p (h Y)) →
    Price (p - 100*b) (dmom G h X)

  lip {h x b p} : Reg h → 0 ≤ b → Marked G b x →
    Around b x h → along p b x h →
    ∀ {H δ}, Face H → Marked H b x → along δ b x (G.g - H.g) →
      along (p+δ - 100*b) b x (dmom G h - dmom H h) ∧
      ∀ l, Price (p+δ - 100*b) (track l G x h - track l H x h)

end

class Surface : Prop where
  brick [Zoom] {G : Rest} : Face G → Brick G
  row [Zoom] {G : Rest} : Face G → RowFacts G
  momentum [Zoom] {G : Rest} : Face G → Momentum G
  fast [Zoom] {G : Rest} : Face G → FastTorque G

  torque [Zoom] {G : Rest} : G.Valid → G.Gaussian → TorqueLaw G

  flux [Zoom] {G : Rest} {l h k} :
    G.Valid → G.Gaussian →
    Reg h → Reg k → SymF h → SymF k → Flo l h → Flo (-l) k →
    TrackFluxLaw G l h k

  half [Zoom] [Request] [Design] [Forecast] {s : Stage} {G} :
    s.Valid → Calm s G → HalfGreen s G

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft
