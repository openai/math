module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet.Glass
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthPlotDefs
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.FifthPlotFine
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJet

/-!
# Local hypotheses for positive branch symbols

EPacket and Slice.3. Functions and constructions are local modulo
negligible. A `Scope` keeps track of the nominal frequency exponent `r`
(`p` or `q`), a `Patch` the actual frequency exponent `ℓ`, spacetime
derivative cost `d`, and a small buffered phase-space box.

The symbol definitions are exported in `Branch`, results in `BranchAPI`.
`Local` has basic lemmas for the hypotheses here.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet

set_option autoImplicit false

@[expose] public section
noncomputable section

open ER PS
open scoped Matrix.Norms.Elementwise

/-- Carrier scale and nominal exponent. -/
structure Scope where
  K : Scale
  r : ℝ

/-- User stencil, wide enough to act on modulated amplitudes. -/
def Scope.plan (S : Scope) : PS.Plan := ⟨S.K, 0.7 * S.r⟩

/-- Regular limiting direction and geometry (normalize frequency for this test). -/
def Glass.Valid (G : ℋ Glass) (z : ℋ Z4) : Prop :=
  ∃ s, Cv (G.view (z.1, ‖z.2‖⁻¹ • z.2)) s ∧ good s

/-- Buffered test box. -/
structure Patch (S : Scope) where
  z : ℋ Z4
  ℓ : ℝ
  d : ℝ
  pos : 0 < S.r
  freq : S.K.Mag ℓ (z.2)
  lower : 0.96 * S.r ≤ ℓ
  upper : ℓ ≤ 1.04 * S.r
  nonneg : 0 ≤ d
  small : d ≤ 0.005 * S.r

namespace Patch
open scoped Est

variable {S : Scope} (P : Patch S)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def near (x : ℋ (X 4)) : Prop := S.K.Bd (-0.02 * S.r) (x - P.z.1)
def box (y : ℋ Z4) : Prop := P.near y.1 ∧ S.K.Bd (0.93 * S.r) (y.2 - P.z.2)

/-- Field, with growth exponent `m` and slope `P.d` near the center event. -/
@[estimate f -m]
def Field (m : ℝ) (f : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), P.near x → S.K.Sym P.d m f x

def cap : Fin 4 ⊕ Fin 3 → ℝ := Sum.elim (fun _ => P.d) (fun _ => -P.ℓ)

/-- Symbol with growth exponent `m` throughout box. -/
@[estimate a -m]
def Sym (m : ℝ) (a : ℋ (Z4 → E)) : Prop :=
  ∀ y : ℋ Z4, P.box y → S.K.ASym P.cap m a y

/-- Main condition on the low geometry for symbol calculus on this patch. -/
structure Fits (G : ℋ Glass) : Prop where
  valid : Glass.Valid G P.z
  field : P.Field 0 G.film
  time : ∀ x : ℋ (X 4), P.near x → Ev (G.j x 0 = dtCov)

/-- Condition on geometry varying along an analytic arc (in powers).
Optical data stay power-close at the center; can thus plot even through
smooth (nonanalytic) functions near their limit. -/
structure Arc (G : ℋ (ℝ → Glass)) : Prop where
  fits : ∀ t : ℋ ℝ, S.K.Bd 0 t → P.Fits (G t)
  plot : ∀ x : ℋ (X 4), P.near x → S.K.Plot .arc (fun t => (G t).film x)
  close : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℋ ℝ, S.K.Bd 0 t →
    S.K.Bd (-δ) ((G t).optic P.z.1 - (G 0).optic P.z.1)

def shift (v : ℋ (X 4)) : Patch S :=
  { P with z := (P.z.1 + v, P.z.2) }

def Agrees (v : ℋ (X 4)) (f g : ℋ (X 4 → E)) : Prop :=
  ∀ x : ℋ (X 4), P.near x → S.K.Negl (f x - g (x + v))

end Patch

/-- Vector field and scalar change. -/
abbrev Change := X 4 → X 4 × ℝ

/-- Extra for leakage estimates: closed scale form, zero λ, and field, gauge
and external-stress errors of growth m (negative in applications). -/
structure Patch.Clean {S : Scope} (P : Patch S) (m : ℝ) (G : ℋ Glass) : Prop where
  closed : ∀ x : ℋ (X 4), P.near x →
    Ev (∀ i j, pd i (Raw.z ∘ G.fr.a) x j = pd j (Raw.z ∘ G.fr.a) x i)
  lam : ∀ x : ℋ (X 4), P.near x → Ev (G.fr.lam x = 0)
  constraint : ∀ x : ℋ (X 4), P.near x → S.K.Bd m (G.fr.C G.g x)
  residual : ∀ x : ℋ (X 4), P.near x → S.K.Bd m (G.fr.F G.g x)
  stress : ∀ x : ℋ (X 4), P.near x → S.K.Bd m (G.fr.f x)

namespace Scope

variable (S : Scope)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Semiclassical radius hypothesis. -/
def Small (h : ℋ ℝ) : Prop := S.K.Bd (0.82 * S.r) h

def ArcSmall (h : ℋ (ℝ → ℝ)) : Prop :=
  S.K.Plot .arc h ∧ ∀ t : ℋ ℝ, S.K.Bd 0 t → S.Small (h t)

/-- API for symbols of order w, internal in low geometry and semiclassical h. -/
structure Regular (w : ℝ) (a : ℋ (Glass → ℝ → Z4 → E)) : Prop where
  sym {P : Patch S} {G : ℋ Glass} {h : ℋ ℝ} :
    P.Fits G → S.Small h → P.Sym (w * P.ℓ) (a G h)
  plot {P : Patch S} {G : ℋ (ℝ → Glass)} {h : ℋ (ℝ → ℝ)} :
    P.Arc G → S.ArcSmall h → S.K.Plot .arc (fun t => a (G t) (h t) P.z)
  shift {P : Patch S} {G G' : ℋ Glass} {h : ℋ ℝ} {v : ℋ (X 4)} :
    P.Fits G → (P.shift v).Fits G' → S.Small h → P.Agrees v G.film G'.film →
    S.K.Negl (a G h P.z - a G' h (P.shift v).z)
  dil {P : Patch S} {G : ℋ Glass} {h t : ℋ ℝ} :
    P.Fits G → S.Small h → Ev (0 < t) → S.K.Mag 0 t →
    S.K.Negl (a G (t * h) (P.z.1, t • P.z.2) - (t ^ w) • a G h P.z)

/-- Upper bound allowed on the growth exponent of the change field
(to obtain regularity). Lets us make internal definitions using a
perturbation of the geometry at sufficiently small power scale. -/
def maxChange : ℝ := 1e6 * (S.r + 1)

/-- Variant with change as input. -/
structure RegularChange (m w : ℝ) (a : ℋ (Glass → Change → ℝ → Z4 → E)) : Prop where
  sym {P : Patch S} {G : ℋ Glass} {W : ℋ Change} {h : ℋ ℝ} :
    P.Fits G → P.Field m W → S.Small h → P.Sym (m + w * P.ℓ) (a G W h)
  plot {P : Patch S} {G : ℋ (ℝ → Glass)} {W : ℋ (ℝ → Change)} {h : ℋ (ℝ → ℝ)} :
    P.Arc G → (∀ t : ℋ ℝ, S.K.Bd 0 t → P.Field m (W t)) →
    (∀ x : ℋ (X 4), P.near x → S.K.Plot .arc (fun t => W t x)) →
    S.ArcSmall h → S.K.Plot .arc (fun t => a (G t) (W t) (h t) P.z)
  shift {P : Patch S} {G G' : ℋ Glass} {W W' : ℋ Change} {h : ℋ ℝ} {v : ℋ (X 4)} :
    P.Fits G → (P.shift v).Fits G' → P.Field m W → (P.shift v).Field m W' →
    S.Small h → P.Agrees v G.film G'.film → P.Agrees v W W' →
    S.K.Negl (a G W h P.z - a G' W' h (P.shift v).z)
  dil {P : Patch S} {G : ℋ Glass} {W : ℋ Change} {h t : ℋ ℝ} :
    P.Fits G → P.Field m W → S.Small h → Ev (0 < t) → S.K.Mag 0 t →
    S.K.Negl (a G W (t * h) (P.z.1, t • P.z.2) - (t ^ w) • a G W h P.z)

end Scope

namespace Patch

variable {S : Scope} (P : Patch S)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Principal part, including error estimate on a smaller semiclassical disk. -/
structure Principal (m : ℝ) (a : ℋ (ℝ → Z4 → E)) (p : ℋ (Z4 → E)) : Prop where
  zero : ∀ y : ℋ Z4, P.box y → S.K.Negl (a 0 y - p y)
  error {h : ℋ ℝ} : S.K.Bd (0.03 * S.r) h → P.Sym (m - 0.79 * S.r) (a h - p)

/-- `p + h • q` first two semiclassical coefficients of symbol with size m. -/
structure TwoTerm (m : ℝ) (a : ℋ (ℝ → Z4 → E)) (p q : ℋ (Z4 → E)) : Prop
    extends Principal P m a p where
  one : ∀ y : ℋ Z4, P.box y → S.K.Negl (S.K.pcoeff .arc (fun h => a h y) 1 - q y)
  error2 {h : ℋ ℝ} : S.K.Bd (0.03 * S.r) h →
    P.Sym (m - 1.58 * S.r) (a h - (p + h • q))

end Patch

/-! ## Symbol conventions -/

abbrev Symbol (ι κ : Type) := Z4 → Matrix ι κ ℂ

def cx {ι κ : Type} (m : Matrix ι κ ℝ) : Matrix ι κ ℂ :=
  Matrix.of fun i j => (m i j : ℂ)

/-- Acceleration symbol multiplying displacement; velocity and acceleration
are with respect to h∂t. -/
def accel0 {ι : Type} [DecidableEq ι] (L : Wave.LinearEq ι) (h : ℝ) (z : Z4) :
    Matrix ι ι ℂ :=
  let l := L z.1
  Matrix.of fun i j =>
    (if i = j then ↑(-(∑ a, ∑ b, l.p.c a b * z.2 a * z.2 b)) else 0) +
    h * Complex.I * ↑(∑ a, l.low (some a.succ) i j * z.2 a) +
    (h : ℂ) ^ 2 * l.low none i j

/-- Acceleration symbol multiplying velocity. -/
def accel1 {ι : Type} [DecidableEq ι] (L : Wave.LinearEq ι) (h : ℝ) (z : Z4) :
    Matrix ι ι ℂ :=
  let l := L z.1
  Matrix.of fun i j =>
    (if i = j then Complex.I * ↑(2 * (l.p.d ⬝ᵥ z.2)) else 0) +
    (h : ℂ) * l.low (some 0) i j

def root (ι : Type) [DecidableEq ι] (f : Z4 → ℝ) : Symbol ι ι :=
  fun z => (-Complex.I * (f z : ℂ)) • 1

/-! ## Chart comparison -/

namespace Change

def v (W : Change) : VecF := fun x => (W x).1

def l (W : Change) : ScalF := fun x => (W x).2

end Change

def cross (f : Z4 → ℝ) (z : Z4) : ℝ :=
  ∑ i, pd (.inl i.succ) (pd (.inr i) f) z

namespace Glass

def move (G : Glass) (v : X 4) : Glass := ofFilm (fun x => G.film (x + v))

variable (G : Glass) (W : Change)

abbrev wave := G.fr.eWave G.g

/-- Addition to variation of a field like the metric in changing chart and scale.
The corresponding addition to variation of the z-form is `−dl/2`. -/
def act (u : TenF) (x : X 4) : Ten ℝ :=
  G.fr.J u W.v x + W.l x • u x

/-- Zeroth-order part of act. -/
def action0 (x : X 4) : Matrix IdS IdS ℝ :=
  columns fun h =>
    Raw.J h 0 (Raw.z (G.fr.a x)) (W.v x) (grad4 W.v x) + W.l x • h

def phase (z : Z4) : ℝ := W.v z.1 ⬝ᵥ G.cov z

def tt (z : Z4) : Matrix (Fin 2) IdS ℝ :=
  (G.topB z).submatrix BIndex.y id

/-- Pointwise variation of principal TT extraction. -/
def varTT (z : Z4) : Matrix (Fin 2) IdS ℝ :=
  fderiv ℝ (pointFn tt) (G.view z) ((G.act W G.g z.1, 0), 0)

def commTT (z : Z4) : Matrix (Fin 2) IdS ℝ :=
  (∑ i, (pd i.succ W.v z.1 ⬝ᵥ G.cov z) • pd (.inr i) G.tt z) -
  ∑ μ, W.v z.1 μ • pd (.inl μ) G.tt z

/-- Order zero of back action, left convention. -/
def subLeft (z : Z4) : Matrix (Fin 2) (Fin 2) ℝ :=
  -(W.v z.1 0 • (G.turnLeft z).submatrix BIndex.y BIndex.y +
    (G.varTT W z + G.tt z * G.action0 W z.1 + G.commTT W z) *
      (G.topLift z).submatrix id BIndex.y)

/-- Order zero of back action, Weyl convention. -/
def sub (z : Z4) : Matrix (Fin 2) (Fin 2) ℝ :=
  G.subLeft W z + (cross (G.phase W) z / 2) • 1

end Glass

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Packet
