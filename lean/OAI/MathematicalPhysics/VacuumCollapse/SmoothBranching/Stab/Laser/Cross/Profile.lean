module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross.Travel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Frame.Defs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.WJ.QForm

/-!
# From single-phase fields to traveling tests

Interface used in Hm. The medium is the linearization at a field represented by
a one-phase family with small amplitude. Hypotheses include the deleted residual
and eikonal conditions (for crossing we only need to control the angle derivative
of the residual). The regular-site test is local; the red-site test also uses an
extension of the lower slow medium in order to travel through that ray.

The special case `base` is for the initial station without a laser. There we take
as input wedge regularity for an ordinary field.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped Extensions.Matrix

open Filter Topology Ultra WJ Wedge
open scoped Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

/-- Eulerian data. The amplitude is in units K⁻¹. -/
structure Profile (E ι : Type) [Fintype ι] where
  F : QForm E ι
  p₀ : V 4 → E
  g₀ : V 4 → ι → ℝ
  p : Hy (V 4 → E)
  g : Hy (V 4 → ι → ℝ)
  amp : Hy (V 4 × ℝ → ι → ℝ)
  φ : Hy (V 4 → ℝ)

namespace Profile

local notation "∞" => (WithTop.some (⊤ : ℕ∞))

variable {E ι : Type} [Fintype ι]

def inChart (X Z : V 4 → V 4) (A : V 4 → Mat 4 4) (z : V 4) : Mat 4 4 :=
  jacmat Z (X z) * A (X z) * (jacmat Z (X z))ᵀ

/-- Indicial size needed for acting on wedge symbols; only in the band at this tip. -/
def Aligned (S : Sector) (t : ℝ) (A : Hy (V 4 → Mat 4 4)) : Prop :=
  ∀ z : Hy (V 4), ‖z - tx t 0‖ ≺ 1 → Ev (z ∈ S.band) →
    ∀ i j : Fin 4, AllJetAt .base
      (S.r.scale4 (S.ρ (sp z)) i * S.r.scale4 (S.ρ (sp z)) j / S.ρ (sp z))
      (fun y => A (S.zoom z y) i j) 0

/-- Inside a strict margin of the upper barrier. -/
def inside (S : Sector) (ε : ℝ) (z : V 4) : Prop :=
  z ∈ S.domain ∧ z 1 ≤ S.ρ (sp z) * (S.hi - ε)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

def law (F : QForm E ι) (z : E × (ι → ℝ)) : Prop :=
  ∀ᶠ w in 𝓝 z, (F.form 1).smoothAt w ∧ (F.a w).IsSymm

def coeff (F : QForm E ι) (p : V 4 → E) (g : V 4 → ι → ℝ) (x : V 4) : LC ι ℂ :=
  ((F.form 1).lin (p x, j2 g x)).toComplex

variable (R : Profile E ι)

def principal : Hy (V 4 → Mat 4 4) := fun x => R.F.a (R.p x, R.g x)

def active : Hy (V 4 → Prop) := fun x => ¬∀ᶠ y in 𝓝 x, ∀ θ, R.amp (y, θ) = 0

def eval (ω : Scale) : Hy (V 4 → ι → ℝ) :=
  R.g + ω.K⁻¹ • (R.amp ∘ angle R.φ ω.K⁻¹)

def model (ω : Scale) : Hy (V 4 → LC ι ℂ) :=
  coeff R.F R.p (R.eval ω)

def del (ω : Scale) : Hy (V 4 × ℝ → ι → ℝ) :=
  fun z => R.F.del 1 ω.K⁻¹ (R.p z.1) (j2 R.g z.1) (jCov R.φ z.1) (jFast R.amp z)

def eik : Hy (V 4 → ℝ) := fun x => symb (R.principal x) (grad R.φ x)

/-- Bounds in a specified regular or zoom chart `h`, taking `z` to `x`.
Angle variable unrestricted. -/
structure Busy (ω : Scale) (x z : Hy (V 4)) (h : Hy (V 4 → V 4)) (d w : Hy ℝ) : Prop where
  periodic : Ev (∀ᶠ y in 𝓝 x, Function.Periodic (fun θ => R.amp (y, θ)) (2 * Real.pi))
  phase : AllJetAt .base 1 (R.φ ∘ h) z
  amp (θ : Hy ℝ) : AllJetAt ω.sub (ω.a * w) (fun y : V 4 × ℝ => R.amp (h y.1, y.2)) (z, θ)
  eik : AllJetAt ω.sub ((ω.K ^ 2)⁻¹ / d) (R.eik ∘ h) z
  del_cd (θ : Hy ℝ) : Ev (ContDiffAt ℝ 1 (R.del ω) (x, θ))
  angle (θ : Hy ℝ) : AllJetAt ω.sub (ω.K⁻¹ * ω.a * w / d)
    (fun y : V 4 × ℝ => dTheta (R.del ω) (h y.1, y.2)) (z, θ)

structure Standard (A : V 4 → Mat 4 4) (y : V 4) : Prop where
  law : law R.F (R.p₀ y, R.g₀ y)
  primary : A =ᶠ[𝓝 y] fun z => R.F.a (R.p₀ z, R.g₀ z)
  tends_p : ∀ᶠ z in 𝓝 y, TendsCAt ∞ uf (@R.p) R.p₀ z
  tends_g : ∀ᶠ z in 𝓝 y, TendsCAt 2 uf (@R.g) R.g₀ z

def Attested (ω : Scale) (n : ℕ) (D : Hy (Set (V 4))) (e : Hy (V 4 → LC ι ℂ))
    (y : V 4) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ x : Hy (V 4), ‖x - z‖ ≺ 1 → Ev (x ∈ D) →
    TinyJet ω (n+2) (e - R.model ω) x

def Regular (ω : Scale) (dirty : Set (V 4)) (k : V 4 → V 4) (y : V 4) : Prop :=
  ∀ᶠ z in 𝓝 y, ∀ x : Hy (V 4), ‖x - z‖ ≺ 1 →
    AllJetAt .base 1 R.g x ∧
    (Ev (R.active x) →
      z ∈ dirty ∧ ‖grad R.φ x - k z‖ ≺ 1 ∧ R.Busy ω x x id 1 1)

/-- Red through-hit chart and lower field. -/
structure Deck (a : ℕ) (ι : Type) where
  s : Hy (ℝ → Frame.Slot a)
  s₀ : ℝ → Frame.Slot a
  S : Sector
  t : ℝ
  G : Hy (V 4 → ι → ℝ)

variable {a : ℕ}

namespace Deck

variable (d : Deck a ι)

def X : Hy (V 4 → V 4) := Frame.chart d.s
def Z : Hy (V 4 → V 4) := Frame.unchart d.s
def X₀ := Frame.chart d.s₀
def Z₀ := Frame.unchart d.s₀

end Deck

/-- Data at the tip on the band. -/
def BandData (ω : Scale) (d : Deck a ι) (n : ℕ) (quiet : Bool)
    (z : Hy (V 4)) : Prop :=
  let w : Hy ℝ := d.S.ρ (sp z) ^ (n+5)
  let h : Hy (V 4 → V 4) := d.X ∘ d.S.zoom z
  AllJetAt .base w ((R.g - d.G) ∘ h) 0 ∧
  (Ev (R.active (d.X z)) →
    quiet = false ∧
    1 ≲ d.S.ρ (sp z) * pd 1 (R.φ ∘ d.X) z ∧
    R.Busy ω (d.X z) 0 h (d.S.ρ (sp z)) w)

structure Red (ω : Scale) (d : Deck a ι) (n : ℕ) (quiet : Bool)
    (D : Hy (Set (V 4))) (y : V 4) : Prop where
  sector : d.S.Valid
  time : d.t ∈ d.S.time
  center : y = d.X₀ (tx d.t 0)
  frame : Ev (Continuous d.s ∧ ∀ t, (d.s t).OK)
  frame₀ : ∀ t, (d.s₀ t).OK
  tends : ∀ t, TendsCAt ∞ uf (@d.s) d.s₀ t
  under : ∃ G₀ : V 4 → ι → ℝ, G₀ y = R.g₀ y ∧ ∀ᶠ z in 𝓝 y, TendsCAt ∞ uf (@d.G) G₀ z
  low : ∀ᶠ z in 𝓝 y, ∀ x : Hy (V 4), ‖x - z‖ ≺ 1 → Ev (d.Z x ∈ d.S.lower) →
    Ev (R.g =ᶠ[𝓝 x] d.G ∧ ¬R.active x)
  aligned : Aligned d.S d.t (inChart d.X d.Z R.principal)
  band (z : Hy (V 4)) : ‖z - tx d.t 0‖ ≺ 1 → Ev (z ∈ d.S.band) →
    R.BandData ω d n quiet z
  target : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ z in 𝓝 y, ∀ x : Hy (V 4),
    ‖x - z‖ ≺ 1 → Ev (x ∈ D) → Ev (inside d.S ε (d.Z x))

/-- Special case: ordinary station (for through-tip crossing without a laser). -/
structure Base (F : QForm E ι) (p : V 4 → E) (g : V 4 → ι → ℝ) (y : V 4)
    (s : ℝ → Frame.Slot a) (S : Sector) (t b : ℝ)
    (A : V 4 → Mat 4 4) (D : Set (V 4)) (e : V 4 → LC ι ℂ) : Prop where
  sector : S.Valid
  time : t ∈ S.time
  center : y = Frame.chart s (tx t 0)
  slot : ∀ t, (s t).OK
  smooth : ContDiff ℝ ∞ s
  params : ∀ᶠ x in 𝓝 y, ContDiffAt ℝ ∞ p x
  field_cd : ContDiffAt ℝ 2 g y
  field : WField.Std S (fun _ => 1) b (g ∘ Frame.chart s)
  law : law F (p y, g y)
  primary : A =ᶠ[𝓝 y] fun x => F.a (p x, g x)
  aligned : Aligned S t (inChart (Frame.chart s) (Frame.unchart s) A)
  target : ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ x in 𝓝 y, x ∈ D → inside S ε (Frame.unchart s x)
  actual : e =ᶠ[𝓝 y] coeff F p g

end Profile

open Profile

class ProfileAPI : Prop where
  regular {E ι : Type} [Fintype ι] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {R : Profile E ι} {ω : Scale} {n : ℕ} {e : Hy (V 4 → LC ι ℂ)}
      {A : V 4 → Mat 4 4} {y : V 4} {dirty : Set (V 4)} {k : V 4 → V 4}
      (hr : R.Standard A y) (ha : R.Attested ω n Set.univ e y)
      (h : R.Regular ω dirty k y) : RegularCriterion ω A dirty k n e y
  red {E ι : Type} [Fintype ι] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {R : Profile E ι} {ω : Scale} {n a : ℕ} {e : Hy (V 4 → LC ι ℂ)}
      {A : V 4 → Mat 4 4} {y : V 4} {d : Deck a ι} {quiet : Bool}
      {D : Hy (Set (V 4))}
      (hr : R.Standard A y) (ha : R.Attested ω n D e y)
      (h : R.Red ω d n quiet D y) :
    RedCriterion ω A n D e y d.Z₀ d.Z d.S quiet
  base {E ι : Type} [Fintype ι] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {n a : ℕ} {F : QForm E ι} {p : V 4 → E} {g : V 4 → ι → ℝ} {y : V 4}
      {s : ℝ → Frame.Slot a} {S : Sector} {t b : ℝ}
      {A : V 4 → Mat 4 4} {D : Set (V 4)} {e : V 4 → LC ι ℂ}
      (h : Base F p g y s S t b A D e)
      (hb : (n : ℝ) + 5 ≤ b) (ω : Scale) :
    RedCriterion ω A n D e y (Frame.unchart s) (Frame.unchart s) S true

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Cross
