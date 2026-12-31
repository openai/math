module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.EscapeDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Peel.PeelDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Two.PortDefs

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
open Set Filter Triple Geographic Symp
open scoped Topology Real

/-- Joint angular coordinates: geographic attitude and relative direction. -/
abbrev Z := Center 3 × Center 3

def rays (z : Z) := Geographic.full z.1 z.2

def mom (z : Z) := attJ z.1 (Center.area 3 z.2)

def yaw (a : ℝ) (z : Z) : Z := z + (((a, 0), 0), 0)

def form : Bil Z := prodForm (centerForm 3) (centerForm 3)

def prodIso {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E ≃ₗᵢ[ℝ] E) (g : F ≃ₗᵢ[ℝ] F) :
    E × F ≃ₗᵢ[ℝ] E × F where
  toLinearEquiv := f.toLinearEquiv.prodCongr g.toLinearEquiv
  norm_map' x := by
    change max ‖f x.1‖ ‖g x.2‖ = ‖x‖
    rw [f.norm_map, g.norm_map]
    rfl

def equator : Z ≃ₗᵢ[ℝ] Z :=
  let f : Center 3 ≃ₗᵢ[ℝ] Center 3 := prodIso (.refl _ _) (.neg _)
  prodIso f f

def meridian : Z ≃ₗᵢ[ℝ] Z :=
  let f : Center 3 ≃ₗᵢ[ℝ] Center 3 := prodIso (.neg _) (.refl _ _)
  prodIso f f

def rev : Z ≃ₗᵢ[ℝ] Z :=
  let f : Pair ≃ₗᵢ[ℝ] Pair := prodIso (.refl _ _) (.neg _)
  prodIso (prodIso f f) (prodIso f f)

lemma equator_apply (z : Z) :
    equator z = (Center.equator 3 z.1, Center.equator 3 z.2) := rfl

lemma meridian_apply (z : Z) :
    meridian z = (Center.meridian 3 z.1, Center.meridian 3 z.2) := rfl

lemma rev_apply (z : Z) : rev z = (Center.rev 3 z.1, Center.rev 3 z.2) := rfl

def reflections : Set (Z ≃ₗᵢ[ℝ] Z) := {equator, meridian}

/-- Scalar integrals: all components of total angular momentum. -/
def integrals : Set (Z → ℝ) := range (fun i => fun z => mom z i)

def pole (s : Split) : Peel.Pole M := ⟨s.k, s.kappa⟩

/-- Obligations for setting up the peeling problem at given masses,
split and (negative) energy, with geographic angular coordinates. -/
structure Setup (s : Split) (m₀ : M) (b₀ : ℝ) : Prop where
  k_pos : 0 < s.k m₀
  κ_pos : 0 < s.kappa m₀
  k_analytic : AnalyticAt ℝ s.k m₀
  κ_analytic : AnalyticAt ℝ s.kappa m₀
  h_pos : 0 < b₀
  symplectic : IsSymp form
  revZ_involutive : Function.Involutive rev
  revZ_omega (x y) : form (rev x) (rev y) = -form x y
  sym_omega : ∀ g ∈ reflections, ∀ x y, form (g x) (g y) = form x y
  conserved_analytic : ∀ᶠ z in 𝓝 0, ∀ F ∈ integrals, AnalyticAt ℝ F z

variable {s : Split} {m₀ : M} {b₀ : ℝ}

def Setup.problem (h : Setup s m₀ b₀) : Peel.Problem M Z :=
  { h with
    toPole := pole s, m₀, h₀ := b₀, ωz := form,
    revZ := rev, sym := reflections, conserved := integrals }

abbrev X := Peel.Point M Z

/-- Interpreting a path in peel coordinates. Unneeded values outside the interval
may be extended arbitrarily (subject to the fixed parameter pair, and derivatives
at endpoints). -/
structure Tracks (P : Peel.Problem M Z) (R : X → ℝ) (safe : Set X)
    (m : M) (b : ℝ) (I : Set ℝ) (u : ℝ → X) : Prop where
  params (p) : (u p).1 = (m,p)
  energy ⦃p⦄ : p ∈ I → (u p).h = b
  mem ⦃p⦄ : p ∈ I → u p ∈ safe
  deriv ⦃p⦄ : p ∈ I →
    HasDerivAt (fun q => (u q).2) (P.field (P.full R) (u p)) p

/-- Cut decoder laws at one peel point. -/
structure Laws (h : Setup s m₀ b₀) (decode : X → RPt 3) (clock : X → ℝ) (x : X) : Prop where
  mass : x.m.Pos
  good : (sys x.m 3).Good (-x.h) (decode x)
  remote : Remote s x.m (decode x)
  angular : regJ (decode x) = mom x.z
  analytic : AnalyticAt ℝ decode x
  analytic_clock : AnalyticAt ℝ clock x
  preserves : Preserves (Peel.stateForm form) (regForm 3 (decode x))
    (fderiv ℝ (fun u => decode (x.1, u, x.2.2)) x.2.1)
  periodic (n : ℤ) (b : ℝ) : decode (x.add (2*π*n) b) = decode x
  clock_add (n : ℤ) (b : ℝ) : clock (x.add (2*π*n) b) = clock x + b
  equator : decode (x.mapZ Osc.equator) = mapR (flipAxis 3 2) (decode x)
  meridian : decode (x.mapZ Osc.meridian) = mapR (flipAxis 3 1) (decode x)
  rev : decode (h.problem.rev x) = revR 3 (decode x)
  clock_rev : clock (h.problem.rev x) = -clock x

/-- Peel input together with decoder. -/
structure Decoder (h : Setup s m₀ b₀) where
  R : X → ℝ
  regular : Peel.Regular h.problem R
  safe : Set X
  safe_mem : safe ∈ h.problem.good
  decode : X → RPt 3
  clock : X → ℝ
  laws : ∀ ⦃x⦄, x ∈ safe → Laws h decode clock x
  yaw : ∀ᶠ a in 𝓝 0, ∀ x ∈ safe,
    decode (x.mapZ (Osc.yaw a)) = mapR (azimuth 3 a) (decode x)
  /-- Outer radius up to a bounded additive error. -/
  radius : ∃ C : ℝ, ∀ x ∈ safe,
    |‖(position s x.m (decode x)).1‖ - h.problem.pole x| ≤ C
  /-- Every compact track gives a physical passage. -/
  pass {m b u a c} :
    a ≤ c → Tracks h.problem R safe m b (Icc a c) u →
    Pass m (-b) (decode (u c)) (decode (u a)) (clock (u a) - clock (u c)) ∧
    ContinuousOn (fun p => clock (u p)) (Icc a c) ∧
    StrictAntiOn (fun p => clock (u p)) (Icc a c)
  /-- Identification of escaping trajectories as D tends to zero. -/
  escape {m b u w c z} :
    0 ≤ w → w < c → Tracks h.problem R safe m b (Ioc w c) u →
    Tendsto (fun p => (u p).θ) (𝓝[>] w) atTop →
    Tendsto (fun p => (u p).t) (𝓝[>] w) atTop →
    Tendsto (fun p => (u p).z) (𝓝[>] w) (𝓝 z) →
    Tendsto (fun p => h.problem.D (u p)) (𝓝[>] w) (𝓝 0) →
    Escape s m (-b) (decode (u c)) .future w (rays z) ∧
    Tendsto (fun p => clock (u p)) (𝓝[>] w) atTop
  /-- Pointwise estimate convenient for uniformity on parabolic families. -/
  para_estimate (m : M) (r ε : ℝ) : m.Pos → 0 < ε →
    ∀ᶠ p in 𝓝[>] (0 : ℝ), ∀ x ∈ safe, x.m = m → x.p = p →
      |h.problem.D x - p^2/2| ≤ p^3 →
      ∀ q, s.IsApo m q → s.ord m q = decode x →
        r ≤ (outerRad q).1 ∧
        |(outerRad q).2 * √(outerRad q).1 - √(2 * s.kappa m)| ≤ ε
  /-- Coverage on a collinear apocenter probe. -/
  coverage : ∃ f : Probe → X,
    Tendsto f (Probe.filter 3 s m₀ (-b₀) 0) h.problem.good ∧
    ∀ᶠ v in Probe.filter 3 s m₀ (-b₀) 0,
      (f v).m = m₀ ∧ (f v).h = b₀ ∧ (f v).z = 0 ∧
      decode (f v) = s.ord m₀ (Probe.pt 3 v)

/-- Oscillator theorem (interface). -/
def Spec : Prop :=
  ∀ (s : Split) (m₀ : M) (b₀ : ℝ), m₀.Pos → 0 < b₀ →
    ∃ h : Setup s m₀ b₀, Nonempty (Decoder h)

end OAI.MathematicalPhysics.NewtonianGravity.Two.Osc
