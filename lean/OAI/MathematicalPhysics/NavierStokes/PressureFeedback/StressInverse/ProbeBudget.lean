module

public import OAI.Analysis.AsymptoticField.Tropical.NormRules
public import OAI.Analysis.AsymptoticField.SpacetimeDerivativeBounds
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.MovingDomain.Definition
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Ports.Dial
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Geo.Base


open OAI.Analysis.AsymptoticField SeparatedParameters
open Tropical
open scoped MovingDomain OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.StressInverse

open Analysis.AsymptoticField MovingDomain Set
open scoped FastCol Matrix Matrix.Norms.Elementwise

/-! ## Tiers and prices -/

/-- E (RE-type), P (RP), K (RQ). -/
inductive Tier
  | E | P | K
  deriving DecidableEq

section Rates
open Real (exp)
variable [p : Params]

/-- Weight allowance on deep stresses, and on the circle coefficient. -/
abbrev weight := exp (p.B 405)

/-- Price for E launch datum. -/
abbrev pPrice := exp (p.B 413)

/-- Filtered E launch vertical rate. -/
abbrev pRate := exp (p.B 412)

/-- Smallness factor on the P refinement component of stress. -/
abbrev refinement := exp (-p.B 440 / 4)

namespace Tier

/-- Switch values between the three uses (E, P, K). -/
abbrev which {α : Type} (s : Tier) (e p k : α) :=
  match s with | E => e | P => p | K => k

variable (s : Tier)

abbrev fee (e m k : ℚ) := exp (p.B (s.which e m k))

/-- Geometry price. -/
abbrev G := s.fee 307 338 541

/-- Issuance price including diagnostic readout (before up-charging the repin). -/
abbrev diagnose := s.fee 309 340 544

/-- Target gain (inverse small parameter). -/
abbrev gain := s.fee 310.25 340.9 544.5

/-- Repin allowance. -/
abbrev repin := s.fee 310.5 341 545

/-- Port-history price and command price (after repin up-charge). -/
abbrev issue := s.fee 311 341.5 546

/-- Beacon low-frequency height. -/
abbrev tall [Scale] := cpowN (-p.B (s.which 312 342 547))

/-- Time smoothing rate for ordinary command. -/
abbrev smooth := s.fee 316 345 550

/-- Horizontal rate. -/
abbrev H := exp (s.which (p.B 407) (p.B 435) (0.979 * p.B 800))

/-- Smoothing vertical rate in late anchor labels. -/
abbrev Z := exp (s.which (p.B 409) (p.B 440) (0.99 * p.B 800))

/-- Ordinary command vertical rate in original labels. -/
abbrev payZ := s.fee 409 440 802

/-- Resolution ceiling (bounds general rates, chart fees etc.). -/
abbrev resolution := s.fee 425 455.5 812

/-- Raw force, early price. -/
abbrev tiny := (s.fee 425.5 456 812.3)⁻¹

/-- Velocity price. -/
abbrev speed := s.fee 426 456.7 813

end Tier
end Rates

section
variable [Scale]

/-! ## Cap maps -/

/-- Spatial cap map. Rate H horizontally and Z vertically. -/
def cap (H Z : ℝ) (x : AsymptoticVector3) : AsymptoticVector3 := fun i =>
  (if i = 2 then Geo.rod Z else Geo.rod H) * x i

lemma cap_linear (H Z : ℝ) : IsLinearMap 𝓡 (cap H Z) :=
  ⟨fun _ _ => funext fun _ => mul_add _ _ _,
    fun _ _ => funext fun _ => mul_left_comm _ _ _⟩

section
variable {H Z : ℝ}
variable (hh : 0 < H) (hz : H ≤ Z)
include hh hz

lemma cap_norm (v : AsymptoticVector3) :
    ‖cap H Z v‖ = max (H * ‖v‖) (Z * ‖v 2‖) := by
  have vz : 0 < Z := hh.trans_le hz
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    unfold cap
    rw [norm_mul]
    split
    · subst i
      rw [Geo.norm_rod vz]
      exact le_max_right _ _
    · rw [Geo.norm_rod hh]
      exact le_max_of_le_left (mul_le_mul_of_nonneg_left (norm_le_pi_norm v i) hh.le)
  · have h := norm_le_pi_norm (cap H Z v) 2
    rw [cap, ite_eq_left rfl, norm_mul, Geo.norm_rod vz] at h
    refine max_le ((le_div_iff₀' hh).mp ?_) h
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (le_div_iff₀' hh).mpr ?_
    have a := norm_le_pi_norm (cap H Z v) i
    by_cases e : i = 2
    · subst i
      exact (mul_le_mul_of_nonneg_right hz (norm_nonneg _)).trans h
    · rwa [cap, ite_eq_right e, norm_mul, Geo.norm_rod hh] at a

lemma cap_upper (v : AsymptoticVector3) : ‖cap H Z v‖ ≤ Z * ‖v‖ := by
  rw [cap_norm hh hz]
  exact max_le (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm _ _) (hh.le.trans hz))

lemma cap_lower (v : AsymptoticVector3) : ‖v‖ ≤ H⁻¹ * ‖cap H Z v‖ := by
  rw [le_inv_mul_iff₀ hh, cap_norm hh hz]
  exact le_max_left _ _

lemma cap_le {v : AsymptoticVector3} : ‖cap H Z v‖ ≤ 1 ↔ ‖v‖ ≤ H⁻¹ ∧ ‖v 2‖ ≤ Z⁻¹ := by
  rw [cap_norm hh hz, max_le_iff, ← le_div_iff₀' hh, ← le_div_iff₀' (hh.trans_le hz),
    one_div, one_div]

lemma cap_lt {v : AsymptoticVector3} : ‖cap H Z v‖ < 1 ↔ ‖v‖ < H⁻¹ ∧ ‖v 2‖ < Z⁻¹ := by
  rw [cap_norm hh hz, max_lt_iff, ← lt_div_iff₀' hh, ← lt_div_iff₀' (hh.trans_le hz),
    one_div, one_div]

lemma norm_cap_asymptoticUnitVec_le (i) : ‖cap H Z (asymptoticUnitVec i)‖ ≤ Z := by
  simpa only [norm_asymptoticUnitVec, mul_one] using cap_upper hh hz (asymptoticUnitVec i)

lemma norm_cap_asymptoticUnitVec_eq {i : Fin 3} (hi : i ≠ 2) :
    ‖cap H Z (asymptoticUnitVec i)‖ = H := by
  rw [cap_norm hh hz, norm_asymptoticUnitVec, mul_one,
    asymptoticUnitVec, Pi.single_eq_of_ne hi.symm, norm_zero, mul_zero,
    max_eq_left hh.le]

end

lemma cap_mono_both {h z H Z : ℝ}
    (h₁ : 0 < h) (h₂ : h ≤ z) (H₂ : H ≤ Z) (hr : h ≤ H) (zr : z ≤ Z) (x) :
    ‖cap h z x‖ ≤ ‖cap H Z x‖ := by
  rw [cap_norm h₁ h₂, cap_norm (h₁.trans_le hr) H₂]
  exact max_le_max (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    (mul_le_mul_of_nonneg_right zr (norm_nonneg _))

lemma cap_mono {H Z : ℝ} (hh : 0 < H) (hz : H ≤ Z) {Z' : ℝ} (h : Z ≤ Z') (v : AsymptoticVector3) :
    ‖cap H Z v‖ ≤ ‖cap H Z' v‖ :=
  cap_mono_both hh hz (hz.trans h) le_rfl h v

section
variable {H Z : ℝ}
variable {c : MovingDomain.Clock} {D : Set (𝓡 × AsymptoticVector3)} {z : 𝓡 → ℝ} {C : ℝ}

/-- Assemble a ledger with cap of fixed horizontal width. -/
lemma ledger_ok (hh : 0 < H) (hz : ∀ t ∈ c.dom, H ≤ z t ∧ z t ≤ C)
    (clock : c.OK) (time : ∀ {p}, p ∈ D → p.1 ∈ c.dom)
    (same : ∀ {t s}, t ∈ c.dom → c.same t s → z s = z t)
    (mem : ∀ {p q}, p ∈ D → Ledger.same ⟨c, fun t => cap H (z t), D⟩ p q → q ∈ D) :
    Ledger.OK ⟨c, fun t => cap H (z t), D⟩ where
  clock := clock
  time := time
  cap_eq h s := congrArg (cap H) (same h s)
  mem := mem
  linear _ := cap_linear _ _
  upper := ⟨C, fun t ht v => (cap_upper hh (hz t ht).1 v).trans
    (mul_le_mul_of_nonneg_right (hz t ht).2 (norm_nonneg _))⟩
  lower := ⟨_, fun t ht => cap_lower hh (hz t ht).1⟩

lemma ledger_ok_const (hh : 0 < H) (hz : H ≤ Z)
    (clock : c.OK) (time : ∀ {p}, p ∈ D → p.1 ∈ c.dom)
    (mem : ∀ {p q}, p ∈ D → Ledger.same ⟨c, fun _ => cap H Z, D⟩ p q → q ∈ D) :
    Ledger.OK ⟨c, fun _ => cap H Z, D⟩ :=
  ledger_ok hh (fun _ _ => ⟨hz, le_rfl⟩) clock time (fun _ _ => rfl) mem

end

/-- Global spatial sheet at constant rates. -/
def space (H Z : ℝ) : MovingDomain.Sheet AsymptoticVector3 := ⟨univ, fun _ => {v | ‖cap H Z v‖ < 1}⟩

/-! ## Station data -/

/-- Remove the scalar component. -/
def deviator (M : AsymptoticMatrix3) := M - (M.trace / 3) • (1 : AsymptoticMatrix3)

/-- Spacetime (Cartesian labels). -/
abbrev ST := 𝓡 × AsymptoticVector3
abbrev Vec := ST → AsymptoticVector3
abbrev Stress := ST → AsymptoticMatrix3

variable [p : Params]

/-- Station data used to say what is billed and delivered. Further
geometry conditions (including auxiliary sites etc.) apply only to the
issuance theorem. -/
structure ProbeBudget where
  tier : Tier
  dial : Ports.Dial
  launch : 𝓡
  /-- Activation time. -/
  act : 𝓡
  /-- Clock domain, part of hours. -/
  U : Set 𝓡
  /-- Workspace. -/
  D : Set ST
  /-- Compact-support marker. -/
  K : Set ST
  /-- Body inside K, for ordinary commands (late only). -/
  body : Set AsymptoticVector3
  /-- Allowed E launch support (includes hole). -/
  disk : Set AsymptoticVector3
  /-- Reference motion. -/
  Y : Vec
  /-- Reader aperture weight for this virtual station. -/
  fade : 𝓡 → 𝓡
  /-- Circle credit (zero in P, K). -/
  circleV : Vec
  /-- Prestress (zero in P, K). -/
  circleS : Stress
  /-- For E, depth. -/
  depth : 𝓡 → ℝ
  /-- General vertical rate. Constant except possibly K. -/
  z : 𝓡 → ℝ
  /-- Extra prefix conditions; empty except K. -/
  stars : Set (Sky AsymptoticVector3)
  /-- Late anchor. Identity except K. -/
  psi : AsymptoticVector3 → AsymptoticVector3

namespace ProbeBudget
variable (d : ProbeBudget)

def clock := d.dial.clock.restrict d.U

/-- Ledger with vertical rate parameter. -/
def book (z : 𝓡 → ℝ) : MovingDomain.Ledger AsymptoticVector3 where
  clock := d.clock
  cap t := cap d.tier.H (z t)
  dom := d.D

/-- Station ledger. -/
def L := d.book d.z

/-- Last day for pin / strong weight checkpoint. -/
def pier := d.dial.stop - 2 * Ports.spacer

end ProbeBudget

abbrev tick := cpowN (-p.B 302)

/-- Times after a, including its valuation collar (width smaller
than the tick, larger than the spans). -/
def after (a : 𝓡) : Set 𝓡 :=
  {t | a ≤ t ∨ ‖t - a‖ < Real.exp (-p.B 302.5)}

namespace ProbeBudget
variable (d : ProbeBudget)

/-- Start of taper, strictly after activation. -/
def taperStart := d.act + 2 * tick

/-- Late times. Commands (and some stresses) must vanish until then. -/
def late := after d.taperStart

def active := after d.act

/-- Body times and labels. -/
abbrev floor := d.late ×ˢ d.body

/-- Late support inside compact marker. -/
abbrev roof := d.K ∩ (d.late ×ˢ univ)

/-- Ledger for ordinary commands, on active times.
In P this also serves as the taller ledger for body stresses. -/
def paid : MovingDomain.Ledger AsymptoticVector3 :=
  (d.book (fun _ => d.tier.payZ)).restrict (d.D ∩ (d.active ×ˢ univ))

/-- Late anchor coordinate directions as a matrix field. -/
def basis (x : AsymptoticVector3) := (jacobianWithin univ d.psi x)⁻¹

/-- Anchor derivative in the i-th direction (used late only). -/
def anchored {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (i : Fin 3) (f : ST → E) (p : ST) : E :=
  dirDerivWithin univ ((0 : 𝓡), d.basis p.2 *ᵥ asymptoticUnitVec i) f p

def Starry {E : Type} [AddCommGroup E] [Module 𝓡 E] (f : ST → E) : Prop :=
  ∀ s ∈ d.stars, Lit s f

end ProbeBudget

end


namespace Rates

theorem three {P : Prop} (s : Tier)
    (e : s = .E → P) (p : s = .P → P) (k : s = .K → P) : P := by
  cases s with
  | E => exact e rfl
  | P => exact p rfl
  | K => exact k rfl

theorem changeTier (s i : Tier) (h : s = i) (f : Tier → ℝ) : f s = f i := congrArg _ h

open Lean Meta Elab Tactic
meta section

/-- Derive extra facts for an encountered tropical atom (reducible
weak head normalization here includes a second step on the exponent
of an exponential). -/
def extra (s i h : Expr) (atom : Expr) : MetaM (Array Expr) := do
  unless atom.isAppOf ``Real.exp do return #[]
  let u ← withReducible <| kabstract atom s
  unless u.hasLooseBVars do return #[]
  let f := mkLambda `s .default (mkConst ``Tier) u
  check f
  return #[mkApp4 (mkConst ``changeTier) s i h f]

def prove (goal : Expr) (facts : Array Expr) (s : Expr) : MetaM Expr := do
  let branch (n : Name) := do
    let i := mkConst n
    withLocalDeclD `h (← mkEq s i) fun h => do
      let pf ← Trop.proveWith goal facts (extra s i h)
      mkLambdaFVars #[h] pf
  return mkApp5 (mkConst ``three) goal s
    (← branch ``Tier.E) (← branch ``Tier.P) (← branch ``Tier.K)

elab &"ratify " s:term:max args:(Trop.tropArgs)? : tactic => do
  closeMainGoalUsing `ratify fun goal _ => do
    let x ← instantiateMVars (← elabTerm s none)
    if x.hasMVar then throwError "unresolved metavariables"
    let t ← instantiateMVars (← inferType x)
    let facts ← Trop.elabFacts args
    if ← isDefEq t (mkConst ``Tier) then
      return ← prove goal facts x
    if let some (type, s, i) := t.eq? then
      if (← isDefEq type (mkConst ``Tier)) &&
          [``Tier.E, ``Tier.P, ``Tier.K].any i.isConstOf then
        return ← Trop.proveWith goal facts (extra s i x)
    throwError "expected a tier or a tier equality (with a literal tier on the right)"

end
end Rates

end PressureFeedback.StressInverse

end

end OAI.MathematicalPhysics.NavierStokes
