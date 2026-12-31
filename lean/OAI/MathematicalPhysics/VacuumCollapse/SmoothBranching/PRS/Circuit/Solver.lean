module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Replay.ABI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Signal.Packet

/-!
# Smooth relay solve with physical border

Interface to the separated-chamber phase feedback problem (PRS III.E).
Using finite lags and real probes. The chamber field responses will have to
be constructed at replay; the kit here specifies kernels, border patches and
the exact finite equations, and `Armed` ensures they can be solved within budgets.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open Stab.Port.Control Replay MeasureTheory Ultra
open scoped ContDiff FastInstances

/-- Data at a site and spectral test. Window of `N` lags beginning at lag 0.
`K` is the array of kernels, `r` their reading aperture; `col`, `obs` are the
defect column and observation in device terms. `band` gives the border for the
physical equation. `w` is a column wave and `ψ` a sensor of the wave source. -/
structure Kit where
  N : ℕ
  K : UnitID → UnitID → ℕ → Desk × Desk → ℝ
  r : ℝ
  col : UnitID → Desk → ℝ
  obs : (UnitID → Desk → ℝ) → ℝ
  band : Band
  w : Wave
  ψ : Wave

/-- Channel coefficient. -/
def osc : Bool → ℂ
  | false => 1
  | true => Complex.I

/-- Total desk profile to be supplied to the device (relevant on its duty). -/
def sound (fund : Finset UnitID)
    (N : ℕ) (K : UnitID → UnitID → ℕ → Desk × Desk → ℝ) (col : UnitID → Desk → ℝ)
    (z q : ℂ) (a Z : UnitID → Bool → Desk → ℝ) (j : UnitID) (c : Bool) (l : Desk) : ℝ :=
  a j c l + (probe c * q).re * col j l +
    ∑ i ∈ fund, ∑ b : Bool, ∑ e ∈ Finset.range N,
      (probe c * osc b * (z^e)⁻¹).re *
        ∫ s in (if j = i ∧ e = 0 then Set.Iio l.1 else Set.univ),
          ∫ p, K j i e (l, (s, p)) * Z i b (s, p)

def hearing (F : Form) (k : Kit) : ℂ → ℂ → Script → Script → Script :=
  sound F.fund k.N k.K k.col

/-- Exact device laws with a margin condition on the defect for the unit test. -/
structure ScriptLaw (F : Form) (k : Kit) (z q : ℂ) (a Z : Script) (v : ℂ)
    (M : ℂ → Prop) : Prop where
  cd (i : UnitID) (b : Bool) : i ∈ F.fund → ContDiff ℝ ∞ (Z i b)
  support (i : UnitID) (b : Bool) : i ∈ F.fund →
    Function.support (Z i b) ⊆ duty (F.r i) (F.r i)
  demands (i : UnitID) (b : Bool) : i ∈ F.fund →
    (F.dev i).Demands (F.h i) (F.r i) (F.r i) (Z i b) (hearing F k z q a Z i b)
  obs (b : Bool) : k.obs (fun i => Z i b) = (probe b * v).re
  blank : k.band.active = false → q = 0
  margin : (∀ i ∈ F.fund, ∀ b, a i b = 0) → v = 1 → M q

/-- Physical reading and measurement laws for replay. The column is realized
by a patch of metric perturbation, and the band test uses a sensor patch
on the source side of the equation. -/
structure Working (F : Form) (k : Kit) : Prop where
  aperture (i : UnitID) : i ∈ F.fund → duty (F.r i) (F.r i) ⊆ Metric.ball 0 k.r
  sends (j i : UnitID) (e : ℕ) : j ∈ F.fund → i ∈ F.fund → e < k.N →
    Signal.Sends (F.way.met F.side) F.P (F.way.node i) (F.way.node (j.shift (e * F.way.ticks)))
      (decide (j = i ∧ e = 0)) (fun t => (F.taper i t)^2) k.r (k.K j i e)
  secure : k.band.Guard F
  patch : Band.Patch F.d k.w
  act : Shard.act F.P k.w = k.band.column
  read (i : UnitID) : i ∈ F.fund →
    Set.EqOn (F.way.long i k.w) (k.col i) (duty (F.r i) (F.r i))
  silent (i : UnitID) (l : Desk) (t : ℝ) (e : ℤ) : i ∈ F.fund →
    l ∈ duty (F.r i) (F.r i) →
    t ∈ Set.Icc (F.way.kick i.origin i) (F.way.clock i l.1) → e ≠ 0 →
      k.w ((F.way.sky i.origin i l t).1 + tx (e * F.d) 0) = 0
  sensor : Band.Patch F.d k.ψ
  sensor_blank : k.band.active = false → k.ψ = 0
  peek {w f : Wave} {Z : UnitID → Desk → ℝ} :
    ContDiff ℝ ∞ w → ContDiff ℝ ∞ f →
    (∀ i ∈ F.fund, Function.support (Z i) ⊆ duty (F.r i) (F.r i)) →
    (∀ x ∈ F.way.exterior F.side, x 0 ∈ Set.Ioo 0 F.d → ¬Stripe (x 0) →
      k.band.column x = 0 →
      ∀ i l, i ∈ F.fund → F.way.On F.side i l x → F.way.Out F.side i l (x 0) →
        Shard.act F.P w x = f x + (F.taper i (x 0))^2 • F.way.emission i (Z i) x) →
      k.band.peek w = (∫ x, k.ψ x ⬝ᵥ f x) + k.obs Z

/-- Relay solver in the WKB regime. -/
structure Armed (Ω : Stab.Laser.Scale) (F : Hy Form) (k : Hy Kit)
    (z : Hy ℂ) (M : Hy (ℂ → Prop)) : Prop where
  works : Ev (Working F k)
  tame_w : Tame Ω.sub k.w
  tame_column : Tame Ω.sub k.band.column
  tame_sense : Tame Ω.sub k.band.sense
  tame_ψ : Tame Ω.sub k.ψ
  solve (a : Hy Script) (v : Hy ℂ) :
    Balanced Ω F a → ‖v‖ ≲[Ω.sub] 1 → Ev (k.band.active = false → v = 0) →
    ∃ (q : Hy ℂ) (Z : Hy Script), ‖q‖ ≲[Ω.sub] 1 ∧ Ev (ScriptLaw F k z q a Z v M) ∧
      ∀ (i : Hy UnitID) (b : Bool), Ev (i ∈ F.fund) → Emits Ω.sub (F.r i) (F.r i) (Z i b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Circuit
