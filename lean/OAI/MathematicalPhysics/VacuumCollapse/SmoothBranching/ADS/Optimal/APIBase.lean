module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.APIGauge
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Action.Height.APIEnergyHeight

/-!
# Long smooth evolution — setup

To show sharpness of the power scale, we consider a new problem
with **no pump**, evolving arbitrary data approaching empty.
We use the same retarded gauges and energies as for the backward
construction, here in ordinary forward time. We will combine this with
a cancellation in a corrected Dirac energy. Compare Theorem D of
“Smooth nonlinear instability of four-dimensional vacuum anti-de
Sitter space”.

* `Solo`: gauged history with a short artificial past.
* `Through`: its use to continue a fixed seed.
* `Live`: an on-shell raw field, not necessarily in gauge.
* `core`, `silk`: two Sobolev bounds to bootstrap.
* `Δweyl`, `Δconn`: defects of the spacetime parity.

All fields are extended smoothly throughout; only the north
(physical side) matters, including for `Live`. Artificial past
takes a unit of time; gauged history is on-shell thereafter.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ultra Action CEFE Set MeasureTheory
open scoped ContDiff
open scoped FastInstances FastInstances.Normed

abbrev Script := ESU → Phase
abbrev Reel := ESU → Raw

namespace NoPump

/-- Empty background. Open this scope away from other `StagePt` instances. -/
scoped instance none : StagePt := ⟨0⟩

end NoPump

open scoped NoPump

section
variable [RM.Primitive]

/-- Gauged history. -/
structure Solo (t : ℝ) (f : Script) : Prop extends Book 1 t f where
  gauged : Gauged t f

abbrev Seed := Solo 400

structure Through (s : Script) (t : ℝ) (f : Script) : Prop extends Solo t f where
  length : 400 ≤ t
  agrees : EqOn f s (iSlab (Iic 400))

lemma Seed.through {f : Script} (h : Seed f) : Through f 400 f :=
  ⟨h, le_rfl, fun _ _ => rfl⟩

end

/-! ## Raw fields -/

def still (p : ESU) : Raw := (ESU.I₀ p, ESU.A₀, 0)

def weyl (g : Reel) (p : ESU) : Two LorAlg := (g p).r
def conn (g : Reel) (p : ESU) : Frm TAlg := Adapter.diff (g p)

/-- Raw solution on a slab. No smallness or solder margin included. -/
structure Live (a b : ℝ) (g : Reel) : Prop where
  smooth : Cm ESU ∞ g
  good : ∀ p ∈ iSlab (Icc a b), Adapter.RawGood p (g p)
  actual : ∀ p ∈ iSlab (Icc a b), Adapter.rawError g p 0 = 0
  wall (p : ESU) : p.1 ∈ Icc a b → ESU.z p = 0 →
    Adapter.RawEdge p (g p - still p)

lemma Live.mono {a b c d : ℝ} {g : Reel} (h : Live a b g)
    (ac : a ≤ c) (db : d ≤ b) : Live c d g :=
  have sub := Icc_subset_Icc ac db
  ⟨h.smooth, fun p hp => h.good p ⟨sub hp.1, hp.2⟩, fun p hp => h.actual p ⟨sub hp.1, hp.2⟩,
    fun p hp => h.wall p (sub hp)⟩

/-! ## Costs -/

/-- `box t` inside the indicated interval. -/
def Fits (a b t : ℝ) : Prop := a ≤ t ∧ t+1 ≤ b

def box (t : ℝ) : Set ℝ := Icc t (t+1)

lemma Fits.sub {a b t : ℝ} (h : Fits a b t) : box t ⊆ Icc a b := Icc_subset_Icc h.1 h.2

lemma Fits.mono {a b c d t : ℝ} (h : Fits c d t) (ac : a ≤ c) (db : d ≤ b) : Fits a b t :=
  ⟨ac.trans h.1, h.2.trans db⟩

abbrev cost {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (t : ℝ)
    (u : ESU → F) : ℝ := dNorm k (iSlabVol (box t)) u

def slice {F : Type} [NormedAddCommGroup F] (t : ℝ) (u : ESU → F) :=
  lpNorm (fun q => u (t,q)) 2 (area3.restrict Height.north)

/-- Curvature. -/
def core (d : ℕ) (t : ℝ) (f : Script) := cost d t (weyl (toRaw f))

/-- History including gauge variables. -/
def silk (d : ℕ) (t : ℝ) (f : Script) := cost (d+1) t (paper f)

lemma core_nonneg {d : ℕ} {t : ℝ} {f : Script} : 0 ≤ core d t f := dNorm_nonneg
lemma silk_nonneg {d : ℕ} {t : ℝ} {f : Script} : 0 ≤ silk d t f := dNorm_nonneg

/-- The estimates used in the later part of the bootstrap. -/
structure Cool (d : ℕ) (ε a b : Hy ℝ) (g : Hy Reel) : Prop where
  curvature (t : Hy ℝ) : Ev (Fits a b t) → cost d t (weyl g) ≲ ε
  connection (t : Hy ℝ) : Ev (Fits a b t) → cost (d+1) t (conn g) ≲ ε

lemma Cool.mono {d : ℕ} {ε a b c e : Hy ℝ} {g : Hy Reel} (h : Cool d ε a b g)
    (ha : Ev (a ≤ (c : ℝ))) (hb : Ev (e ≤ (b : ℝ))) : Cool d ε c e g := by
  have hfit (t : Hy ℝ) (ht : Ev (Fits c e t)) : Ev (Fits a b t) := by
    filter_upwards [ha, hb, ht] with i hi hj hk using hk.mono hi hj
  exact ⟨fun t ht => h.curvature t (hfit t ht), fun t ht => h.connection t (hfit t ht)⟩

/-! ## Parity -/

def ahead (p : ESU) : ESU := (p.1 + Real.pi, p.2)

open Reflection

def Δweyl (g : Reel) :=
  weyl g + Reflection.pull .inversion (turnTwo turnLor) (weyl g ∘ ahead)

def Δconn (g : Reel) :=
  conn g + Reflection.pull .inversion (turnOne turnAlg) (conn g ∘ ahead)

/-! ## Helpers -/

lemma paper_eq (f : Script) : paper f = graph f := by
  change graph (f-0) = graph f
  rw [sub_zero]

class StillAPI : Prop where
  toRaw_zero : toRaw 0 = still
  residual_zero : residual 0 = 0
  background_zero [RM.Period] : Background 0
  wall_zero (p : ESU) : BackgroundWall 0 p
  live_of_book {a b : ℝ} {f : Script} : Book a b f → Live a b (toRaw f)
  cm_paper {f : Script} : Cm ESU ∞ f → Cm ESU ∞ (paper f)
  cm_weyl {g : Reel} : Cm ESU ∞ g → Cm ESU ∞ (weyl g)
  cm_conn {g : Reel} : Cm ESU ∞ g → Cm ESU ∞ (conn g)

export StillAPI (toRaw_zero residual_zero background_zero wall_zero live_of_book
  cm_paper cm_weyl cm_conn)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Optimal
