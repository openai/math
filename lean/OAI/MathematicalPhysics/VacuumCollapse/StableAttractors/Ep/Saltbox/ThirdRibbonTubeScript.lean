module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.DraftPlan
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeContract
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdRibbonTubeTariff

/-!
# Planner estimates schema

We need only one plot dimension or fewer. A Saltbox bundles inputs
and fixes notation for the various plots appearing in the planner.

Bridge across two stages of planner proof:

* Geometry lead-up (`Aim`, `Spin`, `Cruise`, `Face`):
  obtain `Well` for settings with good estimates.
* Update stage (`Engine`): for `Well`,
  prove estimates gain. At high accuracy fixed point,
  deliver calibration.

Also `Season`: fixed point via gain.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Accelerate FastAdditive

open Ribbon DraftPlan
open Set Filter Topology

variable [Epoch]

/-- Host and bid plots. -/
structure Saltbox (n : ℕ) where
  D : Reed n
  i : ℋ Kit.Lens
  b : ℋ (X n → Bid)

namespace Saltbox
variable {n : ℕ} (P : Saltbox n)

def A : ℋ Rail := rail P.i

def h : ℋ ℝ := lensPrice P.i.track

lemma price : Ev (P.h ∈ Icc 0.80 0.98) := Tariff.lens P.i.track

/-- Instantiate the planning context. -/
def C : ℋ (X n → Context) :=
  fun q => ⟨P.h, P.A.c.hi, P.A.mast, P.A.key, (P.D.L q).center P.A.c.center, P.b q⟩

/-! Builder / solver test along the plot; slow cap; waist width;
plot prices at zero; base parameter. -/

def T := P.D.test P.A
def R : ℋ ℝ := P.T.R
def ℓ : ℋ ℝ := P.T.s.ℓ
def pc : ℋ (X n) := P.T.w 0
def p : ℋ (X n) := P.D.p

lemma waist_pos : Ev (0 < P.ℓ) := Tariff.waist_pos _

lemma charge : H.Bd (-0.8) P.ℓ ∧ H.Lo (-0.98) P.ℓ :=
  ⟨Tariff.waist_bd P.price, Tariff.waist_lo P.price⟩

/-- Plot of tunings. We lift various functions of the state to such plots. -/
abbrev Plot (n : ℕ) := ℋ (X n → Context.State)

section
variable (S : Plot n)

def seed : ℋ (X n → Seed) := fun q => (P.C q).seed (S q)
def ann : ℋ (X n → Ann Lens.modes) := fun q => (P.C q).ann (S q)
def tube : ℋ (X n → Tube) := fun q => (P.C q).tube (S q)
def incoming : ℋ (X n → Incoming) := fun q => (P.C q).incoming (S q)
def host : ℋ (X n → X 4 → Mat 4) := fun q => (P.C q).host (S q)
def freq : ℋ (X n → ℝ → ℝ) := fun q => (P.C q).freq (S q)
def approx : ℋ (X n → Fields) := fun q => (P.C q).envelope (S q)
def focus : ℋ (X n → Lens.Focus) := fun q => (P.C q).focus (S q)

/-- Update without localization. -/
def update : Plot n :=
  fun q => (P.C q).update (S q)

def step : Plot n := fun q => (P.C q).step (S q)

def last : Plot n := fun q => (P.C q).last
end

/-! ## Updating and asymptotic fixed points -/

open Lens (Active ax)

omit [Epoch] in
lemma axis_eq (y : ℝ) : ixt y 0 0 = ax y := by
  ext i; fin_cases i <;> rfl

/-- Guide equations in rotated coordinates of the tube, and metric control
before applying the low field correction `p`. Screen columns
of host metric exactly the standard basis. The
bounds here include a special one at shutter edges (`quiet`). -/
structure Poise (S : Plot n) (u : ℋ ℝ) : Prop where
  high : P.T.J P.p (P.host S) (ax u) 0 (fun _ => P.R) 1
  det : K.g.Dom (1 : ℋ ℝ) (P.host S P.p (ax u)).det
  screen : Ev (∀ (i : Fin 4) (j : Fin 2), P.host S P.p (ax u) i (tx j) =
    if i = tx j then 1 else 0)
  speed : P.T.J P.p (P.freq S) u 0 (fun _ => P.R) 1
  speed_lo : ordinary.Dom (1 : ℋ ℝ) (P.freq S P.p u)
  speed_diff : K.g.Dom (P.freq S P.p u - (P.C P.p).a0) shutter
  force : Ev (Lens.accel (P.host S P.p) (P.freq S P.p) u =
    P.freq S P.p u • (P.C P.p).veer u - (S P.p u).1)
  quiet (hw : Ev (Shutter.W shutter u ≤ 1)) (i : Fin 2) :
    K.g.Dom (pd (tx 0) (pd (tx i) (P.host S P.p)) (ax u) 0 0) 1

/-- Valid iteration stage: estimates and geometry that
let us analyze the approximate fields and the tuners update. -/
structure Well (S : Plot n) : Prop where
  turn_factor : K.g.Sym ⊤ (fun q => 2 / (P.C q).a0) P.p P.pc 1 Mask.simple
  harmonic (j : ℕ) :
    K.g.Sym ⊤ (fun q => (P.C q).harmonic j) P.p P.pc 1 Mask.simple
  test : P.T.Shuttered
  geometry : P.T.Geometry P.p (P.tube S)
  fermi : P.T.Fermi P.p (P.tube S)
  ann : P.T.AnnOK P.p (P.ann S)
  incoming : P.T.IncomingOK P.p (P.incoming S)
  poised {u : ℋ ℝ} : P.T.Label u → P.Poise S u
  start : Ev (P.host S P.p (ax entryU) 0 0 = 0)

/-- Tiny error scale, used for fixed point and for geodesic calibration. -/
def speck : ℋ ℝ := H.val ^ (-10 : ℝ)

/-- Fixed point precision. -/
def Fixed (S : Plot n) : Prop :=
  ∀ u : ℋ ℝ, Active u → K.g.Dom (P.update S P.p u - S P.p u) speck

/-! ## Label ranges

`Active` on radius 7.7 times shutter width, `Label` on radius 8. -/

lemma shutter_pos [Cur] : 0 < shutter := Real.rpow_pos_of_pos H.pos _

lemma active_entry : Active entryU := by
  unfold Active entryU origin
  evt []
  rw [abs_mul, abs_of_pos shutter_pos]
  exact mul_le_mul_of_nonneg_right (by norm_num) shutter_pos.le

variable {P}

lemma active_label {u : ℋ ℝ} (hu : Active u) : P.T.Label u :=
  hu.mono fun h => h.trans (mul_le_mul_of_nonneg_right (by norm_num) shutter_pos.le)

lemma entry_label : P.T.Label entryU := active_label active_entry

end Saltbox

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
