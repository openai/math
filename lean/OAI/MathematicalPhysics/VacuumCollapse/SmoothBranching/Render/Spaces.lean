module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Levels
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Phase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Gauge.Compact

/-!
# Spaces for rendering

The Sobolev scale for the joint solve has two components in the target:
the stress residual at level `s`, its cap-divergence partner at `s-1`.
We use one additional derivative for the metric correction and gauge command.
All Sobolev levels refer to uniformly local norms (`Cyl.loc`). For the launch
field one can use a fixed high regularity, measured by a phase gauge.

Corresponding C-level gauges measure all components at the same number of
derivatives. Both kinds of gauges include auxiliary conditions: cap
support in designated slots, zero launch in vacuum mode, radial angular cutoff
of launch. The departure data include an auxiliary cap-supported stress (as
well as the auxiliary coefficients for gauge fixing).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix

open Cyl
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

abbrev hLoc {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℝ) : Gauge (V n → E) := loc (Micro.sob s)

def capG {E : Type*} [Zero E] (α : ℝ) (p : Gauge (V 4 → E)) : Gauge (V 4 → E) :=
  p.pullOn (Cap α) id

variable (c : Mode)

def launchC (m : ℕ) : Gauge Launch :=
  (Gas.phaseGauge 1 m).pullOn (fun F => c.gas = false → F = 0) id

def seedC (m : ℕ) : Gauge Seed :=
  (cdGauge m).prod (launchC c m)

def dataC (m : ℕ) : Gauge Data :=
  (seedC c m).prod ((capG c.α (cdGauge m)).prod (cdGauge m))

def ctrlC (m : ℕ) : Gauge Ctrl :=
  (seedC c m).prod ((capG c.α (cdGauge m)).prod (cdGauge m))

def forceC (m : ℕ) : Gauge Force :=
  (cdGauge m).prod (capG c.α (cdGauge m))

def ctrlH (l : ℕ) (s : ℝ) : Gauge Ctrl :=
  ((hLoc (s+1)).prod (launchC c l)).prod ((capG c.α (hLoc s)).prod (hLoc (s+1)))

def forceH (s : ℝ) : Gauge Force :=
  (hLoc s).prod (capG c.α (hLoc (s-1)))

variable {c}

/-! ## Two-level gauges -/

section

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Strong at low level, and also strong after shrinking at high level. -/
def mixG (δ : ℝ) (p q : Gauge E) : Gauge E :=
  p.both (q.pull (δ • ·))

/-- Impose an echo symmetry. -/
def loopsG [Dilate E] (p : ℕ) (q : Gauge E) : Gauge E :=
  q.pullOn (Loops p) id

/-- Impose continuous self-similarity. -/
def cssG [Dilate E] (q : Gauge E) : Gauge E :=
  q.pullOn IsCSS id

variable {δ : ℝ} {p q : Gauge E}

theorem mixG_valid (hp : p.Valid) (hq : q.Valid) : (mixG δ p q).Valid :=
  hp.both (hq.pull (fun _ _ => smul_add ..) (fun _ _ => smul_comm ..))

theorem mixG_ball {x : E} {r} :
    mixG δ p q x r ↔ p x r ∧ q (δ • x) r := .rfl

theorem mixG_ball_div (hq : q.Valid) (hd : 0 < δ) {x : E} {r} :
    mixG δ p q x r ↔ p x r ∧ q x (r/δ) := by
  rw [mixG_ball]
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · simpa only [inv_smul_smul₀ hd.ne', abs_inv, abs_of_pos hd, ← div_eq_inv_mul] using
      hq.smul δ⁻¹ h
  · simpa only [abs_of_pos hd, mul_div_cancel₀ _ hd.ne'] using hq.smul δ h

theorem loopsG_valid [Dilate E] {r : ℕ} (hq : q.Valid) : (loopsG r q).Valid :=
  hq.pullOn Loops.zero (fun _ _ hx hy => hx.add hy) (fun a _ hx => hx.smul a)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

theorem cssG_valid [Dilate E] (hq : q.Valid) : (cssG q).Valid :=
  hq.pullOn IsCSS.zero (fun _ _ hx hy => hx.add hy) (fun a _ hx => hx.smul a)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

theorem loopsG_ball [Dilate E] {k : ℕ} {x : E} {r} :
    loopsG k q x r ↔ Loops k x ∧ q x r := .rfl

theorem cssG_ball [Dilate E] {x : E} {r} :
    cssG q x r ↔ IsCSS x ∧ q x r := .rfl

end

/-! ## Field conditions -/

variable {m l : ℕ} {s r : ℝ}

theorem capG_valid {E : Type*} [AddCommGroup E] [Module ℝ E] {α : ℝ} {p : Gauge (V 4 → E)}
    (hp : p.Valid) : (capG α p).Valid :=
  hp.pullOn Cap.zero (fun _ _ hx hy => hx.add hy) (fun a _ hx => hx.smul a)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

theorem capG_ball {E : Type*} [Zero E] {α : ℝ} {p : Gauge (V 4 → E)} {f : V 4 → E} :
    capG α p f r ↔ Cap α f ∧ p f r := .rfl

theorem launchC_valid : (launchC c m).Valid :=
  Gas.phaseGauge_valid.pullOn (fun _ => rfl)
    (fun _ _ hx hy h => by rw [hx h, hy h, add_zero])
    (fun _ _ hx h => by rw [hx h, smul_zero])
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)

theorem launchC_ball {F : Launch} :
    launchC c m F r ↔ (c.gas = false → F = 0) ∧ Gas.phaseGauge 1 m F r := .rfl

theorem seedC_ball {x : Seed} :
    seedC c m x r ↔ cdGauge m x.1 r ∧ launchC c m x.2 r := .rfl

theorem dataC_ball {x : Data} :
    dataC c m x r ↔ seedC c m x.1 r ∧ capG c.α (cdGauge m) x.2.1 r ∧ cdGauge m x.2.2 r :=
  .rfl

theorem ctrlC_ball {x : Ctrl} :
    ctrlC c m x r ↔ seedC c m x.1 r ∧ capG c.α (cdGauge m) x.2.1 r ∧ cdGauge m x.2.2 r :=
  .rfl

theorem forceC_ball {x : Force} :
    forceC c m x r ↔ cdGauge m x.1 r ∧ capG c.α (cdGauge m) x.2 r := .rfl

theorem ctrlH_ball {x : Ctrl} :
    ctrlH c l s x r ↔
      (hLoc (s+1) x.1.1 r ∧ launchC c l x.1.2 r) ∧
      capG c.α (hLoc s) x.2.1 r ∧ hLoc (s+1) x.2.2 r :=
  .rfl

theorem forceH_ball {x : Force} :
    forceH c s x r ↔ hLoc s x.1 r ∧ capG c.α (hLoc (s-1)) x.2 r := .rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render
