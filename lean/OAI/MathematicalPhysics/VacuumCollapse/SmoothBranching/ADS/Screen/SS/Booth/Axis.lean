module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.ExteriorEllSS
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Rank
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI

/-!
# Schwarzschild inversion over the price field

Intermediate interface for the stationary screen solve (ADS).
Like the real Schwarzschild problem this is a square system, using
tracefree kinematics to eliminate the conformal knob and constant combinations
of work outputs to isolate the linearized mean curvature. Everything here
is in the price field. The estimates are sharp in price; in particular there
is no Hölder fraction charged to the data.

Also an interior estimate: where the pilot already has wide analyticity,
wider analyticity for the right hand side implies it for the unknown.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open ZoomCalc AxK Ext Ext.Ell
open scoped Matrix Matrix.Norms.Elementwise ContDiff
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

section
variable [Zoom] [AxK.Theory] {w : ℝ} {x : KV 4}

theorem parity_mem (h : x ∈ extAF w) : parity x ∈ extAF w := by
  simpa only [extAF, Set.mem_ofPred_eq, srad_parity] using h

theorem shift_mem (h : x ∈ extAF w) (t) : shiftT t x ∈ extAF w := by
  simpa only [extAF, Set.mem_ofPred_eq, srad_shiftT] using h

end

section
variable [Zoom]

/-! ## Vector and tensor cases -/

abbrev Z (k : Rank) := k.Ten K

scoped instance (k : Rank) : AddCommGroup (Z k) :=
  Rank.rec (motive := fun k => AddCommGroup (Z k)) inferInstance inferInstance k

scoped instance (k : Rank) : Module K (Z k) :=
  Rank.rec (motive := fun k => Module K (Z k)) inferInstance inferInstance k

scoped instance (k : Rank) : Prices (Z k) :=
  Rank.rec (motive := fun k => Prices (Z k)) inferInstance inferInstance k

scoped instance (k : Rank) : Arcs (Z k) :=
  Rank.rec (motive := fun k => Arcs (Z k)) inferInstance inferInstance k

scoped instance (k : Rank) : Cart (Z k) :=
  Rank.rec (motive := fun k => Cart (Z k)) inferInstance inferInstance k

scoped instance (k : Rank) : Reps (Z k) k.R :=
  Rank.rec (motive := fun k => Reps (Z k) k.R) inferInstance inferInstance k

scoped instance (k : Rank) : RepsCart (Z k) k.R :=
  Rank.rec (motive := fun k => RepsCart (Z k) k.R) inferInstance inferInstance k

abbrev Bundle (k : Rank) := KV 4 → Z k

def Good (w : ℝ) : (k : Rank) → Bundle k → Prop
  | .v => VecOK w
  | .m => TenOK w

theorem Good.reg {w k} {u : Bundle k} (h : Good w k u) : RegAF w u := by
  cases k
  · exact VecOK.toRegAF h
  · exact TenOK.toRegAF h

def op (p : Pilot) : (k : Rank) → Bundle k → Bundle k
  | .v => rough p
  | .m => App p

/-- Normalize the principal part by undoing trace reversal. -/
def flip (p : Pilot) : (k : Rank) → Bundle k → Bundle k
  | .v => id
  | .m => fun f => (-2 : K) • reverse p f

def bulk (p : Pilot) (k : Rank) : Bundle k → Bundle k :=
  flip p k ∘ op p k

/-! ## Trace apparatus -/

def gam (n : KS2) : KMat 4 4 :=
  Kin.tang n - (4/3:K) • Matrix.vecMulVec dt dt

def tr (n : KS2) (h : KMat 4 4) : K :=
  EE.pair (Kin.tang n - (4:K) • Matrix.vecMulVec dt dt) h

def tf (n : KS2) (h : KMat 4 4) : KMat 4 4 :=
  Kin.cut n h - (tr n h / 3) • gam n

abbrev Pad := K × K × KV 4

abbrev Port (k : Rank) :=
  (KS2 → Z k) × (KS2 → K) × (KS2 → KV 4) × Pad

def padKnob (a : Pad) : Knob := (0, a.1, a.2.1)

def press (r : KS2 → KMat 4 4) (w : Knob) (y : KS2 → KV 4) (z : KV 4) : Port .m :=
  (fun n => tf n (r n), fun n => w.1 n / (-36), y,
    (w.2.1 - (∫ᶻ n, w.1 n ∂kArea2))/(-108), w.2.2/(-108), z)

def gauge (h : Ten) (a : Pad) (n : KS2) :=
  B schwarzPilot h (ring 3 n) - post a.2.2 n

def output : (k : Rank) → Bundle k → Pad → Port k
  | .v, u, a => (fun n => u (ring 3 n), 0, 0, a)
  | .m, h, a =>
    press (Kin.clin schwarzPilot h (padKnob a) 0) (Kin.reply schwarzPilot h (padKnob a) 0)
      (gauge h a) (dial h)

def Fair : (k : Rank) → Port k → Prop
  | .v, (f, r, y, _) =>
    (∀ n, f (-n) = parity (f n)) ∧ r = 0 ∧ y = 0
  | .m, (f, r, y, _) =>
    (∀ n, f (-n) = parityM * f n * parityM) ∧
    (∀ n, (f n).IsSymm ∧ tf n (f n) = f n) ∧
    (∀ n, r (-n) = r n) ∧ (∀ n, y (-n) = parity (y n))

/-! ## Schwarzschild solve -/

variable {k : Rank}

structure Valid (w q : ℝ) (f : Bundle k) (d : Port k) : Prop where
  good : Good w k f
  fair : Fair k d
  low : RegularZ w d.1 Set.univ
  high : RegularZ w d.2.1 Set.univ
  gauge : RegularZ w d.2.2.1 Set.univ
  bound : BoundAF w 0 2.8 q f
  bound_low : BoundS 2 q d.1
  bound_high : BoundS 1 q d.2.1
  bound_gauge : BoundS 1 q d.2.2.1
  price : Price q d.2.2.2

structure Gate (w : ℝ) (f : Bundle k) (d : Port k) (u : Bundle k) (a : Pad) : Prop where
  good : Good w k u
  decay : ∃ q, BoundAF w 0 0.8 q u
  eq : Set.EqOn (bulk schwarzPilot k u) f (extAF w)
  output : Booth.output k u a = d

def Flux (H : Fin 4 → Bundle .v) : KMat 4 4 :=
  Matrix.of fun i j => dial ((2 : K) • DeT.symD schwarzPilot.g (H j)) i

structure Card (w : ℝ) (H : Fin 4 → Bundle .v) : Prop where
  ok (i) : VecOK w (H i)
  decay (i) : BoundAF w 2 0.8 0 (H i)
  rough (i) : Set.EqOn (SS.rough schwarzPilot (H i)) 0 (extAF w)
  trace (i n) : H i (ring 3 n) = post (Pi.single i 1) n
  flux : Price 0 (Flux H)
  det : ExactPrice 0 (Flux H).det

end

/-- Schwarzschild stationary inverse over the price field. -/
class AxisTheory : Prop where
  estimate [Zoom] {w q : ℝ} {k : Rank} {f : Bundle k} {d : Port k} {u : Bundle k} {a : Pad} :
    0 ≤ w → Valid w q f d → Gate w f d u a →
    BoundAF w 2 0.8 q u ∧ Price q a
  solve [Zoom] {w q : ℝ} {k : Rank} {f : Bundle k} {d : Port k} :
    0 ≤ w → Valid w q f d → ∃ u a, Gate w f d u a
  lifts [Zoom] {w q : ℝ} {k : Rank} {I R : Type} [Reps I R] {s : Set I}
      {f : I → Bundle k} {d : I → Port k} {u : I → Bundle k} {a : I → Pad} :
    0 ≤ w → (∀ i ∈ s, Valid w q (f i) (d i)) →
    (∀ i ∈ s, ∀ v b, Gate w (f i) (d i) v b → Set.EqOn (u i) v (extAF w) ∧ a i = b) →
    LiftsOn (Function.uncurry f) (s ×ˢ extAF w) →
    LiftsOn (fun x => (d x.1).1 x.2) (s ×ˢ Set.univ) →
    LiftsOn (fun x => (d x.1).2.1 x.2) (s ×ˢ Set.univ) →
    LiftsOn (fun x => (d x.1).2.2.1 x.2) (s ×ˢ Set.univ) →
    LiftsOn (fun i => (d i).2.2.2) s →
    LiftsOn (Function.uncurry u) (s ×ˢ extAF w) ∧ LiftsOn a s
  card [Zoom] {w : ℝ} : 0 ≤ w → ∃ H, Card w H
  local_wide [Zoom] {p : Pilot} {w b q : ℝ} {k : Rank} {u f : Bundle k} {x} :
    Okay p w → Good w k u → BoundAF w 0 0.8 q u →
    7 ≤ srad x → 0 ≤ b →
    Set.EqOn (op p k u) f (extAF w) → Hol f (discAF b x) → Hol u (discAF b x)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.SS.Booth
