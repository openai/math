module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House.BrickFrame
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.OutwardHouseDesk

/-!
# Contracts for the auxiliary regulator and seam launch

All fields below are Cartesian (degree-zero weight convention, as in
`Render.Gravity`). `p` is ticks-per-period. Complex fields use two real
components, with scalar monodromy at one echo of `p` ticks. Seam placement
allows two choices of radius: the central seam or a shifted one (shifted
in either direction).

* `Safe`: one-sided injectivity. Used for the constraints after the
  correction.
* `Shut`: analogous negligible gauge-error criterion, two-sided.
  Used before the correction.
* `Hush`: actuator acting on linear gauge errors costs only displacement.
  Thus compatible with displacement-level accuracy in the forward analysis.
* `Media`: a macro solver at the launch baseline (smooth; true vacuum up
  to negligible error). Has an ordinary algorithm version.
* `Splice`: splitting a through-seam gauge-error slot when all traces are
  negligible.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace Brick

open Ultra Cyl Set MeasureTheory
open Render (VField gravLin rj1 divert)
open scoped ContDiff

def Safe (p : ℕ) (d : VField) (g : Fabric) (B : Box) : Prop :=
  ∀ (z : Circle) (b : Bool) (c : Fin 2 → VField), Twists p z c →
    (∀ i, IsCd 100 (c i)) →
    (∀ i, Function.support (c i) ⊆ zone b 0.130) →
    (∀ i, divert g (B.addCut d g (c i)) = 0) →
    c = 0

theorem Safe.echo {p : ℕ} {d : VField} {g : Fabric} {B : Box}
    (H : Safe p d g B) (b : Bool) (c : VField)
    (hc : Echo p c) (hr : IsCd 100 c) (hs : Function.support c ⊆ zone b 0.130)
    (he : divert g (B.addCut d g c) = 0) : c = 0 := by
  have ht : Twists p 1 (fun _ => c) := by
    have h : recenter p c = c := funext hc
    intro i
    rw [h, cscale_apply]
    fin_cases i <;> simp [cscaleMat, Fin.sum_univ_two]
  exact congrFun (H _ b _ ht (fun _ => hr) (fun _ => hs) (fun _ => he)) 0

def RimNegl (K : Hy ℝ) (b : Bool) (r : ℝ) (c : Hy VField) : Prop :=
  ∀ (k : ℕ) (x : Hy (V 4)), Ev (x ∈ brim b r) → cnorm k c x ≺₀[Budget.poly 0 K] 1

def Shut (K : Hy ℝ) (p : Hy ℕ) (d : Hy VField) (g : Hy Fabric) (B : Hy Box) : Prop :=
  ∀ c : Hy VField, Ev (Echo p c) → CdPoly K c → RimNegl K false 0.125 c →
    CdNegl K (divert g (B.addCut d g c)) →
    CdNegl K c

def displacement (p : ℕ) (b : Bool) (h : Fabric) : ℝ :=
  Real.sqrt (∫ y in {y : V 4 | y 0 ∈ Icc 0 (shift p) ∧ rad (sp y) ≤ 0.130},
    ‖h (putAt b y)‖ ^ 2)

def Hush (p : Hy ℕ) (d : Hy VField) (g : Hy Fabric) (B : Hy Box) : Prop :=
  ∀ (b : Bool) (z : Hy Circle) (h : Hy (Fin 2 → Fabric)) (A : Hy ℝ), Ev (Twists p z h) →
    Ev (∀ i, IsCd 2 (h i)) →
    Ev (∀ i, Function.support (h i) ⊆ zone b 0.130) →
    Ev (∀ i, displacement p b (h i) ≤ A) →
    ∀ (k : ℕ) (i : Fin 2), B.act (lin d g (h i)) ≲g[Budget.level 1, cdGauge k] A

/-- Radius control needed even for the actuator footprints. -/
def Cuff (B : Hy Box) (R : Bool → Hy (V 4 → ℝ)) : Prop :=
  ∀ (b : Bool) (y : Hy (V 4)), Ev (rad (sp y) ∈ Icc (2 * B.δ) 0.115) → 1 ≲[Budget.level 1] R b y

/-! ## Media macro

For a source `f` and a seam gauge seed `u`, produces metric variation
`h`, gauge command `v`, resulting gauge error `c` and stress tape `tape`.
The gauge command and tape are zero along the tube where hitting the exact
(targeted) equation is important; in addition the tape is negligible
everywhere.
-/

structure Brickwork where
  h : Fin 2 → Fabric
  v : Fin 2 → VField
  c : Fin 2 → VField
  tape : Fin 2 → Fabric

instance : Inhabited Brickwork := ⟨⟨0, 0, 0, 0⟩⟩

structure Meets (p : ℕ) (d : VField) (g : Fabric) (B : Box) (b : Bool) (r : ℝ) (z : Circle)
    (f : Fin 2 → Fabric) (u : Fin 2 → VField) (w : Brickwork) : Prop where
  h_twists : Twists p z w.h
  v_twists : Twists p z w.v
  c_twists : Twists p z w.c
  tape_twists : Twists p z w.tape
  h_smooth (i) : IsCd ∞ (w.h i)
  v_smooth (i) : IsCd ∞ (w.v i)
  c_smooth (i) : IsCd ∞ (w.c i)
  tape_smooth (i) : IsCd ∞ (w.tape i)
  relation (i) : gravLin g (w.h i) + B.addCut d g (w.c i) = f i + w.tape i
  gauge (i) : lin d g (w.h i) + w.v i = w.c i
  seam (i) : EqOn (rj1 (w.c i)) (rj1 (u i)) (brim b r)
  v_zero (i) : EqOn (w.v i) 0 (tube p B.δ)
  tape_zero (i) : EqOn (w.tape i) 0 (tube p B.δ)

structure MeetsSlow (K : Hy ℝ) (p : Hy ℕ) (d : Hy VField) (g : Hy Fabric) (B : Hy Box)
    (b : Bool) (r : ℝ) (z : Hy Circle)
    (f : Hy (Fin 2 → Fabric)) (u : Hy (Fin 2 → VField)) (w : Hy Brickwork) : Prop where
  meets : Ev (Meets p d g B b r z f u w)
  h_slow (i : Fin 2) : CdSlow K (w.h i)
  v_slow (i : Fin 2) : CdSlow K (w.v i)
  c_slow (i : Fin 2) : CdSlow K (w.c i)
  tape_negl (i : Fin 2) : CdNegl K (w.tape i)

structure Wants (K : Hy ℝ) (p : Hy ℕ) (r : ℝ) (z : Hy Circle)
    (f : Hy (Fin 2 → Fabric)) (u : Hy (Fin 2 → VField)) : Prop where
  rim : r = 0.125 ∨ r = 0.130
  f_twists : Ev (Twists p z f)
  u_twists : Ev (Twists p z u)
  f_smooth : Ev (∀ i, IsCd ∞ (f i))
  u_smooth : Ev (∀ i, IsCd ∞ (u i))
  f_slow (i : Fin 2) : CdSlow K (f i)
  u_slow (i : Fin 2) : CdSlow K (u i)

def depth (K : ℝ) (w : Brickwork) (n : ℕ) : Prop :=
  ∀ i j, j ≤ n → ∀ m : ℕ, m ≤ n →
  let A := K ^ ((m : ℝ) + 1)⁻¹
  cdGauge j (w.h i) A ∧ cdGauge j (w.v i) A ∧ cdGauge j (w.c i) A ∧
    cdGauge j (w.tape i) (K ^ (-(m : ℝ)))

/--
Macro algorithm. Maximizes finite depth (capped by K) among all responses.
Ordinary-data definition; no reference to nonstandard witnesses.
-/
def mold (K : ℝ) (p : ℕ) (d : VField) (g : Fabric) (B : Box)
    (b : Bool) (r : ℝ) (z : Circle) (f : Fin 2 → Fabric) (u : Fin 2 → VField) : Brickwork :=
  Classical.epsilon fun w => ∀ n : ℕ, n ≤ ⌊K⌋₊ →
    (∃ y, Meets p d g B b r z f u y ∧ depth K y n) →
      Meets p d g B b r z f u w ∧ depth K w n

attribute [irreducible] mold

def Media (K : Hy ℝ) (p : Hy ℕ) (d : Hy VField) (g : Hy Fabric) (B : Hy Box) : Prop :=
  ∀ (b : Bool) (r : ℝ) (z : Hy Circle) (f : Hy (Fin 2 → Fabric)) (u : Hy (Fin 2 → VField)),
    Wants K p r z f u →
    MeetsSlow K p d g B b r z f u (mold K p d g B b r z f u)

/-! ## Helper contracts -/

class Splice : Prop where
  /-- Split across the seam into parts supported on closed sides,
  with only negligible error. -/
  split {K : Hy ℝ} (hK : Huge 1 K)
    (p : Hy ℕ) (z : Hy Circle) (b : Bool) (r : ℝ) (hr : r = 0.125 ∨ r = 0.130)
    (c : Hy (Fin 2 → VField))
    (hc : Ev (Twists p z c)) (hp : ∀ i : Fin 2, CdPoly K (c i))
    (he : ∀ i : Fin 2, RimNegl K b r (c i)) :
    ∃ L R : Hy (Fin 2 → VField),
      Ev (Twists p z L) ∧ Ev (Twists p z R) ∧
      Ev (∀ i, Function.support (L i) ⊆ zone b r) ∧
      Ev (∀ i, Function.support (R i) ⊆ zone (!b) (0.125 ^ 2 / r)) ∧
      (∀ i : Fin 2, CdPoly K (L i)) ∧ (∀ i : Fin 2, CdPoly K (R i)) ∧
      (∀ i : Fin 2, CdNegl K (c i - L i - R i))

/--
Hyper-estimates on the actuator follow from playing. Third one especially
handy with nonstationary phase.
-/
class Sense : Prop where
  /-- Preservation of estimates, gauge-bound form. -/
  price {p : Hy ℕ} {B : Hy Box}
    (hp : Std 1 p) (hB : Std 1 B) (h : Ev (B.Playing p))
    {c : Hy VField} {A : Hy ℝ} {β : Budget} (hβ : Budget.level 1 ≤ β)
    (hc : c ≲g[β, cdGauge 0] A) (k : ℕ) :
    B.act c ≲g[β, cdGauge k] A
  /-- Preservation of estimates, footprint form. -/
  priceFoot {p : Hy ℕ} {B : Hy Box}
    (hp : Std 1 p) (hB : Std 1 B) (h : Ev (B.Playing p))
    {c : Hy VField} {A : Hy ℝ} {β : Budget} (hβ : Budget.level 1 ≤ β)
    (hc : Ev (∀ b, ContinuousOn c (B.footprint b)))
    (ha : ∀ (b : Bool) (x : Hy (V 4)), Ev (x ∈ B.footprint b) → ‖c x‖ ≲[β] A) (k : ℕ) :
    B.act c ≲g[β, cdGauge k] A
  /-- Weak sensing criterion. The tester is an ordinary smooth vector
  test on spacetime of one chamber, level-1 standard. -/
  quiet {K : Hy ℝ} (hK : Huge 1 K)
    {p : Hy ℕ} {B : Hy Box} (hp : Std 1 p) (hB : Std 1 B) (h : Ev (B.Playing p))
    {c : Hy VField} (hc : Ev (∀ b, ContinuousOn c (B.footprint b)))
    (quiet : ∀ (b : Bool) (m : Hy ℤ) (τ : Hy VField), Std 1 τ → Ev (B.Tester p τ) →
      Box.sample p τ c b m ≺₀[Budget.poly 0 K] 1) :
    CdNegl K (B.act c)
  listen {p : Hy ℕ} {B : Hy Box}
    (hp : Std 1 p) (hB : Std 1 B) (h : Ev (B.Playing p))
    {c : Hy VField} {A : Hy ℝ} {β : Budget} {rel : Hy ℝ → Hy ℝ → Prop}
    [GRel rel β] (hβ : Budget.level 1 ≤ β)
    (hc : Ev (∀ b, ContinuousOn c (B.footprint b)))
    (read : ∀ (b : Bool) (m : Hy ℤ) (τ : Hy VField), Std 1 τ → Ev (B.Tester p τ) →
      rel (Box.sample p τ c b m) A) (k : ℕ) :
    GBound rel (cdGauge k) (B.act c) A

theorem Sense.price_little [Sense]
    {p : Hy ℕ} {B : Hy Box}
    (hp : Std 1 p) (hB : Std 1 B) (h : Ev (B.Playing p))
    {c : Hy VField} {A : Hy ℝ} {β : Budget} (hβ : Budget.level 1 ≤ β)
    (hc : c ≺₀g[β, cdGauge 0] A) (k : ℕ) :
    B.act c ≺₀g[β, cdGauge k] A := by
  obtain ⟨_, he, hr⟩ := hc
  exact (Sense.price hp hB h hβ (.of_ball he) k).trans_rel hr

end Brick
end

namespace Desk

open Ultra Render Cyl

variable (D : Desk)

/-- Physical solver input at the exact raw vacuum. -/
def RawSolver : Prop :=
  ∀ (z : Hy Circle) (f : Hy (Fin 2 → Fabric)),
    Ev (Twists D.p z f) → (∀ i : Fin 2, CdSlow D.K (f i)) →
    Ev (∀ i, divert D.exact (f i) = 0) →
    ∃ h : Hy (Fin 2 → Fabric), Ev (Twists D.p z h) ∧
      (∀ i : Fin 2, CdSlow D.K (h i)) ∧
      Ev (∀ i, gravLin D.exact (h i) = f i)

/-- Split auxiliary solver at the exact raw vacuum. -/
def Bucket (B : Hy Box) : Prop :=
  ∀ (z : Hy Circle) (f : Hy (Fin 2 → VField))
    (b : Bool) (r : ℝ), r ∈ Set.Icc 0.120 0.130 →
    Ev (Twists D.p z f) → (∀ i : Fin 2, CdSlow D.K (f i)) →
    Ev (∀ i, Function.support (f i) ⊆ zone b r) →
    ∃ c : Hy (Fin 2 → VField), Ev (Twists D.p z c) ∧
      (∀ i : Fin 2, CdSlow D.K (c i)) ∧
      Ev (∀ i, Function.support (c i) ⊆ zone b r) ∧
      Ev (∀ i, divert D.exact (B.addCut D.d D.exact (c i)) = f i)

end Desk

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.House
