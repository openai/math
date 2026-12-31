module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Develop
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonJac
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Ch.Film

/-!
# Local stationary phase answer

In the mixed test (Fourier in the source label), a putative contributing
walk must be much closer than the K^(−0.4) stationary radius, allowing
localization in all stationary variables. We give that conclusion here,
together with a symbol for the localized integral.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass

set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Param Bichar Code Cal Stab Geo Ch
open scoped Matrix Real Matrix.Norms.Elementwise
  FastInstances FastInstances.Normed FastInstances.Elementwise ContDiff

sb_fix_matrix

local notation "yc" => Budget.level YY

namespace Scan

variable (S : Scan) {n : ℕ}

def negative (n : ℕ) : Negative n :=
  ⟨S.F.S, S.src, S.dst, fun i => S.G.time (S.G.lo + i)⟩

def slots (z : W) := S.grid (z (.src 0)) (z (.dst 0))

/-- One short kernel with frequency variable exposed and rescaled.
Position arguments ordered as in the kernel (output, input). -/
def rawSlot (m : Masks) (z : W) (i : ℕ) (x y k : V 3) : Proc :=
  let j := S.G.lo + i
  let G := S.slots z
  (S.K ^ 3) • (S.F.χ x * S.F.χ y / (2 * π)^3) •
    S.F.wave ((S.M * m) j) (G.pulse S.imp j)
      (G.time j) (G.time (j+1)) x y (S.K • k)

def radius := S.K ^ (-0.4 : ℝ)

/-- The literal integral, localized at the supplied center. -/
def flatShot (m : Masks) (z : W) (c : Y n) : Proc :=
  ∫ y : Y n,
    let X := (S.negative n).x z y
    locator (S.radius⁻¹ • (y - c)) •
    Micro.cis (S.K * z .q * y .u) •
    S.src.xjac (z (.src 0)) (tx (y .u) (sp (pose z).1)) •
    strand 0 (n+1) (fun i => S.rawSlot m z i (X (i+1)) (X i) (y.k i))

end Scan

/-- Exterior smooth multiplier on the spool arguments. -/
structure Shutter (a : Hy ℝ) (L : Hy (W → ℝ)) : Prop where
  std : Std YY L
  smooth : Ev (ContDiff ℝ ∞ L)
  supp : ∃ r : Hy ℝ, Std YY r ∧ Ev (0 < r ∧
    ∀ z, L z ≠ 0 → ‖pose z‖ ≤ a/2 ∧ z .q ∈ Set.Icc r⁻¹ r)

/-- Trim and shutter chosen to retain the marked data. -/
structure KeepCenter (S : Hy Scan) (R : Hy ℝ) (m : Hy Masks) (L : Hy (W → ℝ)) : Prop where
  plateau (z : Hy W) : ‖z - mark‖ ≺[yc] 1 → Ev (L z = 1)
  middle : Ev (∀ i, i ≠ S.G.lo → i ≠ S.G.hi-1 → m i = 1)
  opens : ∃ ε : Hy ℝ, ∀ {s t : Hy ℝ}, s ≺[yc] 1 → t ≺[yc] 1 →
    Opens S ε R ⟨m, 0⟩ s t

section
variable [Scale]

/-- A possible path in the mixed test. -/
structure ImageWalk (P : Hy PassPlan) (S : Hy Scan) (n : Hy ℕ) (a : Hy ℝ)
    (z : Hy W) (g : Hy Met) (u : Hy ℝ) (w : Hy Walk) : Prop where
  small : Ev (|u| ≤ a)
  pass : ∃ M : Hy Masks, Ev (PointPass g S.F M S.imp (S.slots z)
    ((S.negative n).right z) ((S.negative n).left z u) w)
  freq : ‖(w.first (S.slots z)).2‖ ≐[yc] S.K
  first : Ev (sightGap S.src (w.first (S.slots z)) ≤ a)
  last : Ev (sightGap S.dst (w.last g (S.slots z)) ≤ a)
  derivative : (S.K * z .q -
      deriv ((S.negative n).left z) u ⬝ᵥ (w.first (S.slots z)).2) /
      ‖(w.first (S.slots z)).2‖ ≲[sub] hh ^ (0.45 * P.e)

structure WalkHit (P : Hy PassPlan) (S : Hy Scan) {n : Hy ℕ}
    (z : Hy W) (c : Family (Y n)) (g : Hy Met) (u : Hy ℝ) (w : Hy Walk) : Prop where
  label : u - c .u ≲[sub] hh ^ (0.45 * P.e)
  freq (i : Hy ℕ) : Ev (i ≤ n) →
    ‖S.K⁻¹ • (w (S.G.lo + i)).2 - c.k i‖ ≲[sub] hh ^ (0.45 * P.e)
  pos (i : Hy ℕ) : Ev (i ≤ n) →
    ‖(w.arrival g (S.slots z) (S.G.lo + i)).1 -
      (S.negative n).x z c (i+1)‖ ≲[sub] hh ^ (0.45 * P.e)

structure Resolved (P : Hy PassPlan) (S : Hy Scan) {n : Hy ℕ}
    (a : Hy ℝ) (z : Hy W) (c : Family (Y n)) : Prop where
  label : c .u - z .v ≺[yc] 1
  freq (i : Hy ℕ) : Ev (i ≤ n) → ‖c.k i‖ ≐[sub] 1
  hit {g : Hy Met} {u : Hy ℝ} {w : Hy Walk} :
    ImageWalk P S n a z g u w → WalkHit P S z c g u w

structure NegativePrint (S : Hy Scan) {n : Hy ℕ} (C : Family (W → Y n))
    (m : Hy Masks) (L : Hy (W → ℝ)) (B : Hy Spool) : Prop where
  spool : SpoolOK B
  supp : Ev (∀ z, L z = 0 → B z = 0)
  shot (z : Hy W) :
    ‖S.D • Micro.cis (S.K * z .q * (z .v + S.δ)) • B z -
      L z • S.flatShot m z (C z)‖ ≺[powb] 1

end

variable [Device] [Cal.Program] [Built] [Bench] [Scope] [Stock]
  [Clock] [Annual] [Gait] [Graphite] [Rain] [Ruler] [Ink]

structure Stroke [Scale] (P : Hy PassPlan) (S : Hy Scan) {n : Hy ℕ}
    (a R : Hy ℝ) (C : Family (W → Y n)) : Prop where
  resolves {z : Hy W} :
    Ev (‖pose z‖ ≤ a) → Ev (0 < z .q) → z .q ≐[yc] 1 →
      Resolved P S a z (C z)
  print {m : Hy Masks} : AllowsAt 0 S.C m S.G → ∀ {L : Hy (W → ℝ)}, Shutter a L →
    ∃ B : Hy Spool, NegativePrint S C m L B ∧
      ∀ {p : Hy MarkPlan}, Marked P S p → KeepCenter S R m L →
        TrueColor (p.target P) ⟨m, B⟩

variable [Drum] [Master]

structure Window [Scale] (S : Hy Scan) : Prop where
  engine : Engine S.C g₀ S.F
  front : Ev (S.F.S = Ch.front (lc 0))
  two : Ev (S.G.lo + 2 ≤ S.G.hi)
  price : S.D ≐[powb] 1
  src : Ev (rad (sp S.src.center) ≤ 0.129)
  dst : Ev (rad (sp S.dst.center) ≤ 0.129)

class PhotoAPI : Prop where
  window [Scale] {P : Hy PassPlan} {S : Hy Scan} :
    Exposed P S → Window S
  stroke [Scale] {P : Hy PassPlan} {S : Hy Scan} :
    Exposed P S → ∀ {n : Hy ℕ}, Ev (S.G.hi = S.G.lo + n + 1) →
      ∃ (a R : Hy ℝ) (C : Family (W → Y n)),
        Std YY a ∧ Ev (0 < a) ∧ Std YY R ∧ Ev (0 < R) ∧
          Stroke P S a R C

namespace Exposed
export PhotoAPI (window stroke)
end Exposed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass
