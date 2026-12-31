module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ThirdRibbonTubeBuilder
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymComp

/-!
# Charts of a drawing

Master times are centered at the catalog case unless explicitly marked.
Deep-coordinate timestamps are centered too.

`Drawn` certifies patches and axis rays of a tube. Under eligibility,
these always hold for retarded builds. See `Workshop`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep

set_option autoImplicit false

@[expose] public section
noncomputable section

open Ribbon Wedge
open Function Topology

variable [Epoch]

namespace Rail
variable (A : Rail)

/-- Pass to centered comoving coordinates. -/
def unmap (L : Loom) :=
  uncom Cyl.focus rates 0 ∘ (L.center A.c.center).back

def deep (L : Loom) (b : Tube) :=
  A.unmap L ∘ b.emb

def deepBack (L : Loom) (b : Tube) :=
  b.back ∘ A.map L

/-- Phase along a ruling. -/
def orbit (L : Loom) (σ : Seed) (u t : ℝ) :=
  (A.launch L).state (σ.slide A.c.s u t) (σ.label u)

end Rail

/-- In the closed parameter box (through the full terminal time). -/
def On (A : ℋ Rail) (x : ℋ (X 4)) :=
  Ev (x ∈ A.c.s.Box A.c.hi)

namespace Reed

variable {n : ℕ} (D : Reed n) (A : ℋ Rail)

/-- Estimates demanded of the coordinate change.

* High: cap `R`, with a one-derivative rebate; also on the plot.
* Low: much slower cap coming from the shutter scale.
* Nondegeneracy. -/
structure Stamp
    (f : ℋ (X n → X 4 → X 4)) (x : ℋ (X 4)) (t : ℋ ℝ) : Prop where
  high : K.g.Drift ⊤ (uncurry f) (D.p, x)
    (Sum.elim ((D.test A).w t) (fun _ => D.R)) D.R⁻¹ Mask.simple.left
  low : K.g.Sym 100 (f D.p) x (fun _ => A.c.s.r⁻¹ ^ 6) 1
  det : K.Mag 0 (jac (f D.p) x).det

/-- Patch estimates. Local inverse valid through a small buffer around the output;
controls for the inverse expressed in the same form, at parameter costs determined
by input timestamp. -/
structure Patch
    (f g : ℋ (X n → X 4 → X 4)) (x : ℋ (X 4)) : Prop where
  fw : D.Stamp A f x (x 3)
  left : Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x), g z.1 (f z.1 z.2) = z.2)
  right (y : ℋ (X 4)) (hy : Ev (dist y (f D.p x) ≤ A.c.s.width ^ 2)) :
    D.Stamp A g y (x 3) ∧
    Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, y), f z.1 (g z.1 z.2) = z.2) ∧
    K.g.Dom (g D.p y - x) ‖y - f D.p x‖

def Fits (f : ℋ (X n → X 4 → X 4)) (x : ℋ (X 4)) (t : ℋ ℝ) (c d : ℋ (X 4)) :=
  K.g.Fits ⊤ (uncurry f) (D.p, x) (Sum.elim ((D.test A).w t) c) d Mask.simple.left

variable (σ : ℋ (X n → Seed)) (b : ℋ (X n → Tube))

def fwd : ℋ (X n → X 4 → X 4) :=
  fun q => A.deep (D.L q) (b q)

def bwd : ℋ (X n → X 4 → X 4) :=
  fun q => A.deepBack (D.L q) (b q)

/-- In deep parts, phase of the corresponding ruling in comoving coordinates. -/
def moving : ℋ (X n → X 4 → Ray.Phase 3) :=
  fun q x => (A.launch (D.L q)).Z (x 3) ((σ q).label (x 0))

def correction : ℋ (X n → X 4 → Ray.Phase 3) :=
  fun q x => D.moving A σ q x - (σ q).label (x 0)

/-- Gain for moving-front coefficients in deep coordinates. -/
structure Gain {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x : ℋ (X 4)) (f : ℋ (X n → X 4 → F)) (size : ℋ ℝ) : Prop where
  high : (D.test A).J D.p f x (x 3) (fun _ => D.R) size
  slope : ordinary.Sym 1 (f D.p) x (fun _ => 1) size
  low : K.g.Sym 100 (f D.p) x (fun _ => A.c.s.r⁻¹ ^ 6) size

/-- Deep chart, including preservation of the slow derivative scales both ways.
The chart formula uses front coefficients with special gains. -/
structure Tail (x : ℋ (X 4)) : Prop where
  patch : D.Patch A (D.fwd A b) (D.bwd A b) x
  fits :
    let c : ℋ (X 4) := A.c.s.slow D.R x
    let d : ℋ (X 4) := twoCap rates (A.c.s.d (x 3)) D.R A.c.s.ℓ
    D.Fits A (D.fwd A b) x (x 3) c d ∧
    D.Fits A (D.bwd A b) (D.fwd A b D.p x) (x 3) d c
  map : Ev (∀ᶠ z : X n × X 4 in 𝓝 (D.p, x),
    let y := X.cons (z.2 3) (plane (D.moving A σ z.1 z.2) (xx z.2))
    D.fwd A b z.1 z.2 = y ∧
    (b z.1).emb z.2 = A.map (D.L z.1) y ∧
    (z.2 3 = A.c.s.lo → D.moving A σ z.1 z.2 = (σ z.1).label (z.2 0)))
  correction : D.Gain A x (D.correction A σ) (A.c.s.d (x 3) ^ (0.1 * A.c.s.α 0))
  transverse : D.Gain A x (fun q y => X.tail (D.correction A σ q y).1) (A.c.s.d (x 3) ^ (0.7 : ℝ))
  negative : Ev ((D.moving A σ D.p x).2 0 < 0)
  z_mag : ordinary.Dom (1 : ℋ ℝ) ((D.moving A σ D.p x).2 0)

/-- A chart point within sanctioned queries. -/
structure Placed (x : ℋ (X 4)) : Prop where
  master (h : ¬Frost A (x 3)) :
    Fleck ((b D.p).emb x + A.c.offset) (A.line (x 3))
  deep (h : Frost A (x 3)) :
    Fleck (D.fwd A b D.p x) (X.cons (x 3) A.key.1)
  time : ordinary.Dom ((b D.p).emb x 0 - x 3) 1
  cost (i : Fin n) :
    let a : ℋ ℝ := D.pc ((b D.p).emb x 0 + A.c.center) i
    let e : ℋ ℝ := (D.test A).w (x 3) i
    K.g.Dom a e ∧ K.g.Dom e a

/-- Minus the label covector equals the propagated momentum on axis. -/
structure Axis (u t : ℋ ℝ) : Prop where
  coords : Ev (∀ᶠ z : X n × ℝ × ℝ in 𝓝 (D.p, u, t),
    let x := ixt z.2.1 0 z.2.2
    let w := A.orbit (D.L z.1) (σ z.1) z.2.1 z.2.2
    let s := (σ z.1).slide A.c.s z.2.1 z.2.2
    (A.launch (D.L z.1)).Runs s ((σ z.1).label z.2.1) ∧
    (b z.1).emb x = w.1 ∧ jac (b z.1).back w.1 0 = -w.2)
  time : ordinary.Drift 1 (uncurry ((σ D.p).slide A.c.s)) (u, t) (fun _ => 1) 1
  tick :
    let v : ℋ ℝ := deriv ((σ D.p).slide A.c.s u) t
    Ev (0 < v) ∧ ordinary.Dom (1 : ℋ ℝ) v

  near : Fleck ((σ D.p).slide A.c.s u t) t

/-- Placement, warm master patches, deep comoving patches, exact ruling
properties and first-order controls. -/
structure Drawn : Prop where
  base : Ev (∀ q, (b q).base = ((D.L q).center A.c.center).ambient)
  here {x : ℋ (X 4)} : On A x → D.Placed A b x
  patch {x : ℋ (X 4)} : On A x → ¬Frost A (x 3) →
    D.Patch A (fun q => (b q).emb) (fun q => (b q).back) x
  tail {x : ℋ (X 4)} : On A x → Ev (x 3 ≤ A.mast) → D.Tail A σ b x
  axis {u t : ℋ ℝ} : On A (ixt u 0 t) → D.Axis A σ b u t
  slope {x : ℋ (X 4)} : On A x → ordinary.Drift 1 (b D.p).emb x (fun _ => 1) 1
  clock {x : ℋ (X 4)} : On A x →
    let r : ℋ ℝ := mix .inner ((b D.p).emb x) ⬝ᵥ pd 3 (b D.p).emb x
    Ev (0 < r) ∧ ordinary.Dom (1 : ℋ ℝ) r

end Reed

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep
