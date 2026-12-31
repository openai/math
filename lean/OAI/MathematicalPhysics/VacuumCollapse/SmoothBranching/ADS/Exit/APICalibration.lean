module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit.APIBlend

/-!
# Compact calibration with a perturbing field

Contracts for the analytic and algebraic parts
(ADd, ADS exit; also used for probe ingredients).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix

open Filter Set Cartan Ultra
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

/-! ### A sleeve condition and exact jet matching -/

namespace Sleeve
variable (l : Sleeve)

/-- Plot point on scri specified by calibration coordinates. -/
def atScri (c : V 4) : V 4 := plot (l.ret (c 0)) 0 (sp c)

/-- Tractor derivative of the plot ray in the z direction, at scri. -/
def side (f : Rig) (c : V 4) : V 6 :=
  let q := l.atScri c
  let v := tx 0 (sp q)
  fderiv ℝ l.factor q v • X +
    l.factor q • (along (f.A (l.map q)) (fderiv ℝ l.map q v) *ᵥ X)

def Lit (f : Rig) (k : ℕ∞ω) (c : V 4) : Prop :=
  l.Active f k c ∧ ∀ᶠ q in 𝓝 (l.atScri c), l.Still f q

structure Hits (f : Rig) (c : V 4) : Prop where
  pos : (f.cal l).pos c = l.map (l.atScri c)
  lam : (f.cal l).lam c = c 0 * l.factor (l.atScri c)
  ee (i j : Fin 3) :
    pair ((f.cal l).E f c i) ((f.cal l).E f c j) =
    screen (sp c) i j / rad (sp c) ^ 2
  side_self : pair (l.side f c) (l.side f c) = 0
  side_X : pair (l.side f c) X = 0
  side_I : pair (l.side f c) ((f.cal l).I f c) = 1
  side_E (i : Fin 3) : pair (l.side f c) ((f.cal l).E f c i) = 0
  side_J (i j : Fin 3) : pair (l.side f c) ((f.cal l).J f c i j) = 0

end Sleeve

/-! ### Curve estimates -/

def Lace.frame (a : Lace) (f : Rig) (c : V 4) :=
  (a.I f c, a.E f c, a.N f c, a.L f c, a.P f c, a.Q f c)

structure Lace.Traces (a : Lace) (f : Rig) (c : V 4) (ε : ℝ) : Prop where
  dξ : D (a.A f) a.ξ c 0 = a.vel c
  orthogonal : pair X (a.vel c) = 0
  null : pair (a.vel c) (a.vel c) = 0
  ξ : Match ε (a.ξ c) (a.I f c + (c 0) • a.vel c)

structure CurveGood (m : Model) (k : ℕ∞ω) (ρ : ℝ) (z : Depth) (f : Hy Rig)
    (c : Hy (V 4)) : Prop where
  lives : Ev (f.Lives m.sl c)
  mem : Ev ((f.cal m.sl).pos c ∈ interior (m.Room ρ))
  near : ‖(f.cal m.sl).state c - m.line.state c‖ ≺ 1
  near_d : ‖pd 0 (f.cal m.sl).state c - pd 0 m.line.state c‖ ≺ 1
  I_ne : 1 ≲ ‖(f.cal m.sl).I f c‖
  traces : ∃ ε : Hy ℝ, ε ≺[z.large] 1 ∧ Ev ((f.cal m.sl).Traces f c ε)
  cost : z.Affords k (f.cal m.sl).state c
  cost_frame (j : ℕ∞ω) (low : j + 2 ≤ k) : z.Affords j ((f.cal m.sl).frame f) c
  firm (more : Firm m k ρ f) : CloseJet k (f.cal m.sl).state m.line.state c
  firm_frame (more : Firm m k ρ f) (j : ℕ∞ω) (low : j + 2 ≤ k) :
    CloseJet j ((f.cal m.sl).frame f) (m.line.frame m.f) c

def CalVaries (l : Sleeve) {ι : Type*} (t : Filter ι) (F : ι → Rig) (f : Rig) (c : V 4) : Prop :=
  TendsCAt ∞ t (fun i => ((F i).cal l).state) (f.cal l).state c ∧
  TendsCAt ∞ t (fun i => ((F i).cal l).frame (F i)) ((f.cal l).frame f) c

class CurveAPI : Prop where
  /-- Sleeve kickoff, and more generally along active plot segments.
  This part uses only the local exact conditions, not a model. -/
  hits {l : Sleeve} {f k c} : l.Lit f k c → 32 ≤ k → ∀ᶠ c' in 𝓝 c, l.Hits f c'
  lit_open {l : Sleeve} {f k c} : l.Lit f k c → ∀ᶠ c' in 𝓝 c, l.Lit f k c'
  lit {m k ρ z} {f : Hy Rig} : Blend m k ρ z f →
    Ev (∀ c : V 4, sp c ≠ 0 → 0 < c 0 → |m.sl.ret (c 0) - m.sl.early| < ρ →
      m.sl.Lit f k c)
  curve {m k ρ z} {f : Hy Rig} {δ} {c : Hy (V 4)} :
    Blend m k ρ z f → m.Pad k ρ δ → m.Arc δ c →
    CurveGood m k ρ z f c
  varies {m ρ z} {f : Hy Rig} {δ} {c : Hy (V 4)} :
    Blend m ∞ ρ z f → m.Pad ∞ ρ δ → m.Arc δ c →
    Ev (∀ {ι : Type} {t : Filter ι} {F : ι → Rig},
      Varies m ρ t F f → CalVaries m.sl t F f c)

/-! ### Frame algebra -/

class ScriAPI : Prop where
  frame {m k ρ z} {f : Hy Rig} {δ} {c : Hy (V 4)} :
    Blend m k ρ z f → m.Pad k ρ δ → m.Arc δ c →
    ∃ ε : Hy ℝ, ε ≺[z.large] 1 ∧ Ev ((f.cal m.sl).Laws f c ε)
  tip {m k ρ z} {f : Hy Rig} (x : Hy (V 3)) : Blend m k ρ z f → m.quiet = true →
    ‖x‖ ≲ 1 → 1 ≲ ‖x‖ →
    ∃ ε : Hy ℝ, ε ≺[z.large] 1 ∧ Ev ((f.cal m.sl).AtTip f x ε)
  side {m k ρ z} {f : Hy Rig} {δ} {c : Hy (V 4)} :
    Blend m k ρ z f → m.Pad k ρ δ → m.Arc δ c →
    Ev (0 < c 0 ∧ |m.sl.ret (c 0) - m.sl.early| < δ/2) →
    ‖(f.cal m.sl).T f c - m.sl.side f c‖ ≺[z.large] 1

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Exit
