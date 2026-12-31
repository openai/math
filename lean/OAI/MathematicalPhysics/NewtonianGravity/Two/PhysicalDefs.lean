module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.HarborDefs

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two

open Filter Triple
open scoped ContDiff Topology

variable {d : ℕ} {P : Type*}

/-- Family of positive-time passages between ports, in physical center units.
Parameters and endpoints continuous. -/
structure PortPath [TopologicalSpace P] (H K : Harbor)
    (m : P → M) (h j : P → ℝ) (x y : P → Port d) (l : Filter P) : Prop where
  cont : ∀ᶠ p in l,
    ContinuousAt m p ∧ ContinuousAt h p ∧ ContinuousAt j p ∧
    ContinuousAt x p ∧ ContinuousAt y p
  safe : ∀ᶠ p in l, H.safe d (m p) (h p) (j p, x p) ∧ K.safe d (m p) (h p) (j p, y p)
  flow : FlowsAlong l m h
    (fun p => H.shore d .past (m p) (h p) (j p, x p))
    (fun p => K.shore d .future (m p) (h p) (j p, y p))

namespace Cross

/-- Genuine smooth crossed passage with center unit `α`. -/
structure Passes (H K : Harbor) (m : M) (h j α : ℝ)
    (F : Cross d) (l : Filter (Port d)) : Prop where
  ne : α ≠ 0
  smooth : ∀ᶠ z in l, ContDiffAt ℝ ∞ F z
  path : PortPath H K (fun _ => m) (fun _ => h) (fun _ => j)
    (fun z => portScale α (F.src z)) (fun z => portScale α (F.dst z)) l

/-- Family version of `Passes`. -/
structure Realizes [NormedAddCommGroup P] [NormedSpace ℝ P] (H K : Harbor)
    (m : P → M) (h j : P → ℝ) (α : ℝ) (F : P → Cross d) (l : Filter (P × Port d)) :
    Prop where
  ne : α ≠ 0
  params : ∀ᶠ z in l,
    ContDiffAt ℝ ∞ m z.1 ∧ ContDiffAt ℝ ∞ h z.1 ∧ ContDiffAt ℝ ∞ j z.1
  smooth : ∀ᶠ z in l, ContDiffAt ℝ ∞ (fun x => F x.1 x.2) z
  path : PortPath H K (fun z => m z.1) (fun z => h z.1) (fun z => j z.1)
    (fun z => portScale α ((F z.1).src z.2))
    (fun z => portScale α ((F z.1).dst z.2)) l

end Cross

/-- Main port and parameters of the problem, except the spin. -/
structure Station where
  m : M
  h : ℝ
  main : Harbor

namespace Station

variable (S : Station)

def par : Pair := S.main.par S.m S.h

structure Good : Prop where
  seam : S.main.IsSeam
  safe : S.main.safe 2 S.m S.h (0, 0)

/-- A genuine passage, in physical units. -/
abbrev Passes (j : ℝ) (F : Cross d) (l : Filter (Port d)) : Prop :=
  Cross.Passes S.main S.main S.m S.h j 1 F l

variable {S}

theorem Good.pos (h : S.Good) : S.m.Pos := (S.main.slice h.safe .past).pos

theorem Good.neg (h : S.Good) : S.h < 0 := h.seam.neg h.safe

theorem Good.par_pos (h : S.Good) : Wind.Pos S.par := h.seam.pos h.safe

end Station

/-- A sequence tending to zero through positive values. -/
structure SmallSpin (σs : ℕ → ℝ) : Prop where
  tendsto : Tendsto σs atTop (𝓝 0)
  pos : ∀ n, 0 < σs n

/-- A setup with a reference spin and a radius in physical center units. -/
structure Setup extends Station where
  σ : ℝ
  r : ℝ

/-- Setup with scaled radius `R`. -/
def Station.setup (S : Station) (σ R : ℝ) : Setup := ⟨S, σ, R * σ⟩

namespace Setup

variable (T : Setup)

/-- Spin in terms of the dimensionless spin parameter `u` (used near 1). -/
def spin (u : ℝ) : ℝ := T.σ * u

structure Good : Prop extends Station.Good T.toStation where
  σ_pos : 0 < T.σ
  r_pos : 0 < T.r
  safe_ball : ∀ᶠ u in 𝓝 1, ∀ x, ‖x‖ ≤ T.r → T.main.safe 2 T.m T.h (T.spin u, x, 0)

/-- A genuine passage depending on spin; physical center units. -/
abbrev Realizes (F : ℝ → Cross d) (l : Filter (ℝ × Port d)) : Prop :=
  Cross.Realizes T.main T.main (fun _ => T.m) (fun _ => T.h) T.spin 1 F l

/-- As `Realizes`, but with scaled centers (unit `σ`). -/
abbrev Scaled (F : ℝ → Cross d) (l : Filter (ℝ × Port d)) : Prop :=
  Cross.Realizes T.main T.main (fun _ => T.m) (fun _ => T.h) T.spin T.σ F l

end Setup

end OAI.MathematicalPhysics.NewtonianGravity.Two
