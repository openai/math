module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Coords
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Frame
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym

/-!
# Pointwise comoving estimates: setup

See ESlow.2 and [V] F1, H. We always work with strong alignment.
Here `skew=0` says the low angular jets on an aligned slice agree with
the target; this only concerns the metric on this slice.

For scaled estimates, we assume a regular part and a small defect.
The regular hypotheses (`Regular`, `Main`) are on the segment from axis
to test event; the defect bounds (`Fine`, `Precision`) are solely at that
event. These are pointwise tests in Cur, with optional parameters.
Compactness of the zeroth-order metric is imposed throughout. All
aligned centers are `Cyl.focus`.

Typical use for a metric `g` and regular part `g₀`:
* `T` carries measurement data (e.g., two costs encoded by `T.cap`).
* `T.Main g₀` and `T.Precision 1 g g₀` used for Hamiltonian
  vector field bounds.
* `T.Main g₀` and `T.Precision 0 g g₀` used for wave principal
  coefficient bounds.

See `ShellData` for the packaged hypotheses (`Input`, etc.).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge

set_option autoImplicit false

@[expose] public section

noncomputable section

open Cyl Set Topology Filter

/-- Contact Hamiltonian, ratio momentum. -/
def contact (m : Mat 4) (p : X 2) : ℝ := -Ray.ham m 0 (-X.cons 1 p)

/-- Alignment defect on a slice (metric in aligned coordinates). -/
def skew (c : Source.Config) (b : Rates) (g : X 3 → Mat 4) : Source.Pose c :=
  Source.read c (fun u => contact (g u.1) u.2) - (Source.target c b).1

/-- Single-event test on a comoving shell. -/
structure Shell (n : ℕ) where
  G : Gauge
  k : ℕ∞
  c : Source.Config
  b : Rates
  τc : ℋ ℝ
  /-- Parameter. -/
  p : ℋ (X n)
  /-- Event in comoving coordinates. -/
  x : ℋ (X 4)
  /-- Parameter cap. -/
  pc : ℋ (X n)
  /-- Regular spacetime cap, isotropic. -/
  R : ℋ ℝ
  /-- Spacetime cap in comoving. -/
  cap : ℋ (X 4)
  /-- Mask on parameter orders to be controlled. -/
  M : Mask (Fin n) := ⊤

namespace Shell

variable {n : ℕ} (T : Shell n)

/-- Comoving → aligned. -/
def map : ℋ (X 4 → X 4) := com focus T.b T.τc

/-- Aligned axis point. -/
def root : ℋ (X 4) := X.cons (T.x 0) focus

/-- Aligned evaluation point. -/
def y : ℋ (X 4) := T.map T.x

def d : ℋ ℝ := depth T.b T.τc (T.x 0)

/-- Comoving cap including parameters. -/
def costs : ℋ (Fin n ⊕ Fin 4 → ℝ) := Sum.elim T.pc T.cap

/-- Admissible measurements. -/
structure Ok : Prop where
  rates : Source.Good T.c T.b
  depth : T.G.Dom T.d 1
  position : T.G.Dom (X.tail T.x) 1
  reg : T.G.Dom (1 : ℋ ℝ) T.R
  bound (i : Fin 4) : T.G.Dom T.R (T.cap i)

/-- Points on the segment (at fixed time). -/
def On (r : ℋ (X 4)) : Prop :=
  Ev (r ∈ segment ℝ T.root T.y)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Regular reserve through `l` spatial derivatives.
All costs `T.R` (except parameter costs); initial spatial derivatives are free. -/
structure Regular (l : ℕ) (f : ℋ (X n → X 4 → E)) (s : ℋ ℝ) : Prop where
  uc (r : ℋ (X 4)) (hr : T.On r) :
    UCAt (T.k + l) (Function.uncurry f) (T.p, r)
  bound (r : ℋ (X 4)) (hr : T.On r) (w : List (Fin 3)) (hw : w.length ≤ l) :
    T.G.Sym T.k (fun z : X n × X 4 => pds (w.map Fin.succ) (f z.1) z.2)
      (T.p, r) (Sum.elim T.pc (fun _ => T.R)) s T.M.left

/-- Fine reserve at just the event. Comoving costs; initial aligned spatial
derivatives are free. -/
structure Fine (l : ℕ) (f : ℋ (X n → X 4 → E)) (s : ℋ ℝ) : Prop where
  uc : UCAt (T.k + l) (Function.uncurry f) (T.p, T.y)
  bound (w : List (Fin 3)) (hw : w.length ≤ l) :
    T.G.Sym T.k (fun z : X n × X 4 => pds (w.map Fin.succ) (f z.1) (T.map z.2))
      (T.p, T.x) T.costs s T.M.left

/-- Compact temporal metric at point. Also temporal in neighborhood. -/
structure Tame (g : ℋ (X n → GField)) (r : ℋ (X 4)) : Prop where
  temporal : Ev (∀ᶠ z : X n × X 4 in 𝓝 (T.p, r), Temporal (g z.1 z.2))
  bounded : ordinary.Dom (temporalSize (g T.p r)) 1

/-- Alignment through required mask (exact). -/
def Aligns (g : ℋ (X n → GField)) : Prop :=
  ∀ w : List (Fin n ⊕ Unit), w.length ≤ T.k → w ∈ T.M.left →
    Ev (pds w (fun z : X n × ℝ => skew T.c T.b (fun a => g z.1 (X.cons z.2 a)))
      (T.p, T.x 0) = 0)

/-- Tests on the regular aligned metric. -/
structure Main (g : ℋ (X n → GField)) : Prop where
  regular : T.Regular (T.c.N + 2) g 1
  tame (r : ℋ (X 4)) : T.On r → T.Tame g r
  aligns : T.Aligns g

/-- Tests on the actual aligned metric, through `l` spatial shifts (0 or 1). -/
structure Precision (l : ℕ) (g g₀ : ℋ (X n → GField)) : Prop where
  fine : T.Fine l (g - g₀) (T.d ^ 2)
  tame : T.Tame g T.y

end Shell

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge
