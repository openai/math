module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion.JetMatrix
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Chart.Subst
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
open CategoryTheory P3.Vol

/-- Jet test for PM arrows: translated, and optionally in the chart. -/
structure Stylus (J : Type) where
  x : J → ℂ
  order : J → ℕ
  bend : Bool

namespace Ibis
open P3.Jensen
variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

def traj (x : ℂ) (bend : Bool) (w : ℂ) : ℂ := x + if bend then Chart.g 1 w else w

def stamp (h : ℂ → ℂ) (n : ℕ) := iteratedDeriv n h 0 / n.factorial

def rune (h : ℂ → ℂ) {n : ℕ} (i j : JetIx n) := digitPart i.2 j.2 (toe (stamp h) i.1 j.1)

def quill (φ : ℂ → ℂ) (n : ℕ) (a : Series W W) : Matrix (JetIx n) (JetIx n) (End W) :=
  .of fun i j => ∑' k, rune (φ^k) i j • (show End W from a k)

end Ibis

namespace Stylus
open P3.Jensen _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound

variable {J K : Type}

abbrev pull (O : Stylus J) (f : K → J) : Stylus K := ⟨O.x ∘ f, O.order ∘ f, O.bend⟩

abbrev flat (O : Stylus J) : Stylus J := { O with bend := false }

/-- Log of norm and jet length, and real part, at most polynomial. -/
structure Tame (O : Stylus J) (u : J → ℝ) : Prop where
  real : Poly u (fun j => (O.x j).re)
  norm : Moderate u (fun j => ‖O.x j‖)
  order : Moderate u (fun j => O.order j)

variable {u : J → ℝ} {O : Stylus J}

theorem Tame.pull (h : O.Tame u) (f : K → J) : (O.pull f).Tame (u ∘ f) :=
  ⟨h.real.comp f, h.norm.comp f, h.order.comp f⟩

theorem Tame.flat (h : O.Tame u) : O.flat.Tame u := ⟨h.real,h.norm,h.order⟩

abbrev Ix (O : Stylus J) (j : J) := JetIx (O.order j)

variable {C : Type*} [Category C] [Preadditive C] [Linear ℝ C] [CostCat C]
variable {W : C}

/-- Real matrix on the first `n` jet coefficients of multiplication by
`f(x + g(w))` (or by `f(x + w)`). -/
def twine (x : ℂ) (bend : Bool) (n : ℕ) (f : Series W W) :
    Matrix (JetIx n) (JetIx n) (End W) :=
  Ibis.quill (Ibis.traj x bend) n f

abbrev block (O : Stylus J) (j : J) (f : Series W W) :
    Matrix (O.Ix j) (O.Ix j) (End W) :=
  twine (O.x j) O.bend (O.order j) f

end Stylus

/-- Disk in the translated chart. -/
def WithinPlot (x c r : ℂ) : Prop :=
  Metric.closedBall (c - x) ‖r‖ ⊆ Chart.region 0

theorem exists_plot (c r : ℂ) : ∃ x, WithinPlot x c r := by
  let t : ℂ := (↑(‖r‖+1) : ℂ)
  have h : ‖r‖ < t.re - 0 := by simp [t]
  have ht : 0 < t.re := by linarith [norm_nonneg r]
  refine ⟨c - Chart.phi t, ?_⟩
  rw [WithinPlot, sub_sub_cancel]
  exact (Metric.closedBall_subset_ball h).trans (Chart.ball_phi_subset le_rfl ht)

abbrev quadratic (x : ℂ) : Stylus ℕ where
  x _ := x
  order n := n^2
  bend := true

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Motion
