module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.APIPathRakeBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.BaseTranslateAPI

/-!
# Raw initial packet family

An intermediate step for constructing moving packet frames.
We only need moment bounds on individual packets here. The
resolution should be tight on a wide annulus surrounding the
one of interest. The packets have a larger but still fixed
range of angular degrees.

We use the left commuting fields (left-invariant generators of
right translation) in our momentum moments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom

set_option autoImplicit false

@[expose] public section
noncomputable section

open Micro Ultra RM

abbrev Line := SField Unit
abbrev Op := SOp Unit Unit

/-- Ambient quaternion coordinate observable. -/
def hod (k : Fin 4) : Op :=
  sscalarOp (fun x => x.1 k)

/-- Generator with spectral variable in ℝ, left frame. -/
def rod (i : Fin 3) : Op :=
  (-Complex.I) • rightGen i

abbrev Peg := Fin 4 ⊕ Fin 3

/-- Position or momentum moment. -/
def tooth (w : ℝ) (y : S3) (ξ : V 3) : Peg → Op
  | .inl k => ((w : ℂ)⁻¹) • (hod k - (y.1 k : ℂ) • 1)
  | .inr i => (w : ℂ) • (rod i - (ξ i : ℂ) • 1)

/-- Moment test by a word in the observables. -/
def comb (w : ℝ) (y : S3) (ξ : V 3) (l : List Peg) (v : Line) : Line :=
  l.foldr (fun j x => tooth w y ξ j x) v

attribute [irreducible] hod rod tooth

theorem comb_nil (w y ξ v) : comb w y ξ [] v = v := rfl
theorem comb_cons (w y ξ j l v) :
    comb w y ξ (j :: l) v = tooth w y ξ j (comb w y ξ l v) := rfl

attribute [irreducible] comb

/-- Initial packets on a possibly redundant index set.
The momenta are in the **left** frame. -/
structure Coil where
  n : ℕ
  pos : 0 < n
  mat : MatOp (Fin n) (S3.Freq × Unit)
  y : Fin n → S3
  ξ : Fin n → V 3

/-- Exact Hilbert structure: contraction, support and tightness. -/
structure Coil.Spans (c : Coil) (p : ℝ) : Prop where
  norm : MBd 1 1 c.mat 1
  support {q j} (h : c.mat.get q j ≠ 0) :
    slam q.1 ∈ Set.Icc (p / 2 ^ 38) (2 ^ 38 * p)
  gram (q) (hq : slam q.1 ∈ Set.Icc (p / 2 ^ 34) (2 ^ 34 * p)) :
    (c.mat ⊚ c.mat†).col q = unit q

variable [Request] [Design] [Scene]

/-- A spanning family with bounds on the moments.
For a priori estimates, even a polynomial bound will do,
provided its exponent doesn't depend on the word length. -/
structure Charged (p R : Hy ℝ) (c : Hy Coil) : Prop where
  spans : Ev (c.Spans p)
  count : ↑c.n ≲[coarse] 1
  moments : ∃ C : Hy ℝ, C ≲[coarse] 1 ∧
    ∀ l : List Peg, ∀ j : ([UIdx] → Fin c.n),
      wnorm 1 (comb (rakeWidth p R) (c.y j) (c.ξ j) l (c.mat.col j)) ≲[faint] C

class CoilAPI : Prop where
  exists_family :
    ∃ init : Hy (ℝ → ℝ → Coil), ∀ p R : Hy ℝ, RakeScale p R → Charged p R (init p R)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Front.Loom
