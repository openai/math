module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcBasic
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Bounded C^k up to the boundary

The bundled space stores jets as arrays for norm and completeness.
We impose differentiability relations only in the interior, continuous jets
to the boundary. Closure is always taken after interior, allowing domains
with arbitrary boundary conventions.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

open Set

variable {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace CKSpace

/-- Admissible jet arrays. Normalized by zero off the domain and above the order. -/
structure Good (k : ℕ) (s : Set E) (f : List ι → E → F) : Prop where
  continuousOn (w) : ContinuousOn (f w) (closure (interior s))
  vanishes (w x) (h : k < w.length ∨ x ∉ closure (interior s)) : f w x = 0
  deriv (i w) (hw : w.length < k) (x) (hx : x ∈ interior s) :
    HasLineDerivAt ℝ (f w) (f (i :: w) x) x (axis E i)
  bounded : ∃ r : ℝ, ∀ w x, ‖f w x‖ ≤ r

variable (F) in
def submodule (k : ℕ) (s : Set E) : Submodule ℝ (List ι → E → F) where
  carrier := {f | Good k s f}
  zero_mem' := by
    exact ⟨fun _ => continuousOn_const, fun _ _ _ => rfl,
      fun _ _ _ _ _ => hasDerivAt_const .., ⟨0, by simp⟩⟩
  add_mem' := by
    intro f g hf hg
    change Good .. at hf hg
    refine ⟨fun w => (hf.continuousOn w).add (hg.continuousOn w), ?_,
      fun i w hw x hx => (hf.deriv i w hw x hx).add (hg.deriv i w hw x hx), ?_⟩
    · intro w x hx
      simp only [Pi.add_apply, hf.vanishes w x hx, hg.vanishes w x hx, add_zero]
    rcases hf.bounded with ⟨r, hr⟩
    rcases hg.bounded with ⟨t, ht⟩
    exact ⟨r+t, fun w x => (norm_add_le ..).trans (add_le_add (hr ..) (ht ..))⟩
  smul_mem' := by
    intro c f hf
    change Good .. at hf
    refine ⟨fun w => continuousOn_const.smul (hf.continuousOn w), ?_,
      fun i w hw x hx => (hf.deriv i w hw x hx).const_smul c, ?_⟩
    · intro w x hx
      simp only [Pi.smul_apply, hf.vanishes w x hx, smul_zero]
    rcases hf.bounded with ⟨r, hr⟩
    exact ⟨‖c‖ * r, fun w x =>
      (norm_smul_le c (f w x)).trans (mul_le_mul_of_nonneg_left (hr ..) (norm_nonneg _))⟩

end CKSpace

/-- Space of bounded Cᵏ fields with bounded derivatives and continuous jets up
to the boundary. -/
def CKSpace (k : ℕ) (s : Set E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : Type :=
  ↥(CKSpace.submodule F k s)

namespace CKSpace

variable {k : ℕ} {s : Set E}

instance : AddCommGroup (CKSpace k s F) :=
  inferInstanceAs (AddCommGroup ↥(submodule F k s))

instance : Module ℝ (CKSpace k s F) :=
  inferInstanceAs (Module ℝ ↥(submodule F k s))

def mk (f : List ι → E → F) (h : Good k s f) : CKSpace k s F := ⟨f, h⟩

def jet (f : CKSpace k s F) : List ι → E → F := f.1

theorem good (f : CKSpace k s F) : Good k s f.jet := f.2

/-- Function, zero off `closure (interior s)`. -/
def val (f : CKSpace k s F) : E → F := f.jet []

theorem jet_inj {f g : CKSpace k s F} (h : f.jet = g.jet) : f = g :=
  Subtype.ext h

instance : Norm (CKSpace k s F) := ⟨fun f => ⨆ w, ⨆ x, ‖f.jet w x‖⟩

theorem norm_le (f : CKSpace k s F) {r : ℝ}
    (h : ∀ w x, ‖f.jet w x‖ ≤ r) : ‖f‖ ≤ r :=
  ciSup_le fun w => ciSup_le (h w)

theorem bound (f : CKSpace k s F) (w) (x) : ‖f.jet w x‖ ≤ ‖f‖ := by
  rcases f.good.bounded with ⟨r, hr⟩
  refine le_ciSup_of_le (f := fun v => ⨆ y, ‖f.jet v y‖)
    ⟨r, Set.forall_mem_range.mpr fun v => ciSup_le (hr v)⟩ w ?_
  exact le_ciSup ⟨r, Set.forall_mem_range.mpr (hr w)⟩ x

theorem core : NormedSpace.Core ℝ (CKSpace k s F) where
  norm_nonneg f := (norm_nonneg _).trans (f.bound [] 0)
  norm_triangle f g := norm_le _ fun w x =>
    (norm_add_le ..).trans (add_le_add (f.bound w x) (g.bound w x))
  norm_smul c f := by
    apply le_antisymm
    · exact norm_le _ fun w x => (norm_smul c (f.jet w x)).le.trans
        (mul_le_mul_of_nonneg_left (f.bound _ _) (norm_nonneg _))
    · rcases (norm_nonneg c).eq_or_lt with h | h
      · rw [← h, zero_mul]
        exact (norm_nonneg _).trans ((c • f).bound [] 0)
      rw [← le_div_iff₀' h]
      exact norm_le _ fun w x => (le_div_iff₀' h).mpr
        ((norm_smul c (f.jet w x)).symm.le.trans ((c • f).bound w x))
  norm_eq_zero_iff f := by
    constructor
    · intro h
      apply jet_inj
      funext w x
      exact norm_le_zero_iff.mp ((f.bound w x).trans h.le)
    · rintro rfl
      refine le_antisymm (norm_le _ fun _ _ => norm_zero.le) ?_
      exact (norm_nonneg _).trans ((0 : CKSpace k s F).bound [] 0)

instance : NormedAddCommGroup (CKSpace k s F) := .ofCore core
instance : NormedSpace ℝ (CKSpace k s F) := .ofCore core

end CKSpace

/-- Domain Cᵏ bound on an ordinary function. Only `closure (interior s)` matters. -/
def CKBd (k : ℕ) (f : E → F) (s : Set E) (r : ℝ) : Prop :=
  ∃ u : CKSpace k s F, ‖u‖ ≤ r ∧ EqOn f u.val (closure (interior s))

/-- Domain Cᵏ with bounded jets. -/
def CKOn (k : ℕ) (f : E → F) (s : Set E) : Prop :=
  ∃ r, CKBd k f s r

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
