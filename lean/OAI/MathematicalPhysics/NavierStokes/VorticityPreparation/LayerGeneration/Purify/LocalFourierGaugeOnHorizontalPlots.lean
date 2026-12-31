module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LayerGeneration.TierBudgets
public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.Spec.Gauge
public import OAI.Analysis.Calculus.JetBounds.Definition
public import OAI.Analysis.VectorCalculus.ScopedInstances
import OAI.Analysis.VectorCalculus.Basic


open OAI.Analysis.Calculus.JetBounds OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace VorticityPreparation.LayerGeneration.Purify

open VortexLayer.Spec
open scoped FastVector

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {w u : Weight} {s : Set R2} {A r : ℝ}

/-- Window gauge. -/
def sheet (w : Weight) (s : Set R2) : Gauge s :=
  sheetGauge w Subtype.val

theorem sheet_loss : (sheet w s).loss = 1 := rfl

abbrev BoundOn (w : Weight) (s : Set R2) (f : R2 → E) (A : ℝ) :=
  (sheet w s).Bounds (fun x => f x) A

theorem boundOn_of_hor {f : R2 → E} (h : (Hor w).Bounds f A) :
    BoundOn w s f A :=
  SheetBound.restrict h Subtype.val (fun _ => rfl)

theorem boundOn_univ {f : R2 → E} :
    BoundOn w Set.univ f A ↔ (Hor w).Bounds f A :=
  ⟨fun h => SheetBound.restrict h (fun x => ⟨x, Set.mem_univ _⟩) (fun _ => rfl),
    boundOn_of_hor⟩

theorem sheet_tiny (hA : 0 ≤ A) {f : s → E} (hf : ∀ x, ‖f x‖ ≤ A * Real.exp (-w.cap)) :
    (sheet w s).Bounds f A := by
  classical
  let g (x) := if h : x ∈ s then f ⟨x, h⟩ else 0
  have : Atom w A g := .tiny fun x => by
    dsimp [g]
    split
    · exact hf _
    · rw [norm_zero]; positivity
  exact (boundOn_of_hor this.bounds).congr fun x => dite_eq_left x.property

/-- Change price from `w` to `u` at multiplicative cost `r`. -/
def Cheaper (u w : Weight) (r : ℝ) : Prop :=
  ∃ d, Tweak u w id d ∧ Real.exp d ≤ r

theorem Cheaper.one (hc : u.cap ≤ w.cap) (hk : ∀ k ∈ w.low, u.cost k ≤ w.cost k) :
    Cheaper u w 1 := ⟨0, Tweak.zero hc hk, by simp⟩

theorem Cheaper.sheet {f : s → E} (h : Cheaper u w r) (hf : (sheet w s).Bounds f A) :
    (sheet u s).Bounds f (r * A) := by
  obtain ⟨d, hd, hr⟩ := h
  exact Gauge.Bounds.mono
    (SheetBound.pull hf (P := id) (fun _ _ => rfl) id (fun _ => rfl) hd)
    (mul_le_mul_of_nonneg_right hr hf.nonneg)

/-! ## Plot estimates -/

def cube2 (r : ℝ) : Set R2 := {z | |z 0| ≤ r ∧ |z 1| ≤ r}

/-- Which of the horizontal coordinates the plot varies. -/
inductive Mark
  | x | y | xy
  deriving DecidableEq

def Mark.embed : Mark → (R2 →L[ℝ] R3)
  | .x => (EuclideanSpace.proj 0).smulRight (unitVec 0)
  | .y => (EuclideanSpace.proj 1).smulRight (unitVec 1)
  | .xy => (EuclideanSpace.proj 0).smulRight (unitVec 0) +
    (EuclideanSpace.proj 1).smulRight (unitVec 1)

def plot (m : Mark) (X : R3) (f : R3 → E) (z : R2) : E :=
  f (X + m.embed z)

abbrev Bound (w : Weight) (m : Mark) (X : R3) (f : R3 → E) (A : ℝ) :=
  BoundOn w (cube2 2) (plot m X f) A

structure Nice (p : TierBudgets) (w : Weight) : Prop where
  cap : w.cap ≤ p.tierBudget 155000
  allows : Allows w (p.κ ^ (0.981 : ℝ))
  lattice {k} : k ∈ w.low → OnGrid k

lemma Mark.embed_bound (m : Mark) {v : R2} {r : ℝ} (hv : v ∈ cube2 r) :
    ‖m.embed v‖ ≤ 2 * r := by
  have hx : ‖v 0 • (unitVec 0 : R3)‖ ≤ r := by
    rw [norm_smul, norm_unitVec, mul_one]; exact hv.1
  have hy : ‖v 1 • (unitVec 1 : R3)‖ ≤ r := by
    rw [norm_smul, norm_unitVec, mul_one]; exact hv.2
  have hr := (abs_nonneg _).trans hv.1
  rw [two_mul]
  cases m with
  | x => exact hx.trans (le_add_of_nonneg_right hr)
  | y => exact hy.trans (le_add_of_nonneg_right hr)
  | xy => exact (norm_add_le ..).trans (add_le_add hx hy)

lemma Mark.norm_embed_apply (m : Mark) (v : R2) : ‖m.embed v‖ ≤ 2 * ‖v‖ :=
  m.embed_bound ⟨PiLp.norm_apply_le v _, PiLp.norm_apply_le v _⟩

lemma Mark.embed_norm (m : Mark) : ‖m.embed‖ ≤ 2 :=
  m.embed.opNorm_le_bound (by norm_num) m.norm_embed_apply

lemma Nice.trivial (p : TierBudgets) : Nice p Weight.trivial where
  cap := (p.pos _).le
  allows _ _ := zero_le_one
  lattice := by simp [Weight.trivial]

/-! ## From Gevrey bounds -/

/-- Local Gevrey control plus sharper sup suffices for gauge control at
polynomial cost (used in particular for pressure far-field estimates). -/
class FeeRule (p : TierBudgets) : Prop where
  gev {w : Weight} {R : ℝ} (hw : Nice p w) (hr : 1 ≤ R) (hr' : R ≤ p.tierBudget 226000)
    (ha : Allows w (p.tierBudget 159990 * R))
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : R2 → E} {H : ℝ}
    (hjet : ∀ k, JetBoundOn k 2 R⁻¹ f (cube2 3) (p.tierBudget 299999 * H))
    (hsup : ∀ x ∈ cube2 3, ‖f x‖ ≤ H) :
    BoundOn w (cube2 2) f (p.tierBudget 227000 * H)

end VorticityPreparation.LayerGeneration.Purify

end

end OAI.MathematicalPhysics.NavierStokes
