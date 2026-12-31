module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.WaveEinsteinLinear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.JEq
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Testing field variations

Jet evaluation at a point, on a parametrized family.
Used to compute the first variation of the equations both
for the circle wave (Robust) and in the augmented system (Aug).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Probe

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open Function (uncurry)
open Filter Topology

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {e : P}
  {z : X 4} {k : ℕ}

section
open Extensions
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

section
variable {ι : Type} {f : P → E → F} {s : E}

/-- Variation field, along direction `v`. -/
def variation (v : P) (f : P → E → F) (s) := fderiv ℝ (fun r => f r s) 0 v

lemma variation_reg (hf : CAt (k+1 : ℕ) (uncurry f) (0, s)) (v : P) :
    CAt k (variation v f) s :=
  (hf.fderiv_fst (by simp)).right.clm_apply (CAt.const v)

lemma variation_comm [Axes E ι] (hf : CAt 2 (uncurry f) (0, s)) (v : P) (i : ι) :
    variation v (fun r => pd i (f r)) s = pd i (variation v f) s :=
  fderiv_interchange f hf _ _

end

/-- Test a family of fields against target value and variation. -/
structure Tracks (e : P) (z : X 4) (f : P → X 4 → E) (a b : E) : Prop where
  reg : CAt 1 (uncurry f) (0, z)
  value : f 0 z = a
  delta : HasDerivAt (fun r : ℝ => f (r • e) z) b 0

/-- Higher-order test with field targets. -/
structure Carries (k : ℕ) (e : P) (z : X 4) (f : P → X 4 → E) (a b : X 4 → E) : Prop where
  reg : CAt (k+1 : ℕ) (uncurry f) (0, z)
  base : JEq z k (f 0) a
  var : JEq z k (variation e f) b

lemma carries_variation (e : P) {f : P → X 4 → E}
    (hf : CAt (k+1 : ℕ) (uncurry f) (0, z)) :
    Carries k e z f (f 0) (variation e f) :=
  ⟨hf, .refl (hf.right.lower (by simp)), .refl (variation_reg hf _)⟩

variable {f : P → X 4 → E} {a b : E}

lemma test_D (hr : CAt 1 (uncurry f) (0, z)) :
    HasDerivAt (fun r : ℝ => f (r • e) z) (variation e f z) 0 := by
  unfold variation
  simpa only [zero_add] using! hr.left.diff1.along_line e

lemma Tracks.var (h : Tracks e z f a b) : variation e f z = b :=
  (test_D h.reg).unique h.delta

lemma Carries.test {a b} (h : Carries k e z f a b) : Tracks e z f (a z) (b z) :=
  have hr := h.reg.lower (by simp : (1 : ℕ∞) ≤ _)
  ⟨hr, h.base.value, h.var.value ▸ test_D hr⟩

lemma Carries.next {a b} (h : Carries (k+1) e z f a b) (i : Fin 4) :
    Carries k e z (fun r => pd i (f r)) (pd i a) (pd i b) := by
  have hv := h.var.pd i (by simp : (k : ℕ∞)+1 ≤ _)
  have he : variation e (fun r => pd i (f r)) =ᶠ[𝓝 z] pd i (variation e f) := by
    filter_upwards [(tendsto_const_nhds.prodMk_nhds tendsto_id).eventually h.reg.ev_nat] with y hy
    exact variation_comm (hy.lower (by norm_cast; omega)) e i
  exact ⟨h.reg.pd_snd i (by simp), h.base.pd i (by simp),
    (JEq.of_eq hv.left he.symm).symm.trans hv⟩

lemma Tracks.fixed {f : X 4 → E} (hf : CAt 1 f z) :
    Tracks e z (fun _ => f) (f z) 0 :=
  ⟨hf.comp ((0 : P), z) contDiffAt_snd, rfl, hasDerivAt_const ..⟩

lemma Tracks.add_fixed (h : Tracks e z f a b) {u : X 4 → E} (hu : CAt 1 u z) :
    Tracks e z (fun r y => u y + f r y) (u z + a) b :=
  ⟨(hu.comp ((0 : P), z) contDiffAt_snd).add h.reg,
    congrArg (u z + ·) h.value, h.delta.const_add _⟩

lemma Tracks.sub (h : Tracks e z f a b) {g u v} (h' : Tracks e z g u v) :
    Tracks e z (fun r y => f r y - g r y) (a-u) (b-v) :=
  ⟨h.reg.sub h'.reg, congrArg₂ (· - ·) h.value h'.value, h.delta.sub h'.delta⟩

lemma Tracks.post (h : Tracks e z f a b) {w : E → F} (hw : CAt 1 w a) :
    Tracks e z (fun r y => w (f r y)) (w a) (fderiv ℝ w a b) := by
  obtain ⟨hr, rfl, hd⟩ := h
  exact ⟨hw.chain (f := uncurry f) (x := (0, z)) hr, rfl, hw.diff1.along_path hd (by simp)⟩

variable {ι : Type} [Fintype ι]

lemma Tracks.pi {f : P → X 4 → ι → E} {a b}
    (h : ∀ i, Tracks e z (fun r y => f r y i) (a i) (b i)) : Tracks e z f a b :=
  ⟨CAt.pi_iff.mpr fun i => (h i).reg, funext fun i => (h i).value,
    hasDerivAt_pi.mpr fun i => (h i).delta⟩

lemma Tracks.eval {f : P → X 4 → ι → E} {a b} (h : Tracks e z f a b) (i) :
    Tracks e z (fun r y => f r y i) (a i) (b i) :=
  ⟨CAt.pi_iff.mp h.reg i, congrFun h.value i, hasDerivAt_pi.mp h.delta i⟩

end

variable {f : P → TenF} {g v : TenF} {d b : Frozen}

/-- Putting together input from field variation and auxiliary data variation. -/
lemma Carries.withData (h : Carries 2 e z f g v) {aux : P → X 4 → Data ℝ}
    {a b} (hd : Tracks e z aux a b) :
    Tracks e z (fun r y => Inp.mk (f r y) (grad4 (f r) y) (hes4 (f r) y) (aux r y))
      (Inp.mk (g z) (grad4 g z) (hes4 g z) a)
      (Inp.mk (v z) (grad4 v z) (hes4 v z) b) := by
  refine .pi ?_
  rintro (_|_|_|_)
  · exact h.test.eval _
  · exact (h.next _).test.eval _
  · exact ((h.next _).next _).test.eval _
  · exact hd.eval _

lemma input (hf : Carries 2 e z f g v) {q : P → Frozen}
    (hd : Tracks e z (fun r => (q r).data) (d.data z) (b.data z)) :
    Tracks e z (fun r => (q r).input (f r)) (d.input g z) (b.input v z) :=
  hf.withData hd

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.Probe
