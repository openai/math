module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.FIRClassicalDefs
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

-- internal

/-!
# Smooth convergence on cylinders and other fixed domains

Basic properties of `JetsCv`. In particular, the limit is regular
(`smooth`), and at any fixed finite order we can also extract uniform
regularity on compact domains (`smooth_ev`). For estimates see
`Wave.FIR.Jets`.
-/

public section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetsCv

set_option autoImplicit false

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {k : ℕ∞} {n : ℕ} {f : ℋ (X 4 → E)} {g : X 4 → E} {W V : Set (X 4)}

lemma lower (h : JetsCv k W f g) {l : ℕ∞} (hl : l ≤ k) : JetsCv l W f g := /-impl-/
  fun x hx y hy hc => (h x hx y hy hc).lower hl

lemma subset (h : JetsCv k W f g) (hs : V ⊆ W) : JetsCv k V f g := /-impl-/
  fun x hx y hy => h x (hx.mono fun hx => hs hx) y (hs hy)

lemma fixed (hg : COn k g W) : JetsCv k W g g := /-impl-/
  fun _ _ y hy hc => CvJet.fixed (hg y hy) hc

lemma smooth (h : JetsCv k W f g) : COn k g W := /-impl-/
  fun y hy => (h y (Ev.const_iff.mpr hy) y hy cv_const).reg

lemma smooth_ev (h : JetsCv n W f g) (hc : IsCompact W) : Ev (COn n f W) := /-impl-/ by
  refine Ev.forall_imp.mpr fun x hx => ?_
  obtain ⟨y, hy, hxy⟩ := exists_cv_mem hc hx
  exact (h x hx y hy hxy).uc _ le_rfl

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wave.JetsCv
