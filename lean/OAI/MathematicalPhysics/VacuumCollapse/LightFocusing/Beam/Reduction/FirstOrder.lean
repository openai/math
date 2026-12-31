module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.ReductionBundles

/-!
# Differential slots

A small interface to first-order differential operators on bundles over
the slices. `FirstOrder` records the periodic expression on the larger
torus; `FirstOrder.Good` includes preservation of coherence on the disks
and the compatible principal symbol.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open SmoothBranching.CEFE SmoothBranching.Micro

structure FirstOrder (E F : Type) where
  K : ℝ → V 3 → E → F
  L : ℝ → V 3 → Sp3 E → F

namespace FirstOrder

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (D : FirstOrder E F)

def eval (t : ℝ) (f : V 3 → E) (x : V 3) : F :=
  D.K t x (f x) + D.L t x (parts3 f x)

/-- Real principal symbol (to be multiplied by i). -/
def top (t : ℝ) (x η : V 3) (u : E) : F := D.L t x (long3 η u)

def principal [Axis E] [Axis F] (t : ℝ) (z : PS 3) : MatC E F :=
  Complex.I • mtx (D.top t z.1 z.2)

structure Regular : Prop where
  lin_K (t x) : IsLinearMap ℝ (D.K t x)
  lin_L (t x) : IsLinearMap ℝ (D.L t x)
  cd_K : ContDiff ℝ ∞ (fun z : V 4 × E => D.K (z.1 0) (sp z.1) z.2)
  cd_L : ContDiff ℝ ∞ (fun z : V 4 × Sp3 E => D.L (z.1 0) (sp z.1) z.2)
  per_K (t) : TPer (D.K t)
  per_L (t) : TPer (D.L t)
  tail_K {t} : 2 < |t| → D.K t = D.K 3
  tail_L {t} : 2 < |t| → D.L t = D.L 3

variable {Y : Mfd 3} [Pack Y] [Turns E] [Turns F]

/-- Regular differential operator with compatible principal symbol
(no requirement on lower-order coherence). Useful if the output is
known to be coherent for some other reason. -/
structure Symbolic (a : Auxiliary Y) : Prop extends D.Regular where
  top_rotate (t) {i j x} (h : Overlap i j 0.9 x) (η u) :
    D.top t x ((Pack.jmat i j x)ᵀ *ᵥ η) (rotate (a.rot i j x) u) =
      rotate (a.rot i j x) (D.top t (Pack.move i j x) η u)

structure Good (a : Auxiliary Y) : Prop extends D.Symbolic a where
  eval_coh (t) {r} (hr : r ≤ 0.9) {f : V 3 → E}
      (df : ContDiff ℝ ∞ f) (hf : a.Coh r f) :
    a.Coh r (D.eval t f)

end FirstOrder

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction
