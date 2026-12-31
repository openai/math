module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Background
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Reduction.Body
public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDefs
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.RFTransferDisk

/-!
# Fiber bundles of the reduction

A `Body` yields a bundle in the packed atlas. For smooth real sections
we work with the frame change test `Coh` on the periodized disks.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching
open scoped VacuumCollapse.Extensions.Matrix

open scoped ContDiff Topology Matrix Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise SmoothBranching.FastInstances.Normed
sb_fix_matrix

open Reduction SmoothBranching.Micro

variable {Y : Mfd 3} [Pack Y]

namespace Auxiliary

private lemma cross_of_disk {i j : Disk Y} {x} (hx : x ∈ disk i 0.9)
    (hy : Pack.move i j x ∈ disk j 0.9) : Pack.cross i j x :=
  (overlap_disk hx hy).crossing (by norm_num) hx

variable (a : Auxiliary Y)

def bundle (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Turns E] [Axis E] [Body E] : PBun Y (Idx E) where
  mat i j x := mtxR (rotate (a.rot i j x))
  cd i j := contDiff_iff_contDiffAt.mpr fun _ =>
    cd_mtxR fun _ => cda_rot (a.rot_cd i j).contDiffAt contDiffAt_const
  per i j x k := by dsimp only; rw [a.rot_per]
  self _ := by
    rw [a.rot_self, show ⇑(rotate (E := E) 1) = fun x => x from funext rotate_one, mtxR_id]
  swap hx hy := by rw [transpose_rotate, a.rot_swap (cross_of_disk hx hy)]
  chain hx hy hz := by
    rw [mtxR_mul (rotate _).isLinear,
      ← a.rot_comp (cross_of_disk hx hy) (cross_of_disk hx hz)]
    exact congrArg mtxR (funext fun _ => (rotate_mul ..).symm)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Turns E]

def Coh (r : ℝ) (f : V 3 → E) : Prop :=
  ∀ ⦃i j x⦄, Overlap i j r x → rotate (a.rot i j x) (f (Pack.move i j x)) = f x

lemma Coh.prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Turns F]
    {a : Auxiliary Y} {r} {f : V 3 → E} {g : V 3 → F}
    (hf : a.Coh r f) (hg : a.Coh r g) :
    a.Coh r (fun x => (f x, g x)) :=
  fun _ _ _ h => Prod.ext (hf h) (hg h)

variable [Axis E] [Body E]

lemma cmat_bundle (i j x) :
    (a.bundle E).cmat i j x = mtx (rotate (a.rot i j x)) := rfl

lemma coh_enc_iff (r) (f : V 3 → E) :
    (a.bundle E).Coh r (fun x => enc (f x)) ↔ a.Coh r f := by
  unfold PBun.Coh Coh
  simp only [cmat_bundle, mtx_enc (rotate _).isLinear, enc_injective.eq_iff]

end Auxiliary

namespace Reduction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axis E]

/-- Analysis of a section in the quadratic partition windows. -/
def store (Y : Mfd 3) [Pack Y] : (V 3 → E) →ₗ[ℝ] FSeq 3 (Idx E) :=
  (vanalyze.restrictScalars ℝ).comp (LinearMap.pi fun x =>
    joined (pcut Y) x • enc.toLinearMap.comp (LinearMap.proj x))

lemma store_eq (f : V 3 → E) :
    store Y f = vanalyze (fun x => joined (pcut Y) x • enc (f x)) := rfl

end Reduction

end
end

end OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
