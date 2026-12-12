import OAI.Geometry.Manifold.IsotopyExtension
import OAI.Geometry.Manifold.SmoothEuclideanEmbedding
import OAI.Geometry.Skein.CircleCoordinates
import OAI.Geometry.Skein.Sector.Meridian

/-!
Smooth phase rotations and reflection act on the normal space of a circle in polar coordinates.
-/

namespace OAI.Geometry.Skein.NormalFraming

open scoped ContDiff _root_.Manifold _root_.Topology Function
open Skein
open Set Function Filter Manifold.PartialDiffeomorph _root_.Topology
noncomputable section

open CircleCoordinates.Winding
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
 [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : Circle → E}

private local instance finrank_complex : Fact (Module.finrank ℝ ℂ=1+1):= ⟨by norm_num⟩
local notation "ε" => Circle.exp
local notation "C(" E ")" => 𝓘(ℝ,E)
namespace CircleSmoothness
open Sector.Meridian.Arc

abbrev angleChart (t : ℝ) := chart t

lemma mem_source (t : ℝ) : t ∈ (angleChart t).source :=
  ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

lemma smooth_of_comp_exp {f : Circle→ E} (h : ContDiff ℝ ∞ (f∘ ε)) : ContMDiff (𝓡 1) C(E) ∞ f := by
 intro x; let t := Complex.arg (x : ℂ); have a : ε t = x := Circle.exp_arg _
 have u : x ∈ (angleChart t).target := a ▸ (angleChart t).mem_target (CircleSmoothness.mem_source t)
 refine ((h.contMDiff.comp_contMDiffOn (angleChart t).symm.contMDiffOn).contMDiffAt
     ((angleChart t).open_target.mem_nhds u)).congr_of_eventuallyEq ?_
 filter_upwards [(angleChart t).open_target.eventually_mem u] with x u; exact congrArg f ((angleChart t).apply_symm_apply u).symm

lemma smooth_coe : ContMDiff (𝓡 1) C(ℂ) ∞ (fun x : Circle => x.val) := contMDiff_coe_sphere

end CircleSmoothness

end

end OAI.Geometry.Skein.NormalFraming

namespace OAI.Geometry.Skein.NormalFraming

open Function Set Filter Manifold.PartialDiffeomorph Relation
open scoped _root_.Manifold ContDiff _root_.Topology Function ComplexConjugate
open Skein _root_.Topology

noncomputable section
abbrev NormalSpace := ℝ × ℂ

abbrev NormalEnd := NormalSpace→L[ℝ]NormalSpace

abbrev FrameField := Circle→NormalEnd

namespace Rotation
-- Smooth hom to right fibre profiles.
open CircleCoordinates.Winding ContinuousLinearMap

abbrev SmoothOnCircle {E : Type*}[NormedAddCommGroup E][NormedSpace ℝ E] (v : Circle→E) :=
  ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ v

end Rotation
end

end OAI.Geometry.Skein.NormalFraming

namespace OAI.Geometry.Skein.NormalFraming.Rotation

open Function Set Filter Manifold.PartialDiffeomorph Relation
open scoped _root_.Manifold ContDiff _root_.Topology Function ComplexConjugate Real
open Skein _root_.Topology Khovanov Khovanov.DoublePoints

noncomputable section
open CircleCoordinates.Winding ContinuousLinearMap

abbrev Fiber := NormalSpace

abbrev PlaneEnd := ℂ→L[ℝ]ℂ

def mulLinear (z : ℂ) := ContinuousLinearMap.mul ℝ ℂ z

def signedConj (s : Bool) : ℂ≃L[ℝ]ℂ := if s then Complex.conjCLE else ContinuousLinearEquiv.refl ..

lemma signedConj_one (s) : signedConj s (1) = 1 := by cases s; rfl; exact map_one (starRingEnd ℂ)

def extendNormal (f : Circle→PlaneEnd) : FrameField :=
  fun p => (ContinuousLinearMap.id ℝ ℝ).prodMap (f p)

def rotate (c : Circle→ℂ) : FrameField := extendNormal (mulLinear ∘ c)

def reflect (s : Bool) : FrameField := extendNormal (fun _ => (signedConj s).toContinuousLinearMap)

def signedRotation (s : Bool) (c : Circle→ℂ) : FrameField := rotate c * reflect s

end

end OAI.Geometry.Skein.NormalFraming.Rotation

namespace OAI.Geometry.Skein.NormalFraming.Rotation

open Function Set Filter Manifold.PartialDiffeomorph Relation
open scoped _root_.Manifold ContDiff _root_.Topology Function ComplexConjugate Real
open Skein _root_.Topology Khovanov Khovanov.DoublePoints

noncomputable section
open CircleCoordinates.Winding ContinuousLinearMap
open OAI.Topology.CircleLift
local notation "ε" => Circle.exp

def descend (f : ℝ→ℝ) (x : Circle) := unitVector (f (Complex.arg (x : ℂ)))

lemma descend_exp {k : ℤ} (F : ℝ→ℝ) (q : ∀x, F (x+period) = F x+(k : ℝ)* period) (x : ℝ) :
    descend F (ε x) = unitVector (F x) := by
 have u : Periodic (unitVector ∘ F) period :=
   fun t => (congrArg unitVector (q t)).trans (periodic_unitVector.int_mul k (F t))
 obtain ⟨v, h⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg (ε x)); unfold descend; rw [h]; exact u.int_mul v x
-- $`AngleLift` U$ chosen to match spin, based on slope parity only.
def phase {M : ℕ} (U : AngleLift M) : Circle→ℂ := descend U.angle

lemma phase_exp {M : ℕ} (U : AngleLift M) (x : ℝ) : phase U (ε x) = unitVector (U.angle x) :=
  descend_exp (k := (M : ℤ)) _ (by exact_mod_cast U.add_period) _

lemma norm_phase {M : ℕ} (U : AngleLift M) (x) : ‖phase U x‖ = 1 := norm_unitVector _

lemma smooth_phase {k : ℕ} (U : AngleLift k) : SmoothOnCircle (phase U) :=
  CircleSmoothness.smooth_of_comp_exp (show ContDiff ℝ ∞ _ from (funext (phase_exp U) : phase U∘ ε =
        _ ) ▸ (contDiff_unitVector.comp U.smooth))

end

end OAI.Geometry.Skein.NormalFraming.Rotation
