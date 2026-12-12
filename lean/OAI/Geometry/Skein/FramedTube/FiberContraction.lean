import OAI.Geometry.Skein.Sector.PhasedTransport

/-!
A disk fiber in a framed tube contracts about a chosen center along a smooth family of charts. The
family preserves convex fiber domains containing the center.
-/

namespace OAI.Geometry.Skein.FramedTube.FiberContraction

open scoped ContDiff _root_.Manifold _root_.Topology Function ExoticSphere.Cap
open Function Set Filter Manifold.PartialDiffeomorph _root_.Topology
open Skein SeparatingCut ExoticSphere.ParallelCore Retiming Sector Sector.Region
open AnnularTrace
open ExoticSphere.WesternCollar
open ExoticSphere.SlotChart.Framing
noncomputable section

variable {S : Ambient} (c : Manifold.SmoothPartialEquiv TubeModel AmbientSpace TorusTube S.X)
variable {r : ℝ} (u : 0 < r) (v : r ≤ 1)
variable (b : Euclidean 2)
local notation "Op" => Euclidean 2
local notation "σ" => Real.smoothTransition

/-- The contraction factor varies smoothly from one to `r`. -/
def scale (r s : ℝ) := 1-(1-r)*σ s

include v in
lemma scale_mem_Icc (s : ℝ) : r ≤ scale r s ∧ scale r s ≤ 1 := by
  have a := Real.smoothTransition.nonneg s; have w := Real.smoothTransition.le_one s; unfold scale; constructor <;> nlinarith

include v u in
lemma scale_pos (s : ℝ) : 0 < scale r s := lt_of_lt_of_le u (scale_mem_Icc v s).1

lemma contDiff_scale (r : ℝ) : ContDiff ℝ ∞ (scale r) :=
  contDiff_const.sub (contDiff_const.mul Real.smoothTransition.contDiff)

lemma scale_zero (r : ℝ) : scale r 0 = 1 := by simp [scale, Real.smoothTransition.zero]

lemma scale_one (r : ℝ) : scale r 1 = r := by simp [scale, Real.smoothTransition.one]

def contract (b : Op) (r : ℝ) (x : Op) := (1-r) • b + r • x

def diffeomorph (u : 0 < r) (v : r ≤ 1) (b : Op) (s : ℝ) :=
  ExoticSphere.SlotChart.affineDiffeomorph ((1-scale r s) • b) (ContinuousLinearEquiv.smulLeft
      (M₁ := Op) (Units.mk0 (scale r s) (scale_pos u v s).ne'))

def tubeChart (s : ℝ) : Manifold.SmoothPartialEquiv TubeModel TubeModel TorusTube TorusTube :=
  ProductCharts.prod (refl TorusModel Torus) (diffeomorph u v b s).toPartialDiffeomorph

lemma tubeChart_zero (p : TorusTube) : tubeChart u v b 0 p = p := Prod.ext rfl (by
  change contract b _ p.2 = p.2; rw [scale_zero]; simp [contract])

lemma tubeChart_one (p : TorusTube) : tubeChart u v b 1 p = (p.1, contract b r p.2) :=
  Prod.ext rfl (by
  change contract b (scale r 1) p.2 = contract b r p.2; rw [scale_one])

/-- The product of the torus with the domain of the fiber maps. -/
def cylinder (V : Set Op) := (univ : Set Torus) ×ˢ V

variable {V U K : Set Op}

lemma mapsTo_cylinder (w : b ∈ U) (y : Convex ℝ U) (t : ℝ) :
    MapsTo (tubeChart u v b t) (cylinder U) (cylinder U) := fun _ h =>
  ⟨trivial, y w h.2 (sub_nonneg.mpr (scale_mem_Icc v t).2) (scale_pos u v t).le
      (sub_add_cancel _ _)⟩

variable (o : IsOpen V) (Y : Convex ℝ V) (w : b ∈ V)
variable (s : cylinder V ⊆ c.source)

def chartFamily : ChartFamily S TubeModel TorusTube (cylinder V) where
  chart t := (tubeChart u v b t).trans c
  isOpen := isOpen_univ.prod o
  subset_source t := fun x h => ⟨⟨trivial, trivial⟩, s (mapsTo_cylinder u v b w Y t h)⟩
  smooth t x h := by
    apply ContMDiffAt.comp (t, x) (f := fun p : ℝ × TorusTube => tubeChart u v b p.1 p.2) (g := c)
      (c.contMDiffAt (s (mapsTo_cylinder u v b w Y t h)))
    change ContMDiffAt ((modelWithCornersSelf ℝ ℝ).prod _) _ ∞ (fun p : ℝ ×
        TorusTube => (p.2.1, contract b (scale r p.1) p.2.2)) _
    rw [modelWithCornersSelf_prod (E := TorusModel) (F := Op)]
    let f :=
      (contDiff_scale r).contMDiff.comp (contMDiff_fst (J := 𝓘(ℝ, TorusModel).prod (𝓡 2))
          (N := Torus × Op))
    exact (contMDiff_snd.fst.prodMk (((contMDiff_const.sub f).smul contMDiff_const).add
      (f.smul contMDiff_snd.snd))).contMDiffAt

def cylinderImage (U : Set Op) := c '' (cylinder U)

end

end OAI.Geometry.Skein.FramedTube.FiberContraction
