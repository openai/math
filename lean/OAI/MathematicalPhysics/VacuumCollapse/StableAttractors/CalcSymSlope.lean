module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDivide
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra

-- internal

/-!
# Slope at a limit

Preserve symbol bounds and difference bounds through a smooth
function `f`, working at a common ordinary limit `a`. Factor the difference
as a slope times the difference of arguments, at the level of
hyper germs. This step is also useful when further transforming
or comparing such differences: just treat the slope as an ordinary
smooth function.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors

set_option autoImplicit false

public section

open Set Filter Topology

variable {X E F ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {k : ℕ∞} {x : ℋ X} {u v d : ℋ (X → E)} {a : E} {f : E → F}

section
variable [CompleteSpace F]

theorem CAt.slope_smooth (hf : CAt (k+1) f a) : CAt k (slopeMap f) (a, 0) := /-impl-/
  contDiffAt_slopeMap fun _ _ => by simpa [CAt] using hf

theorem CAt.slope_germ (hf : CAt 1 f a) :
    ∀ᶠ p in 𝓝 (a, (0 : E)), slopeMap f p p.2 = f (p.1 + p.2) - f p.1 := /-impl-/ by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp (hf.ev (by simp))
  have l : Tendsto (fun p : E × E => p.1 + p.2) (𝓝 (a, 0)) (𝓝 a) := by
    simpa [ContinuousAt] using (continuousAt_fst.fun_add continuousAt_snd (x := (a, 0)))
  have b := Metric.ball_mem_nhds a hr
  filter_upwards [continuousAt_fst b, l b] with p h k
  refine slopeMap_apply fun t ht => hb ((convex_ball a r).segment_subset h k ?_)
  rw [uIcc_of_le zero_le_one] at ht
  rw [segment_eq_image']
  exact ⟨t, ht, by simp⟩

theorem UCAt.slope_factor (h : UCAt k (fun y => (v y, d y)) x)
    (hc : Cv (v x, d x) (a, 0)) (hf : CAt 1 f a) :
    Ev ((fun y => f (v y + d y) - f (v y)) =ᶠ[𝓝 x]
      fun y => slopeMap f (v y, d y) (d y)) := /-impl-/ by
  evt [h.continuous, hc.ev hf.slope_germ.eventually_nhds] with hc he
  exact EventuallyEq.symm (hc.eventually he)

end

namespace Gauge
open scoped EO

variable [Axes X ι] [FiniteDimensional ℝ E] {G : Gauge} {c : ℋ (ι → ℝ)} {m : Mask ι} {s : ℋ ℝ}

theorem Drift.post_smooth_cv (hu : G.Drift k u x c 1 m) (cu : Cv (u x) a) (hf : CAt k f a) :
    G.Sym k (fun y => f (u y)) x c 1 m := /-impl-/ by
  let := Axes.ofBasis (Module.finBasis ℝ E)
  exact (CvJet.fixed hf cu).sym.of_ordinary.comp hu.fits_one

theorem Sym.compare_cv [CompleteSpace F]
    (h : G.Sym k (fun y => u y - v y) x c s m)
    (hu : G.Drift k u x c 1 m) (hv : G.Drift k v x c 1 m)
    (cu : Cv (u x) a) (cv : Cv (v x) a) (hf : CAt (k+1) f a) :
    G.Sym k (fun y => f (u y) - f (v y)) x c s m := /-impl-/ by
  have pair := hv.prodMk (hu.sub hv)
  have hc : Cv (v x, u x - v x) (a, 0) := cv.prodMk_nhds (by simpa using cu.sub cv)
  have hs := pair.post_smooth_cv hc hf.slope_smooth
  simpa only [one_mul, add_sub_cancel] using
    (hs.eval h).congr (pair.uc.slope_factor hc (hf.lower (by enat_omega)))

end Gauge

end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors
