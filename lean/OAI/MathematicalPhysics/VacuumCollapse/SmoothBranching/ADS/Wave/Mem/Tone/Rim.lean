module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WGeo.Prime
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.LowTame

/-!
# Cusp input for ordinary membranes

Reflecting proof, ADS hcell. Express the primary optical profile by
a function of height, with conormal regularity at the plume scale.
In particular we use

* an absolute bound on the slope variation (though the scale for
  pointwise derivatives gets bad near height zero),
* a conormal arc radius to control differentiating errors in the
  inclination parameter, paying only the natural scale cost,
* a power error relative to the wedge with `K`-dependent opening.

Use a function defined in a neighborhood of the height interval to
make endpoint derivatives uncomplicated.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc WGeo

variable [Request] [Design] [Book] [Block] [Loom] [Prime]

structure Rim (F : K → K) : Prop where
  polar (n : KS2) : Prime.stem.W n = F (n.val 2)
  lifts : LiftsOn F (Set.Icc (-1 - mon 4) (1 + mon 4))
  arc {z} : |z| ≤ 1 → Arc (fun t => F (z + (|z| + plume)*t))
  even {z} : |z| ≤ 1 → F (-z) = F z
  value {z} : |z| ≤ 1 → |F z| ≤ K.real (10000*p₀)
  slope {z} : |z| ≤ 1 → |difZ F z 1| ≤ K.real (10000*p₀)
  variation : (∫ᶻ z in (-1)..1, |iterZ 2 F z 1|) ≤ K.real (10000*p₀)
  conormal {z} : |z| ≤ 1 → ∀ i : ℕ, i ≤ 3 →
    (|z| + plume)^i * iterZ (i+1) F z 1 ≲ₖ[haze] 1
  wedge : ∃ P, P - K.real (book.factor * book.jump) ≺ₖ 1 ∧ ∀ z, |z| ≤ 1 →
    Price (1/10) (F z - F 0 + P * |z|)

class RimTheory : Prop where
  spec : ∃ F, Rim F

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Tone
