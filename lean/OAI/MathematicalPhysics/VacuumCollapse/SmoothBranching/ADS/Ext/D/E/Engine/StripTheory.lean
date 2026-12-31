module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Array
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.GraftVent

/-!
# Earlier-wave transmission for an ERA film

High-level specialization of the pulse transmission theorem, ADS
dann, for grammar preservation in the era. Apply this to a microscopic
test on the **full Fourier modes**: for each harmonic the singular
integral movement is nonstationary in the earlier ruling, after a
single linear-carrier demodulation one sees a holomorphic arc, and we
also have cheap access to spectral probes localizing the speed of that
demodulation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

public section

open ZoomCalc DSL Aurora.Weather

class StripTheory : Prop where
  moves [Request] [Design] [Forecast] [Size] [Zoom] {m : Menu}
    {V : Space (Engine.Site (Fin (G.dim m)))} {w} {p : Reel}
    {q η cost} {P} {W} {y : Film m}
    {u : Engine.Site (Fin (G.dim m)) → K} {r s} :
    V.Stable →
    (∀ ⦃z⦄, V z → Film.Regular w z) →
    (∀ ⦃z⦄, V z → ∀ i, V (Site.dx i z)) →
    p.Quality q η cost → BasisSet P → p.Installed W P → p.band ≤ W →
    (∀ ⦃c z⦄, P c → V z → V (fun (a,h,x) => c () (a,x) * z (a,h,x))) →
    V y → Pace p r s → LiftsOn u {z | CartInt z.2.1} →
    (∀ k, CartInt k → ∀ a, Tests p r s (fun v x => u (v,k,x))
      (Clock.mode (fun l => y (a,l)) k)) →
    (∀ n ζ t, UniformZ p.band ζ →
      (∀ x, ζ x ≠ 0 → x ∈ Set.Icc (1/2) 2) → t ≠ 0 →
      ∀ ⦃z⦄, V z → ∃ b, V b ∧ ∀ k, CartInt k → ∀ a x,
        Clock.mode (fun l => b (a,l)) k x =
          probe p n ζ t a x (u (a,k,x)) * Clock.mode (fun l => z (a,l)) k x) →
    ∀ {f : Move}, f.Legal p.band →
      V (fun (a,h,x) => f.op (p.rule () a) (fun s => y (a,h,s)) x)

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
