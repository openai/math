module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.AuroraWeatherLaw
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.ArrayMint

/-!
# Pure sector weather tests

For ADS dann (transmission step with pure yaw). We isolate one yaw
harmonic, with no other clocks, in a joint G/E waveform. Under full
stability, weather and gate criteria we can read out this component
and operate on it separately. In particular the Weather Still
multipliers (including the calibration multipliers) are available
on its amplitudes. And, the older moves act.

The statements here are on scalar amplitudes, so they can be applied to
each matrix component. Handling many modes as a whole, and handling
the DC sector, are separate.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Raw Place Aurora Aurora.Weather
open scoped ArrayFast

attribute [local instance 1001] AddCommGroup.toAddCommMonoid

section

variable [Request] [Design] [Forecast] [Zoom] [Size]

/-- Film supported on a single yaw harmonic, with blanks for all other labels. -/
def snowfall (b : Book) (η : K) (z : Air × K4 → KC) : Film b.page :=
  fun p => KC.wave (η * chi p.2.1) * z (p.1,p.2.2)

variable [Socket]

theorem Aurora.Weather.hail_eq (b : Book) (η : K) :
    hail b η = enc 0 0 η := by
  funext i
  unfold hail
  obtain ⟨q | (_ | q), rfl⟩ := (G.dial b.page).surjective i
  · rw [enc_left,Pi.single_eq_of_ne]
    · simpa only [enc_zero,Pi.zero_apply] using (enc_left (m := b.page) 0 0 0 q)
    · simp
  · rw [enc_none,Pi.single_eq_same]
  · rw [enc_some,Pi.single_eq_of_ne]
    · simpa only [enc_zero,Pi.zero_apply] using (enc_some (m := b.page) 0 0 0 q)
    · simp

omit [Socket] in
theorem snowfall_eq (b : Book) (η z) :
    snowfall b η z = fun p => waveZ (hail b η) p.2.1 * z (p.1,p.2.2) := by
  funext p
  rw [snowfall,waveZ,hail,pairZ_pi,Fintype.sum_eq_single (G.dial b.page (.inr none))]
  · rw [Pi.single_eq_same,pairZ_k]; rfl
  · intro i ne; rw [Pi.single_eq_of_ne ne,pairZ_zero_left]

namespace Office
variable {b : Book} (o : Office b) (s : Show o.toJar) (τ : Season) (g : Gate b.page)

/-- Waveforms with a gate imposed. -/
abbrev bath : Space (Site (Fin (G.dim b.page))) :=
  fun y => o.space s τ y ∧ g.Holds y

/-- Single harmonic space. -/
def coeff (η : K) : Space (Air × K4) :=
  fun z => o.bath s τ g (snowfall b η z)

/-- Extraction, closure and compatibility at the pulse tones. -/
structure Powder : Prop where
  extract {y η} : o.bath s τ g y → IntK η →
    o.coeff s τ g η (fun p => Clock.mode (fun q => y (p.1,q)) (hail b η) p.2)
  stable (η) : (o.coeff s τ g η).Stable
  fresh {η z} : IntK η → η ≠ 0 → o.coeff s τ g η z → z ≠ 0 →
    Snow b η ∧ ∀ a, Fresh o.a η (fun X => z (a,X))
  still {η z f} : IntK η → η ≠ 0 → Still b f → o.coeff s τ g η z →
    o.coeff s τ g η (Function.uncurry f * z)
  echo {η z} : IntK η → η ≠ 0 → o.coeff s τ g η z →
    ∀ {e : Reel} {q u cost W P} {m : DSL.Move},
      Gust b e → e.Quality q u cost → DSL.BasisSet P → e.Installed W P → e.band ≤ W →
      (∀ c, P c → o.bath s τ g (fun p => c () (p.1,p.2.2))) →
      m.Legal e.band →
      o.coeff s τ g η (fun p => m.op (e.rule () p.1) (fun X => z (p.1,X)) p.2)

end Office
end

class SnowTheory [Request] [Design] [Forecast] : Prop where
  powder [Zoom] [Size] [Socket] {b : Book} {o : Office b} {s : Show o.toJar} {τ : Season}
      {g : Gate b.page} :
    Dawn o.a → s.Sound → o.Mint s τ → G.Wx.Covers (G.Wx.warm b.yr) (o.scopes s τ) →
    g.Valid s.canvas → (∀ a θ X, g.axis (a,θ,X) ↔ g.axis (0,0,X)) →
    (o.bath s τ g).Full o.wide → (∀ {y}, o.bath s τ g y → ∀ j, o.bath s τ g (Site.dx j y)) →
    o.Powder s τ g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine
