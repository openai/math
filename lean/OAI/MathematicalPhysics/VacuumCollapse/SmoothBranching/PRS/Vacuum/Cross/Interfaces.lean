module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.DCloseAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.D.Err.Input
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stat.Peers

/-!
# Crossing between nearby frequencies on the vacuum path

For independence we use the vacuum construction V.D along paths where
the macro data and demands may eventually change without bound. This
entails changing the large frequency too. The pre-solution isn't required
to vary continuously or even approximately continuously with frequency
(note the dyadic jumps). Instead we connect *two* waves produced at
nearby frequencies by a path of waves having the same moderate-residual
estimates. This module gives the interface.

We work with the explicit statistical recipe (`Engine`). The main
alignment hypothesis (`Accord`) concerns only its leading wave.
Conclusion (`Segment`, `API.mix`): a path in two polynomial pieces,
maintaining `Yield`.

Also included: convenience lemmas pulling back high-probability estimates.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Cross

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix

open Ultra Stat Stat.D Render Filter
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

/-- One endpoint is set up for the V.D estimates. -/
def Stationed [Freq] (ag δ : ℝ) (d : Hy Core) (P : Hy ℕ)
    (e : Family (Err.Engine NoiseSlot)) : Prop :=
  ∃ x : Err.Plan, x.ag = ag ∧ @x.R = @P ∧ Err.Stage x δ e d

/-- Alignment of leading waves, coupling noises via `ρ`.

For batches of parts inputs at the two frequencies such that
the controls (launch and through-knee sum) agree, with high probability
the leading waves on these inputs agree up to cost `-1.80`. -/
def Accord (f g : Freq) (δ : ℝ) (d : Hy Core) (P : Hy ℕ)
    (e : Family (Err.Engine (@NoiseSlot f _))) (e' : Family (Err.Engine (@NoiseSlot g _)))
    (ρ : Family (@NoiseSlot f _ → @NoiseSlot g _)) : Prop :=
  ∀ {I : Hy Type} [∀ [UIdx], Nonempty I] (U U' : Family (I → Parts)),
    @Batch f I d δ U → @Batch g I d δ U' → BatchLoops P U → BatchLoops P U' →
    Ev (∀ i, Err.controls f.N (U i) = Err.controls g.N (U' i)) →
    ∀ᶠ (ω : Family (@Dice g)) in @odds g, ∀ (i : Family I) (z : Hy (V 4)),
      dist ((e.master f.N d (U i)).readA (fun k => ω (ρ k)) z)
        ((e'.master g.N d (U' i)).readA ω z) ≲[@subpow g] g.N ^ (-1.80 : ℝ)

/-- A segment of the path. `Yield` at bounded parameters, with a common
baseline leading wave `A₀`. -/
structure Segment [Freq] (C : Hy Calendar) (t : Tune) (d : Hy Core) (P : Hy ℕ)
    (A₀ : Hy Tensor) (X : Hy (ℝ → Y → Tensor)) : Prop where
  poly : ∃ n : ℕ, Ev (∀ s, LinePoly n (X s))
  curve : ∃ n : ℕ, Ev (∀ y, Curve n (fun s => X s y))
  echo : Ev (∀ j : ℤ, (P : ℤ) ∣ j → ∀ s y, X s (scroll j y) = scroll j (X s y))
  yield ⦃s : Hy ℝ⦄ ⦃y : Hy Y⦄ : s ≲ 1 → BudgetY C t d bottomLevel y →
    ∃ A : Hy Tensor, Yield d t.ag t.δ (cropFreq Freq.N t.beta)
      (crop (cropFreq Freq.N t.beta) y) (X s y) A A₀

/-- High probability of connecting the endpoints through two segments,
at the first frequency, using the first endpoint's zero-input leading
wave. The endpoint expression is `act` (as in `Stat/D/Catalog`) at
the respective frequency, recipe and noise. -/
class API : Prop where
  mix {f g : Freq} {C : Hy Calendar} {t : Tune} {d : Hy Core} {P : Hy ℕ}
      {e : Family (Err.Engine (@NoiseSlot f _))} {e' : Family (Err.Engine (@NoiseSlot g _))}
      {ρ : Family (@NoiseSlot f _ → @NoiseSlot g _)} :
    @Later f → Calendar.Good C → t.Good → Ev (d ∈ C.K) → Ev (C.p ∣ P) →
    Ev (f.N ≤ g.N ∧ g.N ≤ 2 * f.N) →
    @Stationed f t.ag t.δ d P e → @Stationed g t.ag t.δ d P e' →
    Ev (Function.Injective ρ) → Accord f g t.δ d P e e' ρ →
    ∀ᶠ (ω : Family (@Dice g)) in @odds g, ∃ X X' : Hy (ℝ → Y → Tensor),
      @Segment f C t d P ((e.master f.N d 0).readA (fun k => ω (ρ k))) X ∧
      @Segment f C t d P ((e.master f.N d 0).readA (fun k => ω (ρ k))) X' ∧
      Ev (X 0 = (fun y => (e.master f.N d (crop (cropFreq f.N t.beta) y)).X f.N
            (fun k => ω (ρ k))) ∧
          X 1 = X' 0 ∧
          X' 1 = (fun y => (e'.master g.N d (crop (cropFreq g.N t.beta) y)).X g.N ω))

/-! ## High probability pullback -/

open MeasureTheory

theorem gaussLaw_inj {I J : Type} [Fintype I] [Fintype J]
    {ρ : I → J} (h : Function.Injective ρ) :
    MeasurePreserving (fun ω i => ω (ρ i)) (gaussLaw J) (gaussLaw I) := by
  classical
  let p : J → Prop := (· ∈ Set.range ρ)
  let : Fintype (Subtype p) := Subtype.fintype p
  let e : I ≃ Subtype p := Equiv.ofInjective ρ h
  exact ((measurePreserving_piCongrLeft (fun _ => gaussOne) e).symm _).comp <|
    measurePreserving_fst.comp <|
    measurePreserving_piEquivPiSubtypeProd (fun _ => gaussOne) p

variable {I J : Hy Type} [∀ [UIdx], Fintype I] [∀ [UIdx], Fintype J] {D : Hy ℝ}

theorem tendsto_gauss {r : Family ((J → ℝ) → I → ℝ)}
    (h : Ev (MeasurePreserving r (gaussLaw J) (gaussLaw I))) :
    Tendsto (fun ω : Family (J → ℝ) => (r ω : Family (I → ℝ))) (gauss J D) (gauss I D) := by
  intro B hb q
  obtain ⟨S,hs,hb⟩ := hb q
  refine ⟨r ⁻¹' S, ?_, fun ω hω => hb (r ω) hω⟩
  filter_upwards [hs,h] with _ hs h
  exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (h.measure_preimage_le (Sᶜ))) hs

theorem tendsto_gauss_inj {ρ : Family (I → J)} (h : Ev (Function.Injective ρ)) :
    Tendsto (fun ω : Family (J → ℝ) => (fun i => ω (ρ i) : Family (I → ℝ))) (gauss J D) (gauss I D) :=
  tendsto_gauss (r := fun ω i => ω (ρ i)) (h.mono gaussLaw_inj)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Vacuum.Cross
