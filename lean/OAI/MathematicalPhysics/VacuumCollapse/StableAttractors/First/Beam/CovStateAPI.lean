module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovState
import Mathlib.MeasureTheory.Integral.DominatedConvergence -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam.CovStatePrices -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.StatPriceAPI -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FirstStatToneAux -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.BandT -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Torus.SobFourierCoeff

-- internal

/-!
# State lemmas for [V] D1

The two main operations on a track:

* Spatial synthesis, including the plain Fourier synthesis used
  to define the state price. See `sPrice_listen` (analysis),
  `SPrice.castRow` (synthesis).
* Duhamel solving an ODE with skew-Hermitian generator.
  Frequency cap and prices preserved.

See `State` for definitions.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam

set_option autoImplicit false

open scoped Dominance StableAttractors.Price
open Torus Stat
open scoped ComplexConjugate

-- begin internal

open MeasureTheory
open scoped Real
open Propagator (duh)

-- end internal

section

variable {M : ℕ}

theorem listen_eq {f : X 4 → Audio} (M : ℕ) (hf : CPer f) (t : ℝ) (i : Slot M) :
    listen M f t i = fc (fun x => f (X.cons t x) i.2) (k i) := /-impl-/ by
  rw [listen_apply M hf]
  rfl

theorem march_deriv {g : Gen M} (hg : Continuous g) (s : ℝ)
    {f : Track M} (hf : Continuous f) {t : ℝ} (ht : |t| < 2.8) :
    HasDerivAt (march g s f) (act (g t) (march g s f t) + f t) t := /-impl-/ by
  rw [march_eq hg hf]
  simp only [reel_eq ht.le]
  exact (Propagator.duh_deriv hg s t hf).congr_of_eventuallyEq
    ((reel_local ht).fun_comp (duh g s f))

theorem march_unique {g : Gen M} (hg : Continuous g)
    {f : Track M} (hf : Continuous f) (s : ℝ) (u : Track M) (hu : u s = 0)
    {t : ℝ} (ht : |t| ≤ 2.8)
    (hd : ∀ r ∈ Set.uIcc s t, HasDerivAt u (act (g r) (u r) + f r) r) :
    march g s f t = u t := /-impl-/ by
  rw [march_eq hg hf, Propagator.solution hg hf hd, hu]
  simp [reel_eq ht, ← actL_apply]

theorem march_continuous {P : Type} [TopologicalSpace P]
    {g : P → Gen M} {f : P → Track M}
    (hg : Continuous (Function.uncurry g))
    (hf : Continuous (Function.uncurry f)) (s : ℝ) :
    Continuous (Function.uncurry fun p => march (g p) s (f p)) := /-impl-/ by
  have hg' p : Continuous (g p) := hg.comp (continuous_const.prodMk continuous_id)
  have hf' p : Continuous (f p) := hf.comp (continuous_const.prodMk continuous_id)
  simp only [fun p => march_eq (hg' p) (hf' p), duh]
  have hr : Continuous (fun p : P × ℝ => reel p.2) :=
    reel_spec.1.continuous.comp continuous_snd
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ hr
  apply continuous_act
  · exact (Propagator.continuous hg).comp
      (continuous_fst.fst.prodMk (continuous_snd.prodMk (hr.comp continuous_fst)))
  · exact hf.comp (continuous_fst.fst.prodMk continuous_snd)

theorem listen_continuous (M : ℕ) {P : Type} [TopologicalSpace P]
    {f : P → X 4 → Audio}
    (hf : Continuous (Function.uncurry f)) (hp : ∀ p, Per (f p)) :
    Continuous (Function.uncurry fun p => listen M (f p)) := /-impl-/ by
  have e p : CPer (f p) := ⟨hf.comp (continuous_const.prodMk continuous_id), hp _⟩
  simp_rw [listen_apply M (e _)]
  refine continuous_pi fun i => continuous_param_fc ?_ _
  exact (continuous_apply i.2).comp (hf.comp
    (continuous_fst.fst.prodMk (X.continuous_cons.comp (continuous_fst.snd.prodMk continuous_snd))))

end

variable {M : ℋ ℕ} {K : Scale} {d e l : ℝ} {m : Mode}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable {P A B : ℋ Type} [∀ [Cur], Fintype A] [∀ [Cur], Fintype B]
variable [∀ [Cur], Nonempty P] [∀ [Cur], Nonempty A] [∀ [Cur], Nonempty B]
variable {b : ℋ (Slot M → X 4 → E)} {f : ℋ (P → A → B → Track M)}

theorem SPrice.uc
    (h : SPrice K d m e f) (n : ℕ) :
    Ev (∀ p i j, ContDiff ℝ n (f p i j)) := /-impl-/
  Ev.forall_dep.mpr fun p => Ev.forall_dep.mpr fun i => Ev.forall_dep.mpr fun j =>
    (score_of_band ((h.band p i j).mono le_rfl (le_max_right 0 _)) (le_max_left ..)).uc n

lemma SPrice.to_cont (h : SPrice K d m e f) : Ev (∀ p i j, Continuous (f p i j)) := /-impl-/
  (h.uc 0).mono fun h p i j => (h p i j).continuous

/-- Spatial Fourier analysis. -/
theorem sPrice_listen
    {u : ℋ (P → A → B → X 4 → Audio)}
    (hd : 0 ≤ d) (hM : K.Bd d (Nat.cast (R := ℝ) M)) (hm : m ≠ .sup) (h : PriceT K 0 d m e u) :
    SPrice K d m e (fun p i j => listen M (u p i j)) := /-impl-/ by
  rw [← add_zero e]
  exact cast_listen h ⟨hd, hM⟩ hm (voiced_plain K M) (.inl rfl)

/-- Synthesis with slow-symbol beams. With sufficiently large row support frequency one can set the
lower exponent `r=d`. Otherwise take `r=0`. -/
theorem SPrice.castRow (h : SPrice K d m e f)
    (hd : 0 ≤ d) (hM : K.Bd d (Nat.cast (R := ℝ) M)) (hm : m ≠ .sup) (hb : Voiced K b l)
    {r : ℝ} (hr : r = 0 ∨ (r = d ∧ High K d b)) :
    PriceT K r d m (e + l) (fun p i j => castRow b (f p i j)) := /-impl-/ by
  refine (cast_listen h ⟨hd, hM⟩ hm hb hr).congr ?_
  evt [h.tone.cper] with hp
  funext p i j
  rw [listen_chorus _ (hp ..)]

/-- Slab input improves to slice price. -/
theorem SPrice.march_slice (h : SPrice K d .slab e f)
    (hd : 0 ≤ d) (hM : K.Bd d (Nat.cast (R := ℝ) M))
    {g : ℋ (Gen M)} (hg : Powered K d g)
    {s : ℋ ℝ} (hs : Ev (|s| ≤ Real.pi)) :
    SPrice K d .slice e (fun p i j => Beam.march g s (f p i j)) := /-impl-/ by
  have rm : Room K d M := ⟨hd, hM⟩
  refine sPrice_of_sing rm (by decide)
    (fun p i j => (score_of_band (h.band p i j) hd).driven rm hg hs)
    (fun t => ⟨Ev.all fun _ _ _ => sing_cper _, fun e => (nomatch e), fun _ p => ?_,
      fun e => (nomatch e), fun e => (nomatch e)⟩)
  have hC : K.Bd 0 (ports * (2 * π)) := by dominance only
  refine fit_cost ((hC.mul (ToneT.slab_iff.mp h.tone |>.2 p)).mono (by price)) ?_
  evt [hg.cont, hg.skew, h.to_cont, h.tone.cper, hs] with hg sk hf hc hs
  have hp := ports_nonneg
  refine ⟨rss_nonneg _, rss_le_mul _ (by positivity) fun i => ?_⟩
  rw [Real.norm_of_nonneg (mass_nonneg _), Real.norm_of_nonneg (mass_nonneg _)]
  exact (mass_sing _).trans (rss_march hg (hf ..) sk (hc ..) hs t)

/-- Duhamel preserves prices (excluding sup). -/
theorem SPrice.march (h : SPrice K d m e f)
    (hd : 0 ≤ d) (hM : K.Bd d (Nat.cast (R := ℝ) M)) (hm : m ≠ .sup)
    {g : ℋ (Gen M)} (hg : Powered K d g)
    {s : ℋ ℝ} (hs : Ev (|s| ≤ Real.pi)) :
    SPrice K d m e (fun p i j => Beam.march g s (f p i j)) := /-impl-/ by
  have rm : Room K d M := ⟨hd, hM⟩
  by_cases h' : m = .slab
  · subst m
    have h := h.march_slice hd hM hg hs
    exact ⟨h.band, h.tone.toSlab⟩
  refine sPrice_of_sing rm h' (fun p i j =>
    (score_of_band (h.band p i j) hd).driven rm hg hs) fun t => ?_
  have hl : K.Bd 0 (reel t - s) := by
    have hr : Ev (|reel t| ≤ π) := Ev.all (reel_spec.2.2.2 t)
    dominance only [hs, hr]
  refine ((tone_duh hm hg h.to_cont (h.sing h') hl).mono (by price)).congr ?_
  evt [hg.cont, h.to_cont] with hg hf
  funext p i j
  rw [march_eq hg (hf ..)]

/-- Taking the skew part of a quantized slow symbol gives an admissible generator. -/
theorem powered_spatial
    (hd : 0 ≤ d) (hM : K.Bd d (Nat.cast (R := ℝ) M))
    {b : ℋ (Slot M → X 4 → Audio)} (hb : Voiced K b d) :
    Powered K d (skew (spatial b)) := /-impl-/ by
  have rm : Room K d M := ⟨hd, hM⟩
  exact (hb.carrier rm).1.powered rm (Ev.all (skew_id _)) (hb.carrier rm).2

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Beam
