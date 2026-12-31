module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BRawClock
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisFourier
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.ChirpPair.KCloud
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# One-dimensional clock operations

For use compiling ordinary pen responses. In particular, we need the
waveform expansions to be compatible with oscillator inversion on mask
and tile clocks. One ingredient will be the frequency multiplier 1/j.
(See ADS bchirp on slots and profile closure.)

* Use `Clock.flat` to work directly with a scalar clock in dimension one,
  with helpers for reindexing.
* `Clock.pan`, `Clocks.pan`: the multiplier via explicit panning of
  the clock.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext

set_option autoImplicit false

@[expose] public section

noncomputable section

open ZoomCalc

variable [Zoom] {i X R : Type}

/-! ## Scalar clocks -/

namespace Clock

theorem liftsOn_inv_coord [Finite i] (j : i) :
    LiftsOn (fun κ : Clock i => (κ j)⁻¹) (lattice i) := by
  have h : LiftsOn (fun κ : Clock i => κ j) (lattice i) := LiftsOn.id.apply j
  refine (h.mul (((h.mul h).max (.const 1)).inv ?_)).congr ?_
  · exact fun _ _ => ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  · intro κ hk
    beta_reduce
    have hj := cartInt_k.mp (cartInt_pi.mp hk j)
    by_cases he : κ j = 0
    · rw [he, inv_zero, zero_mul]
    have hle : 1 ≤ κ j * κ j := by
      rcases lt_or_gt_of_ne he with hn | hp
      · have hny := hj.add_one_le .zero hn
        nlinarith
      · have hpy := IntK.zero.add_one_le hj hp
        nlinarith
    rw [max_eq_left hle, mul_inv, mul_inv_cancel_left₀ he]

/-- Constant vector; identify scalar with clock in dimension one. -/
def flat (t : K) : Clock i :=
  fun _ => t

@[simp] theorem flat_apply (t : K) (j : i) : flat t j = t := rfl

theorem cartInt_of_intK [Finite i] {k : K} (hk : IntK k) : CartInt (flat (i := i) k) :=
  cartInt_pi.mpr fun _ => cartInt_k.mpr hk

theorem periodic_flat [Finite i] {f : Clock i → X} (h : PeriodicZ f) :
    PeriodicZ (fun t => f (flat t)) :=
  fun x k hk => h (flat x) (flat k) (cartInt_pi.mpr fun _ => hk)

theorem lifts_flat [Finite i] : Lifts (flat (i := i)) :=
  LiftsOn.pi (fun _ => LiftsOn.id)

variable [Subsingleton i]

theorem flat_eta (j : i) (t : Clock i) : flat (t j) = t :=
  funext fun _ => congrArg t (Subsingleton.elim ..)

theorem cartInt_iff (j : i) {k : Clock i} : CartInt k ↔ IntK (k j) := by
  refine ⟨fun h => cartInt_k.mp (cartInt_pi.mp h j), fun h => ?_⟩
  rw [← flat_eta j k]
  exact cartInt_of_intK h

theorem wave_eq (j : i) (k t : Clock i) : waveZ k t = KC.wave (k j * t j) := by
  let := Fintype.ofFinite i
  rw [waveZ, pairZ_pi, Fintype.sum_eq_single j, pairZ_k]
  exact fun _ h => (h (Subsingleton.elim ..)).elim

theorem reindex_flat (j : i) : Cart.Reindex (flat (i := i)) := by
  let σ : ((_ : i) × Unit) ≃ Unit :=
    ⟨Sigma.snd, fun a => ⟨j, a⟩, fun ⟨u, _⟩ => by cases Subsingleton.elim j u; rfl, fun _ => rfl⟩
  exact ⟨σ, fun _ _ => rfl⟩

theorem periodic_iff (j : i) {f : Clock i → X} :
    PeriodicZ f ↔ PeriodicZ (fun t => f (flat t)) := by
  refine ⟨periodic_flat, fun h x k hk => ?_⟩
  rw [← flat_eta j x, ← flat_eta j k]
  exact h (x j) (k j) (cartInt_pi.mp hk j)

variable [IntegrationTheory]

theorem unitZ_flat (j : i) {B S : Type} [AddCommGroup B] [Module K B] [Prices B]
    [Arcs B] [Cart B] [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    {f : Clock i → B} (hf : Lifts f) :
    integralZ unitZ f = ∫ᶻ t, f (flat t) ∂unitZ :=
  (unitZ_reindex (reindex_flat j) (hf.restrict _)).symm

theorem fourierCoeffZ_flat (j : i) {f : Clock i → KC} (hf : Lifts f) (k : Clock i) :
    fourierCoeffZ f k = fourierCoeffZ (fun t => f (flat t)) (k j) := by
  rw [fourierCoeffZ_apply, fourierCoeffZ_apply, unitZ_flat j]
  · simp only [wave_eq j, flat_apply, Pi.neg_apply]
    simp only [waveZ, pairZ_k]
  · exact ((LiftsOn.const (-k)).pairZ LiftsOn.id).wave.mul hf

end Clock

/-! ## Panning a clock -/

namespace Clock

/-- Pan the profile around a clock (we'll use one-component clocks).
Kernel given by a centered sawtooth on the circle. Scaled to yield the
multiplier `1/j` rather than `1/(2π i j)` on frequency `j`. -/
def pan (f : Clock i × X → KC) (z : Clock i × X) : KC :=
  KC.I * 2 * K.pi *
    ∫ᶻ t : K in 0..1, ((t : KC) - 1/2) * f (z.1 + flat t, z.2)

theorem pan_congr {Y : Type} {f : Clock i × X → KC} {g : Clock i × Y → KC}
    {t t' : Clock i} {x : X} {y : Y}
    (h : ∀ u, f (t + flat u, x) = g (t' + flat u, y)) :
    pan f (t, x) = pan g (t', y) := by
  simp only [pan, h]

theorem pan_zero {f : Clock i × X → KC} {x : X} (h : ∀ u, f (u, x) = 0) (t : Clock i) :
    pan f (t, x) = 0 := by
  simp only [pan, h, mul_zero, integralZ_zero]

theorem lifts_pan [IntegrationTheory] [Reps X R] {f : Clock i × X → KC} (hf : Lifts f) :
    Lifts (pan f) := by
  unfold pan
  refine .mul (.const _) (liftsOn_boxZ (.const _) (.const _) ?_)
  unfold Function.uncurry
  refine .mul (.sub (.ofK (.snd .id)) (.const _)) (.post ?_ hf)
  refine .pair (.add (.fst (.fst .id)) ?_) (.snd (.fst .id))
  exact LiftsOn.pi (fun _ => .snd .id)

open ChirpPair

theorem Periodic.pan [Finite i] {f : Clock i × X → KC} (hp : Periodic f) :
    Periodic (pan f) := by
  intro x t k hk
  exact pan_congr fun u => by rw [add_right_comm]; exact hp x _ _ hk

variable [Subsingleton i] [IntegrationTheory] [Reps X R]

theorem mode_flat (j : i) {f : Clock i × X → KC} (hf : Lifts f) (k : Clock i) (x : X) :
    mode f k x = fourierCoeffZ (fun t => f (flat t, x)) (k j) :=
  fourierCoeffZ_flat j (LiftsOn.post (.pair .id (.const x)) hf) k

variable [CloudTheory]

theorem mode_pan (j : i) {f : Clock i × X → KC} (hf : Lifts f) (hp : Periodic f)
    {k : Clock i} (hk : CartInt k) (x : X) :
    mode (pan f) k x = mode f k x / (k j : KC) := by
  let c : KC := KC.I * 2 * K.pi
  let g := fun t => f (flat t, x)
  have hg : Lifts g := .post (.pair lifts_flat (.const x)) hf
  rw [mode_flat j (lifts_pan hf), mode_flat j hf]
  change fourierCoeffZ (fun t => c • circlePrimitive g t) _ = _
  rw [fourierCoeffZ_smul, CloudTheory.coeff_circle hg (periodic_flat (hp x))
    ((cartInt_iff j).mp hk)]
  have hc : c ≠ 0 := by simp [c, KC.I_ne_zero, K.pi_ne_zero]
  rw [smul_eq_mul, mul_inv, mul_assoc c⁻¹, mul_inv_cancel_left₀ hc, div_eq_mul_inv]
  exact mul_comm _ _

theorem mean_pan (j : i) {f : Clock i × X → KC} (hf : Lifts f) (hp : Periodic f) :
    mean (pan f) = 0 := by
  rw [← mode_DC]
  funext x
  rw [mode_pan j hf hp .zero, Pi.zero_apply, KC.ofK_zero, div_zero]
  rfl

end Clock

namespace Clocks

variable {α : Type} {ι : α → Type} [DecidableEq α]

/-- Pan at an axis. -/
def pan (a : α) : (Clocks ι × X → KC) → Clocks ι × X → KC :=
  act a (fun _ => Clock.pan)

theorem focus_pan (a : α) (f : Clocks ι × X → KC) (θ) :
    focus a (pan a f) θ = Clock.pan (focus a f θ) :=
  focus_act (op := fun _ => Clock.pan) (fun _ _ => rfl) f θ

theorem Free.pan {s : Set α} {a : α} {f : Clocks ι × X → KC}
    (h : Free s f) (ha : a ∉ s) : Free s (pan a f) :=
  fun b hb => (h b hb).act (by rintro rfl; exact ha hb) (fun _ _ => rfl)

end Clocks

namespace Pen

omit [Zoom] in
theorem liftsOn_update {α : Type} [DecidableEq α] {D E : α → Type}
    [∀ a, Reps (D a) (E a)] [Reps X R] {S : Set X}
    {f : X → ∀ a, D a} {a} {g : X → D a} (hf : LiftsOn f S) (hg : LiftsOn g S) :
    LiftsOn (fun x => Function.update (f x) a (g x)) S := by
  refine .pi fun b => ?_
  obtain rfl | h := eq_or_ne b a
  · simpa only [Function.update_self] using hg
  · simpa only [Function.update_of_ne h] using hf.apply b

open Clocks

theorem lifts_focus {α : Type} {ι : α → Type} [DecidableEq α]
    {B S : Type} [Reps X R] [Reps B S] {f : Clocks ι × X → B}
    (hf : Lifts f) (a : α) (θ) : Lifts (focus a f θ) :=
  LiftsOn.post (p := f) (.pair (liftsOn_update (.const θ) (.fst .id)) (.snd .id)) hf

end Pen

namespace Clocks

theorem lifts_pan [IntegrationTheory] {α : Type} {ι : α → Type} [DecidableEq α]
    [Reps X R] {f : Clocks ι × X → KC} (hf : Lifts f) (a : α) :
    Lifts (pan a f) := by
  let g : Clock (ι a) × (Clocks ι × X) → KC :=
    fun z => f (Function.update z.2.1 a z.1, z.2.2)
  have hg : Lifts g :=
    LiftsOn.post (p := f)
      (.pair (Pen.liftsOn_update (.fst (.snd .id)) (.fst .id)) (.snd (.snd .id))) hf
  change Lifts (fun z : Clocks ι × X => Clock.pan g (z.1 a, z))
  exact .post (.pair (.apply (.fst .id) a) .id) (Clock.lifts_pan hg)

end Clocks

theorem Clocks.only_pan [IntegrationTheory] [ChirpPair.CloudTheory]
    {α : Type} {ι : α → Type} [LinearOrder α] [∀ a, Finite (ι a)] [Reps X R]
    {a : α} [Subsingleton (ι a)] (j : ι a)
    {f : Clocks ι × X → KC} (hf : Lifts f) (h : Free (Set.Iio a) f)
    (hp : ∀ θ, Clock.Periodic (focus a f θ)) :
    Only a (pan a f) := by
  refine only_iff.mpr ⟨h.pan (lt_irrefl _), fun θ => ?_⟩
  rw [focus_pan]
  exact Clock.mean_pan j (Pen.lifts_focus hf a θ) (hp θ)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext
