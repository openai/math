module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.ShearAmplifier.Cell.Pulse


open OAI.Analysis.AsymptoticField.AnalyticDisc OAI.Analysis.AsymptoticField.SeparatedParameters
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.ShearAmplifier.Cell

open Analysis.AsymptoticField Set
open Real (exp)
open scoped FastCol

open scoped Estimates Costs

variable [Scale]

/-!
## Edge observation

Means, extension, pairing comparison, and required collapse estimates.
The modulation on the mean removes a possibly very large *shift*, which
doesn't affect the center system except through tangential frequency.
-/

section
open Side

/-- Outer rim of the central period, where far charge can contribute. -/
def outer := {y ∈ band | ‖y‖ = 1}

def Silent (f : Row) := ∀ y ∈ outer, f y = 0

lemma Loop.loopStar {g : Row} (hg : Loop g) : Loop (fun x => star (g x)) :=
  ⟨hg.ni.star, fun x => congrArg star (hg.periodic x)⟩

lemma Loop.band_avg {g : Row} (hg : Loop g) :
    intervalIntegral (-(1 / 2)) (1 / 2) g = intervalIntegral 0 1 g := by
  convert intervalIntegral_period hg.ni hg.periodic (-(1 / 2)) using 2
  ring

variable [p : Params]

/-- Normalized edge observable before averaging. -/
def Tip (ρ : 𝓡) (f : Row) (i : Side) (y : 𝓡) :=
  i.root * (wave (ρ * y) * f y)

@[simp] lemma tip_zero (f i y) : Tip 0 f i y = i.root * f y := by simp [Tip]

namespace Pulse
variable (d : Pulse)

/-- Embed two amplitudes as a contour: constant across each transition,
cut off rapidly. -/
def spread (z : Edge) (y : 𝓡) : 𝓒 :=
  (d.mask left y) * (left.proj z / left.root) + (d.mask right y) * (right.proj z / right.root)

lemma spread_loop (z) : Loop (d.spread z) :=
  ((d.mask_loop _).ofReal.mul (.const _)).add ((d.mask_loop _).ofReal.mul (.const _))

def mean (i : Side) (f : Row) :=
  intervalIntegral (-(1 / 2)) (1 / 2) (fun y => d.bump i y * f y)

/-- Reading a transition average with respect to normalized edge density. -/
structure Reads (i : Side) (f : Row) (x : 𝓒) : Prop where
  integral : HasCI (-(1 / 2)) (1 / 2) (fun y => d.bump i y * f y) x

/-- Pair observation: read the two normalized demodulated amplitudes. -/
def Z (ρ : 𝓡) (f : Row) : Edge :=
  (d.mean left (Tip ρ f left), d.mean right (Tip ρ f right))

variable {f g : Row}

lemma mean_spec (hf : NearlyInternal f) (i) : d.Reads i f (d.mean i f) :=
  ⟨hasCI _ _ ((d.ni_bump i).ofReal.mul hf)⟩

lemma Z_spec (hf : NearlyInternal f) (ρ i) : d.Reads i (Tip ρ f i) (i.proj (d.Z ρ f)) := by
  have h : NearlyInternal (Tip ρ f i) := (NearlyInternalOn.const _).mul
    (((NearlyInternalOn.const _).mul .id).wave.mul hf)
  cases i <;> exact d.mean_spec h _

namespace Reads
variable {d} {i : Side} {x z : 𝓒}

lemma unique (hf : d.Reads i f x) (hg : d.Reads i f z) : x = z :=
  hf.integral.unique hg.integral

lemma congr (hf : d.Reads i f x) (h : ∀ y ∈ d.slab i, f y = g y) : d.Reads i g x := by
  refine ⟨hf.integral.congr fun y _ => ?_⟩
  by_cases hy : d.bump i y = 0
  · simp [hy]
  simp only [h y (d.bump_support hy)]

lemma sub (hf : d.Reads i f x) (hg : d.Reads i g z) : d.Reads i (fun y => f y - g y) (x - z) :=
  ⟨(hf.integral.sub hg.integral).congr fun _ _ => (mul_sub ..).symm⟩

lemma mul (hf : d.Reads i f x) (c : 𝓒) : d.Reads i (fun y => c * f y) (c * x) :=
  ⟨(hf.integral.const_mul c).congr fun _ _ => mul_left_comm ..⟩

lemma bound (hf : d.Reads i f x) {B : ℝ} (h : ∀ y ∈ d.slab i, ‖f y‖ ≤ B) : ‖x‖ ≤ B := by
  apply hf.integral.bound_center (d.site i)
  intro y _
  by_cases hy : d.bump i y = 0
  · simp only [hy, map_zero, zero_mul, norm_zero, mul_zero]
    exact (norm_nonneg _).trans (h _ (d.site_mem _))
  have hw := d.bump_support hy
  trop [d.slab_size hw, h y hw]

end Reads

lemma Z_sub (hf : NearlyInternal f) (hg : NearlyInternal g) (ρ) :
    d.Z ρ (fun y => f y - g y) = d.Z ρ f - d.Z ρ g := by
  apply edge_ext; intro i
  rw [map_sub]
  refine (d.Z_spec (hf.sub hg) ρ i).unique
    (((d.Z_spec hf ρ i).sub (d.Z_spec hg ρ i)).congr fun y _ => ?_)
  simp only [Tip, mul_sub]

lemma Z_smul (hf : NearlyInternal f) (c : 𝓒) (ρ) :
    d.Z ρ (fun y => c * f y) = c • d.Z ρ f := by
  apply edge_ext; intro i
  rw [map_smul]
  refine (d.Z_spec ((NearlyInternalOn.const c).mul hf) ρ i).unique
    (((d.Z_spec hf ρ i).mul _).congr fun y _ => ?_)
  simp only [Tip]
  ring

variable [Separated p]

lemma Z_norm (hf : NearlyInternal f) {C} (hb : ∀ y, ‖f y‖ ≤ C) (ρ) : ‖d.Z ρ f‖ ≤ C :=
  edge_norm fun i => (d.Z_spec hf ρ i).bound fun y _ => by unfold Tip; trop [hb y]

lemma spread_norm (z : Edge) (y) : ‖d.spread z y‖ ≤ cap 701 * ‖z‖ := by
  unfold spread; trop [d.norm_mask left y, d.norm_mask right y]

namespace OK
variable {d} (h : d.OK)
include h

lemma reads (i x) : d.Reads i (fun _ => x) x := by
  constructor
  simpa only [map_one, one_mul] using (h.ci_bump i).of_real.mul_const x

lemma spread_exact (z) (i) : ∀ y ∈ d.slab i, i.root * d.spread z y = i.proj z := by
  intro y hy
  have e (j : Side) : (j.root : 𝓒) ≠ 0 := (map_ne_zero _).mpr j.root_ne
  cases i <;>
    rw [spread, mask_here hy, h.mask_there hy (by simp)] <;>
    simp [mul_div_cancel₀ _ (e _)]

lemma spread_silent (z) : Silent (d.spread z) :=
  fun _ hy => by simp [spread, h.mask_far _ hy.1 hy.2]

lemma Z_spread (z) : d.Z 0 (d.spread z) = z := by
  refine edge_ext fun i => (d.Z_spec (d.spread_loop z).ni 0 i).unique
    ((h.reads i _).congr fun y hy => ?_)
  rw [tip_zero, h.spread_exact z i y hy]

private lemma split_near {x : Side → 𝓒}
    (hs : ∀ i : Side, d.Reads i (fun y => (i.root : 𝓒) ^ 2 * g y) (x i))
    (hg : Silent g) :
    HasCI (-(1 / 2)) (1 / 2) (fun y => d.bed.edge y * g y)
      (d.shot * (x left - x right)) := by
  refine (((hs left).integral.sub (hs right).integral).const_mul _).congr fun y hy => ?_
  have : ‖y‖ ≤ 1 := by trop [norm_le_of_abs_le (mem_band.mp hy)]
  rcases this.eq_or_lt with e | e
  · simp [hg _ ⟨hy, e⟩]
  have t := sub_eq_zero.mp (h.tail_zero e)
  rw [t, ← Side.left_sq, ← Side.right_sq]
  simp only [map_mul, map_sub, map_pow]
  ring

/-- Estimate a weighted charge integral by reading the two transition profiles.
Only the error of the profile on its own slab matters. -/
lemma split_approx (hg : NearlyInternal g) (hs : Silent g)
    {k : Side → Row} (z : Side → 𝓒) (hz : ∀ i, d.Reads i (k i) (z i))
    {C} (he : ∀ i : Side, ∀ y ∈ d.slab i, ‖(i.root : 𝓒) ^ 2 * g y - k i y‖ ≤ C) :
    ‖intervalIntegral (-(1 / 2)) (1 / 2) (fun y => d.bed.edge y * g y) -
      d.shot * (z left - z right)‖ ≤ ‖d.shot‖ * C := by
  have actual (i : Side) := d.mean_spec ((NearlyInternalOn.const ((i.root : 𝓒) ^ 2)).mul hg) i
  have close i := ((actual i).sub (hz i)).bound (he i)
  rw [(h.split_near actual hs).eq, ← mul_sub, sub_sub_sub_comm]
  trop [close left, close right]

/-- A contour with no far data and good collapse to a pair `z`
yields pairing comparison even against an arbitrary contour `g`. -/
lemma pair_compare (hf : Loop f) (hg : Loop g)
    (hs : Silent f) (z : Edge) {C}
    (he : ∀ i : Side, ∀ y ∈ d.slab i,
      ‖i.root * f y - i.proj z‖ * ‖i.root * g y‖ ≤ C) :
    ‖d.bed.pair f g - d.shot * Tone.pairing z (d.Z 0 g)‖ ≤ ‖d.shot‖ * C := by
  let k (y) := star (f y) * g y
  have kl : Loop k := hf.loopStar.mul hg
  have pe : d.bed.pair f g = intervalIntegral (-(1 / 2)) (1 / 2) (fun y => d.bed.edge y * k y) := by
    rw [(d.bed_ok.loopEdge.ofReal.mul kl).band_avg]
    refine intervalIntegral_congr (fun y _ => ?_)
    change star (d.bed.charge f y) * _ = _
    simp only [k, Bed.charge, Algebra.smul_def, star_mul', star_ofReal, mul_assoc]
  rw [pe]
  refine h.split_approx kl.ni (fun y hy => by simp [k, hs y hy])
    (fun i => star (i.proj z) * i.proj (d.Z 0 g))
    (fun i => (d.Z_spec hg.ni 0 i).mul _) (fun i t ht => ?_)
  have e : (i.root : 𝓒) ^ 2 * k t - star (i.proj z) * Tip 0 g i t =
      star (i.root * f t - i.proj z) * (i.root * g t) := by
    simp only [k, tip_zero, star_sub, star_mul', star_ofReal]
    ring
  rw [e, norm_mul, norm_star]
  exact he i t ht

end OK

end Pulse

/-- Matched tone for center approximation. -/
def Pulse.tone (d : Pulse) (q : Pitch) (m : 𝓡) : Tone :=
  (d.f, d.χ, m, q.ν / mu)

/-- Collapse of the scalar Hamiltonian.

`cost` gives the full estimate in terms of the edge observation;
for example `H ≈ H spread Z` in unshifted late solves.
`slab` also gives `Z H ≈ H_c Z` by integrating on the edge.
`far` will help make silence exact in a mode, where no far source
is present in the late solve. -/
structure Collapse (d : Pulse) (s : State) (q : Pitch) (m : 𝓡) : Prop where
  cost {f C} : Loop f → (∀ y, ‖f y‖ ≤ C) → ∀ y,
    ‖H d.bed s q f y‖ ≤ max (cap 705 * ‖d.Z q.ρ f‖) ((cap 720)⁻¹ * C)
  slab {f C} : Loop f → (∀ y, ‖f y‖ ≤ C) → ∀ i, ∀ y ∈ d.slab i,
    ‖Tip q.ρ (H d.bed s q f) i y - i.proj ((d.tone q m).H s (d.Z q.ρ f))‖ ≤
      (cap 720)⁻¹ * C
  far {f C} : Loop f → 0 ≤ C → (∀ y ∈ outer, ‖f y‖ ≤ C) →
    ∀ y ∈ outer, ‖H d.bed s q f y‖ ≤ (cap 720)⁻¹ * C

lemma Collapse.center [Separated p] {d : Pulse} {s q m}
    (h : Collapse d s q m) (ok : d.OK)
    {f C} (hf : Loop f) (hb : ∀ y, ‖f y‖ ≤ C) (ni : NearlyInternal (H d.bed s q f)) :
    ‖d.Z q.ρ (H d.bed s q f) - (d.tone q m).H s (d.Z q.ρ f)‖ ≤ (cap 720)⁻¹ * C := by
  refine edge_norm (fun i => ?_)
  rw [map_sub]
  exact ((d.Z_spec ni q.ρ i).sub (ok.reads i _)).bound (h.slab hf hb i)

end

/-! ## Solver interface -/

/-- Shape path and clock. -/
abbrev Path := 𝓡 → State

/-- Full-strength pulse. -/
def full (f : Focus) : Pulse := (f, 1, 1)

/-- Timing for a stage. Solves on all of `I`, response adjusted
using only `start` to `stop`; split analysis at `gate`. -/
structure Span where
  I : Set 𝓡
  start : 𝓡
  gate : 𝓡
  stop : 𝓡

def Span.early (w : Span) := w.I ∩ Iic w.gate
def Span.late (w : Span) := w.I ∩ Ici w.gate

structure Familial {X : Type} {X₀ : ℕ → Type} [Model X X₀] (U : Set X)
    (w : Span) (f : X → Focus) (s : X → Path) : Prop where
  focus : NearlyInternalOn f U
  path : NearlyInternalOn (Function.uncurry s) (U ×ˢ w.I)

/-- Joint condition for families, parameter first then time, angle. -/
def Joint {E : Type} {E₀ : ℕ → Type} [Model E E₀]
    {X : Type} {X₀ : ℕ → Type} [Model X X₀] (U : Set X)
    (I : Set 𝓡) (f : X → Cloth E) :=
  NearlyInternalOn (fun z => f z.1 z.2.1 z.2.2) (U ×ˢ (I ×ˢ univ))

structure Bundle {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    (U : Set X) (I : Set 𝓡) (g : X → Cloth 𝓒) : Prop where
  joint : Joint U I g
  wrap : ∀ x ∈ U, Wrap I (g x)
  bdd : ∃ M, ∀ x ∈ U, Within I (g x) M

def step (d : Channel) (q : Pitch) (a : 𝓡) (r : Row)
    (g f : Cloth 𝓒) (t y : 𝓡) :=
  r y + intervalIntegral a t (fun u => d.drive q f u y + g u y)

/-- Disc through angular shifts. For example one can test with a
single shift and zero. -/
def Sifts {E : Type} [NormedAddCommGroup E] [NormedSpace 𝓡 E]
    (D : Set 𝓡) (v : 𝓡 → 𝓡 → E) :=
  ∀ y, ∀ l ∈ D, Disc (fun z => v z (y + z * l))

variable [p : Params]

structure Span.OK (w : Span) (f : Focus) : Prop where
  ord : w.I.OrdConnected
  start : w.start ∈ w.I
  gate : w.gate ∈ w.I
  stop : w.stop ∈ w.I
  order : w.start ≤ w.gate
  order' : w.gate ≤ w.stop
  pre : w.gate ≤ f.time - 4 * Terminal.window
  post : f.time + 4 * Terminal.window ≤ w.stop
  short : ∀ t ∈ w.I, ∀ r ∈ w.I, |r - t| ≤ 10000

/-- Early comparison. -/
structure Hauls (J : Set 𝓡) (b : Bed) (s : Path) (v : 𝓡 → ℝ) : Prop where
  price (t) : v t ∈ Icc 1 (cap 811.63)
  mono : Monotone v
  low : ∀ t ∈ J, ‖(s t).D‖ ≤ ‖sp (-3.9)‖
  moves : ∀ t ∈ J, ∀ u ∈ J, ∀ y,
    max ‖(s u).r‖ ‖b.slope (s u) y - b.slope (s t) y‖ ≤
      ‖sp 0.1‖ * (v (max t u) / v (min t u)) * ‖(s t).r‖

/-- Geometry. Either no early stage, or the slopes vary reasonably there. -/
structure Run (w : Span) (d : Pulse) (s : Path) : Prop where
  span : w.OK d.f
  pulse : d.OK
  path : NearlyInternalOn s w.I
  pos : ∀ t ∈ w.I, (s t).1.Pos
  bounds : ∀ t ∈ w.I, ‖(s t, (s t).Q⁻¹, (s t).D⁻¹)‖ ≤ cap 811.66
  early : (w.I ⊆ w.late) ∨ ∃ v, Hauls w.early d.bed s v
  focus : Focused d.f s w.late

/-- Clipping multiplier on energy. -/
def clip (focus : 𝓡) (h : Bool) (t : 𝓡) :=
  cstep (sp 1.01 * (if h then t - focus else focus - t))

/-- For mode strength. In the edge region each half of the center pair
is at full size. -/
structure Bright (d : Pulse) (f : Row) (C : ℝ) : Prop where
  size (i) : ‖i.root‖ * ‖f (d.site i)‖ = C
  const (i) : ∀ y ∈ d.slab i,
    ‖i.root‖ * ‖f y - f (d.site i)‖ ≤ (cap 710)⁻¹ * C
  bound (y) : ‖f y‖ ≤ cap 710 * C
  silent : Silent f

def channel (f : Focus) (s : Path) : Channel :=
  ⟨(full f).bed, s⟩

def tone (f : Focus) (n : ℕ) : Tone :=
  (full f).tone (harmonic n) n

def cut (h : Bool) := if h then cutL else cutR

def launch (h : Bool) := if h then Tone.launchPlus else Tone.launchMinus

/-- Scalar amplifier as a functional of the focus parameters
and shape path. Mode trajectories through the stage interval; answer
is a controlled contour response tuned using those modes. -/
structure Battery where
  mode : Focus → Path → Bool → Cloth 𝓒
  /-- Start and stop, focus and path, frequency index and source. -/
  answer : 𝓡 → 𝓡 → Focus → Path → ℕ → Cloth 𝓒 → Cloth 𝓒

namespace Battery
variable (k : Battery)

def rig (w : Span) (d : Pulse) (s : Path) : Rig where
  toBed := d.bed
  s := s
  start := w.start
  stop := w.stop
  focus := d.f.time
  mode := k.mode d.f s
  clip := clip d.f.time
  answer := k.answer w.start w.stop d.f s

/-- Paired bright modes, controlled response with no gain,
and high-harmonic stability. Also NI functionals. -/
structure Wired : Prop where
  resilient {w d s} : Run w d s → (k.rig w d s).Armored
  primed {w f s} : Run w (full f) s → (k.rig w (full f) s).Primed w.I
  bright {w f s} (h) : Run w (full f) s → ∀ t ∈ w.late,
    Bright (full f) (k.mode f s h t) (weight f.time h t)
  congr_mode {w f s s'} (h) : Run w (full f) s → Run w (full f) s' → EqOn s s' w.I →
    EqOn (k.mode f s h) (k.mode f s' h) w.I
  congr_answer {w f s s' n g} : 1 ≤ n → Run w (full f) s → Run w (full f) s' →
    EqOn s s' w.I → Wrap w.I g → Bdd w.I g →
    EqOn (k.answer w.start w.stop f s n g) (k.answer w.start w.stop f s' n g) w.I
  ni_mode {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {w f s} (h) :
    Familial U w f s → (∀ x ∈ U, Run w (full (f x)) (s x)) →
    Joint U w.I (fun x => k.mode (f x) (s x) h)
  ni_answer {X : Type} {X₀ : ℕ → Type} [Model X X₀] {U : Set X} {w f s n g} :
    1 ≤ n → Familial U w f s → (∀ x ∈ U, Run w (full (f x)) (s x)) →
    Bundle U w.I g →
    Joint U w.I (fun x => k.answer w.start w.stop (f x) (s x) n (g x))
  launches {w f s} : Run w (full f) s → ∀ h, k.mode f s h (cut h f.time) =
    gain⁻¹ • (full f).spread (launch h (tone f 1) s)
  cross {w f s} : Run w (full f) s → ‖(k.rig w (full f) s).bridge‖ = ‖J f‖

end Battery

/-- Scalar solver theorem. -/
class BatteryTheory : Prop where
  exists_wired [Scale] [p : Params] [Separated p] : ∃ k : Battery, k.Wired

instance : Nonempty Battery := ⟨⟨0, 0⟩⟩

def battery : Battery := Classical.epsilon Battery.Wired

lemma wired [Separated p] [BatteryTheory] : battery.Wired :=
  Classical.epsilon_spec BatteryTheory.exists_wired

lemma full_ok {f : Focus} (hf : f.OK) : (full f).OK :=
  ⟨hf, ⟨zero_le_one, le_rfl⟩, ⟨zero_le_one, le_rfl⟩, fun _ => rfl⟩

/-! ### Cutoffs and geometric facts -/

lemma regular_clip (x : 𝓡) (h : Bool) : Regular (clip x h) := by
  cases h <;> unfold clip <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

variable {x t : 𝓡} {h : Bool}

lemma clip_nonneg : 0 ≤ clip x h t := cstep_nonneg _

lemma clip_small : ‖clip x h t‖ ≤ 1 :=
  (norm_mono clip_nonneg (cstep_le_one _)).trans_eq norm_one

lemma clip_support (hx : clip x h t ≠ 0) : listens x h t := by
  have : 0 < if h then t - x else x - t := by
    by_contra! hn
    exact hx (cstep_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sp_pos _).le hn))
  cases h <;> simpa [listens] using this

lemma clip_gap (hx : clip x h t ≠ 1) :
    (if h then t - x else x - t) ≤ (sp 1.01)⁻¹ := by
  by_contra! hg
  exact hx (cstep_one_of_one_le ((mul_inv_cancel₀ (sp_pos 1.01).ne').symm.trans_le
    (mul_le_mul_of_nonneg_left hg.le (sp_pos _).le)))

variable [Separated p]

/-- By the time clipping matters, mode strength is already as
small as at focus (inverse square root gain); quadratic effects are
negligible at the signal scale. -/
lemma clip_weight (hx : clip x h t ≠ 1) : (weight x h t) ^ 2 ≤ ‖gain‖⁻¹ := by
  let r := (sp 1.01)⁻¹
  have e (u) (hu : ‖u - x‖ ≤ ‖r‖) : ‖rise x u‖ = exp (p.B 900 / 2) := by
    refine Eq.trans ?_ (norm_rise_mid x)
    apply norm_rise_congr
    rw [sub_self, sub_zero]
    unfold r at hu
    trop [hu]
  have l : (if h then t - x else x - t) ≤ r := clip_gap hx
  unfold weight
  split
  next g =>
    rw [ite_eq_left g] at l
    have hm : t ≤ x + r := by tiny_linarith
    have he := (monotone_norm_rise x hm).trans_eq (e _ (by simp))
    trop [he]
  next g =>
    rw [ite_eq_right g] at l
    have hm : x - r ≤ t := by tiny_linarith
    have he := (e _ (by simp)).symm.trans_le (monotone_norm_rise x hm)
    trop [he]

omit [Params] [Separated p] in
lemma norm_half : ‖(0.5 : 𝓡)‖ = 1 := by rw [show (0.5 : 𝓡) = 1 / 2 by norm_num]; trop []

lemma cut_bounds (x) :
    x - 0.5 * Terminal.window ≤ cutL x ∧ cutR x ≤ x + 0.5 * Terminal.window := by
  have l := congrArg norm (cutL_u x)
  have r := congrArg norm (cutR_u x)
  unfold u at l r
  have h := (sp_pos (-1.002)).le
  have h₀ : (0 : 𝓡) ≤ 0.5 * Terminal.window := by unfold Terminal.window; positivity
  exact ⟨sub_le_comm.mp (col_lt h₀
      (by rw [norm_sub_rev]; unfold Terminal.window; trop [l, norm_half])).le,
    sub_le_iff_le_add'.mp (col_lt h₀ (by unfold Terminal.window; trop [r, norm_half])).le⟩

lemma clip_plateau (ht : listens x h t) (hr : 0.5 * Terminal.window ≤ |t - x|) :
    clip x h t = 1 ∧ weight x h t = 1 := by
  have hlo : 0 ≤ 0.5 * Terminal.window :=
    mul_nonneg (by norm_num) (sp_pos _).le
  have tall : (sp 1.01)⁻¹ < |t - x| :=
    (col_lt hlo (by unfold Terminal.window; trop [norm_half])).trans_le hr
  cases h
  · rw [abs_of_neg (sub_neg.mpr ht), neg_sub] at hr tall
    refine ⟨not_ne_iff.mp fun e => tall.not_ge (clip_gap e), ?_⟩
    simp [weight, rise_pre (show t ≤ cutL x by tiny_linarith [cut_bounds x])]
  · rw [abs_of_pos (sub_pos.mpr ht)] at hr tall
    refine ⟨not_ne_iff.mp fun e => tall.not_ge (clip_gap e), ?_⟩
    simp [weight, rise_post (show cutR x ≤ t by tiny_linarith [cut_bounds x]), norm_gain]

namespace Span.OK
variable {w : Span} {f : Focus} (hw : w.OK f)

include hw
lemma cuts : w.gate ≤ cutL f.time ∧ cutR f.time ≤ w.stop := by
  have : 0 < Terminal.window := sp_pos _
  have hh := mul_le_mul_of_nonneg_right (by norm_num : (0.5 : 𝓡) ≤ 4) this.le
  constructor <;> tiny_linarith [hw.pre, hw.post, cut_bounds f.time]

lemma cuts_late : cutL f.time ∈ w.late ∧ cutR f.time ∈ w.late := by
  have ⟨a, c⟩ := hw.cuts
  have b := (cutL_lt f.time).le.trans (lt_cutR _).le
  have sub := hw.ord.out hw.gate hw.stop
  exact ⟨⟨sub ⟨a, b.trans c⟩, a⟩, ⟨sub ⟨a.trans b, c⟩, a.trans b⟩⟩

end Span.OK

lemma Run.fitted {w d s} (hr : Run w d s) (k : Battery) : (k.rig w d s).Fitted w.I where
  bed := d.bed_ok
  ni := hr.path
  pos := hr.pos
  ord := hr.span.ord
  start := hr.span.start
  stop := hr.span.stop
  le := hr.span.order.trans hr.span.order'
  short t ht u hu := short_norm (hr.span.short u hu t ht)
  shape := hr.bounds
  bed_price y := by
    change ‖(d.bed.P y, d.bed.W y, d.bed.edge y)‖ ≤ _
    trop [hr.pulse.norm_P y, hr.pulse.norm_W y, hr.pulse.norm_edge y, hr.pulse.cost]

end PressureFeedback.ShearAmplifier.Cell

end

end OAI.MathematicalPhysics.NavierStokes
