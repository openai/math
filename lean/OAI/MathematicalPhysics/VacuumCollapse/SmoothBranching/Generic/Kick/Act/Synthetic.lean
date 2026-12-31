module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act.Ham
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Volley
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Signal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraJetIntegral

/-!
# Smooth localization of the interaction

To read mixed cube coefficients of ray evolution, we build an auxiliary
smooth two-parameter perturbation of metrics. Its source is the wave model
of a PairSignal, used only on the active time interval and extended trivially
outside (where along the relevant ray even the model is trivial near both
endpoints). In fact we need an extra slow axis, making three perturbation
parameters in total.

We verify growth and stability on infinitesimal tubes. In particular we
can let the two fast-wave *intensity parameters* have the values used by
a tiny cube. The device is to rescale intensity parameters by a large negative
power of K, independently at each desired standard order. Then we have
actual smooth convergence on the halo, allowing us to apply ordinary
continuous dependence on the metric, to high jet order. Undoing the scaling
costs only polynomial growth.

This also helps relate our auxiliary field to the actual plays: the fields
need not agree for nonzero slow parameters, but will agree as first jets
in that variable on fixed neighborhoods.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Ultra.Grow

open Ultra Bichar Filter Set EAlg EAlg.Reduced Waves
open scoped Topology ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise

/-! ## Resizing and plane wave costs -/

lemma k_one [UIdx] : 1 ≤ K := le_max_of_le_left (by norm_num)
lemma k_pos [UIdx] : 0 < K := one_pos.trans_le k_one

def fly [UIdx] (x : ℝ) := Complex.exp (Complex.I * K * x)

lemma fly_norm [UIdx] (x : ℝ) : ‖fly x‖ = 1 := by simp [fly, Complex.norm_exp]

lemma fly_deriv [UIdx] (x : ℝ) : HasDerivAt fly (Complex.I * K * fly x) x := by
  rw [mul_comm]
  simpa [fly] using! ((hasDerivAt_id' x).ofReal_comp.const_mul (Complex.I * K)).cexp

lemma fly_iter [UIdx] (n : ℕ) :
    iteratedDeriv n fly = fun x => (Complex.I * K) ^ n * fly x := by
  induction n with
  | zero => simp
  | succ n ih =>
    funext x
    rw [iteratedDeriv_succ, ih, ((fly_deriv x).const_mul _).deriv, pow_succ, ← mul_assoc]

lemma fly_jet (n : ℕ) (x : Hy ℝ) : JetAt .base n (K ^ n) fly x := by
  apply JetAt.of_iter (f := fly)
    (.of_forall (.cexp (contDiffAt_const.mul Complex.ofRealCLM.contDiff.contDiffAt)))
  intro i hi
  apply Budget.Bound.of_le (.of_forall (norm_nonneg _))
  filter_upwards [hi] with _ h
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, fly_iter, norm_mul, norm_pow, norm_mul,
    Complex.norm_I, Complex.norm_real, Real.norm_of_nonneg k_pos.le, one_mul, fly_norm, mul_one]
  exact pow_le_pow_right₀ k_one h

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

lemma haloJet {n} {x : Hy X} {x₀ : X} {f : Hy (X → Y)} {f₀ : X → Y}
    (h : NearJet n f f₀ x x₀) : JetAt .base n 1 f x :=
  ⟨h.cd, by
    have b := Limit.bound h.jnorm
    ugrow [b]⟩

/-- Resize factor. -/
def ratio (r : ℕ) : Hy ℝ := (K ^ r)⁻¹
def settled (r : ℕ) : ℝ := if r = 0 then 1 else 0

lemma ratio_near (r : ℕ) : Near (𝓝 (settled r)) (ratio r) := by
  by_cases hr : r = 0
  · subst r
    simpa [ratio, settled] using (Limit.const (1 : ℝ)).near
  have lim : Tendsto @K uf atTop :=
    tendsto_atTop.2 fun b => (huge_K b (.const b)).mono fun h => h.le
  rw [settled, ite_eq_right hr]
  exact ((tendsto_pow_atTop hr).comp lim).inv_tendsto_atTop

lemma resize_near (r n : ℕ) {z : Sample} {y : Hy Sample}
    (hy : Near (𝓝 z) y) : NearJet n (resize r) (freeze r) y z := by
  have h := NearJet.id (n := n) hy
  refine ((h.fst.mul (.const (ratio_near r) hy)).prodMk h.snd).congr
    (.of_forall (.of_forall fun _ => Prod.ext (div_eq_mul_inv _ _).symm rfl))
    (.of_forall fun _ => ?_)
  by_cases hr : r = 0 <;> simp [freeze, settled, hr]

@[simp] lemma freeze_here (r : ℕ) (z : V 4) : freeze r (0, z) = (0, z) := by
  unfold freeze; split <;> rfl

lemma toInf (n : ℕ) : (n : ℕ∞ω) ≤ ∞ := by
  rw [← WithTop.coe_natCast]
  exact WithTop.coe_le_coe.mpr le_top

lemma haloWave (n r : ℕ) {z : V 4} {φ : Sample → ℝ} {a : Hy (Sample → Ten ℂ)}
    (hφ : ContDiffAt ℝ ∞ φ (0, z)) (ha : ActiveAmp a z)
    {y : Hy Sample} (hy : Near (𝓝 (0, z)) y) :
    JetAt .base n (K ^ n) (realWave r φ a) y := by
  have h := haloJet ((resize_near r n hy).post (g := φ)
    (by rw [freeze_here]; exact hφ.of_le (toInf _)))
  have f := h.comp_left (fly_jet n _) (.const _)
  obtain ⟨_, hm, ha⟩ := ha
  apply JetAt.pi
  intro j
  have w := f.mul ((ha y (hy hm) n).apply j) (.const _)
  simp only [mul_one] at w
  exact w.map Complex.reCLM

lemma mutedWave (r : ℕ) (φ : Sample → ℝ) {z : V 4} {a : Hy (Sample → Ten ℂ)}
    (ha : MutedAmp a z) {y : Hy Sample} (hy : Near (𝓝 (0, z)) y) :
    Ev (realWave r φ a =ᶠ[𝓝 y] 0) := by
  obtain ⟨_, hw, hm⟩ := ha
  filter_upwards [hy (eventually_eventually_nhds.mpr hw), hm] with _ h m
  filter_upwards [h] with x hx
  funext j
  simp [realWave, oscillate, m x hx]

/-! ## The localized synthetic metric -/

/-- Data for one two-wave experiment over the fixed ray passage. It carries
a slow metric mode `m`, and the slow power `r` used in the probe test.
The localized mixing interval is `c` to `d`, with a smooth cutoff `χ` which
is to be identically one near actual activity along the passage. -/
structure Rig extends Passage where
  m : Met
  r : ℕ
  c : ℝ
  d : ℝ
  χ : ℝ → ℝ
  l : Carrier
  h : Carrier
  p : PairSignal

abbrev Intensity := ℝ × ℝ
/-- Intensity axes with a slow axis. The latter is the *scaled*
slow variable of the wave amplitudes (not the one in the phases). -/
abbrev Controls := Intensity × ℝ
abbrev Beam := ℝ × Phase
abbrev Color := Fin 2 × Fin 2

namespace Rig

variable (r : Rig)

def base : Beam := (0, r.z)

def event (t : ℝ) := tx t (ray r.g r.A r.z t).1

def test (t : ℝ) := r.χ =ᶠ[𝓝 t] fun _ => (1 : ℝ)

/-- Activity interval. -/
def span := uIcc r.c r.d

def times := uIcc r.A r.B

structure Ready : Prop where
  window : Inset r.A r.B r.c r.d r.χ
  /-- In rays the experiment stays alive, even on the way in and out. -/
  lives : Lives r.g r.A r.z r.B
  smooth {t} : t ∈ r.times →
    ∀ᶠ z in 𝓝 (r.event t),
      ContDiffAt ℝ ∞ r.g z ∧ ContDiffAt ℝ ∞ r.m z ∧ (r.m z).IsSymm
  active {t} : t ∈ r.span →
    r.l.Active (r.event t) ∧ r.h.Active (r.event t) ∧ r.p.Active (r.event t)
  mute {t} : t ∈ r.span → ¬r.test t →
    r.l.Muted (r.event t) ∧ r.h.Muted (r.event t) ∧ r.p.Muted (r.event t)

def slow (q : ℝ) : Met := r.g + q • r.m

@[simp] lemma slow_zero : r.slow 0 = r.g := by simp [slow]

def slowEval (y : Sample) := r.slow y.1 y.2

def bg [UIdx] (y : Sample) := background r.g r.m (resize r.r y)

def model (i : Color) : Hy (Intensity → Sample → Mat 4 4) :=
  fun a => r.p.model r.r r.l r.h r.g r.m i.1 i.2 a.1 a.2

open Classical in
/-- Localize in time. Thanks to the muting condition, near our ray
and on the halo this hard cutoff will cost nothing: there is only
need for the full model when the limiting time lies strictly inside.
We take particular care to have exact values with both knobs at zero. -/
def G (i : Color) : Hy (Controls → Met) := fun b z =>
  if b.1 ≠ 0 ∧ z 0 ∈ r.span then r.model i b.1 (b.2, z)
  else r.slow (b.2 / K ^ r.r) z

lemma G_zero [UIdx] (i : Color) (q : ℝ) :
    r.G i (0, q) = r.slow (q / K ^ r.r) := by funext z; simp [G]

@[simp] lemma G_root [UIdx] (i : Color) : r.G i 0 = r.g := by simpa using! r.G_zero i 0

namespace Ready

variable {r} (h : r.Ready) {t : ℝ}
include h

lemma sub : r.span ⊆ r.times := h.window.sub

lemma family (ht : t ∈ r.times) :
    ∀ᶠ y in 𝓝 (0, r.event t), FamilyAt ∞ r.slow y := by
  have hg : Bichar.Regular r.g (r.event t) := (h.lives.sub ht).finish.1
  have hs : ∀ᶠ y in 𝓝 (0, r.event t),
      ContDiffAt ℝ ∞ r.slowEval y ∧ (r.slowEval y).IsSymm := by
    have f : Tendsto Prod.snd (𝓝 ((0 : ℝ), r.event t)) _ := continuousAt_snd
    filter_upwards [f.eventually (h.smooth ht), f.eventually hg.eventually] with y hy hy'
    exact ⟨(hy.1.comp _ contDiffAt_snd).add (contDiffAt_fst.smul (hy.2.1.comp _ contDiffAt_snd)),
      hy'.sliced.isSymm.add (hy.2.2.smul y.1)⟩
  have s : Sliced (r.slowEval (0, r.event t)) := by simpa [slowEval] using hg.sliced
  have he : ∀ᶠ y in 𝓝 (0, r.event t), Sliced (r.slowEval y) := by
    filter_upwards [hs, hs.self_of_nhds.1.continuousAt.eventually s.eventually_symm]
      with _ a b using b a.2
  filter_upwards [hs, he.eventually_nhds] with _ a b using ⟨a.1, b⟩

lemma sliced (ht : t ∈ r.times) :
    ∀ᶠ y in 𝓝 (0, r.event t), Sliced (r.slowEval y) :=
  (h.family ht).self_of_nhds.sliced_near

lemma bg_decode (ht : t ∈ r.times) {y : Hy Sample} (hy : Near (𝓝 (0, r.event t)) y) :
    Ev (∀ᶠ x in 𝓝 y, decode (r.bg x) = r.slowEval (resize r.r x)) := by
  have hn := (resize_near r.r 0 hy)
  have e := hn.near
  rw [freeze_here] at e
  filter_upwards [hn.cd, e (h.sliced ht).eventually_nhds] with _ c d
  exact (c.continuousAt.eventually d).mono fun _ s => decode_encode_sliced s

lemma muted (ht : t ∈ r.span) (hχ : ¬r.test t)
    {y : Hy Sample} (hy : Near (𝓝 (0, r.event t)) y)
    (i : Color) :
    Ev (∀ᶠ x in 𝓝 y, ∀ a, r.model i a x = r.slowEval (resize r.r x)) := by
  obtain ⟨l, b, p⟩ := h.mute ht hχ
  filter_upwards [mutedWave r.r r.l.phase (l i.1) hy,
    mutedWave r.r r.h.phase (b i.2) hy,
    mutedWave r.r (r.l.phase + r.h.phase) (p i.1 i.2).1 hy,
    mutedWave r.r (r.l.phase - r.h.phase) (p i.1 i.2).2 hy,
    h.bg_decode (h.sub ht) hy] with _ l b p q d
  filter_upwards [l, b, p, q, d] with x l b p q d a
  rw [← d]
  simp [model, PairSignal.model, PairSignal.signal, Carrier.signal, l, b, p, q, bg]

lemma active_inside (ht : t ∈ r.span) (hχ : r.test t) :
    r.span ∈ 𝓝 t := by
  have e := hχ.self_of_nhds
  have a : t ≠ r.c := by
    rintro rfl
    exact zero_ne_one (((h.window.early right_mem_uIcc).self_of_nhds).symm.trans e)
  have b : t ≠ r.d := by
    rintro rfl
    exact zero_ne_one (((h.window.late left_mem_uIcc).self_of_nhds).symm.trans e)
  exact Icc_mem_nhds (lt_of_le_of_ne ht.1 (by grind)) (lt_of_le_of_ne ht.2 (by grind))

omit h in
lemma time_nhds {S : Set ℝ} (ht : S ∈ 𝓝 t)
    {y : Hy Sample} (hy : Near (𝓝 (0, r.event t)) y) :
    Ev (∀ᶠ x in 𝓝 y, x.2 0 ∈ S) := by
  have f : ContinuousAt (fun x : Sample => x.2 0) (0, r.event t) := by fun_prop
  exact hy (eventually_eventually_nhds.mpr (f (by simpa [event] using ht)))

lemma slow_G (ht : t ∉ r.span ∨ ¬r.test t)
    {y : Hy Sample} (hy : Near (𝓝 (0, r.event t)) y)
    (i : Color) :
    Ev (∀ᶠ x in 𝓝 y, ∀ a, r.G i (a, x.1) x.2 = r.slowEval (resize r.r x)) := by
  by_cases ht' : t ∈ r.span
  · filter_upwards [h.muted ht' (ht.resolve_left (not_not.mpr ht')) hy i] with _ m
    filter_upwards [m] with _ m _
    unfold G; split
    · exact m _
    · rfl
  · have e : r.spanᶜ ∈ 𝓝 t := isClosed_Icc.isOpen_compl.mem_nhds ht'
    filter_upwards [time_nhds e hy] with _ m
    filter_upwards [m] with _ m _
    rw [G, ite_eq_right (fun a => m a.2)]
    rfl

/-- At an active time or even at either endpoint: localized G agrees
with the given decoded wave metric on the halo. -/
lemma model_G (ht : t ∈ r.span)
    {y : Hy Sample} (hy : Near (𝓝 (0, r.event t)) y)
    (i : Color) :
    Ev (∀ᶠ x in 𝓝 y, ∀ a, r.G i (a, x.1) x.2 = r.model i a x) := by
  by_cases hχ : r.test t
  · filter_upwards [time_nhds (h.active_inside ht hχ) hy, h.bg_decode (h.sub ht) hy] with _ m d
    filter_upwards [m, d] with x m d a
    by_cases ha : a = 0
    · subst a
      rw [G_zero]
      simpa [model, PairSignal.model] using! d.symm
    · exact ite_eq_left ⟨ha, m⟩
  · filter_upwards [h.slow_G (.inr hχ) hy i, h.muted ht hχ hy i] with _ a b
    filter_upwards [a, b] with _ a b _ using (a _).trans (b _).symm

end Ready

/-! ## Power renormalization -/

def stretch (s : ℝ) (b : Controls) : Controls := (s • b.1, b.2)

/-- Scale back intensity to reach convergence through order n. -/
def corrected (n : ℕ) (i : Color) : Hy (Controls → Met) :=
  r.G i ∘ stretch (ratio (n + 1))

def target (b : Controls) := r.slow (b.2 * settled r.r)

@[simp] lemma target_zero : r.target 0 = r.g := by simp [target]

lemma scaled {n : ℕ} {f : Hy (X → Y)} {x : Hy X} {x₀ : X}
    (hx : Near (𝓝 x₀) x) (hf : JetAt .base n (K ^ n) f x) :
    NearJet n (ratio (n + 1) • f) (fun _ => 0) x x₀ := by
  have e : ∀ [UIdx], ratio (n + 1) * K ^ n = ratio 1 := by
    intro; simp [ratio, pow_succ, k_pos.ne']
  have h := hf.const_smul (c := ratio (n + 1)) .rfl
  simp only [e] at h
  apply NearJet.of_jnorm hx h.cd
  apply Limit.of_zero
  have a : Limit (ratio 1) 0 := ratio_near 1
  ugrow [h.bound, a.tiny]

namespace Ready
variable {r} (h : r.Ready) {t : ℝ}
include h

lemma waves (ht : t ∈ r.span)
    {y : Hy Sample} (hy : Near (𝓝 (0, r.event t)) y)
    (i : Color) (n : ℕ) :
    NearJet n (ratio (n + 1) • r.l.signal r.r i.1) (fun _ => 0) y (0, r.event t) ∧
    NearJet n (ratio (n + 1) • r.h.signal r.r i.2) (fun _ => 0) y (0, r.event t) ∧
    NearJet n (ratio (n + 1) • r.p.signal r.r r.l r.h i.1 i.2) (fun _ => 0) y (0, r.event t) := by
  obtain ⟨l, b, p⟩ := h.active ht
  have a := l.phase.self_of_nhds
  have c := b.phase.self_of_nhds
  refine ⟨scaled hy (haloWave _ _ a (l.amp _) hy), scaled hy (haloWave _ _ c (b.amp _) hy),
    scaled hy ?_⟩
  have hm := haloWave n r.r (a.sub c) (p i.1 i.2).2 hy
  have hp := haloWave n r.r (a.add c) (p i.1 i.2).1 hy
  simpa only [one_mul] using! (hm.add hp).const_smul (.const (2 : ℝ)⁻¹)

lemma slow_jet (ht : t ∈ r.times)
    {y : Hy Sample} (hy : Near (𝓝 (0, r.event t)) y) (n : ℕ) :
    NearJet n (r.slowEval ∘ resize r.r)
      (fun z => r.slow (z.1 * settled r.r) z.2) y (0, r.event t) := by
  have hj := (resize_near r.r n hy).post (g := r.slowEval) (by
    rw [freeze_here]; exact (h.family ht).self_of_nhds.cd.of_le (toInf _))
  exact hj.congr (.of_forall .rfl) (.of_forall fun z => by
    by_cases hr : r.r = 0 <;> simp [slowEval, freeze, settled, hr])

lemma sliced_target (ht : t ∈ r.times) :
    ∀ᶠ y in 𝓝 (0, r.event t), Sliced (Function.uncurry r.target y) := by
  have hv : ContinuousAt (fun x : Controls × V 4 => (x.1.2 * settled r.r, x.2)) (0, r.event t) := by
    fun_prop
  exact hv.eventually (by simpa using h.sliced ht)

/-- Jet convergence for the scaled-down family: every carrier term
dies with all derivatives through the given order. -/
lemma corrected_jet (ht : t ∈ r.times)
    {x : Hy (Controls × V 4)} (hx : Near (𝓝 (0, r.event t)) x)
    (i : Color) (n : ℕ) :
    NearJet n (Function.uncurry (r.corrected n i)) (Function.uncurry r.target)
      x (0, r.event t) := by
  have j := NearJet.id (n := n) hx
  have s := j.fst.snd.prodMk j.snd
  have y : Near (𝓝 (0, r.event t)) (x.1.2, x.2) := s.near
  have base := s.andThen (h.slow_jet ht y n)
  change NearJet n _ (Function.uncurry r.target) _ _ at base
  by_cases ht' : t ∈ r.span
  case neg =>
    refine base.congr ?_ .rfl
    filter_upwards [s.cd, h.slow_G (.inl ht') y i] with _ d e
    exact (d.continuousAt.eventually e).mono fun _ a => (a _).symm
  obtain ⟨l, b, p⟩ := h.waves ht' y i n
  have L := j.fst.fst.fst.smul (s.andThen l)
  have B := j.fst.fst.snd.smul (s.andThen b)
  have P := (((NearJet.const (ratio_near (n + 1)) hx).mul
    j.fst.fst.fst).mul j.fst.fst.snd).smul (s.andThen p)
  have sz := h.sliced_target ht
  have bg := base.post (g := encode)
    (encode_cd contDiffAt_id (sliced_entry sz.self_of_nhds).ne')
  have d := (((bg.add L).add B).add P).post (g := decode) (decode_cd contDiffAt_id)
  refine d.congr ?_ ?_
  · filter_upwards [s.cd, h.model_G ht' y i] with _ f e
    filter_upwards [f.continuousAt.eventually e] with z e'
    refine Eq.trans ?_ (e' (ratio (n + 1) • z.1.1)).symm
    simp only [model, PairSignal.model, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, ← mul_smul]
    rw [mul_comm z.1.1.1 _, mul_comm z.1.1.2 _, mul_assoc, mul_comm z.1.1.2 _]
    rfl
  · simpa using! sz.mono fun _ a => decode_encode_sliced a

lemma plot (ht : t ∈ r.times) (i : Color) {n : ℕ} (hn : 2 ≤ n) :
    PlotAt n uf (fun _ => r.corrected n i) r.target (0, r.event t) := by
  apply plotAt_of_symm (TendsCAt.of_nearJet (fun _ hx => h.corrected_jet ht hx i n))
    (by exact_mod_cast hn) (h.sliced_target ht).self_of_nhds
    ((h.sliced_target ht).mono fun _ hs => hs.isSymm)
  apply (eventually_prod_near (fun x : Controls × V 4 => (r.corrected n i x.1 x.2).IsSymm)).mpr
  intro x hx
  have y : Near (𝓝 (0, r.event t)) (x.1.2, x.2) := hx.fst.snd.prodMk hx.snd
  have e := (resize_near r.r n y).near
  rw [freeze_here] at e
  filter_upwards [e (h.sliced ht)] with _ s
  unfold corrected
  simp only [Function.comp_apply, G]
  split
  · exact decode_sym _
  · exact s.isSymm

lemma adjusted_orbit (ht : t ∈ r.times) (i : Color) {n : ℕ} (hn : 1 ≤ n)
    {x : Hy (Inputs Controls)} (hx : Near (𝓝 (0, r.z, t)) x) :
    NearJet n (orbit (r.corrected (n + 1) i) r.A) (orbit r.target r.A) x (0, r.z, t) ∧
    Ev (Lives (r.corrected (n + 1) i x.1) r.A x.2.1 x.2.2) := by
  have hs : Lives (r.target 0) r.A r.z t := by rw [target_zero]; exact h.lives.sub ht
  have ha : Along (r.target 0) r.A r.z t (fun z =>
      PlotAt ((n : ℕ∞ω) + 1) uf (fun _ => r.corrected (n + 1) i) r.target (0, z)) := by
    rw [target_zero, ← Nat.cast_add_one]
    exact fun _ hu => h.plot (uIcc_subset_uIcc_left ht hu) i (by omega)
  obtain ⟨hj, he, -⟩ := hs.tends_param (by exact_mod_cast hn) (by simp) ha
  have j := NearJet.id (n := n) hx
  have s := j.fst.prodMk ((NearJet.fixed (c := r.A) hx).prodMk j.snd)
  exact ⟨s.post_family hj,
    ((eventually_prod_near (fun y : Controls × ℝ × Phase × ℝ =>
      Lives (r.corrected (n + 1) i y.1) y.2.1 y.2.2.1 y.2.2.2)).mp he _ s.near : _)⟩

end Ready

/-! ## Undo scaling -/

def dial (n : ℕ) : Hy (Controls × X → Controls × X) :=
  fun x => (stretch (K ^ (n + 1)) x.1, x.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma dial_back [UIdx] (n : ℕ) (i : Color) (x : Controls × X) :
    r.corrected n i (dial n x).1 = r.G i x.1 := by
  simp [corrected, dial, stretch, ratio, k_pos.ne']

lemma price (n : ℕ) : K ^ n ≲[poly] 1 := by simpa using K_poly.pow n

omit [NormedSpace ℝ X] in
lemma dial_near {x : Hy (Controls × X)} {z : X}
    (hx : Near (𝓝 (0, z)) x) (ha : Close x.1.1 0) (n : ℕ) :
    Near (𝓝 (0, z)) (dial n x) := by
  have b := close_zero.mp ha
  have a : Limit (K ^ (n + 1) • x.1.1) 0 := by
    apply Limit.of_zero
    simp only [norm_smul]
    ugrow [price (n + 1), b]
  exact (a.near.prodMk hx.fst.snd).prodMk hx.snd

lemma dial_jet {x : Hy (Controls × X)} {z : X}
    (hx : Near (𝓝 (0, z)) x) (n k : ℕ) :
    JetAt poly k 1 (dial n) x := by
  have j := (haloJet (NearJet.id (n := k) hx)).mono_budget poly.base_le
  have d := j.fst.fst.const_smul (price (n + 1))
  simp only [mul_one] at d
  exact (d.prodMk j.fst.snd).prodMk j.snd

end Rig

omit [NormedSpace ℝ X] in
lemma localize {z : X} {p : Hy (X → Prop)}
    (h : ∀ᶠ w in uf ×ˢ 𝓝 z, @p w.1 w.2) {x : Hy X} (hx : Near (𝓝 z) x) :
    Ev (∀ᶠ y in 𝓝 x, p y) := by
  obtain ⟨_, hi, _, hz, a⟩ := mem_prod_iff.mp h
  filter_upwards [hi, hx (eventually_eventually_nhds.mpr hz)] with i hi hz
  exact hz.mono fun y h => @a (i, y) ⟨hi, h⟩

omit [NormedSpace ℝ X] in
lemma germ {z : X} {p : Hy (X → Prop)}
    (h : ∀ x : Hy X, Near (𝓝 z) x → Ev (p x)) {x : Hy X} (hx : Near (𝓝 z) x) :
    Ev (∀ᶠ y in 𝓝 x, p y) :=
  localize ((eventually_prod_near p).mpr h) hx

lemma through {a b : ℝ} {p : Hy (ℝ → Prop)}
    (h : ∀ t ∈ uIcc a b, ∀ x : Hy ℝ, Near (𝓝 t) x →
      Ev (x ∈ uIcc a b) → Ev (p x)) :
    Ev (∀ x ∈ uIcc a b, p x) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  obtain ⟨t, ht, hy⟩ := Limit.compact isCompact_Icc hx
  exact h t ht x hy hx

namespace Rig.Ready
variable {r : Rig} (h : r.Ready) {t : ℝ}
include h

lemma G_family (ht : t ∈ r.times) (i : Color) (n : ℕ) (hn : 2 ≤ n)
    {x : Hy (Controls × V 4)} (hx : Near (𝓝 (0, r.event t)) x) (ha : Close x.1.1 0) :
    Ev (FamilyAt n (r.G i) x) := by
  have hd := dial_near hx ha n
  have hj := h.corrected_jet ht hd i n
  have hs := localize (p := fun x : Controls × V 4 =>
      Bichar.Regular (r.corrected n i x.1) x.2)
    (h.plot ht i hn).eventually_regular hd
  filter_upwards [hj.cd, (dial_jet hx n n).cd, hs] with _ hj j hs
  refine ⟨(hj.comp _ j).congr_of_eventuallyEq ?_, ?_⟩
  · exact .of_forall fun y => (congrFun (r.dial_back n i y) y.2).symm
  · filter_upwards [j.continuousAt.eventually hs] with y hy
    rw [← r.dial_back n i y]
    exact hy.sliced

/-- On infinitesimal tubes and launch parameters, with tiny intensities,
ray evolution exists, near the central ray. All jets have polynomial
cost. This last bound allows safe square-free Taylor. -/
lemma orbit_halo (ht : t ∈ r.times) (i : Color)
    {x : Hy (Inputs Controls)} (hx : Near (𝓝 (0, r.z, t)) x) (ha : Close x.1.1 0) :
    Ev (Lives (r.G i x.1) r.A x.2.1 x.2.2) ∧
    Near (𝓝 (ray r.g r.A r.z t)) (orbit (r.G i) r.A x) ∧
    AllJetAt poly 1 (orbit (r.G i) r.A) x := by
  obtain ⟨j, l⟩ := h.adjusted_orbit ht i le_rfl (dial_near hx ha (1 + 1))
  constructor
  · filter_upwards [l] with _ l
    rw [dial_back] at l
    exact l
  constructor
  · have := j.near
    unfold orbit at this
    simp only [target_zero, dial_back] at this
    exact this
  · intro n
    have j := haloJet (h.adjusted_orbit ht i (n := n + 1) (by omega) (dial_near hx ha (n + 2))).1
    have k := (dial_jet hx _ _).comp_left (j.mono_budget poly.base_le) (.const _)
    refine (k.of_le (.of_forall (Nat.le_succ _))).congr (.of_forall (.of_forall fun y => ?_))
    simp only [orbit, dial_back]
    rfl

lemma point_halo (ht : t ∈ r.times) (i : Color)
    {x : Hy (Inputs Controls)} (hx : Near (𝓝 (0, r.z, t)) x) (ha : Close x.1.1 0) :
    Near (𝓝 (r.event t)) (Bichar.event (r.G i x.1) r.A x.2.1 x.2.2) := by
  have q := hx.snd.snd.prodMk (h.orbit_halo ht i hx ha).2.1.fst
  exact Limit.map (show Limit _ _ from q)
    (txCLE 3).continuous.continuousAt

lemma valid (i : Color)
    {b : Hy Controls} (hb : Near (𝓝 0) b) (ha : Close b.1 0)
    {z : Hy Phase} (hz : Near (𝓝 r.z) z) :
    Ev (Valid (r.G i) r.A b z r.B) := by
  have L := (h.orbit_halo right_mem_uIcc i (hb.prodMk (hz.prodMk (Limit.const _).near)) ha).1
  have F : Ev (∀ u ∈ r.times, FamilyAt 4 (r.G i) (b, Bichar.event (r.G i b) r.A z u)) := by
    apply through
    intro t ht u hu _
    have q := h.point_halo ht i (hb.prodMk (hz.prodMk hu)) ha
    exact h.G_family ht i 4 (by decide) (hb.prodMk q) ha
  exact (L.and F).mono fun a => ⟨a.1, a.2⟩

omit h in
private lemma δ_null {x v : X} {f : X → Y} (e : ∀ s : ℝ, f (x + s • v) = f x) :
    δ v f x = 0 := by
  by_cases d : DifferentiableAt ℝ f x
  · have d' := d.hasFDerivAt
    have hv : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
    have hf : HasDerivAt (fun s : ℝ => f (x + s • v)) (δ v f x) 0 :=
      HasFDerivAt.comp_hasDerivAt _ (by simpa using d') hv
    simp only [e] at hf
    exact hf.unique (hasDerivAt_const _ _)
  · simp [δ, fderiv_zero_of_not_differentiableAt d]

lemma windowed (i : Color) (a : Intensity)
    {b : Hy Controls} (hb : Near (𝓝 0) b) (ha : Close b.1 0)
    {z : Hy Phase} (hz : Near (𝓝 r.z) z) :
    Ev (Windowed (r.G i) r.A b z r.B r.χ (a, 0)) := by
  apply through
  intro t ht u hu _
  rw [ev_imp]
  intro he
  have hx := hb.prodMk (hz.prodMk hu)
  have q := h.point_halo ht i hx ha
  have hχ : ¬r.test t := fun ht => (he.and (hu ht)).exists.elim (fun _ h => h.1 h.2)
  have y : Near (𝓝 (0, r.event t)) (b.2, Bichar.event (r.G i b) r.A z u) := hb.snd.prodMk q
  filter_upwards [h.slow_G (.inr hχ) y i] with _ e
  let P (x : Inputs Controls × Phase) := (x.1.1.2, tx x.1.2.2 x.2.1)
  have c : Continuous P :=
    continuous_fst.fst.snd.prodMk ((txCLE 3).continuous.comp
      (continuous_fst.snd.snd.prodMk continuous_snd.fst))
  have e' : ∀ᶠ x in 𝓝 ((b, z, u), orbit (r.G i) r.A (b, z, u)), ∀ a,
      r.G i (a, (P x).1) (P x).2 = r.slowEval (resize r.r (P x)) :=
    (c.continuousAt (x := ((b, z, u), orbit (r.G i) r.A (b, z, u)))).eventually e
  filter_upwards [e'] with x e
  apply δ_null
  intro s
  unfold stage
  rcases x with ⟨⟨⟨a', q⟩, z', t'⟩, w⟩
  simp only [P] at e
  simp [axis, e]

end Rig.Ready

/-! ## Cube playback -/

abbrev faces : Finset ℕ := {0, 1}

def knobs : HC Intensity :=
  (if 0 ∈ bits then step else 0, if 1 ∈ bits then step else 0)

lemma knobs_close (s : Finset ℕ) : Close (vertex s knobs) 0 := by
  have c : Close step 0 := close_zero.mpr (by ugrow [step_tiny])
  have a (i : ℕ) : Close (if i ∈ s then step else 0) 0 := by
    by_cases h : i ∈ s
    · simpa [h] using c
    · simp [h, Close.refl]
  exact (a 0).pair (a 1)

omit [NormedSpace ℝ X] in
lemma tiny_near {x : Hy X} (hx : Close x 0) : Near (𝓝 0) x :=
  (Limit.of_zero (by have := close_zero.mp hx; ugrow [this]) : Limit x 0).near

namespace Rig
variable (r : Rig)

/-- Correspondence to a cube of played metrics and their slow modes. -/
structure Traces (i : Color) (g m : HC Met) : Prop where
  root : Ev (vertex ∅ g = r.g ∧ vertex ∅ m = r.m)
  inside {t} : t ∈ r.span →
    ∀ z : Hy (V 4), Near (𝓝 (r.event t)) z →
    Ev (OnCube faces (g z = r.model i knobs (0, z) ∧
      m z = K ^ r.r • fderiv ℝ (r.model i knobs) (0, z) (1, 0)))
  outside {t} : t ∈ r.times → t ∉ r.span →
    ∀ z : Hy (V 4), Near (𝓝 (r.event t)) z →
    Ev (OnCube faces (g z = r.g z ∧ m z = r.m z))

/-- Exit cube attached to the rig (and choice of the two columns). -/
def play (i : Color) : Exit :=
  fun y => orbit (r.G i) r.A ((knobs, y.1), y.2, r.B)

lemma play_root [UIdx] (i : Color) (y : Beam) :
    vertex ∅ (r.play i) y = ray (r.slow (y.1 / K ^ r.r)) r.A y.2 r.B := by
  change ray (r.G i (0, y.1)) _ _ _ = _
  rw [G_zero]

def string (i : Color) (s : Finset ℕ) : Hy (ℝ → Met) :=
  fun q => r.G i (vertex s knobs, q)

namespace Ready
variable {r} (h : r.Ready) {t : ℝ}
include h

lemma string_family (i : Color) (s : Finset ℕ) (ht : t ∈ r.times)
    {z : Hy (V 4)} (hz : Near (𝓝 (r.event t)) z) :
    Ev (FamilyAt 5 (r.string i s) (0, z)) := by
  have a := h.G_family ht i 5 (by decide)
    (((tiny_near (knobs_close s)).prodMk (Limit.const (0 : ℝ)).near).prodMk hz) (knobs_close s)
  filter_upwards [a] with _ f
  have e : ContDiffAt ℝ 5 (fun y : Sample => ((vertex s knobs, y.1), y.2)) (0, z) := by fun_prop
  exact ⟨f.cd.comp (f := fun y : Sample => ((vertex s knobs, y.1), y.2)) (0, z) e,
    e.continuousAt.eventually f.sliced_near⟩

variable {i : Color} {g m : HC Met} {s : Finset ℕ} {z : Hy (V 4)}

/-- Agreement of synthetic tangent with actual linear metric path
at each cube vertex and spatial point on the halo. This pointwise
test suffices to invoke Hamiltonian comparison. -/
lemma touch (ht : t ∈ r.times) (hz : Near (𝓝 (r.event t)) z)
    (hf : r.Traces i g m) (hs : s ⊆ faces) :
    Ev (∀ q, vertex s g z + (q / K ^ r.r) • vertex s m z =
      r.string i s 0 z + q • varMet (r.string i s) 0 1 z) := by
  have y := (Limit.const (0 : ℝ)).near.prodMk hz
  by_cases ht' : t ∈ r.span
  · filter_upwards [hf.inside ht' z hz, h.model_G ht' y i, h.string_family i s ht hz]
      with _ a b c q
    have d := (c.cd.differentiableAt (by decide))
    have e : (fun x : Sample => r.string i s x.1 x.2) =ᶠ[𝓝 (0, z)] r.model i (vertex s knobs) :=
      b.mono fun _ a => a _
    have l : vertex s g z = r.string i s 0 z := (a.vertex hs).1.trans e.eq_of_nhds.symm
    have w : vertex s m z =
        K ^ r.r • fderiv ℝ (r.model i (vertex s knobs)) (0, z) (1, 0) := (a.vertex hs).2
    have j : HasDerivAt (fun b : ℝ => r.string i s b z)
        (fderiv ℝ (fun x : Sample => r.string i s x.1 x.2) (0, z) (1, 0)) 0 :=
      (d.hasFDerivAt.comp_hasDerivAt (f := fun q : ℝ => (q, z)) 0
        ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ z)) : _)
    rw [l, w, ← e.fderiv_eq, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ k_pos.ne'),
      ← j.deriv]
    rfl
  · filter_upwards [hf.outside ht ht' z hz, h.slow_G (.inl ht') y i] with _ a b q
    have l : vertex s g z = r.g z := (a.vertex hs).1
    have w : vertex s m z = r.m z := (a.vertex hs).2
    have e : (fun q => r.string i s q z) =ᶠ[𝓝 0] fun q => r.g z + (q / K ^ r.r) • r.m z :=
      ((continuousAt_id.prodMk continuousAt_const).eventually b).mono fun _ b => b _
    have d := (((hasDerivAt_id' (0 : ℝ)).div_const (K ^ r.r)).smul_const (r.m z)).const_add (r.g z)
    have k : varMet (r.string i s) 0 1 z = (1 / K ^ r.r) • r.m z :=
      (d.congr_of_eventuallyEq e).deriv
    rw [l, w, k, show r.string i s 0 z = r.g z by simpa using e.eq_of_nhds, smul_smul,
      ← mul_div_assoc, mul_one]

/-- The synthetic ray exit is as good as the actual one to first
order, as germ in launch. -/
lemma matched (hf : r.Traces i g m) :
    Ev (OnCube faces (Like r.z (r.play i) (trueExit r.toPassage r.r g m))) := by
  rw [ev_cube]
  intro s hs
  let J : Hy (ℝ → Met) := fun q => vertex s g + (q / K ^ r.r) • vertex s m
  have c := knobs_close s
  have hb := (tiny_near c).prodMk (Limit.const (0 : ℝ)).near
  have hz := (Limit.const r.z).near
  have v := h.valid i hb c hz
  have a : Ev (Along (r.string i s 0) r.A r.z r.B (Tangent (r.string i s) J)) := by
    apply through
    intro t ht u hu _
    have q := h.point_halo ht i (hb.prodMk (hz.prodMk hu)) c
    have f := h.string_family i s ht q
    have e := germ (p := fun y => ∀ b,
      J b y = r.string i s 0 y + b • varMet (r.string i s) 0 1 y)
      (fun _ hy => h.touch ht hy hf hs) q
    exact (f.and e).mono fun x => ⟨x.1, x.2⟩
  filter_upwards [a, v] with _ a v
  exact (tangent_path (F := r.string i s) v.lives a : _)

end Ready
end Rig

/-! ## Tiny Taylor quotient -/

section

open MeasureTheory

def diffStep [UIdx] (a : X) (f : X → Y) (x : X) : Y :=
  step⁻¹ • (f (x + step • a) - f x)

variable [CompleteSpace Y]

lemma diffStep_taylor [UIdx] (a : X) (f : X → Y) (x : X)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • step • a)) :
    diffStep a f x - δ a f x =
      step • ∫ t in Icc (0 : ℝ) 1, (1-t) • δ a (δ a f) (x + t • step • a) := by
  let x' (t : ℝ) := x + t • step • a
  let F (t : ℝ) := step⁻¹ • f (x' t) + (1-t) • δ a f (x' t)
  have d (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt F (step • (1-t) • δ a (δ a f) (x' t)) t := by
    have g := hf t ht
    have D (u : X → Y) (hu : DifferentiableAt ℝ u (x' t)) :
        HasDerivAt (fun t => u (x' t)) (step • δ a u (x' t)) t := by
      rw [δ, ← map_smul]
      exact hu.hasFDerivAt.comp_hasDerivAt t (by
        simpa [x'] using ((hasDerivAt_id' t).smul_const (step • a)).const_add x)
    have p := (D f (g.differentiableAt (by decide))).const_smul step⁻¹
    rw [inv_smul_smul₀ step_pos.ne'] at p
    have q := D _ ((δ_cd (k := 1) g a).differentiableAt (by decide))
    convert! p.add (((hasDerivAt_id' t).const_sub 1).smul q) using 1
    rw [smul_comm]
    simp
  have c : ContinuousOn (fun t => step • (1-t) • δ a (δ a f) (x' t)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    exact (continuousAt_const.smul ((continuousAt_const.sub continuousAt_id).smul
      ((δ_cd (k := 0) (δ_cd (hf t ht) a) a).continuousAt.comp
        (by unfold x'; fun_prop)))).continuousWithinAt
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_smul]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (by simpa using d)
    c.intervalIntegrable]
  simp [diffStep, F, x', smul_sub]
  abel

end

/-- Function with all jets polynomial on the tiny halo. -/
structure Safe (f : Hy (X → Y)) (x : X) : Prop where
  jets {y : Hy X} : Close y x → AllJetAt poly 1 f y

namespace Safe
variable {x : X} {f : Hy (X → Y)} (h : Safe f x)
include h

lemma dir (a : X) : Safe (δ a f) x where
  jets hy := (h.jets hy).fderiv.map (ContinuousLinearMap.apply ℝ Y a)

variable [CompleteSpace Y]

lemma error (a : X) {y : Hy X} (hy : Close y x) (n : ℕ) :
    JSmall n (diffStep a f - δ a f) y := by
  let L : Hy (X → ℝ → Y) :=
    fun z t => (1-t) • δ a (δ a f) (z + t • step • a)
  let I := Icc (0 : ℝ) 1
  have hs : Close (step • a) 0 := close_zero.mpr (by
    simp only [norm_smul]
    ugrow [step_tiny, (Budget.Bound.const ‖a‖ (b := poly))])
  have hh (t : Hy ℝ) (ht : Modest t) : Close (y + t • step • a) x := by
    have c : Close (t • step • a) 0 := close_zero.mpr (by
      simp only [norm_smul]
      unfold Modest at ht
      ugrow [ht, step_tiny, (Budget.Bound.const ‖a‖ (b := poly))])
    simpa only [add_zero] using hy.add c
  have cost (t : Hy ℝ) (ht : Ev (t ∈ I)) : Modest t :=
    Modest.of_bound (.const 1) (ht.mono fun h => by rw [Real.norm_of_nonneg h.1]; exact h.2)
  have j (t : Hy ℝ) (ht : Ev (t ∈ I)) : AllJetAt poly 1 (Function.uncurry L) (y, t) := by
    have i := AllJetAt.id ((hy.modest (.const x)).pair (cost t ht))
    have g := i.snd.smul (.const (hs.modest (.const (0 : X))))
    simp only [mul_one] at g
    have d := (i.fst.add g).comp_left (((h.dir a).dir a).jets (hh t (cost t ht)))
    have e := ((AllJetAt.const (c := fun [UIdx] => (1 : ℝ)) (.const _)).sub i.snd).smul d
    simp only [mul_one] at e
    exact e
  have w := (AllJetAt.setIntegral_compact (.of_forall fun [UIdx] => (isCompact_Icc : IsCompact I)) j
    (μ := MeasureTheory.volume)).mono (.const _)
  have d := JAt.const_smul (q := True) (c := step) (by exact ⟨step_tiny.bound, fun _ => step_tiny⟩)
    (JAt.of_jet (w n))
  refine (d.weaken Or.inl).congr ?_
  have cd : Ev (∀ t ∈ I, ContDiffAt ℝ 2 f (y + t • step • a)) := by
    refine ev_forall.mpr fun t => ev_imp.mpr fun ht => ?_
    exact (h.jets (hh t (cost t ht)) 2).cd
  filter_upwards [cd] with _ cd
  have cz : ∀ᶠ z in 𝓝 y, ∀ t ∈ I, ContDiffAt ℝ 2 f (z + t • step • a) :=
    isCompact_Icc.eventually_forall_of_forall_eventually (fun t ht =>
      (continuousAt_fst.add (continuousAt_snd.smul continuousAt_const)).eventually
        ((cd t ht).eventually (by decide)))
  exact cz.mono fun z hz => diffStep_taylor a f z hz

lemma diff (a : X) : Safe (diffStep a f) x where
  jets hy n := by
    have j := ((h.error a hy n).jet.add ((h.dir a).jets hy n))
    simpa only [Pi.sub_apply, sub_add_cancel] using j

lemma error₂ (a b : X) (n : ℕ) :
    JSmall n (diffStep b (diffStep a f) - δ b (δ a f)) x := by
  have e := (h.diff a).error b .rfl n
  have k := (h.error a .rfl (n + 1)).deriv.map (ContinuousLinearMap.apply ℝ Y b)
  refine (e.add k).congr ?_
  filter_upwards [((h.diff a).jets .rfl 1).cd, ((h.dir a).jets .rfl 1).cd] with _ p q
  filter_upwards [p.eventually (by simp), q.eventually (by simp)] with y p q
  simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, ContinuousLinearMap.apply_apply,
    fderiv_sub (p.differentiableAt (by simp)) (q.differentiableAt (by simp))]
  unfold δ
  simp

end Safe

/-! ## Square-free Taylor on the fast intensity axes -/

def knob (s : Bool) : Intensity := if s then (0, 1) else (1, 0)
def lever (s : Bool) : Controls := (knob s, 0)
def line (t : ℝ) (a : Intensity) (y : Beam) : Inputs Controls := ((a, y.1), y.2, t)

lemma line_jets (t : ℝ) {a : Hy Intensity} (ha : Close a 0) (y : Beam) :
    AllJetAt poly 1 (line t a) y := by
  have j := AllJetAt.id (x := fun [UIdx] => y) (b := poly) (.const _)
  exact ((AllJetAt.const (ha.modest (.const 0))).prodMk j.fst).prodMk
    (j.snd.prodMk (.const (.const _)))

namespace Rig
variable (r : Rig)

/-- Fast first variation over the scaled slow and launch variables. -/
def one (i : Color) (s : Bool) (t : ℝ) : Hy (Beam → Phase) :=
  first (r.G i) r.A (lever s) ∘ line t 0

def two (i : Color) (t : ℝ) : Hy (Beam → Phase) :=
  second (r.G i) r.A (lever false) (lever true) ∘ line t 0

lemma play_single [UIdx] (i : Color) (s : Bool) :
    coef {s.toNat} (r.play i) =
      diffStep (axis (lever s)) (orbit (r.G i) r.A) ∘ line r.B 0 := by
  funext y
  rw [coef_apply, coef_singleton]
  cases s <;> simp [diffStep, line, axis, lever, knob] <;> rfl

lemma play_pair [UIdx] (i : Color) :
    coef faces (r.play i) =
      diffStep (axis (lever true))
        (diffStep (axis (lever false)) (orbit (r.G i) r.A)) ∘ line r.B 0 := by
  funext y
  rw [coef_apply, coef_two (show 0 ≠ 1 by decide)]
  simp [diffStep, line, axis, lever, knob]
  rfl

namespace Ready
variable {r} (h : r.Ready)
include h

lemma safe (i : Color) : Safe (orbit (r.G i) r.A) (line r.B 0 r.base) where
  jets {y} hy := by
    apply (h.orbit_halo right_mem_uIcc i hy.tendsto _).2.2
    refine Close.of_bound (C := ‖y - line r.B 0 r.base‖) hy (.of_forall ?_)
    exact le_trans (norm_fst_le (y - line r.B 0 r.base).1) (norm_fst_le _)

lemma regular (i : Color) (n : ℕ) : JRegular faces n (r.play i) r.base := by
  have v (s) : JetAt poly n 1 (vertex s (r.play i)) r.base := by
    have c := knobs_close s
    have d : Close (line r.B (vertex s knobs) r.base) (line r.B 0 r.base) :=
      (c.pair .rfl).pair .rfl
    exact ((line_jets r.B c r.base).comp_left ((h.safe i).jets d)) n
  refine ⟨ev_cube.mpr (fun s _ => (v s).cd), fun s hs => .of_jet ?_⟩
  have cases : s = ∅ ∨ (∃ b : Bool, s = {b.toNat}) ∨ s = faces :=
    (show ∀ s ∈ faces.powerset, s = ∅ ∨ (∃ b : Bool, s = {b.toNat}) ∨ s = faces
      by decide) s (Finset.mem_powerset.mpr hs)
  rcases cases with rfl | ⟨b, rfl⟩ | rfl
  · simp only [coef_empty]; exact v _
  · simp only [play_single]
    exact ((line_jets r.B .rfl r.base).comp_left (((h.safe i).diff _).jets .rfl)) n
  · simp only [play_pair]
    exact ((line_jets r.B .rfl r.base).comp_left ((((h.safe i).diff _).diff _).jets .rfl)) n

lemma compare (i : Color) (n : ℕ) :
    (∀ s : Bool, JSmall n (coef {s.toNat} (r.play i) - r.one i s r.B) r.base) ∧
      JSmall n (coef faces (r.play i) - r.two i r.B) r.base := by
  constructor
  · intro s
    simp only [play_single]
    exact (((h.safe i).error (axis (lever s)) .rfl n).comp (f := line r.B 0)
      (line_jets r.B .rfl r.base n) : _)
  · simp only [play_pair]
    exact (((h.safe i).error₂ (axis (lever false)) (axis (lever true)) n).comp
      (f := line r.B 0) (line_jets r.B .rfl r.base n) : _)

end Ready

/-- Exact mixed Hamiltonian observation, including the harmless
boundary cross product. The signal is minus this. -/
def drift (i : Color) : Hy (Beam → ℝ) := fun y =>
  tautB (vertex ∅ (r.play i) y) (r.two i r.B y) +
    tautB (r.one i true r.B y) (r.one i false r.B y)

/-- Reduce the exit cube calculation to fast-intensity first and mixed
variations at zero intensity, as jets over the beam variables. -/
theorem Ready.strike {r : Rig} (h : r.Ready) {i : Color} {g m : HC Met}
    (he : r.Traces i g m)
    (hs : ∀ s n, JSmall n (r.one i s r.B) r.base)
    {u : Hy (Beam → ℝ)}
    (hu : ∀ n, JSmall n (r.drift i + (Real.sqrt K)⁻¹ • u) r.base) :
    Strike r.toPassage r.r g m (r.play i) u := by
  have l (s : Bool) (n : ℕ) : JSmall n (coef {s.toNat} (r.play i)) r.base := by
    simpa only [sub_add_cancel] using ((h.compare i n).1 s).add (hs s n)
  refine ⟨?_, h.matched he, h.regular i, l false, l true, ?_⟩
  · filter_upwards [he.root] with _ e
    refine .of_forall fun y => ?_
    rw [play_root]
    change _ = ray (vertex ∅ g + _ • vertex ∅ m) _ _ _
    rw [e.1, e.2]
    rfl
  · intro n
    have j := (h.regular i n).cost ∅ (Finset.empty_subset _)
    simp only [coef_empty] at j
    have a := ((j.map tautB).app (h.compare i n).2).weaken Or.inr
    have b := (((hs true n).map tautB).app (hs false n)).weaken Or.inr
    refine ((b.sub a).sub (hu n)).congr (.of_forall (.of_forall fun y => ?_))
    change -tautB (vertex ∅ (r.play i) y) (coef faces (r.play i) y) - _ = _
    simp only [Pi.sub_apply, Function.comp_apply, Pi.add_apply, drift, map_sub]
    abel

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Kick.Act
