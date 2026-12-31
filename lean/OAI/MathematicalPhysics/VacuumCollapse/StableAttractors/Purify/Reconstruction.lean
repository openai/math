module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify.Observation
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FourthViewBlurPower
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroWFDetect
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.MicroWFWindows
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.MicroCoords
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.VDom
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev

/-!
# Reconstruction

Once both localization passes succeed (`Located`), we recover the
envelopes. This concludes purification (`reconstruct`).
This is done in two steps: analyze the low-pass cutoff, then assemble
the charge array.
-/

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify

set_option autoImplicit false
open scoped Accelerate FastAdditive

/-! ## Low-pass cutoff

At each charge blur the demodulation. Here is the elementary microlocal
fact about this cutoff. At aperture frequencies, a test of the blur
implies a test of the input. And at frequencies strictly below the
blur cap in powers there are no tests of the difference. To see
this, limit input to a slightly larger aperture and take the ordinary
Fourier transform.
-/

open scoped Dominance EvRW Price VDom

open MeasureTheory

namespace Cut

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
variable {K : Scale}

section
variable {u : X d → F} [Cur]

omit [Cur] in
theorem wave_cont (ξ : X d) : Continuous (Axes.wave ξ) :=
  (Axes.contDiff_wave 0).continuous.comp (continuous_const.prodMk continuous_id)

/-- In taking the FT of the blur, rewrite the integrand as a sheared
product; the two integrations separate. -/
theorem frequency_response (hu : Continuous u) (hs : HasCompactSupport u)
    (ξ : X d) (h : ℝ) (c : ℂ) :
    Axes.ft (K.blur .omni h u - c • u) ξ =
      (K.blur .omni h (Axes.wave ξ) 0 - c) • Axes.ft u ξ := by
  let a y := K.smoke .omni y • Axes.wave ξ (0 + h • y)
  let b x := Axes.wave (-ξ) x • u x
  have ha : Integrable a := K.blur_integrable BlurWindow.omni_valid (wave_cont ξ).continuousOn
  have hb : Integrable b :=
    ((wave_cont _).smul hu).integrable_of_hasCompactSupport hs.smul_left
  let k (z : X d × X d) := a z.1 • b (z.2 + h • z.1)
  have shear : MeasurePreserving (fun z : X d × X d => (z.1, z.2 + h • z.1))
      (volume.prod volume) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (g := fun y x => x + h • y)
      (by fun_prop) (ae_of_all _ fun _ => (measurePreserving_add_right ..).map_eq)
  have hk : Integrable k (volume.prod volume) :=
    shear.integrable_comp_of_integrable (ha.smul_prod hb)
  have split x : Axes.wave (-ξ) x • (K.blur .omni h u - c • u) x =
      (∫ y, k (y, x)) - c • b x := by
    rw [Pi.sub_apply, Pi.smul_apply, smul_sub, smul_comm _ c, Scale.blur, ← integral_smul]
    congr 2
    funext y
    dsimp only [k, a, b]
    rw [zero_add, smul_comm, smul_assoc, Axes.wave_add, mul_comm (Axes.wave (-ξ) x),
      ← mul_smul, ← mul_assoc, ← Axes.add_wave, add_neg_cancel, Axes.zero_wave, one_mul]
  simp only [Axes.ft, split]
  have hcb : Integrable (fun x => c • b x) := hb.smul c
  rw [integral_sub hk.integral_prod_right hcb, integral_smul, sub_smul]
  congr 1
  rw [← integral_prod_symm k hk, integral_prod k hk]
  have := FiniteDimensional.complete ℂ F
  simp only [k, integral_smul, integral_add_right_eq_self, integral_smul_const]
  rfl

end

abbrev step (K : Scale) : ℋ ℝ := K.val ^ (-0.94 : ℝ)

theorem step_pos : Ev (0 < step K) :=
  .all (Real.rpow_pos_of_pos K.pos _)

abbrev low (K : Scale) [Cur] (u : X d → F) := K.blur .omni (step K) u

variable {u : ℋ (X d → F)} {x y ξ : ℋ (X d)} {p : ℝ}

theorem close (h : Ev (y ∈ BlurWindow.omni.reads (step K) x)) : K.Bd (-0.94) (y-x) := by
  have h' : Ev (dist y x ≤ step K) := by
    evt [h, step_pos (K := K)] with h hp
    rwa [BlurWindow.omni_reads hp.le] at h
  unfold step at h'
  vdom [h']

theorem low_sym {b : ℝ}
    (h : ∀ y : ℋ (X d), K.Bd (-0.94) (y-x) → Ev (ContinuousAt u y) ∧ K.Bd b (u y)) :
    K.Sym 0.94 b (low K u) x := by
  have : CompleteSpace F := FiniteDimensional.complete ℂ F
  refine (K.blurry_omni.blur_sym step_pos ?_ (fun y hy => (h y (close hy)).2.dom)).cost
    (fun i => ?_)
  · show Ev (∀ y ∈ _, ContinuousWithinAt _ _ y)
    exact Ev.forall_imp.mpr fun y hy =>
      (h y (close hy)).1.mono fun hc => hc.continuousWithinAt
  · dsimp only [step]
    dominance

abbrev R (K : Scale) (p : ℝ) : ℋ (Fin d → ℝ) := fun _ => K.val ^ p

theorem r : K.Res (ι := Fin d) (R K p) := K.res_pow _

theorem nearby (hp : p ≤ 0.94) (h : Ev (y ∈ BlurWindow.omni.reads (step K) x)) :
    K.XNear (R K p) y x :=
  (Scale.xNear_mag (fun _ => K.pow_mag p)).mpr ((close h).mono (by price))

/-- Low-pass and low-pass minus identity, depending on c = 0 or 1. -/
def pass (K : Scale) (c : ℂ) [Cur] (u : X d → F) : X d → F :=
  low K u - c • u

omit [FiniteDimensional ℂ F] in
theorem pass_congr [Cur] {u v : X d → F} {y : X d} {c : ℂ}
    (h : Set.EqOn u v (BlurWindow.omni.reads (step K) y)) :
    pass K c u y = pass K c v y := by
  have hp := (Real.rpow_pos_of_pos K.pos (-0.94 : ℝ)).le
  have hy : y ∈ BlurWindow.omni.reads (step K) y := by
    rw [BlurWindow.omni_reads hp]; simpa using hp
  dsimp only [pass, Pi.sub_apply, Pi.smul_apply, low]
  rw [K.blur_congr BlurWindow.omni_valid h, h hy]

omit [FiniteDimensional ℂ F] in
/-- Cut the input to a slightly larger aperture. -/
theorem localize (hp : p ≤ 0.94) {c : ℂ} (h : K.Hit (R K p) (pass K c u) x ξ) :
    ∃ ψ : ℋ (X d → ℂ), K.Aperture (R K p) x ψ ∧
      K.Hit (R K p) (pass K c (fun y => ψ y • u y)) x ξ := by
  obtain ⟨b, χ, hχ, lo⟩ := h
  let S : ℋ (Set (X d)) := {z | ∃ y, χ y ≠ 0 ∧ z ∈ BlurWindow.omni.reads (step K) y}
  have hs (z : ℋ (X d)) (hz : Ev (z ∈ S)) : K.XNear (R K p) x z := by
    obtain ⟨y, h₁, h₂⟩ := Ev.exists_and.mp hz
    exact (hχ.near h₁).symm.trans (nearby hp h₂).symm
  obtain ⟨ψ, hψ, e⟩ := Scale.exists_aperture r S hs
  refine ⟨ψ, hψ, b, χ, hχ, lo.congr ?_⟩
  evt [e]
  congr 1
  funext y
  by_cases hy : χ y = 0
  · simp [hy]
  congr 1
  exact pass_congr fun z hz => by simp [(e z ⟨y, hy, hz⟩).eq_of_nhds]

theorem low_field (hu : K.FieldOK u) : K.FieldOK (low K u) := by
  intro x
  obtain ⟨b, hb⟩ := (hu.tame (N := R K 0.94) (x := x)).sym 0
  refine jet_sym (low_sym (b := b) (fun y hy => ?_))
  have h := hb y (((Scale.xNear_mag (fun _ => K.pow_mag 0.94)).mpr hy).symm)
  exact ⟨h.uc.continuous, .of_dom h.val⟩

omit [FiniteDimensional ℂ F] in
theorem pass_supp (hu : K.SuppMod u) (c : ℂ) : K.SuppMod (pass K c u) := by
  have near (x : ℋ (X d)) (hx : Ev (pass K c u x ≠ 0)) :
      ∃ y : ℋ (X d), K.Bd (-0.94) (y-x) ∧ Ev (u y ≠ 0) := by
    have : Ev (∃ y ∈ BlurWindow.omni.reads (step K) x, u y ≠ 0) := by
      evt [hx]
      by_contra! he
      apply hx
      rw [pass_congr (v := 0) (fun y hy => he y hy)]
      simp [pass, low, K.blur_zero]
    obtain ⟨y, hy, hn⟩ := Ev.exists_and.mp this
    exact ⟨y, close hy, hn⟩
  intro x y hx hy
  obtain ⟨x', hx, hn⟩ := near x hx
  obtain ⟨y', hy, hn'⟩ := near y hy
  vdom [hx, hy, hu x' y' hn hn']

/-- Detection through the filter: a hit after filtering implies a hit
with non-negligible frequency multiplier. -/
theorem detected (hp : p ≤ 0.94) {c : ℂ}
    (hu : K.HitTame (R K p) u x)
    (h : K.Hit (R K p) (pass K c u) x ξ) :
    ∃ η : ℋ (X d), K.FNear (R K p) ξ η ∧ K.Hit (R K p) u x η ∧
      ¬ K.Negl (low K (Axes.wave η) 0 - c) := by
  obtain ⟨ψ, ha, ht⟩ := localize hp h
  let v : ℋ (X d → F) := fun y => ψ y • u y
  have vf : K.FieldOK v := ha.field_smul r hu
  have vs : K.SuppMod v := (ha.suppMod r).mono (Ev.all (fun h => tsupport_smul_subset_left _ _ h))
  have pf : K.FieldOK (pass K c v) := fun y =>
    (low_field vf y).sub ((vf y).clm (c • ContinuousLinearMap.id ℝ F))
  obtain ⟨η, he, hn⟩ := ht.ft r pf (pass_supp vs c)
  have e : Ev (Axes.ft (pass K c v) η = (low K (Axes.wave η) 0 - c) • Axes.ft v η) := by
    evt [vf.smooth 0, vs.compact] with hv vs
    exact frequency_response hv.continuous vs η _ c
  change ¬ K.Negl (Axes.ft (pass K c v) η) at hn
  evrw [e] at hn
  refine ⟨η, he, Scale.hit_iff.mpr ⟨ψ, ha, ?_⟩, ?_⟩
  · have hw := (low_sym (x := 0) (u := Axes.wave η) (K := K) (b := 0) (fun _ _ =>
      ⟨by evt []; exact (wave_cont _).continuousAt, by
        intro d hd
        evt []
        rw [Axes.norm_wave]
        exact Real.one_le_rpow K.one_lt.le hd.le⟩)).kval
    change ¬ K.Negl (Axes.ft v η)
    dominance only [hw, hn]
  · dominance only [vf.modt_ft vs η, hn]

theorem near_one (h : K.Bd 0.92 ξ) : K.Negl (low K (Axes.wave ξ) 0 - 1) := by
  let D := View.all K (X d)
  have cap : D.Cap 0.92 (Axes.wave ξ) := by
    refine ⟨0, (View.band_zero_bare (d := D) (by price)).mpr (fun y _ => ?_)⟩
    have hn : K.FNear (R K 0.92) ξ 0 :=
      (Scale.fNear_mag (fun _ => K.pow_mag 0.92)).mpr (by simpa only [sub_zero] using h)
    simpa only [Real.rpow_zero] using hn.wave_sym y
  have ne := cap.blur_error (U := D) (a := 0.94) K.blurry_omni step_pos (by price)
    (K.pow_mag _).bd (fun _ _ _ _ => ⟨trivial, .refl⟩)
  intro b
  simpa only [Pi.sub_apply, Axes.wave_zero] using
    View.Bd.bare_val (d := D) (ne.bd b) 0 trivial

theorem of_low (hp : p ≤ 0.94)
    (hu : K.HitTame (R K p) u x)
    (h : K.Hit (R K p) (low K u) x ξ) :
    K.Hit (R K p) u x ξ := by
  obtain ⟨η, hn, h', -⟩ := detected (c := 0) hp hu (h.change fun _ _ => by evt []; simp [pass])
  exact h'.move r (.refl _) hn.symm

theorem low_id (hp : p ≤ 0.92)
    (hu : K.HitTame (R K p) u x)
    (hξ : K.Bd 0.92 ξ) :
    ¬ K.Hit (R K p) (low K u - u) x ξ := by
  intro h
  obtain ⟨η, hn, -, hn'⟩ := detected (c := 1) (by price) hu
    (h.change fun _ _ => by evt []; simp [pass])
  have hb := (Scale.fNear_mag (fun _ => K.pow_mag p)).mp hn
  exact hn' (near_one (by vdom [hp, hb, hξ]))

end Cut

/-! ## Assembling the charge array

Operationally, the cutoff kills all the other
charges and acts as identity on the desired one. -/

namespace Frame

variable {α ι : Type} [Fintype ι]

/-- The proposed envelopes. -/
def store (f : Frame α ι) : ℋ (α → X 4 → ι → ℂ) :=
  fun q y => (f.c.mask q y : ℂ) • Cut.low f.K (demod f.c q f.u) y

def layer (f : Frame α ι) : ℋ (α → X 4 → ι → ℂ) :=
  fun q y => f.c.wave q y • f.store q y

variable [DecidableEq ι] {f : Frame α ι}
  {q : ℋ α} {x ξ : ℋ (X 4)}

namespace Sound
variable (s : f.Sound)
include s

theorem store_sym (hx : f.core .fine x) (hq : Ev (q ∈ f.c.charges)) :
    f.K.Sym 0.94 f.peak (f.store q) x :=
  (((s.mask_sym (s.dom hx) hq).clm Complex.ofRealCLM).kcost (by price)).ksmul₀
    (Cut.low_sym (fun _ hy =>
      let h := s.signal_sym (s.dom (s.stable hx (hy.mono (by price)))) hq
      ⟨h.uc.continuous, h.kval⟩))

theorem layer_tame (hx : f.core .fine x) (q : ℋ α) (hq : Ev (q ∈ f.c.charges)) :
    f.K.HitTame (f.res .coarse) (f.layer q) x := fun _ hy =>
  let hc := s.core_near hx hy
  jet_sym ((s.wave_sym (s.dom hc) hq).1.ksmul₀ ((s.store_sym hc hq).kcost (by price)))

variable (pc : f.Located .coarse) (pf : f.Located .fine)
include pc pf

/-- A test of a stored envelope is in the mask, at frequency exponent
at most .94. Removing mask and low-pass gives a test of the demodulated
signal. Hence fine location applies. -/
theorem store_freq (hx : f.core .fine x) (hq : Ev (q ∈ f.c.charges))
    (h : f.K.Hit (f.res .fine) (f.store q) x ξ) :
    f.K.Allowed f.c q x ∧ f.K.Bd 0.05 ξ := by
  have hh : f.K.Hit (f.res .fine) (f.signal q) x ξ := by
    refine Cut.of_low (by dsimp only [Test.width]; price) (fun z hz =>
      jet_sym (s.signal_sym (s.dom_near hx hz) hq)) ?_
    exact Scale.Hit.of_smul (a := fun z => (f.c.mask q z : ℂ)) h (f.res_ok _) 0 fun _ hz =>
      ((s.mask_sym (s.dom_near hx hz) hq).clm Complex.ofRealCLM).kcost
        (by dsimp only [Test.width]; price)
  obtain ⟨y, hy, hn⟩ := h.val (f.res_ok _)
  have hm : Ev (f.c.mask q y ≠ 0) := by
    refine Ev.not_iff.mpr fun he => hn ?_
    dsimp only [store]
    evrw [he]
    simp only [Complex.ofReal_zero, zero_smul]; dominance
  have hb := basic_freq h (by dsimp only [Test.width]; price)
    fun _ hz => s.store_sym (s.core_near hx hz) hq
  obtain ⟨ha, hb⟩ := s.masked_fine pc (s.outer hx) hq
    (res_near hy) hm hh (hb.mono (by price))
  exact ⟨ha, pf ⟨q, x, ξ⟩ ⟨hx, ha, (fun h => by cases h),
    hb.mono (by dsimp only [Game.cap]; price)⟩ hh⟩

omit s pc pf [DecidableEq ι] in
theorem empty {m : Test} {v : ℋ (X 4 → ι → ℂ)}
    (ht : f.K.HitTame (f.res m) v x)
    (h : ∀ ξ : ℋ (X 4), ¬ f.K.Hit (f.res m) v x ξ) (n : ℕ) (b : ℝ) :
    f.K.g.Sym n v x (fun _ => 1) (1 * f.K.val ^ b) := by
  refine ⟨(fun k _ => ht.here.uc k le_top), fun w _ _ => ?_⟩
  have hn : f.K.Negl (pds w v x) := by
    by_contra nh
    obtain ⟨ξ, hh⟩ := Scale.hit_of_pds (f.res_ok _) ht w nh
    exact h ξ hh
  simpa using (hn b).dom

/-- Thus valid envelopes by detection. -/
theorem envelope : (f.view .fine).Env f.c 0.05 f.peak f.store := by
  constructor
  · intro q hq
    refine (View.band_zero_bare (d := f.view .fine) (by price)).mpr fun x hx => ?_
    refine Scale.sym_of_hits (f.res_ok .fine) (f.K.res_pow _) ?_ (fun y hy =>
      jet_sym (s.store_sym (s.core_near hx hy) hq)) ?_ ?_
    · intro; dsimp only [res, Test.width]; dominance
    · intro ξ hh
      exact (Scale.fNear_mag (fun _ => f.K.pow_mag _)).mpr
        (by simpa only [sub_zero] using (s.store_freq pc pf hx hq hh).2)
    · intro y hy
      have hd := (Scale.xNear_mag (fun _ => f.K.pow_mag 0.05)).mp hy.symm
      exact (s.store_sym (s.stable hx (hd.mono (by price))) hq).kval
  · intro q hq n b x hx
    exact empty (fun _ hy => jet_sym (s.store_sym (s.core_near hx.1 hy) hq))
      (fun _ hh => hx.2 (s.store_freq pc pf hx.1 hq hh).1) n b

/-- Frequency consequence at coarse resolution. -/
theorem store_coarse (hx : f.core .fine x) (hq : Ev (q ∈ f.c.charges))
    (h : f.K.Hit (f.res .coarse) (f.store q) x ξ) :
    f.K.Allowed f.c q x ∧ f.K.Bd 0.92 ξ := by
  obtain ⟨η, hN, hh⟩ := h.coarser (f.res_ok _) (f.res_ok .fine)
    (fun _ hy => jet_sym (s.store_sym (s.core_near hx hy) hq))
    (fun _ => by dsimp only [res, Test.width]; dominance)
  obtain ⟨ha, hb⟩ := s.store_freq pc pf hx hq hh
  have hn := (Scale.fNear_mag (fun _ => f.K.pow_mag 0.55)).mp hN
  exact ⟨ha, by vdom [hn, hb]⟩

/-- Tests of partial sums must match a label in the sum. -/
theorem pick (hx : f.core .fine x) (t : ℋ (Finset α)) (hs : Ev (t ⊆ f.c.charges))
    (hh : f.K.Hit (f.res .coarse) (fun y => ∑ q ∈ t, f.layer q y) x ξ) :
    ∃ q : ℋ α, Ev (q ∈ t) ∧ f.K.Allowed f.c q x ∧ f.K.Bd 0.92 (ξ - f.c.grad q x) := by
  have : Nonempty α := Ev.const_iff.mp (.all ⟨f.c.lf⟩)
  have cm : f.K.Modt (t.card : ℋ ℝ) := by
    refine (s.carrier.count.mono_left ?_).modt
    evt [hs]
    simpa using Finset.card_le_card hs
  obtain ⟨q, hq, _, hit⟩ := Scale.Hit.of_sum (w := f.layer) hh (f.res_ok _) cm
    (fun q hq => s.layer_tame hx q (Ev.forall_imp.mp hs q hq))
  have hqc := Ev.forall_imp.mp hs q hq
  exact ⟨q, hq, s.store_coarse pc pf hx hqc (s.of_wave (s.outer hx) hqc hit).hit⟩

omit pc pf in
/-- Near this label's frequency, this single layer matches u. -/
theorem no_diff (hx : f.core .fine x)
    (hq : f.K.Allowed f.c q x) (hb : f.K.Bd 0.92 (ξ - f.c.grad q x)) :
    ¬ f.K.Hit (f.res .coarse) (f.layer q - f.u) x ξ := by
  intro h
  let v : ℋ (X 4 → ι → ℂ) := Cut.low f.K (f.signal q) - f.signal q
  have ht : f.K.Hit (f.res .coarse) (fun y => f.c.wave q y • v y) x ξ := by
    refine h.change (fun y hy => ?_)
    have hd := s.dom_near hx hy
    have ha := s.carrier.stable _ _ _ (s.dom hx) hd hq (near hy)
    evt [s.carrier.mask _ _ hd ha] with hm
    have e : f.c.mask q y = 1 := hm.eq_of_nhds
    simp [layer, store, e, v, signal, smul_sub, demod, Carrier.wave, smul_smul, ← Carrier.cis_add]
  obtain ⟨_, ht⟩ := ht
  exact Cut.low_id (by dsimp only [Test.width]; price)
    (fun y hy => jet_sym (s.signal_sym (s.dom_near hx hy) hq.mem)) hb
    (s.of_wave (s.outer hx) hq.mem ht).hit

/-- Both spectral conclusions imply a splitting.
By detection, it remains to rule out coarse tests of the error. -/
public theorem reconstruct : f.Clear := by
  classical
  have he := s.envelope pc pf
  have hc : (f.view .fine).CarrierOK f.c f.δ :=
    s.carrier.restrict (fun _ hx => s.dom hx)
  have hr := he.realize hc (by price)
  refine ⟨_, _, he, View.Null.symm ?_⟩
  intro n b x hx
  change f.core .fine x at hx
  have ht : f.K.HitTame (f.res .coarse) (f.c.realize f.store) x :=
    fun _ hy => jet_sym (View.Band.bare_sym (d := f.view .fine) hr
      (by price) _ (s.core_near hx hy))
  have hu : f.K.HitTame (f.res .coarse) f.u x :=
    fun _ hy => jet_sym (s.u_sym (s.dom_near hx hy))
  refine empty (fun y hy => (ht y hy).sub (hu y hy)) (fun ξ h => ?_) n b
  -- By the matching rule and coarse location, such a test would also have to match a label.
  obtain ⟨p, hp, hb⟩ : ∃ p : ℋ α, f.K.Allowed f.c p x ∧ f.K.Bd 0.92 (ξ - f.c.grad p x) := by
    rcases h.of_sub (f.res_ok _) ht with hh | hh
    · obtain ⟨p, -, h⟩ := s.pick pc pf hx _ (.all id) hh
      exact ⟨_, h⟩
    exact s.coarse pc (s.outer hx) hh
  -- Split off that label: test impossible on that difference by no_diff,
  -- impossible on the rest by separation.
  have hh : f.K.Hit (f.res .coarse)
      ((f.layer p - f.u) + fun y => ∑ q ∈ f.c.charges.erase p, f.layer q y) x ξ := by
    refine h.change (fun y _ => ?_)
    evt [hp.mem] with hm
    change (∑ q ∈ f.c.charges, f.layer q y) - f.u y =
      f.layer p y - f.u y + ∑ q ∈ f.c.charges.erase p, f.layer q y
    rw [sub_add_eq_add_sub, Finset.add_sum_erase _ (fun q => f.layer q y) hm]
  have vp := s.layer_tame hx _ hp.mem
  rcases hh.of_add (f.res_ok _) (fun y hy => (vp y hy).sub (hu y hy)) with e | e
  · exact s.no_diff hx hp hb e
  obtain ⟨q, hq, hqa, hb'⟩ := s.pick pc pf hx _ (by evt []; exact Finset.erase_subset ..) e
  have hs := s.carrier.sep_of_allowed (s.dom hx) hqa hp
    (hq.mono fun hq => (Finset.mem_erase.mp hq).1)
  vdom [hs, hb, hb']

end Sound
end Frame

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Purify
