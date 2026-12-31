module

public import OAI.NumberTheory.Langlands.BlochKato.Cal.Mission
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Iris
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Yardstick

/-!
# A lighted deck from power
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Cal
open _root_.MeasureTheory _root_.Filter EN Lab Surface TimeGroup Set
open scoped Topology

section
variable {X : Geo finiteKit} {Ω : Type} [MeasurableSpace Ω] {μ ν : Measure Ω}
    {A : Lab finiteKit} {e : Eye X Ω} {J : Rotor X}
    (h : Sparkles e μ J) {t : ℝ} (ht : 0 < t) (x y : State X A)

include h

lemma Sparkles.meas_blink (t) : AEMeasurable (Pump.blink e t x y) μ := by
  unfold Pump.blink
  simp only [h.δ_eq]
  exact ((h.meas_D ..).div_const t).pow_const _

variable [IsCone X]
include ht

lemma Sparkles.blink_le (z : Ω) : Pump.blink e t x y z ≤ dist x y ^ 2 := by
  let f := h.fog ht z
  exact pow_le_pow_left₀ (f.nonneg x y) (f.le x y) _

lemma Sparkles.int_blink [IsFiniteMeasure ν] (a : ν ≪ μ) : Integrable (Pump.blink e t x y) ν :=
  (integrable_const (dist x y ^ 2)).mono' ((h.meas_blink x y t).mono_ac a).aestronglyMeasurable
    (.of_forall fun z => by rw [Pump.blink,Real.norm_of_nonneg (sq_nonneg _)]; exact h.blink_le ht x y z)

private lemma mist_tab [IsProbabilityMeasure ν] (a : ν ≪ μ)
    {b : ℝ} (p : ∫ z, mistCost e t x y z ∂ν ≤ b) :
    Tab ν b (mistCost e t x y) where
  pay := p
  val z := sub_nonneg.mpr (h.blink_le ht x y z)
  integrable := (integrable_const _).sub (h.int_blink ht x y a)

end

section
variable {I : Type} {p : Run I} {Ω : ℕ → Type} [∀ k, MeasurableSpace (Ω k)]
    {μ : ∀ k, Measure (Ω k)} {z : ∀ i, Ω (p.k i)}

lemma Lives.restrict (h : Lives p μ z) {s : ∀ k, Set (Ω k)} (m : ∀ k, MeasurableSet (s k))
    (hz : ∀ᶠ i in p.f, z i ∈ s (p.k i)) :
    Lives p (fun k => (μ k).restrict (s k)) z := by
  intro t ht
  suffices a : ∀ᶠ i in p.f, z i ∈ s (p.k i) → (⟨_,z i⟩ : Sigma Ω) ∈ t from
    hz.mp a
  apply h.eventually (P := fun k w => w ∈ s k → (⟨_,w⟩ : Sigma Ω) ∈ t)
  apply Tendsto.congr _ (UFrame.eventually_tail.mp ht)
  intro k
  rw [Measure.restrict_apply' (m k)]
  congr 1
  ext
  simp only [mem_inter_iff, mem_ofPred, Classical.not_imp]
  exact and_comm

lemma Lives.frame (h : Lives p μ z) {x : ℝ} (hx : 0 < x)
    (mass : ∀ k, μ k univ = ENNReal.ofReal x) :
    Lives p (fun k => Cal.frame (μ k)) z := by
  intro t ht
  apply h
  apply UFrame.eventually_tail.mpr
  have a := ENNReal.Tendsto.const_mul (UFrame.eventually_tail.mp ht)
    (Or.inr (ENNReal.ofReal_ne_top (r := x)))
  simpa only [Cal.frame, Measure.smul_apply, smul_eq_mul, mass, ←mul_assoc,
    ENNReal.mul_inv_cancel (by positivity : ENNReal.ofReal x ≠ 0) ENNReal.ofReal_ne_top,
    one_mul,mul_zero] using a

end

/-- Lens price. -/
abbrev visor := yard 0.4039

lemma visor_error {I} (p : Run I) :
    p.N 0.40385 (fun i => visor (p.k i) (-1)) :=
  .yardstick (by norm_num) (by norm_num) _

private lemma funds (c : ℝ) :
    ∀ᶠ k in home.f, c * visor k (-1) ≤ (glassScale k^5 / 2)^2 :=
  ((Run.M.const c).mn (visor_error home)).fits (by
    simp only [glassScale, ←inv_pow, mul_inv_rev,div_eq_mul_inv,inv_inv]
    exact ((Run.M.const _).mul (Run.M.self.pow _)).pow _)
    (.of_forall fun k => by
      unfold glassScale
      have := EE_pos 0.40385 k
      positivity)

namespace Mission

open Analysis.Langlands

variable (m : Mission)

lemma visor_tiny :
    ∀ᶠ k in home.f, ∀ {A} {x : State (m.E k).X A}, m.g.Band x → Pump.Tiny (m.E k) (visor k) x := by
  have a : home.N 0.4039 (fun k => (EE 0.404 k)⁻¹) := .inv (by norm_num) (by norm_num)
  have b : home.M 0.4038 (EE 0.4038) := .self
  filter_upwards [a.fits_yard (-10000), b.fits_yard (b := 0.4039) (by norm_num) (by norm_num)]
    with k x y
  intro _ _ h
  exact ⟨⟨h.mem,h.height.trans x⟩,h.size.trans y⟩

lemma rel_sparkles (k) :
    ∃ J, Sparkles (m.deck.rel k) (kappa (m.C.G k)) J :=
  let ⟨_,_,h,_⟩ := (m.primed k).eyes; ⟨_,h⟩

lemma rel_unwarp {μ : ∀ k, Measure (TimeGroup (m.C.G k))} {t : ℕ → ℝ}
    (can : ∀ᶠ k in home.f, 0 < t k ∧ ∃ (b : Bool) (f : Age (m.C.G k)),
      0 ≤ f ∧ Short f ∧ (∀ z, f z ≤ t k) ∧ visor k (-1) ≤ moment f b ∧
      μ k = frame (iris b f)) :
    Unwarped m.deck.rel μ t := by
  filter_upwards [can,m.visor_tiny,funds 1] with k a tiny lim
  rw [one_mul] at lim
  rcases a with ⟨ht,b,f,hf,hw,h,deep,eq⟩

  obtain ⟨_,hl⟩ := m.rel_sparkles k
  have p := ((visor k).pos _).trans_le deep
  have := frame_prob (iris_mass b hf) p
  rw [eq]
  refine ⟨ht,this,fun {A x y} hx hy => ?_⟩
  apply mist_tab hl ht x y ((frame_ac _).trans (iris_ac ..))
  apply le_trans _ lim
  apply integral_frame_le (iris_mass b hf) p
  rw [integral_iris b hf, ←(m.B k).deg_rel]
  exact (m.power k).rel (tiny hx) (tiny hy) hf hw ht h (by rwa [Surface.deg_rel])

variable {Ω : Type} {p : Run Ω}

lemma light_rel {z} (h : Deck.RelSpot m.C p z) : Spotlit p m.deck.rel z := by
  obtain ⟨(h : Lives _ _ _),L,hL⟩ := h
  obtain ⟨c,hc⟩ : ∃ c : ℝ, Tendsto (fun i => (z i).1.toAdd) p.f (𝓝 c) := by
    obtain ⟨c,_,e⟩ := (isCompact_Icc (a := -L) (b := L)).ultrafilter_le_nhds
      (p.U.ultra.map (fun i => (z i).1.toAdd)) (le_principal_iff.mpr (hL.mono fun _ => abs_le.mp))
    exact ⟨c,e⟩
  let a := c-1/100
  let b := c+1/100
  have ab : a < b := by dsimp [a,b]; linarith
  have hv := (h.restrict (fun _ => stripe_meas _ a b)
    (hc.eventually (Ioc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)))).frame
    (sub_pos.mpr ab) (fun _ => stripe_mass ..)
  refine m.deck.rel_looks.spotlit (fun t ht => m.rel_unwarp ?_) hv
  filter_upwards [(visor_error home).below (mul_pos ht (sub_pos.mpr ab))] with k hk
  obtain ⟨f,hf,hf',hs,hb,e⟩ :=
    stripe_profile (m.C.G k) ab (by dsimp [a,b]; linarith) ht
  exact ⟨ht,false,f,hf,hf',hs,hb.symm ▸ hk,e.symm⟩

variable {q : Nat.Primes}

lemma light_axis (b : Bool) (hq : q ∈ m.C.good) {z}
    (h : Deck.PoleSpot m.C p q z) : Spotlit p (m.deck.axis b q) z := by
  refine (m.deck.axis_looks b hq).spotlit (fun t ht => ?_)
    (Lives.frame h (logPrime_pos q) fun _ => phaseMeasure_univ ..)
  filter_upwards [m.visor_tiny,funds 1,(visor_error home).below ht]
    with k tiny lim ht'
  rw [one_mul] at lim
  obtain ⟨_,_,_,hl,_⟩ := (m.primed k).eyes
  have := frame_prob (phaseMeasure_univ (m.C.G k) q) (logPrime_pos q)
  refine ⟨ht,this,fun {A x y} hx hy => ?_⟩
  have := (m.primed k).cone
  apply mist_tab (hl b q hq) ht x y (frame_ac _)
  apply le_trans _ lim
  exact integral_frame_le (phaseMeasure_univ ..) (logPrime_pos q)
    ((m.power k).axis (tiny hx) (tiny hy) hq b ht')

lemma far_ray (hq : q ∈ m.C.good) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ∀ᶠ k in home.f, Pump.FarRay (m.B k) (visor k) q r t := by
  have big (x : ℝ) := (Run.M.const (p := home) (a := 0.1) x).fits_yard (b := 0.4039)
    (by norm_num) (by norm_num)
  filter_upwards [big (logPrime q), big r, (visor_error home).below hr,
    (visor_error home).below ht] with k a b c d
  exact ⟨hq,a,⟨c,b⟩,d⟩

private lemma leg_mass (k : ℕ) :
    legMeasure (m.C.G k) q univ = ENNReal.ofReal (logPrime q ^ 2) := by
  rw [legMeasure, ←univ_prod_univ, Measure.prod_prod, phaseMeasure_univ,pow_two,
    ENNReal.ofReal_mul (logPrime_pos q).le]

lemma light_ray (hq : q ∈ m.C.good) {r : ℝ} (hr : 0 < r) {z}
    (h : Deck.LegSpot m.C p q z) : Spotlit p (m.deck.ray q r) z := by
  have pos := pow_pos (logPrime_pos q) 2
  refine (m.deck.ray_looks hq hr).spotlit (fun t ht => ?_) (Lives.frame h pos m.leg_mass)
  filter_upwards [m.visor_tiny,funds (logPrime q ^ 2)⁻¹,m.far_ray hq hr ht]
    with k tiny lim ray
  obtain ⟨_,_,_,_,hl⟩ := (m.primed k).eyes
  have := frame_prob (m.leg_mass k) pos
  refine ⟨ht,this,fun {A x y} hx hy => ?_⟩
  have := (m.primed k).cone
  apply mist_tab (hl q hq r hr) ht x y (frame_ac _)
  apply le_trans _ lim
  apply integral_frame_le (m.leg_mass k) pos
  rw [mul_comm (G := ℝ) (_⁻¹),mul_assoc,inv_mul_cancel₀ pos.ne',mul_one]
  exact (m.power k).ray ray (tiny hx) (tiny hy)

lemma lighted : m.deck.Lighted where
  spot_rel _ _ := m.light_rel
  spot_axis _ b _ hq _ := m.light_axis b hq
  spot_ray _ _ hq _ hr _ := m.light_ray hq hr
end Mission

end OAI.NumberTheory.Langlands.BlochKato.Cal
