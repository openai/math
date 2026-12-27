module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Orbit.Fields

/-! # Orbit energy: price of a field

The price measures the limiting difference between primitive and
Dirichlet energy after rescaling. By the flat limit, compactly supported
fields have zero total price. A cutoff then lets us change the field
inside a compact set without changing the price on that set, provided
the field stays fixed outside.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Orbit

open _root_.OAI.NumberTheory.BirchSwinnertonDyer
open Set _root_.Filter Filter Metric Bornology Topology RS CAT MeasureTheory
open scoped Real NNReal ENNReal
open Complex (I)

structure Region (s : Set ℂ) : Prop where
  bd : Bornology.IsBounded s
  meas : MeasurableSet s

lemma region {s : Set ℂ} (hs : IsCompact s) : Region s :=
  ⟨hs.isBounded, hs.measurableSet⟩

variable {s t : Set ℂ} in
lemma Region.diff (hs : Region s) (ht : Region t) : Region (s \ t) :=
  ⟨hs.bd.subset sdiff_subset, hs.meas.diff ht.meas⟩

abbrev UF : Filter ℕ := hyperfilter ℕ

lemma uf_le : UF ≤ atTop := Nat.hyperfilter_le_atTop

def affine (a b z : ℂ) := b + a * z

variable {X : Type*} [MetricSpace X]

lemma mass_affine
    [CAT0 X] [CompleteSpace X] [WSpace X] {s : Set ℂ}
    {a : ℂ} (ha : a ≠ 0) (b : ℂ)
    (c : Charge X) (g : ℂ → X) (hs : MeasurableSet s) :
    c.mass g (affine a b '' s) = c.mass (g ∘ affine a b) s := by
  unfold affine
  apply c.ét _ _ _ hs
  · intro z _
    refine étAt_complex.mpr ⟨by fun_prop, ?_⟩
    rw [(((hasDerivAt_id' z).const_mul a).const_add b).deriv]
    simpa using ha
  · intro _ _ _ _ h
    exact mul_left_cancel₀ ha (add_left_cancel h)

variable [CAT0 X] [CompleteSpace X] [WSpace X]
variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]

section
variable [FiniteDimensional ℝ A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def Lift.pay (o : Lift X A E) (u : ℕ → ℂ → A) (s : Set ℂ) : ℝ :=
  limUnder UF (o.delta u s)

variable (o : Lift X A E)

def Lift.price (f : ℂ → A) (s : Set ℂ) : ℝ := o.pay (fun _ => f) s
end

lemma Lift.pay_congr
    [FiniteDimensional ℝ A]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {u v : ℕ → ℂ → A} (o : Lift X A E) {s : Set ℂ}
    (hs : MeasurableSet s)
    (he : ∀ z ∈ s, ∀ n, u n =ᶠ[𝓝 z] v n) :
    o.pay u s = o.pay v s := by
  suffices o.delta u s = o.delta v s from congrArg (limUnder UF) this
  funext n
  have h (z) (hz : z ∈ s) : o.map u n =ᶠ[𝓝 z] o.map v n :=
    (he z hz n).mono fun _ => congrArg (o.φ ∘ zoom n)
  rw [Lift.delta, Lift.delta, measureReal_def, measureReal_def,
    o.e.toCharge.congr hs h, (dir X).congr hs h]
  rfl

namespace Lift

lemma e_ac
    [FiniteDimensional ℝ A]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (o : Lift X A E)
    (g : ℂ → X) : o.e.mass g ≪ volume := by
  intro s hs
  exact nonpos_iff_eq_zero.mp ((o.e.bound _ _).trans (by rw [dir_ac g hs, mul_zero]))

end Lift

lemma Lift.price_affine
    [FiniteDimensional ℝ A]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : ℂ → A} (o : Lift X A E) {s : Set ℂ}
    {a : ℂ} (ha : a ≠ 0) (b : ℂ) (hs : MeasurableSet s) :
    o.price f (affine a b '' s) = o.price (f ∘ affine a b) s := by
  unfold price pay
  congr 1
  funext n
  rw [delta, delta, measureReal_def, measureReal_def,
    mass_affine ha b _ _ hs, mass_affine ha b _ _ hs]
  rfl

variable [FiniteDimensional ℝ A] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace Approaches

lemma equiv
    [FiniteDimensional ℝ E] {u : ℕ → ℂ → A} {f : ℂ → A} (o : Lift X A E) {s : Set ℂ}
    (hu : Approaches u f) (hs : Region s) (a : ℕ → A)
    (ha : ∀ᶠ n in atTop, IsUnit (a n)) (G : ℕ → ℂ → X)
    (he : ∀ n z, G n z = o.φ (a n * zoom n (u n z))) :
    ∀ᶠ n in UF, o.e.mass (G n) s = o.e.mass (o.map u n) s ∧
      (dir X).mass (G n) s = (dir X).mass (o.map u n) s := by
  obtain ⟨K,hK,hk⟩ := larger hs.bd
  obtain ⟨C,hC⟩ := hu.bound hK
  have h : {x : A | IsUnit x} ∈ 𝓝 (1:A) := near_unit isUnit_one
  apply Eventually.filter_mono uf_le
  filter_upwards [ha,hC,blows_into h C] with n hn hc hu
  obtain ⟨p,hp,hm,he'⟩ := o.eqv (a n) hn
  have eq (z) (hz : z ∈ s) : G n =ᶠ[𝓝 z] p ∘ o.map u n := by
    filter_upwards [hk z hz] with w hw
    rw [he]
    exact (he' _ (hu _ (hc w hw))).symm
  rw [o.e.toCharge.congr hs.meas eq, hm, (dir X).congr hs.meas eq,
    dir_eq_of_dist_eq (g := o.map u n) (f := p ∘ _) (fun _ _ => hp.dist_eq _ _)]
  exact ⟨rfl,rfl⟩

end Approaches

variable [FiniteDimensional ℝ E]
variable {u v : ℕ → ℂ → A} {f g : ℂ → A} (o : Lift X A E) {s t : Set ℂ}

namespace Approaches

lemma finite (hu : Approaches u f) (hs : Region s) :
    ∀ᶠ n in UF, (dir X).mass (o.map u n) s ≠ ∞ ∧ o.e.mass (o.map u n) s ≠ ∞ := by
  filter_upwards [(hu.map_good o hs.bd.isCompact_closure.isBounded).filter_mono uf_le]
    with n hn
  have h : (dir X).mass (o.map u n) s < ∞ :=
    (measure_mono subset_closure).trans_lt
      (dir_mass_lt_top hs.bd.isCompact_closure (fun z hz => (hn z hz).niceAt))
  exact ⟨h.ne, ((o.e.bound _ _).trans_lt (ENNReal.mul_lt_top (by norm_num) h)).ne⟩

lemma delta_bound (hu : Approaches u f) (hs : Region s) :
    ∀ᶠ n in UF, |o.delta u s n| ≤ ((dir X).mass (o.map u n)).real s / r n ^ 2 := by
  filter_upwards [hu.finite o hs] with n ⟨hd,he⟩
  rw [Lift.delta, abs_div, abs_of_nonneg (sq_nonneg (r n))]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  rw [abs_sub_le_iff]
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞) hd)
    (o.e.bound _ _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
  simp only [measureReal_def]
  constructor <;> linarith [ENNReal.toReal_nonneg (a := o.e.mass (o.map u n) s)]

lemma limit (hu : Approaches u f) (hs : Region s) :
    Tendsto (o.delta u s) UF (𝓝 (o.pay u s)) := by
  have he := ((hu.limit_dir o hs.bd hs.meas).mono_left uf_le).eventually
    (gt_mem_nhds (lt_add_one _))
  let b := ((dir E).mass (o.L ∘ f)).real s + 1
  obtain ⟨a,-,ha⟩ := (isCompact_closedBall 0 b).ultrafilter_le_nhds
    ((hyperfilter ℕ).map (o.delta u s)) (le_principal_iff.mpr (show
      ∀ᶠ n in UF, o.delta u s n ∈ closedBall 0 b from
      (he.and (hu.delta_bound o hs)).mono fun _ h =>
        mem_closedBall_zero_iff.mpr (h.2.trans h.1.le)))
  exact tendsto_nhds_limUnder ⟨a, ha⟩

lemma pay_bound (hu : Approaches u f) (hs : Region s) :
    |o.pay u s| ≤ ((dir E).mass (o.L ∘ f)).real s :=
  le_of_tendsto_of_tendsto (hu.limit o hs).abs ((hu.limit_dir o hs.bd hs.meas).mono_left uf_le)
    (hu.delta_bound o hs)

lemma pay_diff (hu : Approaches u f) (hs : Region s) (ht : Region t) (h : t ⊆ s) :
    o.pay u (s \ t) = o.pay u s - o.pay u t := by
  refine tendsto_nhds_unique (hu.limit o (hs.diff ht))
    (((hu.limit o hs).sub (hu.limit o ht)).congr' ?_)
  filter_upwards [hu.finite o hs] with n ⟨a,b⟩
  simp only [Lift.delta, measureReal_sdiff h ht.meas a, measureReal_sdiff h ht.meas b]
  ring

lemma pay_zero (hu : Approaches u f) {K} (hK : IsCompact K)
    (hu' : ∀ n, Out K (u n)) (hf : Out K f) :
    o.pay u K = 0 :=
  tendsto_nhds_unique (hu.limit o (region hK))
    ((hu.limit_zero o hK hu' hf).mono_left uf_le)

end Approaches

lemma cutoff (hs : IsCompact s) (ht : IsOpen t) (h : s ⊆ t) :
    ∃ J, IsCompact J ∧ s ⊆ J ∧ J ⊆ t ∧ ∃ b : ℂ → ℝ, LocallyLipschitz b ∧
      (∀ z ∈ s, ∀ᶠ w in 𝓝 z, b w = 1) ∧ (∀ z ∉ J, b z = 0) := by
  obtain ⟨d,hd,hJ⟩ := hs.exists_cthickening_subset_open ht h
  let J := cthickening d s
  let f (z) := infDist z Jᶜ * (2/d)
  have hf : LocallyLipschitz f := fun _ =>
    (lipschitz_infDist_pt _).lipAt.mul lipAt_const
  refine ⟨J, hs.cthickening, self_subset_cthickening _, hJ, _, hf.min
    (show LocallyLipschitz (fun _ : ℂ => (1:ℝ)) from fun _ => lipAt_const),
    fun z hz => ?_, ?_⟩
  · have hdist : d ≤ infDist z Jᶜ := by
      rw [le_infDist (nonempty_compl.mpr hs.cthickening.ne_univ)]
      intro w hw
      rw [dist_comm]
      exact le_of_not_gt (fun hh =>
        hw (mem_cthickening_of_dist_le _ _ _ _ hz hh.le))
    have h' : 1 < f z := by unfold f; field_simp; linarith
    exact ((hf.continuous.tendsto z).eventually (lt_mem_nhds h')).mono
      fun _ hw => min_eq_right hw.le
  · intro z hz
    simp [f, infDist_zero_of_mem (show z ∈ Jᶜ from hz)]

namespace Approaches

/-- Price does not change under any change compactly supported inside the region of accounting. -/
lemma alter (hu : Approaches u f) (hv : Approaches v g)
    (hs : IsCompact s) (he : ∀ z ∉ s, ∀ n, u n z = v n z) :
    o.pay u s = o.pay v s := by
  obtain ⟨J,hJ,h,-,b,hb,h₁,h₀⟩ := cutoff hs isOpen_univ (subset_univ _)
  have step {u : ℕ → ℂ → A} {f} (hu : Approaches u f) :
      o.pay (fun n z => b z • u n z) (J \ s) = - o.pay u s := by
    have out (a : ℂ → A) : Out J (fun z => b z • a z) :=
      ⟨0, fun z hz => by simp [h₀ z hz]⟩
    have hw := (fixed hb).smul hu
    rw [hw.pay_diff o (region hJ) (region hs) h, hw.pay_zero o hJ (fun _ => out _) (out _),
      zero_sub]
    congr 1
    refine o.pay_congr hs.measurableSet (fun z hz n => ?_)
    filter_upwards [h₁ z hz] with w hw
    rw [hw, one_smul]
  rw [← neg_inj, ← step hu, ← step hv]
  refine o.pay_congr (hJ.measurableSet.diff hs.measurableSet) fun z hz n => ?_
  filter_upwards [hs.isClosed.isOpen_compl.eventually_mem hz.2] with w hw
  rw [he w hw n]

/-- Price is stable under small perturbations. -/
lemma stable (hu : Approaches u f) (hv : Approaches v f)
    (hs : IsCompact s) : o.pay u s = o.pay v s := by
  let μ := (dir E).mass (o.L ∘ f)
  have : IsLocallyFiniteMeasure μ :=
    ⟨fun z => (o.L.lipschitzWith.lipAt.comp (hu.good z)).niceAt.dir_finite⟩
  refine eq_of_abs_sub_le_all fun ε hε => ?_
  obtain ⟨t,h,ht,-,hμ⟩ := hs.measurableSet.exists_isOpen_sdiff_lt
    (hs.measure_lt_top (μ := μ)).ne (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨J,hJ,h₁,h₂,b,hb,hb₁,hb₀⟩ := cutoff hs ht h
  let w (n) (z) := u n z + b z • (v n z - u n z)
  have hw : Approaches w f := hu.splice hv hb
  have he := hu.alter o hw hJ (fun z hz n => by simp [w, hb₀ z hz])
  have he' : o.pay v s = o.pay w s := by
    refine o.pay_congr hs.measurableSet fun z hz n => ?_
    filter_upwards [hb₁ z hz] with x hx
    simp [w,hx]
  have key {u : ℕ → ℂ → A} (hu : Approaches u f) :
      |o.pay u J - o.pay u s| < ε/2 := by
    rw [← hu.pay_diff o (region hJ) (region hs) h₁]
    exact (hu.pay_bound o ((region hJ).diff (region hs))).trans_lt
      (ENNReal.toReal_lt_of_lt_ofReal ((measure_mono (sdiff_subset_sdiff_left h₂)).trans_lt hμ))
  exact abs_sub_le_iff.mpr (by constructor <;> linarith [abs_lt.mp (key hu), abs_lt.mp (key hw)])

end Approaches

namespace Lift

lemma price_add (hf : LocallyLipschitz f) (c : A) (hs : IsCompact s) :
    o.price (fun z => c + f z) s = o.price f s := by
  let v (n) (z) := c + zoom n c * f z
  have hu := Approaches.fixed hf
  have hz := tendsto_zoom (a := c) tendsto_const_nhds
  have hv : Approaches v (fun z => c + f z) := by
    simpa only [Function.comp_def, one_mul] using!
      ((Approaches.constants hz).pair hu).post (p := fun x => c + x.1 * x.2) (by fun_prop)
  have he := hu.equiv o (region hs) _ (hz.eventually (near_unit isUnit_one)) (o.map v)
    (fun n z => by
      change o.φ (zoom n (v n z)) = o.φ (zoom n c * zoom n (f z))
      calc o.φ (zoom n (v n z))
        _ = o.φ (zoom n c + r n • (zoom n c * f z)) := by
              simp [zoom, v, smul_add, add_assoc]
        _ = _ := by simp [zoom, mul_add])
  unfold price
  rw [hv.stable o (Approaches.fixed hv.good) hs |>.symm]
  refine tendsto_nhds_unique (hv.limit o (region hs)) ((hu.limit o (region hs)).congr' ?_)
  filter_upwards [he] with n ⟨h₁,h₂⟩
  simp only [delta, measureReal_def, h₁,h₂]

lemma price_ae (h : s =ᵐ[volume] t) : o.price f s = o.price f t := by
  suffices o.delta (fun _ => f) s = o.delta (fun _ => f) t from congrArg (limUnder UF) this
  funext n
  let G := o.map (fun _ => f) n
  rw [delta, delta, measureReal_def, measureReal_def,
    measure_congr ((o.e_ac G).ae_le h), measure_congr ((dir_ac G).ae_le h)]
  rfl

lemma price_congr (hs : s =ᵐ[volume] interior s) (h : EqOn f g s) :
    o.price f s = o.price g s := by
  rw [o.price_ae hs, o.price_ae (f := g) hs]
  exact o.pay_congr isOpen_interior.measurableSet
    (fun z hz _ => h.eventuallyEq_of_mem (mem_interior_iff_mem_nhds.mp hz))

end Lift

/-- Recover price + flat Dir as ultralimit zoom energy on any compact. -/
lemma Approaches.limit_mass (hu : Approaches u f) (hs : IsCompact s) :
    Tendsto (fun n => (o.e.mass (o.map u n)).real s / r n ^ 2) UF
      (𝓝 (o.price f s + ((dir E).mass (o.L ∘ f)).real s)) := by
  rw [Lift.price, ← hu.stable o (fixed hu.good) hs]
  refine ((hu.limit o (region hs)).add
    ((hu.limit_dir o hs.isBounded hs.measurableSet).mono_left uf_le)).congr' ?_
  filter_upwards with n
  rw [Lift.delta, sub_div, sub_add_cancel]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Orbit
