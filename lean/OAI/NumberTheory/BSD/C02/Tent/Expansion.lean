module
public import OAI.NumberTheory.BSD.C02.Tent.Paint
public import OAI.NumberTheory.BSD.C02.Courier.Shell
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Tent

open RankCircuits Momentum Scene Plane
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology

/-! ## Shell coordinates -/

abbrev band (p : Nat.Primes) (a : ℝ) := Ioo a (p.val * a)
abbrev band' (p : Nat.Primes) (a : ℝ) := {r : ℝ | |r| ∈ band p a}

/-- Momentums at radial scale d. -/
def shellAt (p : Nat.Primes) (a : ℝ) (d : ℕ+) :=
  {q : Plane | q.fst / d ∈ band' p a}

variable {p : Nat.Primes} {a : ℝ} {n d : ℕ+}

theorem measurableSet_band' : MeasurableSet (band' p a) :=
  measurableSet_Ioo.preimage (by fun_prop : Measurable (fun x : ℝ => |x|))

theorem shellAt_eq : shellAt p a d = shell p (d * a) := by
  ext q
  change |q.fst / d| ∈ band p a ↔ _
  rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < d), mem_Ioo, mem_shell]
  field_simp

theorem shellAt_shell (ha : 0 < a) : Shell p (shellAt p a d) :=
  shellAt_eq ▸ Shell.of_shell (by positivity)

theorem inner_vert (t : ℝ) (q : Plane) : ⟪vert t, q⟫ = t * q.fst := by
  rw [WithLp.prod_inner_apply, of_vert]; simp [mul_comm]

theorem inner_wall (t : ℝ) (q : Plane) : ⟪wall t, q⟫ = -(t * q.snd) := by
  rw [WithLp.prod_inner_apply, of_wall]; simp [mul_comm]

/-- Tilted momentum. -/
def mom (d : ℕ+) (r y : ℝ) : Plane := xy (d*r) (|d*r| *y)

private theorem map_eq :
    ENNReal.ofReal d • (Λ Plane).restrict (shellAt p a d) =
      ((rayLaw.restrict (band' p a)).prod tiltLaw).map (fun z => mom d z.1 z.2) := by
  have hd : (0:ℝ) < d := by positivity
  let t := (fun r : ℝ => r / d) ⁻¹' band' p a
  have ht : MeasurableSet t := measurableSet_band'.preimage (by fun_prop)
  have lin : ENNReal.ofReal d • rayLaw.restrict t =
      (rayLaw.restrict (band' p a)).map ((d:ℝ) * ·) := by
    rw [←Measure.restrict_smul, ←abs_of_pos hd, ←rayLaw_map_mul hd.ne', abs_of_pos hd,
      Measure.restrict_map (by fun_prop) ht]
    congr 2
    ext
    simp [t, mul_div_cancel_left₀ _ hd.ne']
  rw [show shellAt p a d = {q | q.fst ∈ t} from rfl, lambda_restrict ht, ←Measure.map_smul, ←Measure.prod_smul_left, lin]
  conv => lhs; rw [←Measure.map_id (μ:=tiltLaw)]
  rw [Measure.map_prod_map _ _ (by fun_prop) measurable_id,
      Measure.map_map (by fun_prop) (by fun_prop)]
  rfl
  fun_prop

private theorem mirror_tilt {F : Plane → ℝ}
    (h : IntegrableOn F (shellAt p a d) (Λ Plane)) :
    d * ∫ q in shellAt p a d, F q ∂Λ Plane =
      ∫ y in Ioi 0, ∫ r in band' p a, (F (mom d r y) + F (mom d r (-y))) ∂rayLaw ∂tiltLaw := by
  have j := h.smul_measure (c := ENNReal.ofReal d) ENNReal.ofReal_ne_top
  rw [map_eq] at j
  have i := j.comp_aemeasurable (by unfold mom; fun_prop)
  simp only [Function.comp_def] at i
  rw [←ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ d),
    ←smul_eq_mul, ←integral_smul_measure, map_eq,
    integral_map (by unfold mom; fun_prop) j.aestronglyMeasurable,
    integral_prod_symm _ i, tiltLaw_integral_split i.integral_prod_right]
  apply integral_congr_ae
  apply ae_restrict_of_ae
  have t : Tendsto (- ·) (ae tiltLaw) (ae tiltLaw) :=
    (MeasurePreserving.mk measurable_neg tiltLaw_map_neg).quasiMeasurePreserving.tendsto_ae
  filter_upwards [i.prod_left_ae, t.eventually i.prod_left_ae]
    using fun _ l r => (integral_add l r).symm

/-! ## A bill with a good mirror sum -/

structure Mirror (p : Nat.Primes) (a : ℝ) (n d : ℕ+) (H : ℝ)
    (G : ℝ → ℝ → ℝ) (F : Plane → ℝ) : Prop where
  int : IntegrableOn F (shellAt p a d) (Λ Plane)
  eq {r u z} : r ∈ band' p a → 0 ≤ u → H * z = n * |r| * u →
    F (xy (d*r) z) + F (xy (d*r) (-z)) = G r u

/-- A regular nonnegative candidate for the mirror sum. -/
structure Good (p : Nat.Primes) (a B : ℝ) (G : ℝ → ℝ → ℝ) : Prop where
  cont {u} : 0 ≤ u → Continuous (G · u)
  off {r u} : r < 0 → 0 ≤ u → G r u = 0
  nonneg {r u} : r ∈ band p a → 0 ≤ u → 0 ≤ G r u
  anti {r u v} : r ∈ band p a → 0 ≤ u → u ≤ v → G r v ≤ G r u
  tail {r u} : r ∈ band p a → 0 ≤ u → B < u → G r u = 0

def J (p : Nat.Primes) (a : ℝ) (G : ℝ → ℝ → ℝ) (u : ℝ) :=
  ∫ r in band p a, G r u ∂rayLaw

variable {H B : ℝ} {G : ℝ → ℝ → ℝ} {F : Plane → ℝ}

private theorem integral_subst (g : ℝ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ y in Ioi 0, g y = c * ∫ u in Ioi 0, g (c*u) := by
  rw [integral_comp_mul_left_Ioi _ _ hc, mul_zero, smul_eq_mul, mul_inv_cancel_left₀ hc.ne']

theorem mirror_eq (ha : 0 < a) (g : Good p a B G) (hH : 0 < H)
    (f : Mirror p a n d H G F) :
    let c := n/(d*H)
    d * ∫ q in shellAt p a d, F q ∂Λ Plane =
      c * ∫ u in Ioi 0, tiltPdf (c*u) * J p a G u := by
  intro c
  rw [mirror_tilt f.int, setIntegral_tiltLaw measurableSet_Ioi, integral_subst _ (c := c) (by unfold c; positivity)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u (hu : 0 < u)
  dsimp only
  congr 1
  trans ∫ r in band' p a, G r u ∂rayLaw
  · apply setIntegral_congr_fun measurableSet_band'
    intro r hr
    dsimp only [mom]
    rw [mul_neg]
    apply f.eq hr hu.le
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < d)]
    unfold c; field_simp
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_band'
  · intro r hr
    show |r| ∈ band p a
    rwa [abs_of_pos (ha.trans hr.1)]
  · rintro r ⟨(hr : |r| ∈ band _ _), h⟩
    exact g.off (lt_of_not_ge (fun hn => h (abs_of_nonneg hn ▸ hr))) hu.le

theorem integrable_ray (ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) (b : ℝ) :
    IntegrableOn f (Ioo a b) rayLaw := by
  obtain ⟨C, h⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  exact IntegrableOn.of_bound (rayLaw_Ioo_lt_top ha) hf.aestronglyMeasurable C
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hr => h _ (Ioo_subset_Icc_self hr))

namespace Good
variable (g : Good p a B G) {u : ℝ}
include g

theorem pos (hu : 0 ≤ u) : 0 ≤ J p a G u :=
  setIntegral_nonneg measurableSet_Ioo (fun _ hr => g.nonneg hr hu)

theorem desc (ha : 0 < a) : AntitoneOn (J p a G) (Ici 0) := fun _ hu _ hv h =>
  setIntegral_mono_on (integrable_ray ha (g.cont hv) _) (integrable_ray ha (g.cont hu) _)
    measurableSet_Ioo (fun _ hr => g.anti hr hu h)

theorem zero (hu : 0 ≤ u) (hB : B < u) : J p a G u = 0 := by
  unfold J
  rw [setIntegral_congr_fun measurableSet_Ioo
    (show EqOn (G · u) (fun _ => 0) _ from fun _ hr => g.tail hr hu hB), integral_zero]

end Good

private theorem cut {f : ℝ → ℝ} (h : ∀ u, 0 ≤ u → B < u → f u = 0) :
    ∫ u in Ioi 0, f u = ∫ u in Icc 0 B, f u := by
  rw [integral_Icc_eq_integral_Ioc]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    (fun u hu => h u (le_of_lt hu.1) (lt_of_not_ge (fun l => hu.2 ⟨hu.1, l⟩)))

private theorem tilt_error {t : ℝ} (ht : 0 ≤ t) : |2 * tiltPdf t - 1| ≤ 3 * t := by
  unfold tiltPdf
  have : 1 ≤ Real.sqrt (1+t^2) ∧ Real.sqrt (1+t^2) ≤ 1+t := ⟨by cash, by cash⟩
  obtain ⟨h, h'⟩ := this
  generalize Real.sqrt (1+t^2) = x at *
  rw [abs_le]
  constructor
  · have : 0 < x := by cash
    field_simp
    have e : x^3 - 1 = (x-1)*(x^2+x+1) := by ring
    have : x^2+x+1 ≤ 3*x^3 := by cash
    cash [mul_le_mul (show x - 1 ≤ t by cash) this (by positivity) ht]
  · cash

private theorem tilt_est {j : ℝ → ℝ} (ha : AntitoneOn j (Ici 0))
    (hp : ∀ u, 0 ≤ u → 0 ≤ j u) (ht : ∀ u, 0 ≤ u → B < u → j u = 0)
    {c : ℝ} (hc : 0 ≤ c) :
    |2 * (∫ u in Ioi 0, tiltPdf (c*u) * j u) - (∫ u in Ioi 0, j u)|
      ≤ 3 * B * c * ∫ u in Ioi 0, j u := by
  have i : IntegrableOn j (Icc 0 B) :=
    (ha.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
  have k : IntegrableOn (fun u => 2 * (tiltPdf (c*u) * j u)) (Icc 0 B) :=
    (i.continuousOn_mul (by fun_prop) isCompact_Icc).const_mul _
  rw [cut ht, cut (B := B), ← integral_const_mul, ← integral_const_mul, ← integral_sub k i]
  · apply abs_integral_le_integral_abs.trans
    refine setIntegral_mono_on (k.sub i).abs (i.const_mul _) measurableSet_Icc ?_
    rintro u ⟨l, h⟩
    change |2 * (tiltPdf (c*u) * j u) - j u| ≤ _
    rw [←mul_assoc, ← sub_one_mul, abs_mul, abs_of_nonneg (hp u l)]
    exact mul_le_mul_of_nonneg_right ((tilt_error (mul_nonneg hc l)).trans (by cash)) (hp u l)
  · exact fun u hu h => by rw [ht u hu h, mul_zero]

/-- Exact leading energy at level n. -/
def bill (p : Nat.Primes) (a : ℝ) (n : ℕ+) (G : ℝ → ℝ → ℝ) :=
  2 * n * ∫ u in Ioi 0, J p a G u

theorem Good.bill_nonneg (g : Good p a B G) : 0 ≤ bill p a n G :=
  mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_Ioi (fun _ hu => g.pos (le_of_lt hu)))

theorem mirror_bound (ha : 0 < a) (g : Good p a B G) (hH : 0 < H)
    (f : Mirror p a n d H G F) :
    |4 * H * d^2 * (∫ q in shellAt p a d, F q ∂Λ Plane) - bill p a n G|
      ≤ 3 * B * bill p a n G * n / (d * H) := by
  unfold bill
  have h := tilt_est (g.desc ha) (fun _ => g.pos) (fun _ => g.zero)
    (c := n/(d*H)) (by positivity)
  apply le_trans _ (le_trans (mul_le_mul_of_nonneg_left h
    (show (0:ℝ) ≤ 2 * n by positivity)) (by ring_nf; exact le_rfl))
  conv => rhs; rw [←abs_of_pos (show (0:ℝ) < 2 * n by positivity), ← abs_mul]
  apply le_of_eq; congr 1
  rw [mul_sub]
  congr 1
  rw [sq, mul_assoc, mul_assoc (d:ℝ), mirror_eq ha g hH f]
  generalize (∫ u in Ioi 0, tiltPdf ((n/(d*H))*u) * J p a G u) = z
  field_simp; ring

/-! ## Passage to limit -/

private theorem local_uniform {ι : Type} {l : Filter ι} {k : ι → ℝ → ℝ} {j : ℝ → ℝ}
    (hk : ∀ᶠ i in l, AntitoneOn (k i) (Ici 0)) (hj : Continuous j)
    (ht : ∀ u, 0 ≤ u → Tendsto (k · u) l (𝓝 (j u))) :
    TendstoLocallyUniformlyOn k j l (Ici 0) := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x (hx : 0 ≤ x)
  have e : 0 < ε/3 := by positivity
  obtain ⟨d, hd, h⟩ := Metric.continuousAt_iff.mp (hj.continuousAt (x := x)) _ e
  simp only [Real.dist_eq] at h
  let a := max 0 (x-d/2)
  let b := x+d/2
  have ha : 0 ≤ a := le_max_left ..
  have hb : 0 ≤ b := by unfold b; positivity
  refine ⟨Ici 0 ∩ Metric.ball x (d/2), inter_mem_nhdsWithin _ (Metric.ball_mem_nhds _ (by positivity)), ?_⟩
  filter_upwards [hk, (ht a ha).eventually (Metric.ball_mem_nhds _ e),
    (ht b hb).eventually (Metric.ball_mem_nhds _ e)] with i hi l r y hy
  rcases hy with ⟨ny : 0 ≤ y, hy⟩
  simp only [Metric.mem_ball, Real.dist_eq] at l r hy ⊢
  cash [h (x := a) (by cash), h (x := b) (by cash), h (x := y) (by cash),
    hi ha ny (by cash), hi ny hb (by cash)]

private theorem pass {ι : Type} {l : Filter ι} [l.NeBot] {k : ι → ℝ → ℝ} {j : ℝ → ℝ}
    (hk : ∀ᶠ i in l, AntitoneOn (k i) (Ici 0))
    (hz : ∀ᶠ i in l, ∀ u, 0 ≤ u → B < u → k i u = 0)
    (hj : Continuous j)
    (ht : ∀ u, 0 ≤ u → Tendsto (k · u) l (𝓝 (j u))) :
    Tendsto (fun i => ∫ u in Ioi 0, k i u) l (𝓝 (∫ u in Ioi 0, j u)) := by
  have tail u (hu : 0 ≤ u) (hB : B < u) : j u = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (ht u hu) tendsto_const_nhds
      (hz.mono fun _ h => h u hu hB)
  have unif : TendstoUniformlyOn k j l (Icc 0 B) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
      ((local_uniform hk hj ht).mono Icc_subset_Ici_self)
  rw [cut tail, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hk, hz, Metric.tendstoUniformlyOn_iff.mp unif
    (ε / (volume.real (Icc 0 B) + 1)) (by positivity)] with i hi zi w
  rw [dist_comm, cut zi, dist_eq_norm, ←integral_sub (hj.integrableOn_Icc)
    ((hi.mono Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc)]
  simp only [dist_eq_norm] at w
  apply (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
    (fun x hx => (w x hx).le)).trans_lt
  cash only [hε, measureReal_nonneg (μ:=volume) (s := Icc 0 B)]

theorem tendsto_bill {Gs : ℕ+ → ℝ → ℝ → ℝ} {j : ℝ → ℝ} {s : Scale}
    (ha : 0 < a) (g : ∀ᶠ n in divF, Good p a B (Gs n))
    (hj : Continuous j)
    (ht : ∀ u, 0 ≤ u →
      Tendsto (fun n => J p a (Gs n) u / ((n:ℝ)^2 * s.M n)) divF (𝓝 (j u))) :
    Tendsto (fun n => bill p a n (Gs n) / ((n:ℝ)^3 * s.M n)) divF
      (𝓝 (2 * ∫ u in Ioi 0, j u)) := by
  have lim := pass (k := fun n u => J p a (Gs n) u / ((n:ℝ)^2 * s.M n))
    (g.mono fun _ h _ hx _ hy le =>
      div_le_div_of_nonneg_right (h.desc ha hx hy le) (by positivity))
    (g.mono fun _ h u hu hB => by rw [h.zero hu hB, zero_div])
    hj ht
  refine (lim.const_mul 2).congr (fun n => ?_)
  rw [integral_div, bill]
  field_simp

/-! ## The price protocol -/

/-- The price excess is accounted for by an integrand with mirror sum G.
This and the analytic hypotheses on G are all that enter the general
expansion estimate and criterion for energy. -/
def Charged (a : ℝ) (n d : ℕ+) (H : ℝ) (G : ℝ → ℝ → ℝ)
    {p : Nat.Primes} {A : Slot} (D E : Pouch p A) : Prop :=
  ∃ F : Plane → ℝ, Mirror p a n d H G F ∧
    Sale D E H (∫ q in shellAt p a d, F q ∂Λ Plane)

variable {A : Slot} {D E : Pouch p A}

theorem Charged.reindex [Chime.API] (h : Charged a n d H G D E)
    {T : Slot} (e : A ≃ T) :
    Charged (A := T) a n d H G (fun t => (D t).reindex e) (fun t => (E t).reindex e) :=
  let ⟨_, m, g⟩ := h
  ⟨_, m, g.reindex e⟩

theorem Charged.repeat [Chime.API] (h : Charged a n d H G D E)
    (I : Type) [Fintype I] [DecidableEq I] :
    Charged (A := .of (I → A)) a n d H (fun r u => Nat.card I * G r u)
      (fun t => Silk.kronPi fun _ : I => D t)
      (fun t => Silk.kronPi fun _ : I => E t) := by
  obtain ⟨_, m, g⟩ := h
  refine ⟨_, ⟨m.int.const_mul (Nat.card I), ?_⟩, by rw [integral_const_mul]; exact g.repeat I⟩
  intro r u z hr hu e
  rw [←mul_add, m.eq hr hu e]

/-- Normalized frequency. -/
abbrev freq (d : ℕ+) (q : Plane) := q.fst / d

theorem freq_xy (d : ℕ+) (r z : ℝ) : freq d (xy (d*r) z) = r :=
  mul_div_cancel_left₀ _ (by positivity)

/-- Bonus for centering the cost about the baseline. -/
def stipend (p : Nat.Primes) (a : ℝ) (d : ℕ+) (b : ℝ → ℝ) :=
  -(∫ q in shellAt p a d, b (freq d q) ∂Λ Plane) / 2

theorem integrable_freq {b : ℝ → ℝ} (ha : 0 < a) (hb : Continuous b) :
    IntegrableOn (fun q => b (freq d q)) (shellAt p a d) (Λ Plane) := by
  let c : ℝ := p.val * a
  obtain ⟨C, h⟩ := (isCompact_Icc (a := -c) (b := c)).exists_bound_of_continuousOn hb.continuousOn
  have sh := shellAt_shell (p := p) (d := d) ha
  apply IntegrableOn.of_bound sh.measure_lt_top (by unfold freq; fun_prop) C
  filter_upwards [ae_restrict_mem sh.measurableSet]
    using fun q hq => h _ (abs_le.mp hq.2.le)

/-- Mirror check: sum of the two raw bills, minus the two cents
and the baseline. -/
theorem charge_center [Timbre] [Chime.API] [RunFacts] [CourierAPI]
    (ha : 0 < a) (hH : 0 < H)
    {L : ℝ} (width : L * Real.log p.val = Real.log (Nat.card A))
    {b c : ℝ → ℝ} (hb : Continuous b) (hc : Continuous c)
    {C C' : Cart p A}
    (left : Caption D (wall H) C (stipend p a d b))
    (right : Caption E 0 C' (stipend p a d c))
    (i : IntegrableOn F (shellAt p a d) (Λ Plane))
    (price : ∀ M : Bell.Market p, M.cost (C + C').run =
      ∫ q in shellAt p a d, F q ∂Λ Plane)
    (mirror : ∀ r u z, r ∈ band' p a → 0 ≤ u → H*z = n * |r| * u →
      F (xy (d*r) z) + F (xy (d*r) (-z)) - b r - c r - L*(H*z) = G r u) :
    Charged a n d H G D E := by
  have sh := shellAt_shell (p := p) (d := d) ha
  let μ := (Λ Plane).restrict (shellAt p a d)
  have jb : Integrable (fun q => b (freq d q) / 2) μ :=
    (integrable_freq ha hb).div_const 2
  have jc : Integrable (fun q => c (freq d q) / 2) μ :=
    (integrable_freq ha hc).div_const 2
  have w : Integrable (fun q => L * ⟪wall H, q⟫⁺) μ :=
    (sh.integrableOn_inner _).pos_part.const_mul _
  refine ⟨fun q => F q - b (freq d q)/2 - c (freq d q)/2 - L * ⟪wall H, q⟫⁺,
    ⟨((i.sub jb).sub jc).sub w, ?_⟩, ?_⟩
  · intro r u z hr hu e
    have hz : 0 ≤ H*z := e ▸ show 0 ≤ n * |r| * u by positivity
    have snd (x) : (xy ((d:ℝ)*r) x).snd = (x : ℝ) := rfl
    rw [freq_xy, freq_xy, inner_wall, inner_wall, snd, snd, mul_neg, neg_neg,
        posPart_eq_self.mpr hz, posPart_eq_zero.mpr (neg_nonpos.mpr hz),
        ←mirror r u z hr hu e]
    ring
  · refine sale left right fun M => ?_
    unfold stipend
    change Integrable F _ at i
    rw [price, integral_sub ((i.sub' jb).sub' jc) w, integral_sub (i.sub' jb) jc,
      integral_sub i jb, integral_div, integral_div, integral_const_mul,
      sh.integral_inner_posPart, LinearIsometry.norm_map, Real.norm_eq_abs,
      abs_of_pos hH, ←width]
    ring

/-! ## Simple-ray mirror kernels (staff and X) -/

/-- Mirror kernel with multiplicity L, positive profile f, and height difference h. -/
def simpleG (n : ℕ+) (L h : ℝ) (f : ℝ → ℝ) (r u : ℝ) :=
  L * (n * (|h| * f r - |r| * u)⁺)

/-- Profile hypotheses for simple-ray kernels. -/
structure Profile (p : Nat.Primes) (a b : ℝ) (f : ℕ+ → ℝ → ℝ) : Prop where
  pos : 0 < a
  ab : a ≤ b
  sub : b ≤ p.val * a
  cont (n : ℕ+) : Continuous (f n)
  le (n : ℕ+) (r : ℝ) : f n r ≤ r⁺
  off (n : ℕ+) : ∀ r ∈ band p a, b ≤ r → f n r = 0
  tend : ∀ r ∈ Ioo a b, Tendsto (f · r) atTop (𝓝 r)

namespace Profile
variable {b : ℝ} {f : ℕ+ → ℝ → ℝ} (g : Profile p a b f)
include g

theorem good {L : ℝ} (hL : 0 ≤ L) (h : ℝ) :
    Good p a |h| (simpleG n L h (f n)) where
  cont := by intro _ _; unfold simpleG; have := g.cont n; fun_prop
  nonneg := by intros; unfold simpleG; positivity
  anti := by intros; unfold simpleG; gcongr; simp only [posPart_def]; cash
  off := by
    intro r u hr hu
    have w := g.le n r; rw [posPart_def] at w
    unfold simpleG
    rw [posPart_eq_zero.mpr (by cash), mul_zero, mul_zero]
  tail := by
    intro r u _ _ h
    have w := g.le n r; rw [posPart_def] at w
    unfold simpleG
    rw [posPart_eq_zero.mpr (by cash), mul_zero, mul_zero]

private theorem limit (h : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => ∫ r in band p a, (|h| * f n r - |r| * u)⁺ ∂rayLaw)
      divF (𝓝 ((|h| - u)⁺ * Real.log (b/a))) := by
  have eq n : ∫ r in band p a, (|h| * f n r - |r| * u)⁺ ∂rayLaw =
      ∫ r in Ioo a b, (|h| * f n r - |r| * u)⁺ ∂rayLaw := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo (Ioo_subset_Ioo le_rfl g.sub)
    intro r hr
    rw [g.off _ r hr.1 (le_of_not_gt (fun h => hr.2 ⟨hr.1.1, h⟩))]
    apply posPart_eq_zero.mpr; cash
  simp_rw [eq, ←rayLaw_setIntegral_id g.pos g.ab, ← integral_const_mul]
  apply Tendsto.mono_left _ divF_le_atTop
  apply tendsto_integral_filter_of_dominated_convergence (fun r => |h| * r)
  · exact Eventually.of_forall fun n => by have := g.cont n; fun_prop
  · refine Eventually.of_forall fun n => ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs]
    have w := g.le n r
    simp only [posPart_def] at w ⊢
    cash [g.pos.trans hr.1]
  · exact integrable_ray g.pos (by fun_prop) _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [show (|h|-u)⁺*r = (|h| *r - |r| * u)⁺ by simp only [posPart_def]; cash [g.pos.trans hr.1]]
    exact (((g.tend r hr).const_mul _).sub_const _).max tendsto_const_nhds

theorem tendsto {s : Scale} {L : ℕ+ → ℝ} {l : ℝ}
    (hL : Tendsto (fun n => L n / ((n:ℝ) * s.M n)) divF (𝓝 l))
    (h : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    Tendsto (fun n => J p a (simpleG n (L n) h (f n)) u / ((n:ℝ)^2 * s.M n)) divF
      (𝓝 ((l * Real.log (b/a)) * (|h| - u)⁺)) := by
  rw [mul_assoc, mul_comm (Real.log _)]
  refine (hL.mul (g.limit h hu)).congr (fun n => ?_)
  unfold J simpleG
  rw [integral_const_mul, integral_const_mul]
  generalize (∫ r in band p a, (|h| * f n r - |r| * u)⁺ ∂rayLaw) = z
  field_simp

end Profile

theorem integral_tent (M h : ℝ) : 2 * ∫ u in Ioi 0, M * (|h|-u)⁺ = h^2 * M := by
  rw [integral_const_mul, cut (B := |h|), setIntegral_congr_fun measurableSet_Icc
      (g := fun u => |h| - u) (fun u hu => posPart_eq_self.mpr (sub_nonneg.mpr hu.2)),
    integral_Icc_eq_integral_Ioc, ←intervalIntegral.integral_of_le (abs_nonneg _),
    intervalIntegral.integral_sub intervalIntegrable_const
      (continuous_id'.intervalIntegrable _ _), integral_id, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, ←sq, sq_abs]
  · ring
  · exact fun _ _ l => posPart_eq_zero.mpr (sub_nonpos.mpr l.le)

/-- Mirror identity at a positive wall value `w`. -/
theorem mirror_max (n : ℕ+) (h k : ℝ) {f : ℝ → ℝ} {r u w : ℝ}
    (hf : 0 ≤ f r) (hu : 0 ≤ u) (e : w = n * |r| * u) :
    let a := n * h * f r
    let b := n * k * f r
    max (-w + a) b + max (w + a) b - a - b - w =
      n * (|h-k| * f r - |r| * u)⁺ := by
  intro a b
  simp only [posPart_def]
  have hw : 0 ≤ w := e ▸ by positivity
  trans max (|a-b| - w) 0
  · cash -zeta only [hw]
  rw [mul_max_of_nonneg _ _ (by positivity : (0:ℝ) ≤ n), mul_zero,
    show a-b = n * (h-k) * f r by unfold a b; ring,
    abs_mul, abs_mul, abs_of_nonneg hf, abs_of_nonneg (by positivity : (0:ℝ) ≤ n), e]
  ring_nf

end OAI.NumberTheory.BSD.C02.Tent
