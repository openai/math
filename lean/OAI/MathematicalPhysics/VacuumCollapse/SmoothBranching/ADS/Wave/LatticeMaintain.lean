module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeVapor
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Bounds for the gas lattice

Reflecting proof. Prices/consequences of vapor assumptions, including the
average spacing and scalar correction terms (`Δ`, `adjust`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

private theorem two [Zoom] : ExactPrice 0 (2 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (c := 2) (by norm_num)

private theorem four [Zoom] : ExactPrice 0 (4 : K) := by
  simpa only [map_ofNat] using ExactPrice.real (c := 4) (by norm_num)

variable [Request] [Design] [Block]

namespace Vapor

theorem light_pos : 0 < light := by
  simpa only [map_zero] using K.real_strictMono (show 0 < p₀ by price [])

theorem light_lt_half : light < 1 / 2 := by
  simpa only [map_div₀, map_one, map_ofNat] using K.real_strictMono (show p₀ < 1/2 by price [])

theorem light_price : ExactPrice 0 light :=
  ExactPrice.real (ne_of_gt (by price []))

private theorem light_half : ExactPrice 0 (light / 2) := by
  simpa using light_price.div two

variable [Loom] {σ τ : Site → K}

theorem Margins.weigh (h : Margins σ) (hl : Lifts τ) (hd : High 0 (τ - σ)) : Weights τ := by
  have hq : ExactPrice 0 (light / 4) := by simpa using light_price.div four
  have hi (i : Site) : |τ i - σ i| ≤ light / 4 := by
    obtain ⟨p,hp,hd'⟩ := hd
    refine le_trans (((hd' i).high hp).abs_lt hq.low).le ?_
    rw [abs_of_pos (div_pos light_pos (by norm_num))]
  exact
    ⟨hl,
      fun i hn => le_trans (abs_sub_le _ (σ i) _)
        ((add_le_add (hi _) (h.ordinary i hn)).trans (by linarith only [light_pos])),
      le_trans (abs_sub_le _ (σ 0) _)
        ((add_le_add (hi _) h.primary).trans (by linarith))⟩

theorem Margins.toWeights (h : Margins σ) : Weights σ :=
  h.weigh h.lifts (by rw [sub_self]; exact .zero)

namespace Weights

variable (h : Weights σ)
include h

theorem limits (i : Site) : σ i ∈ Set.Icc (light / 2) 2 := by
  rcases eq_or_ne i 0 with rfl | hi
  · constructor <;> linarith only [light_lt_half, abs_le.mp h.primary]
  · constructor <;> linarith only [light_lt_half, abs_le.mp (h.ordinary i hi)]

theorem pos (i : Site) : 0 < σ i :=
  lt_of_lt_of_le (half_pos light_pos) (h.limits i).1

theorem price (i : Site) : ExactPrice 0 (σ i) :=
  ⟨two.price.of_le (h.pos i).le (h.limits i).2,
    light_half.low.of_abs_le (by
      rw [abs_of_pos (half_pos light_pos), abs_of_pos (h.pos _)]
      exact (h.limits i).1)⟩

variable [SiteTheory] [GenericTheory]

theorem mass_ge : siteZ.mass * (light / 2) ≤ mass σ := by
  have hl : (∫ᶻ _ : Site, light / 2 ∂siteZ) ≤ mass σ :=
    integralZ_mono_finite siteZ_mass_pos.le (.const _) h.lifts (fun i _ => (h.limits i).1)
  rwa [integralZ_const, smul_eq_mul] at hl

theorem mass_pos : 0 < mass σ :=
  lt_of_lt_of_le (mul_pos siteZ_mass_pos (half_pos light_pos)) h.mass_ge

theorem mass_price : ExactPrice (-Jj) (mass σ) := by
  constructor
  · simpa only [zero_sub] using! price_siteZ h.lifts (fun i => (h.price i).price)
  · rw [← add_zero (-Jj)]
    apply (siteZ_mass_price.mul light_half).low.of_abs_le
    rw [abs_of_pos (mul_pos siteZ_mass_pos (half_pos light_pos)), abs_of_pos h.mass_pos]
    exact h.mass_ge

theorem spacing_pos : 0 < spacing σ := div_pos K.pi_pos h.mass_pos

theorem spacing_price : ExactPrice Jj (spacing σ) := by
  simpa only [zero_sub, neg_neg] using! ExactPrice.pi_const.div h.mass_price

theorem adjust_price : Price 0 (adjust σ) := by
  have hf : Price (0 - Jj) (∫ᶻ i, (σ i)^2 ∂siteZ) := by
    simp only [sq]
    exact price_siteZ (h.lifts.mul h.lifts) (fun i => by simpa using (h.price i).price.mul (h.price i).price)
  simpa only [zero_sub, zero_add, sub_self] using! hf.div (two.mul h.mass_price).low

end Weights

variable [Vapor] {f : Site → K}

theorem Input.output [VaporLaw] (h : Input σ f) : Output σ f :=
  VaporLaw.output h

theorem Input.pot_price [VaporLaw] (h : Input σ f) : Price 0 (pot σ f) := by
  obtain ⟨C, _, hc⟩ := VaporLaw.bounded
  exact fun _ => (Price.real _).of_abs_le ((hc.bound h _).trans (le_abs_self _))

theorem Output.gap_exact (h : Output σ f) (i) : ExactPrice 0 (gap σ f i) :=
  let hpos := lt_of_lt_of_le (by norm_num : (0:K) < 1/4) (h.gap_bound i).1
  ⟨two.price.of_le hpos.le (h.gap_bound i).2, by
    have hl : ExactPrice 0 ((1:K)/4) := by simpa using ExactPrice.one.div four
    exact hl.low.of_abs_le (by
      rw [abs_of_pos hpos, abs_of_pos (by norm_num : (0:K) < 1/4)]
      exact (h.gap_bound i).1)⟩

end Vapor

variable [Loom]

namespace Vapor

variable [SiteTheory] [IntegrationTheory] {σ : K → Site → K}
  (ha : Arc σ) (h : ∀ t ∈ delta, Weights (σ t))
include ha h

theorem arc_mass : Arc (fun t => mass (σ t)) :=
  arc_integralZ_finite (fun i _ => ha i) (fun _ ht => (h _ ht).lifts)

variable [GenericTheory] [ArcTheory]

theorem arc_spacing : Arc (fun t => spacing (σ t)) :=
  (.const K.pi : Arc _).div (arc_mass ha h)
    (fun _ ht => (h _ ht).mass_price.price) (h _ zero_mem_delta).mass_price.low

theorem arc_adjust : Arc (fun t => adjust (σ t)) := by
  simp only [adjust, sq]
  refine Arc.div ?_ (.mul (.const _) (arc_mass ha h))
    (fun _ ht => (two.mul (h _ ht).mass_price).price)
    (two.mul (h _ zero_mem_delta).mass_price).low
  exact arc_integralZ_finite (fun i _ => (ha i).mul (ha i))
    (fun _ ht => (h _ ht).lifts.mul (h _ ht).lifts)

end Vapor

namespace Dial

variable {q : Site → K} {i j : Site}

theorem price (h : Dial q) : Price 0 q :=
  fun i => Price.pi_const.of_le (h.range i).1 (h.range i).2.le

theorem apart (h : Dial q) (hne : i ≠ j) : Low Jj (K.sin (q i - q j)) := by
  have hs : 1 ≤ i.steps j := by
    apply le_min
    · rcases lt_or_gt_of_ne (Site.coe_injective.ne hne) with hl | hl
      · exact le_trans (by linarith only [i.int.add_one_le j.int hl]) (neg_le_abs _)
      · exact le_trans (by linarith only [j.int.add_one_le i.int hl]) (le_abs_self _)
    · have hb : |(i : K) - j| ≤ Loom.N := by
        rw [abs_le]
        exact ⟨by linarith only [i.nonneg, j.le_N], by linarith only [j.nonneg,i.le_N]⟩
      linarith only [hb]
  have hc : ExactPrice 0 (20 : K) := by
    simpa only [map_ofNat] using ExactPrice.real (c := 20) (by norm_num)
  have hp : ExactPrice Jj (1 / Loom.N / 20) := by
    simpa only [sub_zero, zero_sub, neg_neg] using (ExactPrice.one.div Loom.N_price).div hc
  apply hp.low.of_abs_le
  rw [abs_of_pos (div_pos (one_div_pos.mpr Loom.N_pos) (by norm_num))]
  exact le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right hs Loom.N_pos.le) (by norm_num)) (h.sin i j).1

/-- A change in relative positions, if small, is small also compared
to their circular distance (up to a bounded factor). -/
private theorem strain (h : Dial q) {r : Site → K} (g : Dial r)
    (hne : i ≠ j) (hd : High 0 ((r i - r j) - (q i - q j))) :
    Price 0 (((r i - r j) - (q i - q j)) / K.sin (q i - q j)) := by
  have hp : Low 0 (K.pi / 2) := by
    simpa only [sub_zero] using (ExactPrice.pi_const.div two).low
  have hx := (hd.abs_lt hp).le
  rw [abs_of_pos (half_pos K.pi_pos)] at hx
  apply (Price.ofNat 802).of_abs_le
  rw [abs_of_pos (by norm_num : (0:K)<802), abs_div]
  apply (div_le_iff₀ (abs_pos.mpr (h.apart hne).ne_zero)).mpr
  apply (K.abs_le_two_abs_sin hx).trans
  linarith only [K.abs_sin_sub_le (r i - r j) (q i - q j), (h.sin i j).1, (g.sin i j).2]

/-- Hence Schwarz gives an extra gain for a relative change, even at
the gap that spans the periodic endpoint. -/
theorem relative [ArcTheory] {Q : K → Site → K} (ha : Arc Q)
    (h : ∀ t ∈ delta, Dial (Q t)) {t p} (ht : t ∈ delta) (hp : Price p t)
    (hne : i ≠ j) :
    Price p (((Q t i - Q t j) - (Q 0 i - Q 0 j)) / K.sin (Q 0 i - Q 0 j)) := by
  let f := fun s => Q s i - Q s j
  have af : Arc f := (ha i).sub (ha j)
  have bf (s) (hs : s ∈ delta) : Price 0 (f s) :=
    ((h s hs).price i).sub ((h s hs).price j)
  have ar : Arc (fun s => (f s - f 0) / K.sin (f 0)) := by
    simp only [div_eq_mul_inv]
    exact (af.sub (.const _)).mul (.const _)
  have h0 := h _ zero_mem_delta
  simpa only [sub_self, zero_div, sub_zero, zero_add] using
    ar.price_sub (fun _ hs => h0.strain (h _ hs) hne (af.high_sub bf hs zero_mem_delta))
      ht zero_mem_delta (q := p) (by rwa [sub_zero])

end Dial

/-! ## Comparing close inputs -/

namespace Vapor

variable [Vapor]

/-- Comparing two gas inputs at accuracy exponent p. -/
structure Close (p : ℝ) (σ f τ g : Site → K) : Prop where
  pot : Price p (pot τ g - pot σ f)
  gap : Price p (gap τ g - gap σ f)
  q : Price p (q τ g - q σ f)
  relative {i j : Site} : i ≠ j →
    let a := Vapor.q σ f i - Vapor.q σ f j
    Price p (((Vapor.q τ g i - Vapor.q τ g j) - a) / K.sin a)
  spacing : Price (Jj + p) (spacing τ - spacing σ)

variable [ArcTheory] [SiteTheory] [GenericTheory] [IntegrationTheory] [VaporLaw]

theorem close_arc {σ f : K → Site → K} (ha : Arc σ) (hb : Arc f)
    (h : ∀ t ∈ delta, Input (σ t) (f t))
    {t p} (ht : t ∈ delta) (hp : Price p t) :
    Close p (σ 0) (f 0) (σ t) (f t) := by
  have hd (s) (hs : s ∈ delta) := (h s hs).output.dial
  obtain ⟨aq, ag, ap⟩ := VaporLaw.arc h ha hb
  have hpt : Price p (t-0) := by rwa [sub_zero]
  constructor
  · rw [← zero_add p]
    exact fun i => (ap i).price_sub (fun _ hs => (h _ hs).pot_price i)
      ht zero_mem_delta hpt
  · rw [← zero_add p]
    exact fun i => (ag i).price_sub (fun _ hs => ((h _ hs).output.gap_exact i).price)
      ht zero_mem_delta hpt
  · rw [← zero_add p]
    exact fun i => (aq i).price_sub (fun _ hs => (hd _ hs).price i) ht zero_mem_delta hpt
  · exact Dial.relative aq hd ht hp
  · exact (arc_spacing ha (fun _ hs => (h _ hs).weights)).price_sub
      (fun _ hs => (h _ hs).weights.spacing_price.price) ht zero_mem_delta hpt

theorem Margins.close {o σ τ f g : Site → K} (h : Margins o)
    (hs : Input σ f) (hd : High 0 (σ-o)) (ht : Input τ g)
    {p} (hp : 0 < p) (hm : Price p (τ-σ)) (hg : Price p (g-f)) :
    Close p σ f τ g := by
  let line (x y : Site → K) (t : K) := x + t • mon (-p) • (y-x)
  have al (x y) : Arc (line x y) :=
    fun _ => .add (.const _) (.smul .id (.const _))
  have l (x y t) (hx : Lifts x) (hy : Lifts y) : Lifts (line x y t) :=
    hx.add (.smul (.const t) (.smul (.const (mon (-p))) (hy.sub hx)))
  have aux (x y : Site → K) (t : K) (hxy : Price p (y-x)) (htt : High 0 t) :
      High 0 (line x y t - x) := by
    simpa only [line, add_sub_cancel_left, neg_add_cancel, zero_add] using
      htt.smul_price ((Price.mon (-p)).smul hxy)
  have hh (t) (htt : t ∈ delta) : Input (line σ τ t) (line f g t) := by
    refine ⟨h.weigh (l _ _ _ hs.weights.lifts ht.weights.lifts)
      ((aux _ _ _ hm htt).sub_trans hd), l _ _ _ hs.lifts ht.lifts, ?_⟩
    simpa only [sub_add_cancel] using (aux _ _ _ hg htt).price.add hs.price
  simpa only [line, zero_smul, add_zero, mon_neg, smul_inv_smul₀ (mon_pos p).ne',
    add_sub_cancel] using
    close_arc (al _ _) (al _ _) hh ((Price.mon p).high hp) (Price.mon p)

end Vapor

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave
