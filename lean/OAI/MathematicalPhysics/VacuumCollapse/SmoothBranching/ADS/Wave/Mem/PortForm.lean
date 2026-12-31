module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.Payload
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem.PortBowl

/-!
# Local reconstruction

Shape of the carrier variables. Estimates by section ($L^\infty$
bounds suffice): the enormous smallness margin lets us pay volume of
the transverse support outright. This includes showing the phase
registration is meaningful even though changing frequency changes
the physical amplitude. We control the latter by sharp holomorphy.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc

open Pack

section
variable [Zoom] {p q r s : ℝ} {β f g : K}

theorem pos_exact_add (h : 0 < f ∧ ExactPrice p f) (hg : High p g) :
    0 < f + g ∧ ExactPrice p (f+g) := by
  have e := hg.abs_lt h.2.low
  rw [abs_of_pos h.1] at e
  exact ⟨by linarith [(abs_lt.mp e).1], h.2.add hg⟩

theorem high_sqrt_sub_one (hf : High p (f-1)) (h : 0 ≤ f) :
    High p (f.sqrt - 1) := by
  have e : Low 0 (f.sqrt+1) :=
    ExactPrice.one.low.of_abs_le (by
      rw [abs_one]
      exact (le_add_of_nonneg_left (K.sqrt_nonneg _)).trans (le_abs_self _))
  rw [show f.sqrt - 1 = (f-1)*(f.sqrt+1)⁻¹ by
    rw [← div_eq_mul_inv, eq_div_iff e.ne_zero, mul_comm, ← sq_sub_sq, K.sq_sqrt h, one_pow]]
  exact (hf.mul_price e.inv).mono (by simp)

/-- Cost of changing frequency in a fixed bowl. -/
theorem qPhys_separation [BowlTheory] [ArcTheory] {d : ℝ} (hn : 0 ≤ p+q)
    (hb : ExactPrice 0 β) (hf : 0 < f ∧ ExactPrice (-2*d) f)
    (hs : -2*d+(p+q) ≤ s) (hg : High s (g-f))
    {u} (hu : PhaseBand p q u) (hp : Price r u) :
    High (r+s-(-2*d+(p+q))) (qPhys β g u - qPhys β f u) := by
  let c := -2*d+(p+q)
  have ht t (h : t ∈ disc c f) : 0 < t ∧ ExactPrice (-2*d) t := by
    simpa only [add_sub_cancel] using pos_exact_add hf ((mem_disc.mp h).mono
      (le_add_of_nonneg_right hn))
  have hd y : Hol (fun t => qPhys β t u y) (disc c f) := by
    intro t a b
    have z : Arc (fun x => qPhys β (t x) u) :=
      (BowlTheory.arc_pair (β := fun _ => β) (u := fun _ => u) hn
        (fun _ hx => ⟨hb, (ht _ (b hx)).1, (ht _ (b hx)).2, hu⟩)
        (.const _) a (.const _) fun _ hx =>
          ⟨by simp, (mem_disc.mp (b hx)).sub_trans (mem_disc.mp (b zero_mem_delta)).sub_symm⟩).2
    exact z.apply y
  have mg : g ∈ disc c f := hg.mono hs
  obtain ⟨s', e, w⟩ := hg
  refine ⟨r+s'-c, by unfold c; linarith, fun y => ?_⟩
  exact (hd y).price_sub_disc (fun t h => (price_qPhys hb (ht t h).1 hp).apply y)
    mg mem_disc_self w

theorem qPhys_sub (β f : K) (u v) : qPhys β f (u-v) = qPhys β f u - qPhys β f v := by
  funext y
  simp only [qPhys, qDil, Pi.smul_apply, Pi.sub_apply, smul_sub]

variable [RibbonTheory] {u v : Y → KC}

theorem price_kip (hu : PhaseBand p q u) (hv : PhaseBand p q v)
    (h : Price r u) (g : Price s v) : Price (r+s-2*p) (kip2 u v) :=
  let z := (Web.const (p := 0) hu).bilinear (.const hv) kipLinear
  (z.price_integral_y (fun _ y => (h.apply y).kip (g.apply y))).apply 0

theorem high_kip_left (hu : PhaseBand p q u) (hv : PhaseBand p q v)
    (h : High r u) (g : Price s v) : High (r+s-2*p) (kip2 u v) :=
  let ⟨_, e, w⟩ := h
  (price_kip hu hv w g).high (by gcongr)

theorem high_kip_right (hu : PhaseBand p q u) (hv : PhaseBand p q v)
    (h : Price r u) (g : High s v) : High (r+s-2*p) (kip2 u v) :=
  let ⟨_, e, w⟩ := g
  (price_kip hu hv h w).high (by gcongr)
end

section
variable [Zoom] {p : ℝ}

theorem arc_root [ElemTheory] {z : K → K} (h : Arc z)
    (e : ∀ t ∈ delta, ExactPrice p (z t)) :
    Arc (fun t => (z t).sqrt) :=
  h.sqrt (e _ zero_mem_delta).low fun _ ht =>
    (e _ ht).price.sub (e _ zero_mem_delta).price

theorem arc_modulus [ElemTheory] {z : K → KC} (h : Arc z)
    (e : ∀ t ∈ delta, ExactPrice p (z t)) :
    Arc (fun t => (z t).abs) := by
  have g : Arc (fun t => (z t).normSq) := by
    simp only [KC.normSq_apply, sq]
    exact (h.re.mul h.re).add (h.im.mul h.im)
  exact arc_root g (fun _ ht => (e _ ht).normSq)

theorem arc_tone [ElemTheory] [ArcTheory] {z : K → KC} (h : Arc z)
    (e : ∀ t ∈ delta, ExactPrice p (z t)) :
    Arc (fun t => (z t).abs⁻¹ • z t) :=
  ((arc_modulus h e).inv (fun _ ht => (e _ ht).norm.price)
    (e _ zero_mem_delta).norm.low).smul h

theorem band_integrable [RibbonTheory] {q} {u : Y → KC} (h : PhaseBand p q u) :
    IntegrableZ u volumeZ :=
  (Web.const (p := 0) h).integrable_slice 0

end

namespace Mold
variable [Request] [Design] [Block]
variable {m : Mold} {j d : ℝ}

abbrev seat0 (m : Mold) : Y → KC := qPhys m.β m.f m.u
abbrev pad (m : Mold) : K := 1 - (kip2 m.side m.side).re

namespace Good
variable (h : m.Good j d)
include h

theorem freq_exact : 0 < m.freq ∧ ExactPrice (-2*d) m.freq :=
  pos_exact_add h.f (h.small.fst.mono (by linarith [h.j_nn, h.d_nn]))

theorem side_band : PhaseBand j j m.side :=
  let hu := Web.const (p := 0) h.band.1
  let hv := Web.const (p := 0) h.band.2
  (hv.sub ((Ribbon.const (kip2 m.u m.du)).smul_web hu)).band 0

theorem hat_band : PhaseBand j j m.hat :=
  ((Web.const (p := 0) h.side_band).add
    ((Ribbon.const m.pad.sqrt).smul_web (.const h.band.1))).band 0

section
variable [RibbonTheory]

theorem side_high : High (20*j) m.side := by
  have z := high_kip_right h.band.1 h.band.2 h.u h.small.snd
  exact (h.small.snd.mono (by linarith [h.j_nn, h.d_nn])).sub
    ((z.smul_price h.u).mono (by linarith [h.j_nn, h.d_nn]))

theorem pad_high : High (20*j) (m.pad - 1) := by
  have z := high_kip_left h.side_band h.side_band h.side_high h.side_high.price
  rw [pad, sub_sub_cancel_left]
  exact z.re.neg.mono (by linarith [h.j_nn])

theorem pad_exact : 0 < m.pad ∧ ExactPrice 0 m.pad := by
  simpa only [add_sub_cancel] using
    pos_exact_add ⟨zero_lt_one, .one⟩ (h.pad_high.mono (by linarith [h.j_nn]))

theorem hat_high : High (20*j) (m.hat - m.u) := by
  have z := (high_sqrt_sub_one h.pad_high h.pad_exact.1.le).smul_price h.u
  rw [add_zero, sub_smul, one_smul] at z
  rw [hat, add_sub_assoc]
  exact h.side_high.add z

theorem hat_price : Price 0 m.hat := by
  have z := h.u.add (h.hat_high.price.mono (by linarith [h.j_nn]))
  rwa [add_sub_cancel] at z

/-- Unit tangent geometry after splitting off the complex line. -/
theorem hat_unit (e : kip2 m.u m.u = 1) :
    kip2 m.hat m.hat = 1 ∧ kip2 m.u m.hat ≠ 0 := by
  have g : kip2 m.u m.side = 0 := by
    rw [side, across, alongside, kip2_sub_right, kip2_smul_right, e, mul_one, sub_self]
  have g' : kip2 m.side m.u = 0 := by rw [← kip2_conj_symm, g, map_zero]
  let c := m.pad.sqrt
  have n : 0 < c := K.sqrt_pos.mpr h.pad_exact.1
  have k : kip2 m.u m.hat = KC.ofK c := by
    rw [hat, kip2_add_right, kip2_real_right, e, g, zero_add, KC.smul_def, mul_one]
  refine ⟨?_, by rw [k]; exact_mod_cast n.ne'⟩
  have r : KC.ofK (kip2 m.side m.side).re = kip2 m.side m.side := by rw [kip2_self_pairZ, KC.ofK_re]
  calc kip2 m.hat m.hat
      = kip2 m.side m.hat + c • kip2 m.u m.hat := by
        rw [hat, kip2_add_left, kip2_real_left]
    _ = 1 := by
        rw [k, hat, kip2_add_right, kip2_real_right, g', smul_zero, add_zero, KC.smul_def,
          ← KC.ofK_mul, ← sq, K.sq_sqrt h.pad_exact.1.le, pad, KC.ofK_sub, r, KC.ofK_one,
          add_sub_cancel]
end

variable [BowlTheory]

theorem raw_band : PhaseBand (j-d) (j+d) m.raw :=
  band_qPhys h.beta h.freq_exact.1 h.freq_exact.2 h.hat_band

theorem seat_band : PhaseBand (j-d) (j+d) m.seat0 :=
  band_qPhys h.beta h.f.1 h.f.2 h.band.1

variable [RibbonTheory] [ArcTheory]

theorem raw_high : High (20*j) (m.raw - m.seat0) := by
  have n := h.j_nn
  have e := h.d_nn
  have a : High (100*(j+d)) (m.freq-m.f) := by
    rw [freq, add_sub_cancel_left]
    exact h.small.fst
  have g := qPhys_separation (add_nonneg n n) h.beta h.f (by linarith) a
    h.hat_band h.hat_price
  apply (g.mono (by linarith)).sub_trans
  rw [seat0, ← qPhys_sub]
  obtain ⟨_, e', w⟩ := h.hat_high
  exact (price_qPhys h.beta h.f.1 w).high e'

theorem hue_high : High 0 ((m.f : KC) * m.hue - 1) := by
  suffices g : High 0 (m.f • kip2 m.raw m.seat0 - kip2 m.u m.u) by
    rw [KC.smul_def] at g
    exact g.sub_trans h.unit
  have e : m.f • kip2 m.seat0 m.seat0 = kip2 m.u m.u := by
    rw [seat0, kip2_qPhys h.beta.ne_zero h.f.1 h.band.1.softZ h.band.1.softZ,
      smul_inv_smul₀ h.f.1.ne']
  have b : PhaseBand (j-d) (j+d) (m.raw-m.seat0) :=
    ((Web.const (p := 0) h.raw_band).sub (.const h.seat_band)).band 0
  have g := high_kip_left b h.seat_band h.raw_high (price_qPhys h.beta h.f.1 h.u)
  rw [← e, ← smul_sub, ← kip2_sub_left]
  exact (h.f.2.price.smul_high g).mono (by linarith [h.j_nn])

theorem hue_exact : ExactPrice (2*d) m.hue := by
  have g := ExactPrice.one.add h.hue_high
  rw [add_sub_cancel, ← KC.smul_def] at g
  have e := h.f.2.inv.smul g
  rwa [add_zero, inv_smul_smul₀ h.f.1.ne', neg_mul, neg_neg] at e

theorem tone_unit : m.tone.abs = 1 := by
  rw [tone, KC.smul_def, KC.abs_mul, KC.abs_ofK, abs_inv,
    abs_of_nonneg (KC.abs_nonneg _), inv_mul_cancel₀ h.hue_exact.norm.ne_zero]

theorem shaped : m.Shaped j d where
  freq := h.freq_exact
  hat := h.hat_band
  raw := h.raw_band
  unit := h.hat_unit
  hue := h.hue_high
  tone := h.tone_unit
  price := by
    have raw : Price 0 m.raw := price_qPhys h.beta h.freq_exact.1 h.hat_price
    have tone : Price 0 m.tone :=
      price_norm_iff.mp (by rw [h.tone_unit]; exact ExactPrice.one.price)
    exact h.hat_price.pair (raw.pair (tone.pair
      ((h.mass.2.price.sqrt.smul (tone.smul raw)).mono (by simp))))

end Good

theorem Band.add {z : Mold} (a : m.Band j) (b : z.Band j) : (m+z).Band j :=
  ⟨((Web.const (p := 0) a.1).add (.const b.1)).band 0,
   ((Web.const (p := 0) a.2).add (.const b.2)).band 0⟩

variable [RibbonTheory]

theorem Good.perturb (h : m.Good j d) {z : Mold} (b : z.Band j)
    (e : High (100*(j+d)) z) : (m+z).Good j d := by
  have cj := h.j_nn
  have cd := h.d_nn
  have ez := e.mono (q := 0) (by linarith)
  have u : Price 0 (m+z).u := h.u.add ez.price.snd.snd.snd.fst
  refine ⟨cj, cd, h.beta.add ez.fst, pos_exact_add h.mass ez.snd.fst,
    pos_exact_add h.f (ez.snd.snd.fst.mono (by linarith)), u, h.band.add b, ?_,
    h.small.add e.snd.snd.snd.snd⟩
  have sz := e.snd.snd.snd.fst
  have g₁ := high_kip_left b.1 (h.band.add b).1 sz u
  have g₂ := high_kip_right h.band.1 b.1 h.u sz
  change High 0 (kip2 (m.u+z.u) (m.u+z.u) - 1)
  rw [kip2_add_left, kip2_add_right, add_sub_right_comm, add_sub_right_comm]
  exact (h.unit.add (g₂.mono (by linarith))).add (g₁.mono (by linarith))

variable [BowlTheory] [ArcTheory] [ElemTheory] [KIPTheory]

theorem arc {z : K → Mold} (h : ∀ t ∈ delta, (z t).Good j d) (a : Arc z)
    (w : ∀ t ∈ delta, High (2*j) ((z t).β - (z 0).β) ∧
      High (-2*d + 2*j) ((z t).f - (z 0).f)) :
    Arc (fun t => (z t).out) := by
  have cj := (h _ zero_mem_delta).j_nn
  have cd := (h _ zero_mem_delta).d_nn
  have c := add_nonneg cj cj
  have u : Arc (fun t => (z t).u) := a.snd.snd.snd.fst
  have du : Arc (fun t => (z t).du) := a.snd.snd.snd.snd.snd
  have side : Arc (fun t => (z t).side) :=
    let k := arc_kip2 u du (fun _ ht => band_integrable (h _ ht).band.1)
      (fun _ ht => band_integrable (h _ ht).band.2)
    fun y => (du.apply y).sub (k.smul' (u.apply y))
  have pad : Arc (fun t => (z t).pad) :=
    let i _ ht := band_integrable (h _ ht).side_band
    (Arc.const 1).sub (arc_kip2 side side i i).re
  have hat : Arc (fun t => (z t).hat) :=
    let k := arc_root pad fun _ ht => (h _ ht).pad_exact.2
    fun y => (side.apply y).add (k.smul (u.apply y))
  have b : Arc (fun t => (z t).β) := a.fst
  have f : Arc (fun t => (z t).f) := a.snd.snd.fst
  have seat : Arc (fun t => (z t).seat0) :=
    (BowlTheory.arc_pair c (fun _ ht =>
      let g := h _ ht
      ⟨g.beta, g.f.1, g.f.2, g.band.1⟩) b f u
      (by rw [← two_mul]; exact w)).2
  have fr : Arc (fun t => (z t).freq) := f.add a.snd.snd.snd.snd.fst
  have raw : Arc (fun t => (z t).raw) :=
    (BowlTheory.arc_pair c (fun _ ht =>
      let g := h _ ht
      ⟨g.beta, g.freq_exact.1, g.freq_exact.2, g.hat_band⟩) b fr hat fun _ ht => by
        rw [← two_mul, freq, freq, add_sub_add_comm]
        exact ⟨(w _ ht).1, (w _ ht).2.add
          (((h _ ht).small.fst.sub (h _ zero_mem_delta).small.fst).mono (by linarith))⟩).2
  have hue : Arc (fun t => (z t).hue) :=
    arc_kip2 raw seat (fun _ ht => band_integrable (h _ ht).raw_band)
      (fun _ ht => band_integrable (h _ ht).seat_band)
  have tone : Arc (fun t => (z t).tone) := arc_tone hue fun _ ht => (h _ ht).hue_exact
  have amp : Arc (fun t => (z t).amp) :=
    let k := arc_root a.snd.fst fun _ ht => (h _ ht).mass.2
    fun y => k.smul (tone.smul' (raw.apply y))
  exact hat.pair (raw.pair (tone.pair amp))

theorem form : MoldTheory where
  shape h := h.shaped
  perturb h b := Good.perturb h b
  arc := Mold.arc

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Mem.Mold.form

end Mold

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Mem
