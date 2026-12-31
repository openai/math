module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.YokeAzure
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.Sleeve
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.UniformZ.BRawRegularDif
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.DGeoLocate

/-!
# Through the meridional collar

Construction of the pulse-clock extension and correction
(`AzureTheory`). Work on a collar wider than the lit region.
On branches over that collar, the clock has good holomorphy on
the cheap geometric widths (and nearly Lipschitz variation when
divided by its scale). Thus a *wave* costs the clock winding in
width. We can glue it modulo periods of the clock.

To get the extension of the gradient back, we pair this extension
with its own derivative. A priori the winding cost is still here;
but we can cancel the oscillation in this formula on a full-width
branch. This gives the cheap width on the final object.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Azure

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section
open ZoomCalc T.Glide
open scoped Classical

variable [Zoom]

/-! ## Two coordinate systems

`q` for annulus chart, `p` for pocket coordinates.
-/

lemma unpocket_high {b : Ann K} {w : ℝ} (hb : b.Regular w) {q s : KV 4}
    (h : High (200*w) (s-q)) : High (100*w) (b.unpocket s - b.unpocket q) := by
  have hr : Low 0 b.red := by
    rw [hb.red]
    have h3 : ExactPrice 0 (3 : K) := by
      simpa only [map_ofNat] using ExactPrice.real (show (3 : ℝ) ≠ 0 from by norm_num)
    simpa using (h3.sqrt (by norm_num)).low
  have hu : Low (w - -w) b.pocketUnit := hb.len.priceLow.div hb.a.val hb.a.pos.ne'
  have hs (i) : High (200*w) (s i - q i) := h.apply i
  refine high_pi_iff.mpr fun i => ?_
  fin_cases i <;> simp [Ann.unpocket, Ann.x]
  · rw [← sub_div, ← sub_div]
    exact (((hs _).div hr).div hu).mono (by linarith only [hb.width])
  · rw [← sub_div, ← sub_mul]
    exact (((hs _).mul_price (.ofNat _)).div hu).mono (by linarith only [hb.width])
  · rw [← mul_sub, sub_sub_sub_cancel_right]
    exact (hb.a.val.mul_high (hs _)).mono (by linarith only [hb.width])
  · rw [← sub_mul]
    exact ((hs _).mul_price hb.a.val).mono (by linarith only [hb.width])

lemma hol_unpocket (b : Ann K) (U) : Hol b.unpocket U := by
  refine hol_pi_iff.mpr fun i => ?_
  have v (j) : Hol (fun q => q j) U := Hol.id.apply _
  fin_cases i <;> simp [Ann.unpocket, Ann.x, div_eq_mul_inv]
  · exact ((v _).mul (.const _)).mul (.const _)
  · exact ((v _).mul (.const _)).mul (.const _)
  · exact (Hol.const _).mul ((v _).sub (.const _))
  · exact (v _).mul (.const _)

lemma hol_pocket (b : Ann K) (U) : Hol b.pocket U := by
  refine hol_pi_iff.mpr fun i => ?_
  have v (j) : Hol (fun q => q j) U := Hol.id.apply _
  fin_cases i <;> simp [Ann.pocket, Ann.atDepth, div_eq_mul_inv]
  · exact ((v _).mul (.const _)).mul (.const _)
  · exact ((v _).mul (.const _)).mul (.const _)
  · exact (Hol.const _).add ((v _).mul (.const _))
  · exact (v _).mul (.const _)

lemma lifts_unpocket (b : Ann K) : Lifts b.unpocket := by
  refine LiftsOn.pi fun i => ?_
  have v (j) : Lifts (fun q : KV 4 => q j) := LiftsOn.id.apply _
  fin_cases i <;> simp [Ann.unpocket, Ann.x, div_eq_mul_inv]
  · exact ((v _).mul (.const _)).mul (.const _)
  · exact ((v _).mul (.const _)).mul (.const _)
  · exact (LiftsOn.const _).mul ((v _).sub (.const _))
  · exact (v _).mul (.const _)

structure Blue where
  b : Ann K
  l : Place.Lamp
  w : ℝ
  d : ℝ
  reg : b.Regular w
  pos : 0 < w
  clear : l.Clear b w d

namespace Blue

variable (s : Blue)

lemma scale : 10^8*s.w < s.d := s.clear.small

lemma dpos : 0 < s.d := by linarith only [s.scale, s.pos]

abbrev Q := Spine.strip s.b.pdag (200*s.w)
abbrev X := s.b.cinch s.b.pdag (200*s.w)

lemma collar : s.b.Collar s.b.pdag (200*s.w) s.w :=
  ⟨s.reg.toRegular, by linarith only [s.pos],
    by linarith only [s.reg.pdag, s.reg.quiet.pos]⟩

lemma cinch {x} (hx : x ∈ s.X) : disc (1000*s.w) x ⊆ s.X :=
  fun _ hy => s.collar.disc_cinch hx (disc_anti (by linarith only [s.pos]) hy)

def branch (q x : KV 4) : K := s.l.C (s.b.unpocket (s.b.unchart (guess q) x))

def χ (q x) := s.l.M * s.branch q x

lemma at_center {q} (hq : q ∈ s.Q) :
    s.branch q (s.b.chart q) = s.l.C (s.b.unpocket q) := by
  unfold branch
  rw [s.reg.unchart_near (s.collar.band hq) (by simp)]

lemma across {q} (hq : q ∈ s.Q) :
    Set.MapsTo (s.b.unpocket ∘ s.b.unchart (guess q))
      (disc (1000*s.w) (s.b.chart q)) (disc (100*s.w) (s.b.unpocket q)) :=
  fun _ hx => unpocket_high s.reg
    (s.collar.unchart_branch hq (disc_anti (by linarith only [s.pos]) hx)).2

lemma hol_branch {q} (hq : q ∈ s.Q) :
    Hol (s.branch q) (disc (1000*s.w) (s.b.chart q)) := by
  refine (s.clear.hol _).comp ?_ (s.across hq)
  refine (hol_unpocket s.b Set.univ).comp ?_ (Set.mapsTo_univ ..)
  have g := s.reg.unchart_reg.hol (guess q, s.b.chart q)
    (s.collar.branch hq mem_disc_self)
  exact g.comp ((Hol.const (guess q)).pair Hol.id) (fun x hx => by
    rw [disc_prod]
    exact ⟨mem_disc_self, disc_anti (by linarith only [s.pos]) hx⟩)

lemma hol_χ {q} (hq : q ∈ s.Q) :
    Hol (s.χ q) (disc (1000*s.w) (s.b.chart q)) :=
  (Hol.const _).mul (s.hol_branch hq)

lemma branch_shift {q} (hq : q ∈ s.Q) {x} (hx : x ∈ disc (1000*s.w) (s.b.chart q)) :
    High 0 (s.branch q x - s.branch q (s.b.chart q)) := by
  rw [s.at_center hq]
  have hu : High (100*s.w) (s.b.unpocket q 2) :=
    (s.reg.a.val.mul_high hq).mono (by linarith only [s.pos])
  exact s.clear.shift hu _ (s.across hq hx)

lemma freq : Price (-2.5*s.d) s.l.M := by
  have h := s.clear.high.div ((s.clear.price.pow 12).low)
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ s.clear.pos.ne')] at h
  exact h.mono (by push_cast; linarith only [s.dpos])

lemma narrow : 1000*s.w ≤ 5*s.d := by linarith only [s.scale,s.pos]

lemma hol_wave_branch [ArcTheory] [ElemTheory] {q} (hq : q ∈ s.Q)
    {η} (small : Price (-s.d) η) :
    Hol (fun x => KC.wave (η * s.χ q x)) (disc (5*s.d) (s.b.chart q)) := by
  let x := s.b.chart q
  refine (hol_wave (η * s.χ q x)).comp ((Hol.const _).mul
    ((s.hol_χ hq).mono (disc_anti s.narrow))) ?_
  intro y hy
  have h := (s.hol_branch hq).sub (Hol.const (s.branch q x))
  have hd := h.high_sub_disc (fun z hz => (s.branch_shift hq hz).price)
    (disc_anti s.narrow hy) mem_disc_self hy
  rw [sub_sub_sub_cancel_right] at hd
  unfold χ
  rw [mem_disc, ← mul_sub, ← mul_sub]
  exact (small.mul_high (s.freq.mul_high hd)).mono (by linarith only [s.scale,s.pos])

/-! ## Descent -/

def phase (η : K) (q) := KC.wave (η * s.l.χ (s.b.unpocket q))

lemma phase_deck {η} (he : IntK η) {q r} (hq : q ∈ s.b.band)
    (hr : r ∈ s.b.band) (e : s.b.chart q = s.b.chart r) :
    s.phase η q = s.phase η r := by
  have h := (s.reg.chart_eq hq hr).mp e
  have h0 : q 0 = r 0 := sub_eq_zero.mp h.1
  have h2 : q 2 = r 2 := sub_eq_zero.mp h.2.2.1
  have step : s.b.unpocket q =
      slide 0 (s.b.unpocket q 1 - s.b.unpocket r 1)
        (s.b.unpocket r + Pi.single 3 (s.b.a * (q 3 - r 3))) := by
    ext i
    simp only [slide, Pi.add_apply, Pi.single_apply]
    fin_cases i <;> simp [Ann.unpocket, h0, h2]
    ring
  unfold phase
  rw [step, KC.wave_eq_wave_iff, ← mul_sub, Place.Lamp.χ, s.clear.slide_eq, add_zero]
  exact he.mul (s.clear.period _ h.2.2.2)

def spin (η : K) (x) :=
  if h : x ∈ s.b.tube then s.phase η (s.reg.onto h).choose else 0

lemma spin_chart {η} (he : IntK η) {q} (hq : q ∈ s.b.band) :
    s.spin η (s.b.chart q) = s.phase η q := by
  have h := s.reg.toCharted.into hq
  rw [spin, dite_eq_left h]
  exact s.phase_deck he (s.reg.onto h).choose_spec.1 hq (s.reg.onto h).choose_spec.2

lemma spin_eq {η} (he : IntK η) {q} (hq : q ∈ s.Q) {x}
    (hx : x ∈ disc (1000*s.w) (s.b.chart q)) :
    s.spin η x = KC.wave (η * s.χ q x) := by
  have d : x ∈ disc (200*s.w + s.w) (s.b.chart q) :=
    disc_anti (by linarith only [s.pos]) hx
  calc
    _ = s.spin η (s.b.chart (s.b.unchart (guess q) x)) := by
      rw [s.collar.chart_unchart hq d]
    _ = _ := s.spin_chart he (s.collar.band (s.collar.unchart_mem hq d))

lemma lifts_chart {η} (he : IntK η) :
    LiftsOn (s.spin η ∘ s.b.chart) s.b.band := by
  have c : LiftsOn (fun q => s.l.C (s.b.unpocket q)) s.b.band :=
    s.clear.lifts.comp ((lifts_unpocket _).mono (Set.subset_univ _)) (Set.mapsTo_univ ..)
  have l : LiftsOn (s.phase η) s.b.band :=
    ((LiftsOn.const _).mul ((LiftsOn.const _).mul c)).wave
  exact l.congr (fun q hq => (s.spin_chart he hq).symm)

/-! ## Cutoff and joint lift -/

def bell (t : K) : K :=
  K.smoothTransition (2+t) * K.smoothTransition (2-t)

def bellRaw (t : ℝ) :=
  Real.smoothTransition (2+t) * Real.smoothTransition (2-t)

lemma reads_bell {t : K} {r : Ultra.Hy ℝ} (h : Reads t r) : Reads (bell t) (bellRaw r) :=
  ((Reads.ofNat 2).add h).smoothTransition.mul ((Reads.ofNat 2).sub h).smoothTransition

lemma bell_zero {t} (h : 2 < |t|) : bell t = 0 := by
  unfold bell
  rcases lt_abs.mp h with h|h
  · rw [K.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), mul_zero]
  · rw [K.smoothTransition.zero_of_nonpos (show 2+t ≤ 0 from by linarith), zero_mul]

omit [Zoom] in
lemma raw_zero {t} (h : 2 < |t|) : bellRaw t = 0 := by
  unfold bellRaw
  rcases lt_abs.mp h with h|h
  · rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le), mul_zero]
  · rw [Real.smoothTransition.zero_of_nonpos (show 2+t ≤ 0 from by linarith), zero_mul]

lemma bell_one {t} (h : High 0 t) : bell t = 1 := by
  have h1 := h.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at h1
  unfold bell
  rw [K.smoothTransition.one_of_one_le (show 1 ≤ 2+t from by linarith),
    K.smoothTransition.one_of_one_le (show 1 ≤ 2-t from by linarith), one_mul]

lemma bell_hol [ElemTheory] (t) : Hol bell (disc 0 t) := by
  refine Hol.mul ((hol_smoothTransition (2+t)).comp
    ((Hol.const _).add .id) ?_) ((hol_smoothTransition (2-t)).comp
    ((Hol.const _).sub .id) ?_)
  · intro x hx
    rw [mem_disc, add_sub_add_left_eq_sub]
    exact hx
  · intro x hx
    rw [mem_disc, sub_sub_sub_cancel_left]
    exact High.sub_symm hx

def dial (x) := (s.b.pitch x - s.b.pdag) / mon (300*s.w)

def wash (x) := bell (s.dial x)

lemma lifts_dial : Lifts s.dial := by
  unfold dial
  simp only [div_eq_mul_inv]
  exact (s.reg.pitch_lifts.sub (.const _)).mul (.const _)

lemma far {x} (hx : x ∉ s.X) : 2 < |s.dial x| := by
  by_contra! h
  have h0 : Price 0 (s.dial x) :=
    (Price.ofNat 2).of_abs_le (h.trans (le_abs_self _))
  have hc := h0.mul (Price.mon (300*s.w))
  rw [zero_add, dial, div_mul_cancel₀ _ (mon_pos _).ne'] at hc
  exact hx (hc.high (by linarith only [s.pos]))

lemma dial_shift {x y} (hy : y ∈ disc (1000*s.w) x) :
    s.dial y ∈ disc 0 (s.dial x) := by
  rw [mem_disc, dial, dial, ← sub_div, sub_sub_sub_cancel_right]
  exact ((s.reg.pitch_high_sub hy).div (ExactPrice.mon _).low).mono (by linarith only [s.pos])

lemma hol_wash [ElemTheory] {x} (hx : x ∈ s.X) :
    Hol s.wash (disc (1000*s.w) x) := by
  refine (bell_hol (s.dial x)).comp ?_ (fun _ hy => s.dial_shift hy)
  have g := s.reg.pitch_reg.hol _ (s.collar.tube hx)
  unfold dial
  simp only [div_eq_mul_inv]
  exact ((g.mono (disc_anti (by linarith only [s.pos]))).sub (.const _)).mul (.const _)

def z (η x) := s.wash x • s.spin η x

lemma z_zero {x} (hx : x ∉ s.X) (η) : s.z η x = 0 := by
  rw [z,wash,bell_zero (s.far hx),zero_smul]

lemma lifts_z {η} (h : LiftsOn (s.spin η) s.b.tube) : Lifts (s.z η) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨d,hd⟩ := s.lifts_dial
  refine ⟨fun xr => bellRaw (d xr) • f xr, ?_⟩
  intro x _ xr hr
  by_cases hx : x ∈ s.X
  · exact (reads_bell (hd trivial hr)).smul (hf (s.collar.tube hx) hr)
  · rw [s.z_zero hx]
    exact Reads.zero.congr (((Reads.ofNat 2).ev_lt (hd trivial hr).abs (s.far hx)).mono
      (fun hx' => by
        dsimp only at hx' ⊢
        rw [raw_zero hx', zero_smul]))

lemma z_eq {η} (he : IntK η) {q} (hq : q ∈ s.Q) {x}
    (hx : x ∈ disc (1000*s.w) (s.b.chart q)) :
    s.z η x = s.wash x • KC.wave (η * s.χ q x) := by
  rw [z,s.spin_eq he hq hx]

lemma outside {x} (hx : x ∉ s.X) {y} (hy : y ∈ disc (1000*s.w) x) :
    y ∉ s.X := fun hm => hx (s.cinch hm (High.sub_symm hy))

lemma hol_z [ArcTheory] [ElemTheory] {η} (he : IntK η)
    (small : Price (-s.d) η) (x) : Hol (s.z η) (disc (5*s.d) x) := by
  by_cases hx : x ∈ s.X
  · obtain ⟨q,hq,rfl⟩ := s.collar.onto hx
    exact (((s.hol_wash hx).mono (disc_anti s.narrow)).smul (s.hol_wave_branch hq small)).congr
      (fun _ hy => (s.z_eq he hq (disc_anti s.narrow hy)).symm)
  · exact (Hol.const 0).congr (fun _ hy =>
      (s.z_zero (s.outside hx (disc_anti s.narrow hy)) _).symm)

/-! ## The oscillation cancels for the correction -/

def r (x : KV 4) : KV 4 := fun i =>
  (s.z (-1) x * difZ (s.z 1) x (Pi.single i 1)).im / (2*K.pi)

lemma r_zero {x} (hx : x ∉ s.X) : s.r x = 0 := by
  ext i
  simp [r,s.z_zero hx]

lemma lifts_r [ArcTheory] [TransferTheory] [FilterTheory] {t}
    (h : UniformZ t (s.z 1)) (g : Lifts (s.z (-1))) : Lifts s.r := by
  unfold r
  simp only [div_eq_mul_inv]
  exact LiftsOn.pi fun _ => (g.mul (h.difZ_dir _).lifts).im.mul (.const _)

lemma winding (x a b c : K) :
    let dy := b • KC.wave x + a • (KC.wave x * KC.I * (2 * ↑K.pi) * ↑c)
    ((a • KC.wave (-x)) * dy).im / (2*K.pi) = a^2 * c := by
  intro dy
  have eq : dy = KC.wave x * (↑b + ↑a * (KC.I * (2*↑K.pi) * ↑c)) := by
    simp only [dy, KC.smul_def]
    ring
  rw [eq, smul_mul_assoc, ← mul_assoc, ← KC.wave_add, neg_add_cancel, KC.wave_zero, one_mul]
  apply (div_eq_iff (mul_pos zero_lt_two K.pi_pos).ne').mpr
  simp
  ring

variable [ArcTheory] [ElemTheory]

open Filter

lemma r_eq {q} (hq : q ∈ s.Q) {x} (hx : x ∈ disc (1000*s.w) (s.b.chart q)) (i) :
    s.r x i = (s.wash x)^2 * difZ (s.χ q) x (Pi.single i 1) := by
  have e : s.z 1 =ᶠ[nhdsZ x] fun y => s.wash y • KC.wave (s.χ q y) := by
    filter_upwards [disc_mem_nhdsZ (1000*s.w)] with y hy
    rw [s.z_eq .one hq (disc_subset hx hy), one_mul]
  have f := (s.hol_wash (s.collar.chart_mem hq)).at_disc hx
  have g := (s.hol_χ hq).at_disc hx
  have h : HolAt (fun y => KC.wave (s.χ q y)) x := HolAt.comp ⟨_,hol_wave _⟩ g
  unfold r
  rw [s.z_eq (IntK.one.neg) hq hx, neg_one_mul, difZ_congr e, f.difZ_smul h,
    (g.hasDifZ _).wave.difZ]
  exact winding ..

lemma hol_r (x) : Hol s.r (disc (1000*s.w) x) := by
  by_cases hx : x ∈ s.X
  · obtain ⟨q,hq,rfl⟩ := s.collar.onto hx
    refine hol_pi_iff.mpr fun i => ?_
    have v := ((s.hol_χ hq).hol_difZ (.disc ..)).comp
      (Hol.id.pair (Hol.const (Pi.single i 1))) (fun _ h => ⟨h,trivial⟩)
    exact (((s.hol_wash hx).pow 2).mul v).congr (fun _ hy => (s.r_eq hq hy i).symm)
  exact (Hol.const 0).congr (fun _ hy => (s.r_zero (s.outside hx hy)).symm)

/-! ## Over the shutter -/

section
omit [ArcTheory] [ElemTheory]

lemma inner {p : KV 4} (hp : Price (2*s.d) (p 2)) :
    High (300*s.w) (s.b.pocket p 2 - s.b.pdag) := by
  change High _ (s.b.pdag + p 2 / s.b.a - s.b.pdag)
  rw [add_sub_cancel_left]
  exact (hp.div s.reg.a.priceLow).high (by linarith only [s.pos,s.scale])

lemma q_mem {p : KV 4} (hp : Price (2*s.d) (p 2)) : s.b.pocket p ∈ s.Q :=
  (s.inner hp).mono (by linarith only [s.pos])

lemma χ_chart {p : KV 4} (hp : Price (2*s.d) (p 2)) :
    s.χ (s.b.pocket p) (s.b.pocketChart p) = s.l.χ p := by
  rw [χ,Ann.pocketChart,Function.comp_apply,s.at_center (s.q_mem hp),s.reg.unpocket_pocket]
  rfl

lemma wash_inner {p : KV 4} (hp : Price (2*s.d) (p 2))
    {x} (hx : x ∈ disc (1000*s.w) (s.b.pocketChart p)) : s.wash x = 1 := by
  have h : High 0 (s.dial (s.b.pocketChart p)) := by
    rw [dial,Ann.pocketChart,Function.comp_apply,
      s.reg.pitch_chart (s.collar.band (s.q_mem hp))]
    simpa only [sub_self] using (s.inner hp).div (ExactPrice.mon (300*s.w)).low
  apply bell_one
  simpa only [sub_add_cancel] using High.add (s.dial_shift hx) h

lemma z_inner {η} (he : IntK η) {p : KV 4} (hp : Price (2*s.d) (p 2))
    {x} (hx : x ∈ disc (1000*s.w) (s.b.pocketChart p)) :
    s.z η x = KC.wave (η * s.χ (s.b.pocket p) x) := by
  rw [s.z_eq he (s.q_mem hp) hx,s.wash_inner hp hx,one_smul]

end

lemma r_dot {p : KV 4} (hp : Price (2*s.d) (p 2)) (v) :
    let x := s.b.pocketChart p
    s.r x ⬝ᵥ v = difZ (s.χ (s.b.pocket p)) x v := by
  intro x
  have hx : x ∈ disc (1000*s.w) (s.b.chart (s.b.pocket p)) := mem_disc_self
  have h := (s.hol_χ (s.q_mem hp)).at_disc hx
  have e : ∑ i, v i • (Pi.single i 1 : KV 4) = v := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  unfold dotProduct
  symm
  nth_rw 1 [← e]
  rw [h.difZ_dir_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.difZ_dir_smul,s.r_eq (s.q_mem hp) hx i,s.wash_inner hp hx]
  simp [mul_comm]

lemma z_dif {p : KV 4} (hp : Price (2*s.d) (p 2)) {η} (he : IntK η) (v) :
    let x := s.b.pocketChart p
    difZ (s.z η) x v = s.z η x * KC.I * ↑(2*K.pi*η*(s.r x ⬝ᵥ v)) := by
  intro x
  have h : HolAt (s.χ (s.b.pocket p)) x :=
    (s.hol_χ (s.q_mem hp)).at_disc mem_disc_self
  have e : s.z η =ᶠ[nhdsZ x] fun y => KC.wave (η * s.χ (s.b.pocket p) y) := by
    filter_upwards [disc_mem_nhdsZ (1000*s.w)] using fun _ hy => s.z_inner he hp hy
  have D := ((h.hasDifZ v).const_smul η).wave.difZ
  simp only [smul_eq_mul] at D
  rw [difZ_congr e, s.z_inner he hp mem_disc_self, s.r_dot hp, D]
  push_cast
  ring

lemma grad {p : KV 4} (hp : Price (2*s.d) (p 2)) (v) :
    difZ s.l.χ p v = s.r (s.b.pocketChart p) ⬝ᵥ difZ s.b.pocketChart p v := by
  have hq := s.q_mem hp
  have h : HolAt (s.χ (s.b.pocket p)) (s.b.pocketChart p) :=
    (s.hol_χ hq).at_disc mem_disc_self
  have g : HolAt s.b.pocket p := ⟨0, hol_pocket _ _⟩
  have f : HolAt s.b.pocketChart p :=
    HolAt.comp (f := s.b.pocket) (g := s.b.chart) ⟨_,s.reg.chart_reg.hol _ (s.collar.band hq)⟩ g
  rw [s.r_dot hp, ← h.difZ_comp f]
  apply difZ_congr
  obtain ⟨t,ht⟩ := g.contAtZ (200*s.w)
  filter_upwards [disc_mem_nhdsZ t] with r hr
  have m := ht hr
  have e := s.reg.unchart_near (s.collar.band (Spine.disc_strip hq m))
    (High.mono m (by linarith only [s.pos]))
  rw [χ,branch,Ann.pocketChart,Function.comp_apply,e,s.reg.unpocket_pocket]
  rfl

variable [Geo.Locate]

lemma wide {η} (he : IntK η) (small : Price (-s.d) η) :
    UniformZ (5*s.d) (s.z η) :=
  ⟨s.lifts_z (s.reg.toRegular.liftsOn_tube (s.lifts_chart he)),
   s.hol_z he small⟩

lemma wideGrad [TransferTheory] [FilterTheory] : UniformZ (1000*s.w) s.r := by
  have h := Price.one (A := K) |>.mono (neg_nonpos.mpr s.dpos.le)
  exact ⟨s.lifts_r (s.wide .one h) (s.wide (IntK.one.neg) h.neg).lifts, s.hol_r⟩

end Blue

omit [Zoom] in
public theorem makeTheory [ArcTheory] [ElemTheory] [Geo.Locate]
    [TransferTheory] [FilterTheory] : AzureTheory where
  extend {_ _ _ _ b a} reg pos clear := by
    let s : Blue := ⟨b.ann,a.lamp,b.w,b.d,reg,pos,clear⟩
    refine ⟨⟨s.z,s.r⟩,fun h => s.wide h,s.wideGrad,?_,?_,?_⟩
    · intro η he p hp
      exact (s.z_inner he hp.depth mem_disc_self).trans (by rw [s.χ_chart hp.depth])
    · intro η he _ p hp x v
      exact s.z_dif hp.depth he v
    · intro p hp v
      exact s.grad hp.depth v

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.D.E.Engine.Azure.makeTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Azure
