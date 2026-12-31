module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveEchoRaysSingle
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WaveLongitude
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Far angular bands

The incidence test away from the poles, for a single dominant direction,
will be expressed using a band test at time coσ. At the rim, we can also
use a band test at "mid" time, independent of characteristic direction.
We study the bands abstractly; this includes their grouping, so as to
handle all sums in the echo frequency rule. See ADS qecho.

Also: equatorial longitude estimates, a `best` heading, energy and spin
estimates under small changes of heading, the strip fit in cells.

* `Band` at a direction v and time t: time synchronized with the
  slot and v in an equatorial belt, both within the tolerance given by
  `gain`, the excess frequency exponent. The width is then pinned
  to the cell scale.
* `Tone` of such a band: exact characteristic pitch and spin vector
  (together with the charge). These add within a single observation (v,t).
* Far means radius large relative to cell scale. We are then in a
  unidirectional regime per atom: one characteristic momentum weak,
  the other matching the band's pitch.
* `Vessel`: null covector in that regime with the right momentum
  scales. The carrier test for these completely characterizes atoms:
  we have a band at one characteristic time, with the energy and spin
  matching.
* Therefore a rim description of allowed views in terms of single tones
  (or neutral), and a two-tone description when not at the rim
  (and away from all interacting sites). A null fit to such a two-tone
  sum forces at least one side to vanish, leaving a single allowed
  atom or total cancellation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith
open ZoomCalc Wave
open scoped Matrix

/-! ### Equator estimates -/

section
variable [Zoom] {a p : ℝ} {φ ψ z : K} {q : KS3} {v : Vec}

/-- Signed height. -/
def lat (q : KS3) (v : Vec) : K := axis q ⬝ᵥ v

lemma rad_rotate (q : KS3) (v : Vec) :
    krad (KS3.rotate q *ᵥ v) = krad v := by
  rw [krad_def, KS3.rotate_dot, krad_def]

lemma rotate_surj (q : KS3) :
    Function.Surjective (fun v => KS3.rotate q *ᵥ v) := by
  refine LinearMap.surjective_of_injective (f := (KS3.rotate q).mulVecLin) ?_
  intro x y e
  change KS3.rotate q *ᵥ x = KS3.rotate q *ᵥ y at e
  rw [← sub_eq_zero, ← krad_eq_zero, ← rad_rotate q, Matrix.mulVec_sub, e, sub_self, krad_zero]

lemma price_rotate_iff : Price p (KS3.rotate q *ᵥ v) ↔ Price p v := by
  rw [← price_krad_iff, rad_rotate, price_krad_iff]

lemma price_lon_iff {y : K} :
    Price p ((Pack.lon q φ z).1 - (Pack.lon q ψ y).1) ↔
      Price p ((KS2.longitude φ z).1 - (KS2.longitude ψ y).1) := by
  rw [← price_rotate_iff (q := q) (v := (KS2.longitude φ z).1 - _), Matrix.mulVec_sub]
  rfl

lemma lat_rotate (q : KS3) (v : Vec) :
    lat q (KS3.rotate q *ᵥ v) = v 2 := by
  change (KS3.rotate q *ᵥ (KS2.longitude 0 1).1) ⬝ᵥ _ = _
  rw [KS3.rotate_dot, KS2.longitude_val _ _ (by simp), dotProduct, Fin.sum_univ_three,
    arr3_0, arr3_1, arr3_2, one_pow, sub_self, K.sqrt_zero]
  karith

lemma lat_lon (q : KS3) (φ z : K) :
    lat q (Pack.lon q φ z).1 = (KS2.longitude φ z).1 2 :=
  lat_rotate q _

lemma lat_head (q : KS3) (φ : K) : lat q (head q φ) = 0 :=
  (lat_lon q φ 0).trans (KS2.longitude_z _ (by simp))

lemma exists_lon (q : KS3) (hv : v ⬝ᵥ v = 1) :
    ∃ φ, (Pack.lon q φ (lat q v)).1 = v := by
  obtain ⟨u, rfl⟩ := rotate_surj q v
  rw [KS3.rotate_dot] at hv
  obtain ⟨φ, e⟩ := KS2.exists_longitude ⟨u, hv⟩
  rw [lat_rotate]
  exact ⟨φ, congrArg (fun x : KS2 => KS3.rotate q *ᵥ x.1) e⟩

/-- One choice of longitude, including on non-unit directions (normalize first). -/
def best (q : KS3) (v : Vec) : K :=
  Classical.epsilon (fun φ =>
    (Pack.lon q φ (lat q ((krad v)⁻¹ • v))).1 = (krad v)⁻¹ • v)

lemma best_eq (q : KS3) (hne : krad v ≠ 0) :
    (Pack.lon q (best q v) (lat q ((krad v)⁻¹ • v))).1 = (krad v)⁻¹ • v := by
  have h : krad ((krad v)⁻¹ • v) = 1 := by
    rw [krad_smul, abs_inv, abs_of_nonneg (krad_nonneg v), inv_mul_cancel₀ hne]
  exact Classical.epsilon_spec (exists_lon q (krad_eq_one.mp h))

lemma price_lon_head (q : KS3) (φ : K) (hp : 0 < p) (hz : Price p z) :
    Price p ((Pack.lon q φ z).1 - head q φ) :=
  price_lon_iff.mpr (KS2.price_longitude_sub (hz.high hp) High.zero
    (by rw [sub_self]; exact .zero) (by rwa [sub_zero]))

lemma price_best (hp : 0 < p) (hv : Price p (krad v - 1)) (hl : Price p (lat q v)) :
    Price p (v - head q (best q v)) := by
  have r := ExactPrice.one.also (hv.high hp)
  have z : Price p (lat q ((krad v)⁻¹ • v)) := by
    rw [lat, dotProduct_smul, smul_eq_mul]
    exact (r.low.inv.mul hl).mono (by karith)
  have w := price_lon_head q (best q v) hp z
  have e := (KSph.exactPrice_val (Pack.lon q (best q v) (lat q ((krad v)⁻¹ • v)))).price
  rw [best_eq q r.ne_zero] at e w
  have d := hv.smul e
  rw [sub_smul, one_smul, smul_inv_smul₀ r.ne_zero, add_zero] at d
  exact d.sub_trans w

lemma price_best_sq (hp : 0 < p) (hv : Price p (v ⬝ᵥ v - 1)) (hl : Price p (lat q v)) :
    Price p (v - head q (best q v)) := by
  refine price_best hp ?_ hl
  apply hv.of_abs_le
  have e : v ⬝ᵥ v - 1 = (krad v - 1) * (krad v + 1) := by karith [krad_sq v]
  rw [e, abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _)
    ((le_add_of_nonneg_left (krad_nonneg _)).trans (le_abs_self _))

lemma price_lat (h : Price p (v - head q φ)) :
    Price p (lat q v) := by
  have e : lat q (v-head q φ) = lat q v := by
    unfold lat
    rw [dotProduct_sub, show axis q ⬝ᵥ head q φ = 0 from lat_head q φ, sub_zero]
  rw [← e]
  exact ((exact_axis q).price.kdot h).mono (zero_add _).ge

lemma price_best_of (hp : 0 < p) (h : Price p (v - head q φ)) :
    Price p (v - head q (best q v)) := by
  refine price_best hp ?_ (price_lat h)
  rw [← krad_eq_one.mpr (dot_head q φ)]
  exact h.krad_sub

lemma head_change (hp : 0 < p) (h : Price p (head q φ - head q ψ)) :
    ∃ m, IntK m ∧ Price p (φ-(ψ+m*K.pi)) := by
  obtain ⟨_, m, hm, hp⟩ := KS2.price_of_longitude_sub High.zero hp (price_lon_iff.mp h)
  refine ⟨m+m, hm.add hm, ?_⟩
  rwa [show φ-(ψ+(m+m)*K.pi) = φ-ψ-m*(2*K.pi) by karith]

end

/-! ### Strip fit at cell scales -/

section
variable [Zoom] {a : ℝ} {x y z : K}

lemma price_width_iff
    (h : ExactPrice 0 (z/(x+|y|))) (hx : 0 ≤ x) :
    Price a z ↔ Price a x ∧ Price a y := by
  have n := (div_ne_zero_iff.mp h.ne_zero).2
  have e : Price a z ↔ Price a (x+|y|) := by
    rw [← sub_zero a, ← price_mul_iff h (z := x+|y|), div_mul_cancel₀ _ n, sub_zero]
  rw [e]
  refine ⟨fun g => ⟨g.of_le hx (le_add_of_nonneg_right (abs_nonneg _)),
    price_abs_iff.mp (g.of_le (abs_nonneg _) (le_add_of_nonneg_left hx))⟩, ?_⟩
  exact fun g => g.1.add g.2.abs

end

variable [Request] [Design] [Block] [Loom]
variable {P : Plan} {i : Site} {t : K} {a : ℝ}

namespace Cell
variable (h : Cell P i)
include h

lemma fit_ord (hi : i ≠ 0) (ht : High (3*Jj) (K.sin (t-P.g.q i))) :
    Price a (P.s.L t) ↔ Price a (P.g.u i) ∧ Price a (K.sin (t-P.g.q i)) :=
  price_width_iff (h.fit.ordinary h.present hi t ht) h.scale_pos.le

omit h in
lemma fit_primary (h : Cell P 0) (ht : High (3*Jj) (K.sin (t-P.g.q 0)))
    (ha : a ≤ 5 + U P 0) :
    Price a (P.s.L t) ↔ Price a (P.s.L (P.g.q 0)) ∧ Price a (K.sin (t-P.g.q 0)) := by
  by_cases hn : Price 5 (K.sin (t-P.g.q 0)/P.g.u 0)
  · have s := (h.scale.div_price_iff.mp hn).mono ha
    have d := h.width.price_sub_sin s
    exact ⟨fun g => ⟨g.also d.sub_symm, s⟩, fun g => g.1.also d⟩
  exact price_width_iff (h.fit.primary h.present t ht (.inr hn)) (h.width.pos _).le

lemma recover (ht : High (3*Jj) (K.sin (t-P.g.q i))) (ha : a ≤ 5 + U P i)
    (hw : Price a (P.s.L t)) : Price a (K.sin (t-P.g.q i)) := by
  by_cases hi : i = 0
  · subst i
    exact ((h.fit_primary ht ha).mp hw).2
  · exact ((h.fit_ord hi ht).mp hw).2

lemma low_width (ht : High (3*Jj) (K.sin (t-P.g.q i))) (ha : a < 5 + U P i)
    (hs : Low a (K.sin (t-P.g.q i))) : Low a (P.s.L t) :=
  fun ⟨b, hb, hw⟩ => hs ⟨min b (5+U P i), lt_min hb ha,
    h.recover ht (min_le_right ..) (hw.mono (min_le_left ..))⟩

lemma low_width_ord (hi : i ≠ 0) (ht : High (3*Jj) (K.sin (t-P.g.q i))) :
    Low (U P i) (P.s.L t) :=
  fun ⟨_, hb, hw⟩ => h.scale.low ⟨_, hb, ((h.fit_ord hi ht).mp hw).1⟩

end Cell

/-! ### Row reading -/

variable {r r' : Ray} {φ ψ : K}

/-- Momentum price margin over the low threshold (in (0, p]). -/
def gain (P : Plan) (r : Ray) : ℝ := -P.p - E P r

namespace Live
variable (h : Live P r)
include h

lemma gain_pos : 0 < gain P r := sub_pos.mpr h.hot

lemma gain_le : gain P r ≤ P.p := by
  unfold gain
  karith [h.rate]

omit h in
lemma gain_add : E P r + gain P r = -P.p := add_sub_cancel ..

lemma heading (ha : 0 < a)
    (d : Price a (head (row P r).r φ - head (row P r).r ψ)) :
    Price (E P r + a) ((row P r).F φ - (row P r).F ψ) ∧
    Price (E P r + a) ((row P r).G φ - (row P r).G ψ) := by
  obtain ⟨m, hm, e⟩ := head_change ha d
  obtain ⟨_, g⟩ := h.valid
  rw [← h.active.period_F g ψ hm, ← h.active.period_G g ψ hm]
  exact ⟨h.basic.lip_row_F h.shot h.span.price e _, h.basic.lip_G h.shot h.span.price e⟩

lemma heading_gain
    (d : Price (gain P r) (head (row P r).r φ - head (row P r).r ψ)) :
    Price (-P.p) ((row P r).F φ - (row P r).F ψ) ∧
    Price (-P.p) ((row P r).G φ - (row P r).G ψ) := by
  simpa only [gain_add] using h.heading h.gain_pos d

lemma primary (hi : r.i = 0) : (P.c r.i).Basic true := by
  have b := h.basic
  rwa [decide_eq_true hi] at b

lemma exact_tau (hi : r.i = 0) : ExactPrice 0 (row P r).τ :=
  (h.primary hi).T_exact (r := r.key) h.shot

end Live

omit [Loom] in
lemma high_close {x y z : K} (h : High a (K.sin (x-y))) (g : High a (K.sin (x-z))) :
    High a (K.sin (y-z)) :=
  let ⟨b, hb, h⟩ := h
  let ⟨c, hc, g⟩ := g
  ⟨min b c, lt_min hb hc, sin_chain (sin_rev (h.mono (min_le_left ..))) (g.mono (min_le_right ..))⟩

omit [Loom] in
lemma high_of_sin {x : K} (hx : High 0 x) (h : High a (K.sin x)) :
    High a x :=
  let u := ExactPrice.pi_const.red_div exactPrice_two
  have le : |x| ≤ K.pi/2 :=
    (hx.abs_lt u.low).le.trans (abs_of_pos (half_pos K.pi_pos)).le
  let ⟨_, hb, h⟩ := h
  ⟨_, hb, Price.of_sin le h⟩

/-! ### Bands -/

/-- Ray band at an observation time, in a viewing direction. -/
structure Band (P : Plan) (r : Ray) (t : K) (v : Vec) : Prop extends Live P r where
  synced : Price (U P r.i + gain P r) (K.sin (t-theta P r))
  belt : Price (gain P r) (lat (row P r).r v)

variable {t' : K} {v v' : Vec}

namespace Band
variable (h : Band P r t v)
include h

lemma high_sync : High (U P r.i) (K.sin (t-theta P r)) :=
  h.synced.high (lt_add_of_pos_right _ h.gain_pos)

lemma phase : Price (U P r.i) (K.sin (t-P.g.q r.i)) :=
  h.co_or_center h.high_sync.price

lemma localized : High (3*Jj) (K.sin (t-P.g.q r.i)) :=
  h.phase.high (by price [h.deep])

lemma phase_primary (hi : r.i = 0) : ExactPrice (U P r.i) (K.sin (t-P.g.q r.i)) := by
  refine ⟨h.phase, fun g => ?_⟩
  have d := high_of_sin (h.theta_close.high (by price [h.deep]))
    (high_close h.high_sync g)
  rw [theta, add_sub_cancel_left] at d
  exact ((h.scale.mul (h.exact_tau hi)).atPrice (add_zero _)).low d

lemma pinned : ExactPrice (U P r.i) (P.s.L t) := by
  refine ⟨h.width_le h.phase le_rfl, ?_⟩
  by_cases hi : r.i = 0
  · exact h.low_width h.localized (by karith) (h.phase_primary hi).low
  · exact h.low_width_ord hi h.localized

lemma radial (hi : P.g.u 0 ≠ 0) : K.sin (t-P.g.q 0) ≠ 0 := by
  intro e
  have hi := h.same (h.cell hi) h.localized.price (by rw [e]; exact .zero)
  exact (h.phase_primary hi).ne_zero (by rwa [hi])

lemma shift (ht : Price (U P r.i + P.p) (K.sin (t'-t))) : Band P r t' v :=
  ⟨h.toLive, sin_chain (ht.mono (by karith [h.gain_le])) h.synced, h.belt⟩

lemma tilt (d : Price P.p (v'-v)) : Band P r t v' := by
  refine ⟨h.toLive, h.synced, h.belt.also ?_⟩
  rw [lat, lat, ← dotProduct_sub]
  exact ((exact_axis _).price.kdot d).mono (by karith [h.gain_le])

lemma heading_best (hv : v ⬝ᵥ v = 1) :
    Price (gain P r) (v - head (row P r).r (best (row P r).r v)) :=
  price_best_sq h.gain_pos (by rw [hv, sub_self]; exact .zero) h.belt

lemma weaker (g : Live P r') (hi : r.i = r'.i)
    (le : E P r ≤ E P r') (eq : (row P r).τ = (row P r').τ) :
    Band P r' t v := by
  have a : gain P r' ≤ gain P r := by unfold gain; karith [le]
  have fr : (row P r).r = (row P r').r :=
    congrArg (fun i => (P.c i).frm) hi
  refine ⟨g, ?_, by rw [← fr]; exact h.belt.mono a⟩
  rw [theta, ← hi, ← eq]
  exact h.synced.mono (by karith [a])

lemma site (g : Band P r' t v') : r.i = r'.i :=
  h.same g.toCell h.localized.price g.localized.price

lemma res_tau (g : Band P r' t v') : res (row P r).τ = res (row P r').τ := by
  have hi := h.site g
  have gs := g.high_sync
  have gc := g.theta_close
  rw [← hi] at gs gc
  have d := high_of_sin ((h.theta_close.sub_trans gc.sub_symm).high (by price [h.deep]))
    (high_close h.high_sync gs)
  rw [theta, theta, ← hi, add_sub_add_left_eq_sub, ← mul_sub] at d
  apply (RF.res_eq_res h.tau g.tau).mpr
  simpa only [sub_self, mul_div_cancel_left₀ _ h.present] using d.div h.scale.low

omit h
variable {l m : Canopy.Key}

lemma coherent (h : Band P (tag i l) t v) (g : Band P (tag i m) t v') :
    (P.c i).Coherent l m :=
  h.canopy.coherent h.eligible' g.eligible' (h.res_tau g)

/-- Bands of the same charge give the same row data. -/
lemma unique (h : Band P r t v) (g : Band P r' t v')
    (e : charge r = charge r') : row P r = row P r' := by
  have aux {j : Site} {l m : Canopy.Key}
      (h : Band P (tag j l) t v) (g : Band P (tag j m) t v')
      (e : Phase.single j l.w = Phase.single j m.w) :
      row P (tag j l) = row P (tag j m) := by
    have w : l.w = m.w := by
      rw [← Phase.single_same j l.w, e, Phase.single_same]
    have d := h.coherent g
    have et := d.slope h.basic h.shot g.shot
    have ef : (row P (tag j l)).F = (row P (tag j m)).F := by
      funext φ
      change ((P.c j).row l.ext l.w).F φ = ((P.c j).row m.ext m.w).F φ
      rw [(P.c j).row_energy l, (P.c j).row_energy m, d.factor_eq, w]
    have eg : (row P (tag j l)).G = (row P (tag j m)).G := congrArg (P.c j).G w
    have full := congr (congr (congrArg (Pack.RayRow.mk (P.c j).frm) et) ef) eg
    exact full
  rcases r with ⟨i', w, b⟩
  rcases r' with ⟨j', w', b'⟩
  have eq : i' = j' := h.site g
  subst j'
  exact aux (l := ⟨w, b⟩) (m := ⟨w', b'⟩) h g e

end Band

/-! ### Band slices and their addition -/

/-- (label charge, longitudinal frequency, angular momentum). -/
abbrev Tone := Phase × K × Vec

def az (P : Plan) (r : Ray) (v : Vec) : K := best (row P r).r v

/-- Canonical data associated to a band. -/
def tone (P : Plan) (r : Ray) (v : Vec) : Tone :=
  (charge r, (row P r).F (az P r v) / P.g.u r.i,
    (row P r).G (az P r v) • axis (row P r).r)

/-- A possible band reading, allowing a site filter. -/
def Slice (P : Plan) (f : Site → Prop) (t : K) (v : Vec) (w : Tone) : Prop :=
  w = 0 ∨ ∃ r, Band P r t v ∧ f r.i ∧ w = tone P r v

lemma Live.pitch (h : Live P r) (v : Vec) :
    ExactPrice (E P r - U P r.i) (tone P r v).2.1 :=
  (h.F _).div h.scale

lemma Live.spin_tone (h : Live P r) (v : Vec) :
    ExactPrice (E P r) (tone P r v).2.2 :=
  ((h.G _).smul (exact_axis _)).atPrice (add_zero _)

/-- Linear formula, with a fixed extension factor. -/
def score (P : Plan) (i : Site) (v : Vec) (b : K) (w : Word) : Tone :=
  let φ := best (P.c i).frm v
  (Phase.single i w, (P.c i).F w φ * b / P.g.u i, (P.c i).G w φ • axis (P.c i).frm)

lemma score_zero (P : Plan) (i : Site) (v : Vec) (b : K) :
    score P i v b 0 = 0 := by
  simp only [score, Phase.single_zero, Canopy.F_zero, Canopy.G_zero, zero_mul, zero_div, zero_smul]
  rfl

lemma score_add (P : Plan) (i : Site) (v : Vec) (b : K) (x y : Word) :
    score P i v b (x+y) = score P i v b x + score P i v b y := by
  simp only [score, Phase.single_add, Canopy.F_add, Canopy.G_add, add_mul, add_div, add_smul]
  rfl

lemma tone_tag (P : Plan) (i : Site) (l : Canopy.Key) (v : Vec) :
    tone P (tag i l) v = score P i v ((P.c i).factor l) l.w := by
  rw [score, ← (P.c i).row_energy l]
  rfl

variable {f : Site → Prop}

namespace Band
variable {l m : Canopy.Key}

/-- Two bands at one site combine. -/
lemma add_tag (h : Band P (tag i l) t v) (g : Band P (tag i m) t v) (hi : f i)
    (le : E P (tag i l) ≤ E P (tag i m)) :
    Slice P f t v (tone P (tag i l) v + tone P (tag i m) v) := by
  have d := h.coherent g
  have sumtone : tone P (tag i l) v + tone P (tag i m) v =
      score P i v ((P.c i).factor l) (l.w + m.w) := by
    rw [score_add, tone_tag, tone_tag, d.factor_eq]
  by_cases n : l.w + m.w = 0
  · rw [sumtone, n, score_zero]
    exact .inl rfl
  let k : Fin 2 → Canopy.Key := ![l, m]
  have w : ∑ j, (k j).w = l.w + m.w := by rw [Fin.sum_univ_two]; rfl
  have ok : (P.c i).Eligible (P.useExt i) l := h.eligible
  have shots : ∀ j ∈ Finset.univ, (P.c i).Shot (k j).w := by
    intro j _
    fin_cases j
    · exact h.shot
    · exact g.shot
  have coherent : ∀ j ∈ Finset.univ, (P.c i).Coherent l (k j) := by
    intro j _
    fin_cases j
    · exact h.coherent h
    · exact d
  obtain ⟨m', wm', ok', d'⟩ := h.basic.coherent_net ok shots coherent (w.symm ▸ n)
  change (P.c i).Coherent l m' at d'
  have sum : tone P (tag i l) v + tone P (tag i m) v = tone P (tag i m') v := by
    rw [sumtone, tone_tag, wm', w, d'.factor_eq]
  have a := h.live_tag ok'
  have p : Price (E P (tag i l)) (tone P (tag i m') v).2.2 := by
    rw [← sum]
    exact (h.spin_tone v).price.add ((g.spin_tone v).price.mono le)
  have b := h.weaker a rfl (p.le (a.spin_tone v).low) (d'.slope h.basic h.shot a.shot)
  exact .inr ⟨_, b, hi, sum⟩

lemma add_of_le (h : Band P r t v) (g : Band P r' t v) (hi : f r.i)
    (le : E P r ≤ E P r') :
    Slice P f t v (tone P r v + tone P r' v) := by
  rcases r with ⟨i, w, b⟩
  rcases r' with ⟨i', w', b'⟩
  have eq : i = i' := h.site g
  subst i'
  exact add_tag (l := ⟨w, b⟩) (m := ⟨w', b'⟩) h g hi le

end Band

namespace Slice
variable {w w' : Tone}

lemma zero : Slice P f t v 0 := .inl rfl

lemma add (h : Slice P f t v w) (g : Slice P f t v w') : Slice P f t v (w+w') := by
  by_cases hw : w = 0
  · rwa [hw, zero_add]
  by_cases hw' : w' = 0
  · rwa [hw', add_zero]
  rcases h with n | ⟨r, h, fr, rfl⟩
  · exact (hw n).elim
  rcases g with n | ⟨r', g, fr', rfl⟩
  · exact (hw' n).elim
  rcases le_total (E P r) (E P r') with le | le
  · exact h.add_of_le g fr le
  · rw [add_comm]
    exact g.add_of_le h fr' le

lemma zero_of_charge (h : Slice P f t v w) (n : w.1 = 0) : w = 0 := by
  rcases h with z | ⟨_, h, _, rfl⟩
  · exact z
  · exact (h.active.charge_ne_zero n).elim

lemma spin (h : Slice P f t v w) : Price (-2*P.p) w.2.2 := by
  rcases h with rfl | ⟨_, h, _, rfl⟩
  · exact Price.zero
  · exact (h.spin_tone v).price.mono h.rate

lemma radial (h : Slice P f t v w) (hi : P.g.u 0 ≠ 0) (e : K.sin (t-P.g.q 0) = 0) :
    w = 0 := by
  rcases h with z | ⟨_, h, _, rfl⟩
  · exact z
  · exact (h.radial hi e).elim

lemma zero_of_low (h : Slice P f t v w) (hz : Price (-P.p) (P.s.L t * w.2.1)) :
    w = 0 := by
  rcases h with z | ⟨_, h, _, rfl⟩
  · exact z
  · exact ((h.pinned.mul (h.pitch v)).low (hz.high (by karith [h.hot]))).elim

end Slice

/-! ### Far covectors and bands -/

def Far (P : Plan) (x : KESU) (i : Site) : Prop := S x + 2*P.p ≤ U P i

/-- Null with the right scales of dominant component and angular momentum. -/
structure Vessel (P : Plan) (x : KESU) (r : Ray) (ξ : Cov) (σ : Dir) : Prop
    extends Live P r where
  s_ne : s x ≠ 0
  far : Far P x r.i
  null : Null x ξ
  dom : ExactPrice (E P r - U P r.i) (w x σ ξ)
  spin : Price (E P r) (J x ξ)

variable {x : KESU} {σ : Dir} {ξ : Cov}

lemma Through.vessel (h : Through P x r ξ) (far : Far P x r.i) (hd : Dominates x ξ σ) :
    Vessel P x r ξ σ :=
  ⟨h.toLive, h.s_ne, far, h.null, h.w_dom hd, h.spin.price⟩

omit [Loom] in
lemma exact_four : ExactPrice 0 (4 : K) := by
  rw [show (4 : K) = 2*2 by karith]
  exact exactPrice_two.red_mul exactPrice_two

omit [Loom] in
lemma price_sign {c : K} (h : Price a (c^2-1)) :
    Price a (c-1) ∨ Price a (c+1) := by
  rw [show c^2-1 = (c-1)*(c+1) by karith] at h
  rcases le_total 0 c with hc|hc
  · left
    apply h.of_abs_le
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) ((le_add_of_nonneg_left hc).trans (le_abs_self _))
  · right
    apply h.of_abs_le
    rw [abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) ((show 1 ≤ -(c-1) by karith [hc]).trans (neg_le_abs _))

namespace Vessel
variable (h : Vessel P x r ξ σ)
include h

lemma radius : ExactPrice (S x) (s x) := exact_ord h.s_ne
lemma gap : S x + 2*P.p ≤ U P r.i := h.far

lemma minor : Price (-P.p - S x) (w x (-σ) ξ) := by
  have q := h.spin.kdot h.spin
  rw [h.null.cone σ, sq] at q
  exact pricedK ((exact_four.mul (h.radius.mul h.radius)).mul h.dom) q
    (by karith [h.gap, h.rate, h.pos])

lemma diff : Price (-P.p - U P r.i) (ξ.1 - w x σ ξ) := by
  rw [← w_pair x σ ξ, add_sub_cancel_left]
  exact h.minor.mono (by karith [h.gap, h.pos])

lemma energy : ExactPrice (E P r - U P r.i) ξ.1 :=
  h.dom.also (h.diff.high (by karith [h.hot]))

lemma sync_iff :
    Price (-P.p) (D x (theta P r) ξ) ↔
      Price (U P r.i + gain P r) (K.sin (co x σ - theta P r)) := by
  have e : Price (-P.p) (D x (theta P r) ξ - ξ.1 * K.sin (co x σ-theta P r)) := by
    rw [h.null.tan.D_dom _ σ, mul_comm ξ.1, add_sub_cancel_left]
    exact (((((Price.ofNat 2).mul σ.price_val).mul (.cos _)).mul h.radius.price).mul
      h.minor).mono (by karith)
  rw [show U P r.i + gain P r = -P.p - (E P r - U P r.i) by unfold gain; karith,
    ← price_mul_iff h.energy]
  exact ⟨fun g => g.also e.sub_symm, fun g => g.also e⟩

lemma H_main {d : K} (θ : K) (pd : Price 0 d)
    (hd : Price (gain P r) (σ.val*K.cos (co x σ - θ)-d)) :
    Price (-P.p)
      (P.g.u r.i • H x θ ξ - (P.g.u r.i*ξ.1) • (d • n x)) := by
  have m : Price (-P.p - U P r.i)
      (σ.val * (K.cos (co x σ-θ)*w x σ ξ - K.cos (co x (-σ)-θ)*w x (-σ) ξ) - ξ.1*d) := by
    rw [mul_sub, sub_right_comm, mul_comm ξ.1, ← mul_assoc]
    refine Price.sub (Price.sub_trans (b := d*w x σ ξ) ?_ ?_) ?_
    · rw [← sub_mul]
      exact (hd.mul h.dom.price).mono (by unfold gain; karith)
    · rw [← mul_sub]
      exact (pd.mul h.diff.sub_symm).mono (zero_add _).ge
    · exact (σ.price_val.mul ((Price.cos _).mul h.minor)).mono (by karith [h.gap, h.pos])
  rw [h.null.tan.H_pair h.s_ne θ σ, ← smul_smul (P.g.u r.i), ← smul_sub,
    smul_smul ξ.1, add_sub_right_comm, ← sub_smul, price_smul_iff h.scale]
  refine ((m.smul (price_n x)).mono (add_zero _).ge).add ?_
  exact (((Price.cos _).div h.radius.low).smul (h.spin.kcross3 (price_n x))).mono
    (by karith [h.gap, h.pos, h.rate])

lemma H_pm (sync : Price (-P.p) (D x (theta P r) ξ)) :
    Price (-P.p)
      (P.g.u r.i • H x (theta P r) ξ - (P.g.u r.i*ξ.1) • n x) ∨
    Price (-P.p)
      (P.g.u r.i • H x (theta P r) ξ - (P.g.u r.i*ξ.1) • (-n x)) := by
  let t := co x σ - theta P r
  have e : Price (gain P r) ((σ.val * K.cos t)^2-1) := by
    rw [mul_pow, σ.val_sq, one_mul, ← K.sin_sq_add_cos_sq t,
      show K.cos t ^ 2 - (K.sin t ^ 2 + K.cos t ^ 2) = -(K.sin t ^ 2) by karith,
      sq]
    exact (((h.sync_iff.mp sync).mul (Price.sin t)).mono (by price [h.deep])).neg
  rcases price_sign e with plus | minus
  · exact .inl (by simpa only [one_smul] using h.H_main _ Price.one plus)
  · right
    rw [← sub_neg_eq_add] at minus
    simpa only [neg_one_smul] using h.H_main _ Price.one.neg minus

end Vessel

/-- Points in the given heading, to the tolerance of a ray-band. -/
def Faces (P : Plan) (x : KESU) (r : Ray) (ξ : Cov) (v : Vec) : Prop :=
  ∃ φ,
    Price (-P.p) (P.g.u r.i * ξ.1 - (row P r).F φ) ∧
    Price (-P.p) (J x ξ - (row P r).G φ • axis (row P r).r) ∧
    Price (gain P r) (v - head (row P r).r φ)

lemma Faces.neg (h : Faces P x r ξ v) (g : Live P r) : Faces P x r ξ (-v) := by
  obtain ⟨φ, e, j, d⟩ := h
  obtain ⟨_, p⟩ := g.valid
  refine ⟨φ+K.pi, ?_⟩
  rw [g.active.add_pi_F p, g.active.add_pi_G p, head_add_pi, neg_sub_neg]
  exact ⟨e, j, d.sub_symm⟩

lemma Live.aim_iff (h : Live P r) (pv : Price 0 v)
    (d : Price (-P.p) (P.g.u r.i • H x (theta P r) ξ - (P.g.u r.i*ξ.1) • v)) :
    (∃ φ, Aim P x r ξ φ) ↔ Faces P x r ξ v := by
  unfold Faces
  refine exists_congr fun φ => ?_
  suffices hiff : Price (-P.p) (P.g.u r.i * ξ.1 - (row P r).F φ) →
      (Price (-P.p) (P.g.u r.i • H x (theta P r) ξ - (row P r).F φ • head (row P r).r φ)
      ↔ Price (gain P r) (v - head (row P r).r φ)) by
    exact ⟨fun ⟨e, j, b⟩ => ⟨e, j, (hiff e).mp b⟩,
      fun ⟨e, j, b⟩ => ⟨e, j, (hiff e).mpr b⟩⟩
  intro e
  have u := d.sub_trans (by rw [← sub_smul]; exact (e.smul pv).mono (add_zero _).ge)
    (c := (row P r).F φ • v)
  rw [gain, ← price_smul_iff (h.F φ), smul_sub]
  exact ⟨u.sub_symm.sub_trans, u.sub_trans⟩

lemma Vessel.aim_faces (h : Vessel P x r ξ σ) (sync : Price (-P.p) (D x (theta P r) ξ)) :
    (∃ φ, Aim P x r ξ φ) ↔ Faces P x r ξ (n x) := by
  rcases h.H_pm sync with d|d
  · exact h.aim_iff (price_n x) d
  rw [h.aim_iff (price_n x).neg d]
  exact ⟨fun g => by simpa only [neg_neg] using g.neg h.toLive, fun g => g.neg h.toLive⟩

/-- Fits to a band in the indicated direction, using energy (not w). -/
def Plays (P : Plan) (x : KESU) (r : Ray) (ξ : Cov) (σ : Dir) : Prop :=
  Band P r (co x σ) (n x) ∧
  Price (-P.p - U P r.i) (ξ.1 - (tone P r (n x)).2.1) ∧
  Price (-P.p) (J x ξ - (tone P r (n x)).2.2)

lemma Live.pitch_iff (h : Live P r) :
    Price (-P.p - U P r.i) (ξ.1 - (tone P r v).2.1) ↔
    Price (-P.p) (P.g.u r.i * ξ.1 - (row P r).F (az P r v)) := by
  rw [← price_mul_iff h.scale, mul_sub, tone]
  simp only [mul_div_cancel₀ _ h.present]

lemma Vessel.atom_iff (h : Vessel P x r ξ σ) : Atom P x r ξ ↔ Plays P x r ξ σ := by
  constructor
  · intro a
    obtain ⟨φ, e, j, d⟩ := (h.aim_faces a.sync).mp a.aim
    have b : Band P r (co x σ) (n x) :=
      ⟨h.toLive, h.sync_iff.mp a.sync, price_lat d⟩
    obtain ⟨f, g⟩ := h.heading_gain (d.sub_symm.sub_trans (b.heading_best (dot_n h.s_ne)))
    refine ⟨b, h.pitch_iff.mpr (e.sub_trans f), j.sub_trans ?_⟩
    change Price _ (_ - (row P r).G _ • axis _)
    rw [← sub_smul]
    exact (g.smul (exact_axis _).price).mono (add_zero _).ge
  · rintro ⟨b, e, j⟩
    have d := h.sync_iff.mpr b.synced
    exact ⟨h.active, h.null, d, (h.aim_faces d).mpr
      ⟨_, h.pitch_iff.mp e, j, b.heading_best (dot_n h.s_ne)⟩⟩

lemma Through.plays (h : Through P x r ξ) (far : Far P x r.i) (hd : Dominates x ξ σ) :
    Plays P x r ξ σ :=
  (h.vessel far hd).atom_iff.mp h.atom

lemma Band.vessel_w (b : Band P r (co x σ) (n x)) (sx : s x ≠ 0)
    (far : Far P x r.i) (hn : Null x ξ)
    (dw : Price (-P.p - U P r.i) (w x σ ξ - (tone P r (n x)).2.1))
    (dj : Price (-P.p) (J x ξ - (tone P r (n x)).2.2)) :
    Vessel P x r ξ σ :=
  ⟨b.toLive, sx, far, hn, (b.pitch _).also (dw.high (by karith [b.hot])),
    (b.spin_tone _).price.also (dj.mono b.hot.le)⟩

lemma Band.atom_w (b : Band P r (co x σ) (n x)) (sx : s x ≠ 0)
    (far : Far P x r.i) (hn : Null x ξ)
    (dw : Price (-P.p - U P r.i) (w x σ ξ - (tone P r (n x)).2.1))
    (dj : Price (-P.p) (J x ξ - (tone P r (n x)).2.2)) :
    Atom P x r ξ :=
  let g := b.vessel_w sx far hn dw dj
  g.atom_iff.mpr ⟨b, g.diff.sub_trans dw, dj⟩

lemma Plays.atom (h : Plays P x r ξ σ) (sx : s x ≠ 0)
    (far : Far P x r.i) (hn : Null x ξ) (hd : Dominates x ξ σ) :
    Atom P x r ξ :=
  have g : Vessel P x r ξ σ :=
    ⟨h.1.toLive, sx, far, hn,
      exact_dom hn hd ((h.1.pitch _).also (h.2.1.high (by karith [h.1.hot]))),
      (h.1.spin_tone _).price.also (h.2.2.mono h.1.hot.le)⟩
  g.atom_iff.mpr h

lemma Band.exists_play (b : Band P r (co x σ) (n x)) (sx : s x ≠ 0)
    (far : Far P x r.i) : ∃ ξ, Atom P x r ξ ∧ Plays P x r ξ σ := by
  let j := (tone P r (n x)).2.2
  have h : Price (-P.p) (n x ⬝ᵥ j) := by
    rw [dotProduct_comm]
    change Price _ ((_ • _) ⬝ᵥ _)
    rw [smul_dotProduct, smul_eq_mul]
    exact ((b.G _).price.mul b.belt).mono Live.gain_add.ge
  have e : n x ⬝ᵥ (j - (n x ⬝ᵥ j) • n x) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, dot_n sx, smul_eq_mul, mul_one, sub_self]
  obtain ⟨ξ, hn, hw, hj⟩ := exists_null sx σ (b.pitch (n x)).ne_zero e
  have dj : Price (-P.p) (J x ξ - j) := by
    rw [hj, sub_sub_cancel_left]
    exact ((h.smul (price_n x)).mono (add_zero _).ge).neg
  have g := b.vessel_w sx far hn (by rw [hw, sub_self]; exact .zero) dj
  have p : Plays P x r ξ σ := ⟨b, hw ▸ g.diff, dj⟩
  exact ⟨ξ, g.atom_iff.mpr p, p⟩

/-! ### Rim characterization -/

/-- Away from all sites that hit it. -/
def Away (P : Plan) (x : KESU) : Prop := ∀ i, Hit P x i → Far P x i

lemma Cell.far_of_unit (h : Cell P i) (sx : ExactPrice 0 (s x)) : Far P x i := by
  have e : S x = 0 := (exact_ord sx.ne_zero).uniq sx
  rw [Far, e]
  price [h.deep, h.tier.2]

lemma Cell.far_rim (h : Cell P i) (hr : Rim P.s.L P.p x) : Far P x i :=
  h.far_of_unit (hr.exact_s h.width h.pos)

lemma Ready.away_rim (h : Ready P) (hr : Rim P.s.L P.p x) : Away P x := by
  rintro _ ⟨_, _, a, rfl⟩
  exact (h.through a).far_rim hr

lemma Band.from_mid (b : Band P r (mid x) v) (hr : Rim P.s.L P.p x) (σ : Dir) :
    Band P r (co x σ) v :=
  b.shift (by rw [sin_co_sub_mid, add_comm]; exact hr.price_z b.pinned)

lemma Band.to_mid (b : Band P r (co x σ) v) (hr : Rim P.s.L P.p x) :
    Band P r (mid x) v := by
  apply b.shift
  apply sin_rev
  rw [sin_co_sub_mid, add_comm]
  exact b.pinned.div_price_iff.mp ((rim_iff_co b.width b.pos σ).mp hr)

lemma Through.band_mid (h : Through P x r ξ) (hr : Rim P.s.L P.p x) :
    Band P r (mid x) (n x) :=
  let ⟨_, hd⟩ := exists_dominates x ξ
  (h.plays (h.far_rim hr) hd).1.to_mid hr

lemma Through.width_rim {Q : Plan} (h : Through P x r ξ) (g : Through Q x r' ξ)
    (hr : Rim P.s.L P.p x) :
    ExactPrice 0 (Q.s.L (mid x) / P.s.L (mid x)) := by
  obtain ⟨σ, hd⟩ := exists_dominates x ξ
  have spin := h.spin.uniq g.spin
  have energy := h.energy.uniq g.energy
  have u : U P r.i = U Q r'.i := by karith [spin, energy]
  have hc := (g.plays (g.far_of_unit (hr.exact_s h.width h.pos)) hd).1.pinned
  rw [← u] at hc
  have hm := (h.band_mid hr).pinned
  apply hm.div_exact_zero_iff.mpr
  apply g.width.exact_of_sin hc
  exact (sin_rev (by rw [sin_co_sub_mid]; exact hr.price_z hm)).high (lt_add_of_pos_left _ h.pos)

lemma Ready.radial_not_rim (h : Ready P) (hi : Hit P x i) (hz : P.g.u 0 ≠ 0)
    (e : K.sin (co x σ - P.g.q 0) = 0) :
    ¬ Rim P.s.L P.p x :=
  let ⟨_, _, a, _⟩ := hi
  fun hr => (((h.through a).band_mid hr).from_mid hr σ).radial hz e

/-- Tangential measurement built from a tone. -/
def rimView (P : Plan) (x : KESU) (w : Tone) : View :=
  ((P.s.L (mid x) * w.2.1, 0), 0, w.2.2)

lemma rimView_zero (P : Plan) (x : KESU) : rimView P x 0 = 0 :=
  Prod.ext (Prod.ext (mul_zero _) rfl) rfl

lemma rimView_add (P : Plan) (x : KESU) (w w' : Tone) :
    rimView P x (w+w') = rimView P x w + rimView P x w' :=
  Prod.ext (Prod.ext (mul_add ..) (add_zero _).symm) (Prod.ext (add_zero _).symm rfl)

lemma Band.price_rimView (b : Band P r (mid x) (n x)) (hr : Rim P.s.L P.p x) (σ : Dir) :
    Price (-P.p)
      (view P.s.L P.p x ξ - rimView P x (tone P r (n x))) ↔ Plays P x r ξ σ := by
  rw [view_rim b.width b.pos hr, Plays, and_iff_right (b.from_mid hr σ),
    ← price_mul_iff b.pinned, mul_sub]
  exact ⟨fun d => ⟨d.1.1, d.2.2⟩,
    fun d => ⟨⟨d.1, Price.zero.sub .zero⟩, Price.zero.sub .zero, d.2⟩⟩

lemma Band.allow_rimView (b : Band P r (mid x) (n x)) (hr : Rim P.s.L P.p x) :
    Allow P x (charge r) (rimView P x (tone P r (n x))) :=
  let ⟨_, a, p⟩ := (b.from_mid hr .plus).exists_play (hr.exact_s b.width b.pos).ne_zero (b.far_rim hr)
  a.allow.offset ((b.price_rimView hr _).mpr p).sub_symm

variable {ν : Phase} {z : View}

lemma Ready.slice_rim (h : Ready P) (hr : Rim P.s.L P.p x) (hz : Allow P x ν z) :
    ∃ w, Slice P (Far P x) (mid x) (n x) w ∧ ν = w.1 ∧ Price (-P.p) (z-rimView P x w) := by
  refine Allow.inductionOn (motive := fun ν z =>
    ∃ w, Slice P (Far P x) (mid x) (n x) w ∧ ν = w.1 ∧ Price (-P.p) (z-rimView P x w))
    hz ?_ ?_ ?_
  · intro _ d
    exact ⟨0, .zero, rfl, by rwa [rimView_zero, sub_zero]⟩
  · intro _ ξ a
    obtain ⟨σ, hd⟩ := exists_dominates x ξ
    have l := h.through a
    have b := l.band_mid hr
    exact ⟨_, .inr ⟨_, b, l.far_rim hr, rfl⟩, rfl,
      (b.price_rimView hr σ).mpr (l.plays (l.far_rim hr) hd)⟩
  · intro _ _ _ _ ia ib
    obtain ⟨_, b, rfl, d⟩ := ia
    obtain ⟨_, b', rfl, d'⟩ := ib
    refine ⟨_, b.add b', rfl, ?_⟩
    rw [rimView_add, add_sub_add_comm]
    exact d.add d'

lemma Ready.rim_zero (h : Ready P) (hr : Rim P.s.L P.p x) (hz : Allow P x 0 z) :
    Price (-P.p) z := by
  obtain ⟨_, b, e, d⟩ := h.slice_rim hr hz
  rwa [b.zero_of_charge e.symm, rimView_zero, sub_zero] at d

/-- Rim characterization at a nonzero charge. -/
lemma Ready.allow_rim (h : Ready P) (hr : Rim P.s.L P.p x) (hn : ν ≠ 0) :
    Allow P x ν z ↔ ∃ r, Band P r (mid x) (n x) ∧ ν = charge r ∧
      Price (-P.p) (z - rimView P x (tone P r (n x))) := by
  constructor
  · intro hz
    obtain ⟨_, b, rfl, d⟩ := h.slice_rim hr hz
    rcases b with rfl | ⟨_, b, _, rfl⟩
    · exact (hn rfl).elim
    · exact ⟨_, b, rfl, d⟩
  · rintro ⟨_, b, rfl, d⟩
    exact (b.allow_rimView hr).offset d

/-- Desired collapse property at a point and label, with a null covector. -/
def Collapse (P : Plan) (x : KESU) (ν : Phase) (ξ : Cov) : Prop :=
  (ν = 0 ∧ Price (-P.p) (view P.s.L P.p x ξ)) ∨
  (∃ r, Atom P x r ξ ∧ charge r = ν)

lemma Ready.collapse_rim (h : Ready P) (hr : Rim P.s.L P.p x)
    (hn : Null x ξ) (hz : Allow P x ν (view P.s.L P.p x ξ)) :
    Collapse P x ν ξ := by
  by_cases n : ν = 0
  · exact .inl ⟨n, h.rim_zero hr (n ▸ hz)⟩
  obtain ⟨_, b, rfl, d⟩ := (h.allow_rim hr n).mp hz
  obtain ⟨σ, hd⟩ := exists_dominates x ξ
  have p := (b.price_rimView hr σ).mp d
  exact .inr ⟨_, p.atom (hr.exact_s h.width h.pos).ne_zero (b.far_rim hr) hn hd, rfl⟩

/-! ### Two directions, away from poles -/

/-- Approximate reading by tones in directions σ and −σ. -/
structure Duo (P : Plan) (x : KESU) (ν : Phase) (z : View) (σ : Dir)
    (b c : Tone) : Prop where
  left : Slice P (Far P x) (co x σ) (n x) b
  right : Slice P (Far P x) (co x (-σ)) (n x) c
  eq : ν = b.1 + c.1
  other : Price (-P.p) z.1
  spin : Price (-P.p) (z.2.2 - (b.2.2 + c.2.2))
  left_pitch : Price (-P.p) (z.2.1 σ - P.s.L (co x σ) * b.2.1)
  right_pitch : Price (-P.p) (z.2.1 (-σ) - P.s.L (co x (-σ)) * c.2.1)

variable {b c : Tone}

lemma Duo.symm (d : Duo P x ν z σ b c) : Duo P x ν z (-σ) c b :=
  ⟨d.right, by rw [Dir.neg_neg]; exact d.left, d.eq.trans (add_comm ..), d.other,
    by rw [add_comm]; exact d.spin, d.right_pitch, by rw [Dir.neg_neg]; exact d.left_pitch⟩

lemma duo_zero : Duo P x ν z σ 0 0 ↔ ν = 0 ∧ Price (-P.p) z := by
  constructor
  · intro d
    have l := d.left_pitch
    have r := d.right_pitch
    have j := d.spin
    simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero] at l r j
    exact ⟨d.eq.trans (add_zero _), d.other,
      fun τ => by rcases τ.eq_or_eq_neg σ with rfl|rfl; exact l; exact r, j⟩
  · rintro ⟨rfl, h⟩
    refine ⟨.zero, .zero, (add_zero _).symm, h.1, ?_, ?_, ?_⟩ <;>
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero, sub_zero]
    · exact h.2.2
    · exact h.2.1 σ
    · exact h.2.1 (-σ)

lemma Duo.add {ν' : Phase} {z' : View} {b' c' : Tone}
    (d : Duo P x ν z σ b c) (d' : Duo P x ν' z' σ b' c') :
    Duo P x (ν+ν') (z+z') σ (b+b') (c+c') := by
  refine ⟨d.left.add d'.left, d.right.add d'.right, ?_, d.other.add d'.other, ?_, ?_, ?_⟩
  · rw [d.eq, d'.eq, add_add_add_comm]; rfl
  · simp only [Prod.snd_add]
    rw [add_add_add_comm b.2.2, add_sub_add_comm]
    exact d.spin.add d'.spin
  · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [mul_add, add_sub_add_comm]
    exact d.left_pitch.add d'.left_pitch
  · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
    rw [mul_add, add_sub_add_comm]
    exact d.right_pitch.add d'.right_pitch

lemma Through.duo (h : Through P x r ξ) (away : Away P x) (hr : ¬ Rim P.s.L P.p x)
    (hd : Dominates x ξ σ) :
    Duo P x (charge r) (view P.s.L P.p x ξ) σ (tone P r (n x)) 0 := by
  have far := away _ h.atom.hit
  have g := h.vessel far hd
  obtain ⟨b, e, j⟩ := h.plays far hd
  rw [view_polar h.not_core hr]
  refine ⟨.inr ⟨_, b, far, rfl⟩, .zero, (add_zero _).symm, .zero, ?_, ?_, ?_⟩
  · simpa only [Prod.snd_zero, add_zero] using j
  · change Price _ (_ * w x σ ξ - _)
    rw [← mul_sub, price_mul_iff b.pinned]
    exact g.diff.sub_symm.sub_trans e
  · simp only [Prod.snd_zero, Prod.fst_zero, mul_zero, sub_zero]
    exact ((h.co_width _).mul g.minor).mono (by karith)

lemma Ready.duo (h : Ready P) (away : Away P x) (hr : ¬ Rim P.s.L P.p x)
    (hz : Allow P x ν z) (σ : Dir) :
    ∃ b c, Duo P x ν z σ b c := by
  refine Allow.inductionOn (motive := fun ν z => ∃ b c, Duo P x ν z σ b c) hz
    (fun _ d => ⟨_, _, duo_zero.mpr ⟨rfl, d⟩⟩) (fun _ ξ a => ?_) ?_
  · obtain ⟨τ, hd⟩ := exists_dominates x ξ
    have d := (h.through a).duo away hr hd
    rcases σ.eq_or_eq_neg τ with rfl|rfl
    · exact ⟨_, _, d⟩
    · exact ⟨_, _, d.symm⟩
  · rintro _ _ _ _ ⟨_, _, d⟩ ⟨_, _, d'⟩
    exact ⟨_, _, d.add d'⟩

/-- A null fitting the two-tone sum forces its minor tone absent. -/
lemma Duo.no_minor (h : Ready P) (hc : ¬ Core P.s.L x) (hr : ¬ Rim P.s.L P.p x)
    (hn : Null x ξ) (hd : Dominates x ξ σ)
    (d : Duo P x ν (view P.s.L P.p x ξ) σ b c) : c = 0 := by
  rw [view_polar hc hr] at d
  have hj : Price (-2*P.p) (J x ξ) :=
    (d.left.spin.add d.right.spin).also (d.spin.mono (by karith [h.pos]))
  rcases d.right with z | ⟨r, g, far, rfl⟩
  · exact z
  apply d.right.zero_of_low
  refine Price.also ?_ d.right_pitch.sub_symm
  have sx : ExactPrice (S x) (s x) := exact_ord (s_ne hc)
  have hw := (price_mul_iff sx).mp (hn.price_minor hd hj)
  unfold Far at far
  exact (g.pinned.price.mul hw).mono (by karith [h.pos, far])

theorem Ready.collapse_away (h : Ready P) (away : Away P x) (hn : Null x ξ)
    (hz : Allow P x ν (view P.s.L P.p x ξ)) : Collapse P x ν ξ := by
  by_cases hr : Rim P.s.L P.p x
  · exact h.collapse_rim hr hn hz
  by_cases hc : Core P.s.L x
  · refine .inl ((Allow.iff_of_no_hit ?_).mp hz)
    rintro _ ⟨_, _, a, _⟩
    exact (h.through a).not_core hc
  obtain ⟨σ, hd⟩ := exists_dominates x ξ
  obtain ⟨b, c, d⟩ := h.duo away hr hz σ
  rw [Duo.no_minor h hc hr hn hd d] at d
  rcases d.left with rfl | ⟨r, g, far, rfl⟩
  · exact .inl (duo_zero.mp d)
  rw [view_polar hc hr] at d
  refine .inr ⟨r, g.atom_w (s_ne hc) far hn ?_ ?_, (d.eq.trans (add_zero _)).symm⟩
  · rw [← price_mul_iff g.pinned, mul_sub]
    exact d.left_pitch
  · simpa only [Prod.snd_zero, add_zero] using d.spin

/-- Desired test along a radial chord through the primary site. -/
def Chord (P : Plan) (σ : Dir) (ν : Phase) (z : View) : Prop :=
  (ν = 0 ∧ Price (-P.p) z) ∨ (ν ≠ 0 ∧ ¬ Price (-P.p) (z.2.1 (-σ)))

lemma Chord.offset {z' : View} (h : Chord P σ ν z)
    (d : Price (-P.p) (z'-z)) : Chord P σ ν z' := by
  rcases h with ⟨e, g⟩|⟨n, h⟩
  · exact .inl ⟨e, g.also d⟩
  · exact .inr ⟨n, fun g => h (g.also (d.sub_symm.2.1 (-σ)))⟩

theorem Ready.chord_away (h : Ready P) (away : Away P x) (hz : Allow P x ν z)
    (hi : P.g.u 0 ≠ 0) (e : K.sin (co x σ - P.g.q 0) = 0) :
    Chord P σ ν z := by
  by_cases hr : Rim P.s.L P.p x
  · exact .inl ((Allow.iff_of_no_hit (fun _ a => h.radial_not_rim a hi e hr)).mp hz)
  obtain ⟨b, c, d⟩ := h.duo away hr hz σ
  rw [d.left.radial hi e] at d
  by_cases n : c = 0
  · subst c
    exact .inl (duo_zero.mp d)
  exact .inr ⟨fun g => n (d.right.zero_of_charge ((d.eq.trans (zero_add _)).symm.trans g)),
    fun g => n (d.right.zero_of_low (g.also d.right_pitch.sub_symm))⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Echo.Rays
