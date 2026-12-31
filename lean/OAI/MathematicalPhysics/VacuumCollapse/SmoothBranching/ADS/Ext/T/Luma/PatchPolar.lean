module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.PatchLuma
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.CommonArctan

/-!
# Ring geometry

Sharp neighborhoods in a private patch (ADS).

These neighborhoods are equivalence classes (`Friend`). Angular
variations of positive price, radial variations of positive price
relative to local depth (`breadth` is its valuation). They are
regularity test domains for the sharp conormal class:
see `smoothCore_iff`, `hol_polar`, `hol_polarLog`. Conveniently,
these tests characterize conormality of ring-supported functions by
ordinary unit-vdisc tests in polar-log coordinates (`smoothCore_ring`).

`angle` is not a regular coordinate and need not be a liftable one.
Instead use the small angle increment `sweep` to parametrize changes
in a friend's neighborhood; it is analytic and small on entire
unit vdiscs near the ring. Unambiguous winding using an integer index:
the angular harmonic `wave`, liftable off the origin.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped KArith

open ZoomCalc
open Set

variable [Request] [Design] [Block]
variable {Z Y X : KV 2} {p : ℝ} {x y : K}

/-! ## Basic geometry -/

lemma dot_two (Z Y : KV 2) : Z ⬝ᵥ Y = Z 0 * Y 0 + Z 1 * Y 1 := Fin.sum_univ_two _

lemma radius_nonneg (Z : KV 2) : 0 ≤ radius Z := K.sqrt_nonneg _

lemma sq_radius (Z : KV 2) : radius Z ^ 2 = Z ⬝ᵥ Z :=
  K.sq_sqrt (by rw [dot_two]; karith [sq_nonneg (Z 0), sq_nonneg (Z 1)])

lemma gap_radius (Z : KV 2) : gap Z = (radius Z - 1) * (radius Z + 1) := by
  unfold gap; karith [sq_radius Z]

lemma abs_le_radius (Z : KV 2) (i) : |Z i| ≤ radius Z := by
  rw [← sq_le_sq₀ (abs_nonneg _) (radius_nonneg _), sq_abs, sq_radius, dot_two]
  have : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases this with rfl | rfl
  · karith [sq_nonneg (Z 1)]
  · karith [sq_nonneg (Z 0)]

lemma price_radius : Price p (radius Z) ↔ Price p Z := by
  refine ⟨fun h i => h.of_abs_le ((abs_le_radius Z i).trans (le_abs_self _)), fun h => ?_⟩
  unfold radius
  zprice [h]

lemma gap_price (h : Price 0 Z) : Price 0 (gap Z) := by
  unfold gap; zprice [h]

lemma gap_price_sub (h : Price 0 Z) (h' : Price 0 Y) :
    (Price p (Z - Y) → Price p (gap Z - gap Y)) ∧
    (High p (Z - Y) → High p (gap Z - gap Y)) := by
  have e : gap Z - gap Y = (Z + Y) ⬝ᵥ (Z - Y) := by
    unfold gap
    rw [dotProduct_sub, add_dotProduct, add_dotProduct, dotProduct_comm Z Y]
    abel
  rw [e]
  zprice [h, h']

lemma Core.limited (h : Core Z) : Limited Z := by
  obtain ⟨_, hs, -⟩ := h
  have hr : Limited (radius Z) := hs.sqrt.limited
  exact limited_pi_iff.mpr fun i => hr.of_abs_le ((abs_le_radius Z i).trans (le_abs_self _))

lemma Core.price (h : Core Z) : Price 0 Z := h.limited.price

lemma Core.move (h : Core Z) (d : High 0 (Y - Z)) : Core Y := by
  have py : Price 0 Y := by zprice [h.price, d]
  have d' := (gap_price_sub py h.price).2 d
  obtain ⟨r, hs, hr⟩ := h
  refine ⟨r, ?_, hr⟩
  simp only [gap, sub_sub_sub_cancel_right] at d'
  simpa using d'.shadows.add hs

lemma ring_gap : Ring Z ↔ Price (2 * τVal) (gap Z) := by
  unfold Ring; zprice []

lemma Ring.gap_high (h : Ring Z) : High 0 (gap Z) := by zprice [ring_gap.mp h]

lemma Ring.shadows_dot (h : Ring Z) : Shadows (Z ⬝ᵥ Z) 1 := by
  simpa [gap] using h.gap_high.shadows.add Shadows.one

lemma Ring.core (h : Ring Z) : Core Z := ⟨_, h.shadows_dot, by norm_num⟩

lemma Ring.price (h : Ring Z) : Price 0 Z := h.core.price

lemma Ring.shadows_radius (h : Ring Z) : Shadows (radius Z) 1 := by
  simpa only [radius, Real.sqrt_one] using h.shadows_dot.sqrt

lemma Ring.pos (h : Ring Z) : 0 < radius Z :=
  h.shadows_radius.pos zero_lt_one

lemma Ring.exact (h : Ring Z) : ExactPrice 0 (radius Z) :=
  h.shadows_radius.exactPrice one_ne_zero

lemma ring_radius : Ring Z ↔ Price (2 * τVal) (radius Z - 1) := by
  rw [ring_gap, gap_radius]
  zprice +sign [radius_nonneg Z]

/-! ## Radial width -/

lemma depth_pos (Z : KV 2) : 0 < depth Z :=
  add_pos_of_pos_of_nonneg (pow_pos (mon_pos _) _) (abs_nonneg _)

/-- Radial width exponent. -/
def breadth (Z : KV 2) : ℝ :=
  (exists_exact (depth_pos Z).ne').choose

lemma depth_exact (Z : KV 2) : ExactPrice (breadth Z) (depth Z) :=
  (exists_exact (depth_pos Z).ne').choose_spec

lemma le_breadth :
    p ≤ breadth Z ↔ p ≤ 2 * τVal ∧ Price p (gap Z) := by
  have e := depth_exact Z
  unfold depth at e
  zprice +sign [e]

lemma breadth_le (Z : KV 2) : breadth Z ≤ 2 * τVal :=
  (le_breadth.mp le_rfl).1

lemma breadth_nonneg (h : Price 0 Z) : 0 ≤ breadth Z :=
  le_breadth.mpr ⟨by zprice [], gap_price h⟩

lemma ring_breadth : Ring Z ↔ breadth Z = 2 * τVal := by
  rw [ring_gap]
  exact ⟨fun h => (breadth_le Z).antisymm (le_breadth.mpr ⟨le_rfl, h⟩),
    fun h => (le_breadth.mp h.ge).2⟩

lemma breadth_eq (h : High (breadth Z) (gap Y - gap Z)) : breadth Y = breadth Z := by
  have py := depth_exact Y
  have pz := depth_exact Z
  unfold depth at *
  zprice +sign [h, py, pz]

/-! ## Sharp neighborhoods -/

/-- `Friend Z Y`: Y lies in the sharp neighborhood at Z. -/
structure Friend (Z Y : KV 2) : Prop where
  close : High 0 (Y - Z)
  radial : High (breadth Z) (gap Y - gap Z)

namespace Friend

lemma refl (Z : KV 2) : Friend Z Z :=
  ⟨by zprice [], by zprice []⟩

lemma breadth_eq (h : Friend Z Y) : breadth Y = breadth Z :=
  Luma.breadth_eq h.radial

lemma symm (h : Friend Z Y) : Friend Y Z :=
  ⟨by zprice [h.close], by zprice [h.breadth_eq, h.radial]⟩

lemma trans (h : Friend Z Y) (g : Friend Y X) : Friend Z X :=
  ⟨by zprice [h.close, g.close, sub_add_sub_cancel X Y Z],
   by zprice [h.radial, h.breadth_eq, g.radial, sub_add_sub_cancel (gap X) (gap Y) (gap Z)]⟩

lemma core (h : Friend Z Y) (hc : Core Z) : Core Y := hc.move h.close

lemma ring (h : Friend Z Y) (hr : Ring Z) : Ring Y :=
  ring_breadth.mpr (h.breadth_eq.trans (ring_breadth.mp hr))

lemma ring_iff (h : Friend Z Y) : Ring Y ↔ Ring Z := ⟨h.symm.ring, h.ring⟩

lemma of_high (pz : Price 0 Z) (h : High (breadth Z) (Y - Z)) : Friend Z Y := by
  have h0 := h.mono (breadth_nonneg pz)
  exact ⟨h0, (gap_price_sub (by zprice [pz, h0]) pz).2 h⟩

lemma of_tiny (pz : Price 0 Z) (h : High (2 * τVal) (Y - Z)) : Friend Z Y :=
  of_high pz (h.mono (breadth_le _))

end Friend

lemma Ring.move (r : Ring Z) (h : High (2 * τVal) (Y - Z)) : Ring Y :=
  (Friend.of_tiny r.price h).ring r

lemma ring_iff (h : High (2 * τVal) (Y - Z)) : Ring Y ↔ Ring Z :=
  ⟨fun r => r.move (by zprice [h]), fun r => r.move h⟩

/-! ## Sharp curves -/

variable {z : K → KV 2} {t : K}

lemma Curve.friend (h : Curve z) (ht : t ∈ delta) : Friend (z 0) (z t) :=
  ⟨h.close t ht, by zprice [depth_exact (z 0), h.radial t ht]⟩

lemma Curve.core_at (h : Curve z) (ht : t ∈ delta) : Core (z t) :=
  (h.friend ht).core h.core

lemma Curve.ring_iff (h : Curve z) (ht : t ∈ delta) : Ring (z t) ↔ Ring (z 0) :=
  (h.friend ht).ring_iff

lemma Curve.build (core : Core Z) (ha : Arc z) (hf : ∀ t ∈ delta, Friend Z (z t)) :
    Curve z :=
  let f₀ := hf _ zero_mem_delta
  ⟨ha, f₀.core core, fun t ht => (f₀.symm.trans (hf t ht)).close, fun t ht => by
    zprice [depth_exact (z 0), (f₀.symm.trans (hf t ht)).radial]⟩

lemma Curve.move (h : Curve z) {w : K → KV 2} (hw : Arc w)
    (hf : ∀ t ∈ delta, Friend (z t) (w t)) : Curve w :=
  build h.core hw fun t ht => (h.friend ht).trans (hf t ht)

lemma Curve.tweak (h : Curve z) {w : K → KV 2} (hw : Arc w)
    (hf : ∀ t ∈ delta, High (2 * τVal) (w t - z t)) : Curve w :=
  h.move hw fun t ht => .of_tiny (h.core_at ht).price (hf t ht)

lemma Curve.reparam [ArcTheory] (h : Curve z) {w : K → K} (hw : Arc w)
    (m : MapsTo w delta delta) : Curve (fun u => z (w u)) :=
  build h.core (h.arc.hol hw m) fun _ ht => h.friend (m ht)

lemma smoothCore_iff {A : Type} [Arcs A] {f : KV 2 → A} :
    SmoothCore f ↔ ∀ ⦃Z⦄, Core Z → Hol f {Y | Friend Z Y} :=
  ⟨fun h _ hc _ hz hm => h (.build hc hz (fun _ ht => hm ht)),
   fun h _ hz => h hz.core hz.arc (fun _ ht => hz.friend ht)⟩

/-! ## Polar coordinates -/

variable {r ρ θ φ : K}

lemma sq_radius_polar (r θ : K) : radius (polar r θ) ^ 2 = r ^ 2 := by
  rw [sq_radius, dot_two, polar, vec2_zero, vec2_one]
  karith [K.sin_sq_add_cos_sq θ * (r ^ 2)]

lemma radius_polar_abs (r θ : K) : radius (polar r θ) = |r| :=
  (sq_eq_sq₀ (radius_nonneg _) (abs_nonneg _)).mp
    ((sq_radius_polar _ _).trans (sq_abs _).symm)

lemma radius_polar (hr : 0 ≤ r) (θ : K) : radius (polar r θ) = r :=
  (radius_polar_abs _ _).trans (abs_of_nonneg hr)

lemma polar_gap (r θ : K) : gap (polar r θ) = r ^ 2 - 1 := by
  rw [gap, ← sq_radius, sq_radius_polar]

lemma high_polar (pr : Price 0 r) (hr : High 0 (ρ - r)) (ht : High 0 (φ - θ)) :
    High 0 (polar ρ φ - polar r θ) := by
  have aux {a b : K} (pa : Price 0 a) (h : High 0 (a - b)) :
      High 0 (ρ * a - r * b) := by
    rw [show ρ * a - r * b = (ρ-r)*a + r*(a-b) by karith]
    zprice [hr, pa, pr, h]
  apply high_pi_iff.mpr
  intro i
  fin_cases i
  · exact aux (by zprice []) (ht.of_abs_le (K.abs_cos_sub_cos_le ..))
  · exact aux (by zprice []) (ht.of_abs_le (K.abs_sin_sub_sin_le ..))

lemma polar_friend (pr : Price 0 r) (hr : High (breadth (polar r θ)) (ρ - r))
    (ht : High 0 (φ - θ)) : Friend (polar r θ) (polar ρ φ) := by
  have pz : Price 0 (polar r θ) := by
    rw [← price_radius, radius_polar_abs]
    zprice [pr]
  have h0 := hr.mono (breadth_nonneg pz)
  refine ⟨high_polar pr h0 ht, ?_⟩
  rw [polar_gap, polar_gap, sub_sub_sub_cancel_right, sq_sub_sq]
  zprice [pr, hr, h0]

variable {a b : K → K}

lemma arc_vec2 (ha : Arc a) (hb : Arc b) : Arc (fun t => vec2 (a t) (b t)) := by
  apply arc_pi_iff.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb

lemma arc_polar [ElemTheory] (ha : Arc a) (hb : Arc b) (bm : MapsTo b delta (disc 0 θ)) :
    Arc (fun t => polar (a t) (b t)) :=
  arc_vec2 (ha.mul (hol_cos _ hb bm)) (ha.mul (hol_sin _ hb bm))

lemma polar_curve [ElemTheory] (hc : Core (polar r θ))
    (ha : Arc a) (am : MapsTo a delta (disc (breadth (polar r θ)) r))
    (hb : Arc b) (bm : MapsTo b delta (disc 0 θ)) :
    Curve (fun t => polar (a t) (b t)) := by
  have pr : Price 0 r := by
    have := price_radius.mpr hc.price
    rw [radius_polar_abs] at this
    zprice [this]
  exact .build hc (arc_polar ha hb bm) fun _ ht => polar_friend pr (am ht) (bm ht)

/-! ### Inverting radius -/

lemma low_radius : Low p (radius Z) ↔ Low p Z := by
  simp only [Low, High, price_radius]

lemma Friend.radius_high (h : Friend Z Y) (hr : Low 0 (radius Z)) :
    High (breadth Z) (radius Y - radius Z) := by
  have e : (radius Y + radius Z) * (radius Y - radius Z) = gap Y - gap Z := by
    rw [gap_radius, gap_radius]
    karith
  zprice +sign [e, radius_nonneg Y, radius_nonneg Z, h.radial, hr]

lemma arc_dot {w : K → KV 2} (hz : Arc z) (hw : Arc w) : Arc (fun t => z t ⬝ᵥ w t) := by
  simp only [dot_two]
  exact ((hz.apply 0).mul (hw.apply 0)).add ((hz.apply 1).mul (hw.apply 1))

lemma hol_radius [ElemTheory] (pz : Price 0 Z) (hr : Low 0 (radius Z)) :
    Hol radius (disc 0 Z) := by
  intro z hz hm
  refine hol_sqrt (a := Z ⬝ᵥ Z) (p := 0) ?_ (arc_dot hz hz) ?_
  · zprice [sq_radius Z, hr]
  intro t ht
  change High 0 _
  simpa only [gap, sub_sub_sub_cancel_right] using
    (gap_price_sub (by zprice [hm ht, pz]) pz).2 (hm ht)

/-! ### Ring log coordinates -/

/-- Radius in log coordinates. -/
def level (x : K) := (τZ ^ 2 * x).exp

lemma log_arg (h : Price 0 x) : High 0 (τZ ^ 2 * x) := by zprice [h]

lemma level_pos (h : Price 0 x) : 0 < level x :=
  (log_arg h).shadows.exp.pos (Real.exp_pos _)

lemma level_log (h : Price 0 x) : (level x).log = τZ ^ 2 * x :=
  K.log_exp (log_arg h).shadows.limited.expOK (level_pos h)

lemma radius_polarLog (h : Price 0 x) (θ : K) : radius (polarLog x θ) = level x :=
  radius_polar (level_pos h).le _

lemma height_polarLog (h : Price 0 x) (θ : K) : height (polarLog x θ) = x := by
  rw [height, radius_polarLog h, level_log h, mul_div_cancel_left₀ _ (by zprice [])]

lemma level_height (h : 0 < radius Z) : level (height Z) = radius Z := by
  rw [level, height, mul_div_cancel₀ _ (by zprice []), K.exp_log h]

private lemma exp_bound : ∀ y ∈ disc 0 (0:K), Price 0 y.exp :=
  fun _ h => (show High 0 _ by zprice [h]).shadows.exp.price

private lemma log_bound : ∀ y ∈ disc 0 (1:K), Price 0 y.log := by
  intro y hy
  have ys : Shadows y 1 := by
    simpa using (show High 0 (y - 1) from hy).shadows.add Shadows.one
  exact (ys.log one_ne_zero).price

private lemma Ring.rad_disc (h : Ring Z) : radius Z ∈ disc 0 1 := by
  zprice [ring_radius.mp h]

lemma hol_level [ElemTheory] (px : Price 0 x) : Hol level (disc 0 x) :=
  fun _ hz m => hol_exp .zero ((Arc.const _).mul hz)
    (fun _ ht => by zprice [m ht, px])

lemma Curve.height_arc [ElemTheory] (h : Curve z) (r : Ring (z 0)) :
    Arc (fun t => height (z t)) := by
  simp only [height, div_eq_mul_inv]
  exact (hol_log (p := 0) (a := 1) (by zprice [])
    (hol_radius r.price r.exact.low h.arc (fun _ ht => (h.friend ht).close))
    (fun _ ht => ((h.ring_iff ht).mpr r).rad_disc)).mul (.const _)

section
variable [ArcTheory] [ElemTheory]

lemma price_level (px : Price 0 x) : Price (2 * τVal) (level x - 1) := by
  let g : K := τZ ^ 2 * x
  have pg : Price (2 * τVal) g := by unfold g; zprice [px]
  have hg : g ∈ disc 0 0 := by zprice [pg]
  have := (hol_exp .zero).price_sub_disc exp_bound hg (z := 0) (q := 2 * τVal)
    (by zprice []) (by rwa [sub_zero])
  simpa [g, level] using this

lemma ring_polarLog (px : Price 0 x) (θ : K) : Ring (polarLog x θ) := by
  rw [ring_radius, radius_polarLog px]
  exact price_level px

lemma Ring.height_price (h : Ring Z) : Price 0 (height Z) := by
  have := (hol_log (by zprice [])).price_sub_disc log_bound h.rad_disc
    (by zprice []) (ring_radius.mp h)
  rw [K.log_one] at this
  unfold height; zprice [this]

lemma level_high (px : Price 0 x) (d : High 0 (y - x)) :
    High (2 * τVal) (level y - level x) := by
  have h : High (2 * τVal) (τZ ^ 2 * y - τZ ^ 2 * x) := by
    rw [← mul_sub]; zprice [d]
  have := (hol_exp .zero).high_sub_disc exp_bound (by zprice [px, d])
    (by zprice [px]) h
  rw [zero_add, sub_zero] at this
  exact this

lemma Friend.height_high (f : Friend Z Y) (r : Ring Z) : High 0 (height Y - height Z) := by
  have := (hol_log (by zprice [])).high_sub_disc log_bound (f.ring r).rad_disc r.rad_disc
    (f.radius_high r.exact.low)
  rw [height, height, ← sub_div]
  zprice [this, ring_breadth.mp r]

lemma polarLog_friend (px : Price 0 x) (d : High 0 (y - x)) (dt : High 0 (φ - θ)) :
    Friend (polarLog x θ) (polarLog y φ) := by
  change Friend (polar (level x) θ) (polar (level y) φ)
  refine polar_friend (by zprice [price_level px]) ?_ dt
  exact (level_high px d).mono (breadth_le _)

lemma polarLog_curve (px : Price 0 x)
    (ha : Arc a) (am : MapsTo a delta (disc 0 x))
    (hb : Arc b) (bm : MapsTo b delta (disc 0 θ)) :
    Curve (fun t => polarLog (a t) (b t)) :=
  .build (ring_polarLog px θ).core (arc_polar (hol_level px ha am) hb bm)
    (fun _ ht => polarLog_friend px (am ht) (bm ht))

end

/-! ## Angles -/

open Ultra in
/-- One branch can be chosen compatibly with each rendering. This helps
lifting constructions which are insensitive to adding full turns. -/
lemma exists_angle_reads {w : Hy (Fin 2 → ℝ)} (h : Reads Z w) :
    ∃ θ, Reads θ (Complex.arg ⟨w 0, w 1⟩) ∧ polar (radius Z) θ = Z := by
  have hr : Reads (radius Z) ‖(⟨w 0, w 1⟩ : ℂ)‖ := by
    rw [radius, dot_two]
    simp only [Complex.norm_def, Complex.normSq_apply]
    exact (((h.apply 0).mul (h.apply 0)).add ((h.apply 1).mul (h.apply 1))).sqrt
  have hm : Moderate (Complex.arg ⟨w 0, w 1⟩) :=
    (Moderate.const Real.pi).of_bound (.of_abs_le
      (.of_forall ((Complex.abs_arg_le_pi _).trans (le_abs_self _))))
  obtain ⟨θ, ht⟩ := hm.exists_value
  exact ⟨θ, ht, ext2
    ((hr.mul ht.cos).eq (h.apply 0) (.of_forall (Complex.norm_mul_cos_arg _)))
    ((hr.mul ht.sin).eq (h.apply 1) (.of_forall (Complex.norm_mul_sin_arg _)))⟩

lemma polar_angle (Z : KV 2) : polar (radius Z) (angle Z) = Z := by
  apply Classical.epsilon_spec (p := fun θ => polar (radius Z) θ = Z)
  obtain ⟨θ,-,e⟩ := exists_angle_reads (Reads.rep Z)
  exact ⟨θ,e⟩

lemma polar_period {n : K} (hn : IntK n) (r θ : K) :
    polar r (θ + n * (2 * K.pi)) = polar r θ := by
  unfold polar
  rw [K.cos_add_int_mul_two_pi _ hn, K.sin_add_int_mul_two_pi _ hn]

lemma polar_eq (hr : r ≠ 0) :
    polar r θ = polar r φ ↔ IntK ((θ - φ) / (2 * K.pi)) := by
  have h2 : 2 * K.pi ≠ 0 := by zprice []
  refine ⟨fun e => ?_, fun h => ?_⟩
  · have hc : θ.cos = φ.cos := mul_left_cancel₀ hr (congrFun e 0)
    have hs : θ.sin = φ.sin := mul_left_cancel₀ hr (congrFun e 1)
    have one : (θ - φ).cos = 1 := by
      rw [K.cos_sub, hc, hs]; karith [K.sin_sq_add_cos_sq φ]
    obtain ⟨n, hn, he⟩ := K.cos_eq_one_iff.mp one
    rwa [he, mul_div_cancel_right₀ _ h2]
  · have := polar_period h r φ
    rwa [div_mul_cancel₀ _ h2, add_sub_cancel] at this

lemma polarLog_height (hr : 0 < radius Z) :
    polarLog (height Z) (angle Z) = Z := by
  change polar (level _) _ = _
  rw [level_height hr, polar_angle]

variable {wind : KV 2}

/-- Angular phase in cycles at a chosen lift. -/
def twist (wind : KV 2) (θ : K) := (θ / (2 * K.pi)) • wind

lemma turn_int (hw : CartInt wind) (hr : radius Z ≠ 0)
    (e : polar (radius Z) θ = Z) : CartInt (turn wind Z - twist wind θ) := by
  unfold turn twist
  rw [← sub_smul, ← sub_div]
  intro i
  rw [map_smul, Pi.smul_apply]
  exact ((polar_eq hr).mp ((polar_angle Z).trans e.symm)).mul (hw i)

lemma turn_eq {A : Type} {f : KV 2 → A} (hf : PeriodicZ f)
    (hw : CartInt wind) (hr : radius Z ≠ 0) (e : polar (radius Z) θ = Z) :
    f (turn wind Z) = f (twist wind θ) := by
  simpa only [add_sub_cancel] using hf (twist wind θ) _ (turn_int hw hr e)

/-- Angular character with integer index n. -/
def wave (n : K) (Z : KV 2) := KC.phase (n * angle Z)

lemma waveZ_turn (wind k Z : KV 2) : waveZ k (turn wind Z) = wave (pairZ k wind) Z := by
  unfold waveZ turn wave KC.wave
  rw [pairZ_smul_right, ← mul_assoc, mul_div_cancel₀ _ (by zprice []), mul_comm]

variable {n : K}

lemma wave_eq (hn : IntK n) (hr : radius Z ≠ 0) (e : polar (radius Z) θ = Z) :
    wave n Z = KC.phase (n * θ) := by
  have h := (polar_eq hr).mp ((polar_angle _).trans e.symm)
  let j := n * ((angle Z - θ) / (2 * K.pi))
  have : n * angle Z = n * θ + j * (2 * K.pi) := by
    unfold j
    rw [mul_assoc n (_ / _) _, div_mul_cancel₀ _ (by zprice [])]; karith
  rw [wave, this, KC.phase_add, KC.phase_int_mul_two_pi (hn.mul h), mul_one]

lemma wave_polar (hn : IntK n) (hr : 0 < r) (θ : K) :
    wave n (polar r θ) = KC.phase (n * θ) :=
  wave_eq hn (by rw [radius_polar hr.le]; exact hr.ne') (by rw [radius_polar hr.le])

open Ultra in
lemma wave_reads {w : Hy (Fin 2 → ℝ)} {u : Hy ℝ}
    (hz : Reads Z w) (hr : radius Z ≠ 0) (hu : Reads n u) (hn : IntK n) :
    Reads (wave n Z) (Complex.exp (((u * Complex.arg ⟨w 0, w 1⟩ : ℝ) : ℂ) * Complex.I)) := by
  obtain ⟨θ,ht,e⟩ := exists_angle_reads hz
  rw [wave_eq hn hr e]
  exact (hu.mul ht).phase

lemma wave_liftsOn (hn : IntK n) : LiftsOn (wave n) {Z | radius Z ≠ 0} :=
  ⟨fun w => Complex.exp (((rep n * Complex.arg ⟨w 0, w 1⟩ : ℝ) : ℂ) * Complex.I),
    fun _ hr _ hz => wave_reads hz hr (.rep _) hn⟩

/-! ## Small angle between close points -/

def cross (Z Y : KV 2) := Z 0 * Y 1 - Z 1 * Y 0

/-- Signed angle increment for nearby points. -/
def sweep (Z Y : KV 2) := K.arctan (cross Z Y / (Z ⬝ᵥ Y))

lemma sweep_self (Z : KV 2) : sweep Z Z = 0 := by simp [sweep, cross, mul_comm]

lemma cross_sub (Z Y : KV 2) : cross Z (Y - Z) = cross Z Y := by
  simp only [cross, Pi.sub_apply]
  karith

lemma cross_sq (Z Y : KV 2) :
    (Z ⬝ᵥ Y)^2 + cross Z Y^2 = (radius Z * radius Y)^2 := by
  rw [mul_pow, sq_radius, sq_radius]
  simp only [dot_two, cross]; karith

private lemma polar_atan {g d c : K} (hg : 0 ≤ g) (hd : 0 < d)
    (e : d^2 + c^2 = g^2) :
    g * K.cos (K.arctan (c/d)) = d ∧ g * K.sin (K.arctan (c/d)) = c := by
  have hv : g / d = K.sqrt (1 + (c/d)^2) := by
    refine (K.sqrt_eq (div_nonneg hg hd.le) ?_).symm
    rw [div_pow, ← e, add_div, div_self (pow_ne_zero _ hd.ne'), div_pow]
  have hc : g * K.cos (K.arctan (c/d)) = d := by
    rw [K.cos_arctan, mul_one_div, div_eq_iff (K.sqrt_one_add_sq_pos _).ne',
      ← hv, mul_div_cancel₀ _ hd.ne']
  refine ⟨hc, ?_⟩
  rw [K.sin_arctan', mul_left_comm, hc, div_mul_cancel₀ _ hd.ne']

lemma sweep_trig (hd : 0 < Z ⬝ᵥ Y) :
    radius Z * radius Y * K.cos (sweep Z Y) = Z ⬝ᵥ Y ∧
    radius Z * radius Y * K.sin (sweep Z Y) = cross Z Y :=
  polar_atan (mul_nonneg (radius_nonneg _) (radius_nonneg _)) hd (cross_sq ..)

lemma polar_sweep (hd : 0 < Z ⬝ᵥ Y) (e : polar (radius Z) θ = Z) :
    polar (radius Y) (θ + sweep Z Y) = Y := by
  have c : radius Z * θ.cos = Z 0 := congrFun e 0
  have s : radius Z * θ.sin = Z 1 := congrFun e 1
  obtain ⟨d,b⟩ := sweep_trig hd
  have hr : radius Z ≠ 0 := fun h => hd.ne' (by rw [← d, h, zero_mul, zero_mul])
  rw [dot_two, ← c, ← s] at d
  rw [cross, ← c, ← s] at b
  rw [polar, K.cos_add, K.sin_add]
  apply ext2
  · rw [vec2_zero]
    apply mul_left_cancel₀ hr
    karith [d * θ.cos, b * θ.sin, K.sin_sq_add_cos_sq θ * (radius Z * Y 0)]
  · rw [vec2_one]
    apply mul_left_cancel₀ hr
    karith [d * θ.sin, b * θ.cos, K.sin_sq_add_cos_sq θ * (radius Z * Y 1)]

lemma close_exact (hr : ExactPrice 0 (radius Z)) (d : High 0 (Y - Z)) :
    ExactPrice 0 (radius Y) := by
  constructor
  · rw [price_radius]
    zprice [price_radius.mp hr.price, d]
  · rw [low_radius]
    zprice [low_radius.mp hr.low, d]

lemma close_dot (hr : ExactPrice 0 (radius Z)) (d : High 0 (Y - Z)) :
    0 < Z ⬝ᵥ Y ∧ ExactPrice 0 (Z ⬝ᵥ Y) := by
  have h : High 0 (Z ⬝ᵥ Y - (radius Z)^2) := by
    rw [sq_radius, ← dotProduct_sub]
    zprice [price_radius.mp hr.price, d]
  zprice +sign [hr, h]

private lemma high_slope (hr : ExactPrice 0 (radius Z)) (d : High 0 (Y - Z))
    (h : High p (Y - Z)) : High p (cross Z Y / (Z ⬝ᵥ Y)) := by
  have hc : High p (cross Z Y) := by
    rw [← cross_sub, cross]
    zprice [price_radius.mp hr.price, h]
  zprice [(close_dot hr d).2, hc]

lemma high_sweep (hr : ExactPrice 0 (radius Z)) (d : High 0 (Y - Z))
    (h : High p (Y - Z)) : High p (sweep Z Y) :=
  (high_slope hr d h).of_abs_le (K.abs_arctan_le_abs _)

lemma price_sweep (hr : ExactPrice 0 (radius Z)) (d : High 0 (Y - Z))
    (h : Price p (Y - Z)) : Price p (sweep Z Y) := by
  by_contra hs
  obtain ⟨_, hq, hl⟩ := not_price_iff.mp hs
  exact hl (high_sweep hr d ⟨_, hq, h⟩)

lemma polar_next (hr : ExactPrice 0 (radius Z)) (d : High 0 (Y - Z)) :
    polar (radius Y) (angle Z + sweep Z Y) = Y :=
  polar_sweep (close_dot hr d).1 (polar_angle _)

lemma sweep_turn (hw : CartInt wind)
    (hr : ExactPrice 0 (radius Z)) (d : High 0 (Y - Z)) :
    CartInt (turn wind Y - (turn wind Z + twist wind (sweep Z Y))) := by
  have := turn_int hw (by zprice [close_exact hr d]) (polar_next hr d)
  rwa [twist, add_div, add_smul] at this

lemma wave_sweep (hn : IntK n) (hr : ExactPrice 0 (radius Z)) (d : High 0 (Y - Z)) :
    wave n Y = wave n Z * KC.phase (n * sweep Z Y) := by
  rw [wave_eq hn (by zprice [close_exact hr d]) (polar_next hr d),
      mul_add, KC.phase_add]
  rfl

section
variable [ArcTheory] [ElemTheory]

lemma arc_sweep {w : K → KV 2} (ha : Arc z) (hb : Arc w)
    (hr : ∀ t ∈ delta, ExactPrice 0 (radius (z t)))
    (d : ∀ t ∈ delta, High 0 (w t - z t)) :
    Arc (fun t => sweep (z t) (w t)) := by
  have hc : Arc (fun t => cross (z t) (w t)) :=
    ((ha.apply 0).mul (hb.apply 1)).sub ((ha.apply 1).mul (hb.apply 0))
  have pd t (ht : t ∈ delta) := (close_dot (hr t ht) (d t ht)).2
  refine hol_arctan 0
    (hc.div (arc_dot ha hb) (fun t ht => (pd t ht).price) (pd _ zero_mem_delta).low)
    (fun t ht => ?_)
  change High 0 (_ - 0)
  rw [sub_zero]
  exact high_slope (hr t ht) (d t ht) (d t ht)

lemma hol_sweep (hr : ExactPrice 0 (radius Z)) : Hol (sweep Z) (disc 0 Z) :=
  fun _ h m => arc_sweep (.const _) h (fun _ _ => hr) (fun _ ht => m ht)

lemma hasDifZ_sweep (h : Z ⬝ᵥ Y ≠ 0) (v : KV 2) :
    HasDifZ (sweep Z) Y v (cross Y v / radius Y^2) := by
  have i : HasDifZ (fun y => y) Y v v := .id
  have l (c : K) (j) : HasDifZ (fun y => c * y j) Y v (c * v j) := by
    simpa using (HasDifZ.const c).mul (i.apply j)
  have d : HasDifZ (fun y => Z ⬝ᵥ y) Y v (Z ⬝ᵥ v) := by
    simp only [dot_two]
    exact (l _ _).add (l _ _)
  have c : HasDifZ (cross Z) Y v (cross Z v) := (l _ _).sub (l _ _)
  have u := (c.div d h).arctan
  have e : cross Z v * (Z ⬝ᵥ Y) - cross Z Y * (Z ⬝ᵥ v) = radius Z^2 * cross Y v := by
    rw [sq_radius]
    simp only [cross, dot_two]; karith
  have hg : radius Z ^ 2 ≠ 0 := by zprice +sign [cross_sq Z Y, h]
  rw [e, div_div, mul_add, mul_one, div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ h), cross_sq, mul_pow,
      mul_div_mul_left _ _ hg] at u
  exact u

lemma hasDifZ_wave (hn : IntK n) (hr : ExactPrice 0 (radius Z)) (v : KV 2) :
    HasDifZ (wave n) Z v
      (wave n Z * (KC.I * KC.ofK (n * (cross Z v / radius Z^2)))) := by
  have hd := (close_dot hr (Y := Z) (by zprice [])).1
  have h := (HasDifZ.const (wave n Z)).mul
    ((HasDifZ.const n).mul (hasDifZ_sweep hd.ne' v)).phase
  rw [sweep_self, mul_zero, zero_mul, zero_mul, zero_add, zero_add,
      KC.phase_zero, one_mul] at h
  exact h.congr (Filter.eventually_of_mem (disc_mem_nhdsZ 0)
    (fun _ hy => (wave_sweep hn hr hy).symm))

lemma hol_wave (hn : IntK n) (hr : ExactPrice 0 (radius Z)) (p0 : 0 ≤ p)
    (pn : Price (-p) n) : Hol (wave n) (disc p Z) := by
  intro z ha hm
  have d t (ht : t ∈ delta) : High 0 (z t - Z) := by zprice [hm ht, p0]
  have np t (ht : t ∈ delta) : Price 0 (n * sweep Z (z t)) := by
    zprice [high_sweep hr (d t ht) (show High p _ from hm ht), pn]
  have h := hol_sweep hr ha (fun t ht => d t ht)
  exact ((Arc.const _).mul (((Arc.const n).mul h).phase
    (fun t ht => (np t ht).sub (np _ zero_mem_delta)))).congr
    (fun t ht => (wave_sweep hn hr (d t ht)).symm)

end

/-! ## Sharp regularity in polar coordinates -/

variable {A : Type} [Arcs A] {f : KV 2 → A}

lemma hol_high (hz : High 0 Z) :
    Hol f {Y | Friend Z Y} ↔ Hol f (disc 0 Z) := by
  have pz := hz.price
  have hb : breadth Z = 0 := by
    apply le_antisymm _ (breadth_nonneg pz)
    have h : Price (breadth Z) (gap Z) := (le_breadth.mp le_rfl).2
    unfold gap at h; zprice [hz, h]
  have : {Y | Friend Z Y} = disc 0 Z := Set.ext fun _ =>
    ⟨fun (h : Friend _ _) => h.close, fun h => Friend.of_high pz (by rw [hb]; exact h)⟩
  rw [this]

lemma angle_add (hr : ExactPrice 0 (radius Z)) (e : polar (radius Z) θ = Z)
    (d : High 0 (Y - Z)) :
    θ + sweep Z Y ∈ disc 0 θ ∧ polar (radius Y) (θ + sweep Z Y) = Y := by
  refine ⟨?_, polar_sweep (close_dot hr d).1 e⟩
  change High 0 (_ - _)
  simpa using high_sweep hr d d

section
variable [ArcTheory] [ElemTheory]

lemma hol_polar (hr : ExactPrice 0 (radius Z)) (e : polar (radius Z) θ = Z) :
    Hol f {Y | Friend Z Y} ↔
      Hol (fun p => f (polar p.1 p.2)) (disc (breadth Z) (radius Z) ×ˢ disc 0 θ) := by
  constructor
  · intro h z ha m
    refine h (arc_polar ha.fst ha.snd (fun _ ht => (m ht).2)) (fun t ht => ?_)
    have u := polar_friend hr.price (θ := θ) (ρ := (z t).1) ?_
      (show High 0 ((z t).2 - θ) from (m ht).2)
    · rwa [e] at u
    · rw [e]; exact (m ht).1
  · intro h z ha m
    have g t (ht : t ∈ delta) : Friend Z (z t) := m ht
    have d : MapsTo z delta (disc 0 Z) := fun t ht => (g t ht).close
    have a := (hol_radius (price_radius.mp hr.price) hr.low ha d).pair
      ((Arc.const θ).add (hol_sweep hr ha d))
    have pair t ht := angle_add hr e (g t ht).close
    exact (h a (fun t ht => ⟨(g t ht).radius_high hr.low, (pair t ht).1⟩)).congr
      (fun t ht => congrArg f (pair t ht).2)

lemma hol_polarLog (px : Price 0 x) (e : polarLog x θ = Z) :
    Hol f {Y | Friend Z Y} ↔
      Hol (fun p => f (polarLog p.1 p.2)) (disc 0 (x, θ)) := by
  rw [disc_prod]
  constructor
  · intro h z ha m
    exact h (polarLog_curve px ha.fst (fun _ ht => (m ht).1) ha.snd
      (fun _ ht => (m ht).2)).arc
      (fun _ ht => e ▸ polarLog_friend px ((m ht).1) ((m ht).2))
  · intro h z ha m
    have r : Ring Z := e ▸ ring_polarLog px θ
    have he : height Z = x := e ▸ height_polarLog px θ
    have e' : polar (radius Z) θ = Z := by rw [← e, radius_polarLog px]; exact rfl
    have g t (ht : t ∈ delta) : Friend Z (z t) := m ht
    have rt t ht := (g t ht).ring r
    have a := ((Curve.build r.core ha g).height_arc (rt _ zero_mem_delta)).pair
      ((Arc.const θ).add (hol_sweep r.exact ha (fun t ht => (g t ht).close)))
    have pair t ht := angle_add r.exact e' (g t ht).close
    refine (h a (fun t ht =>
      ⟨he ▸ (g t ht).height_high r, (pair t ht).1⟩)).congr (fun t ht => congrArg f ?_)
    change polar (level (height (z t))) _ = _
    rw [level_height (rt t ht).pos]
    exact (pair t ht).2

lemma smoothCore_ring
    {B : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
    {g : KV 2 → B} (supp : ∀ Z, ¬ Ring Z → g Z = 0) :
    SmoothCore g ↔ ∀ x θ, Price 0 x →
      Hol (fun p => g (polarLog p.1 p.2)) (disc 0 (x, θ)) := by
  rw [smoothCore_iff]
  refine ⟨fun h x θ px => (hol_polarLog px rfl).mp (h (ring_polarLog px θ).core),
    fun h Z _ => ?_⟩
  by_cases r : Ring Z
  · exact (hol_polarLog r.height_price (polarLog_height r.pos)).mpr
      (h _ _ r.height_price)
  intro z _ m
  exact (Arc.const 0).congr (fun _ ht =>
    (supp _ (mt (Friend.ring_iff (m ht)).mp r)).symm)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Luma
