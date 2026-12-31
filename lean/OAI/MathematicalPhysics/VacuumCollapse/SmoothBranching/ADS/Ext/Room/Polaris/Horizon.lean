module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Erase
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris.Gnomon
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# The chamber and its two coordinates

Thicknesses, stability of the waived zone, and movements between the
Cartesian and spherical coordinates. We keep spherical radius
unscaled (so the last coordinate vector is convenient to gauge
impulses); `r` is its deviation in scaled units.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped KArith

open Ultra ZoomCalc Cal
open scoped Matrix

variable [Zoom]

scoped infix:50 " ≤ₛ " => LEstd

def StdPos (x : K) : Prop := ∃ c : ℝ, 0 < c ∧ K.real c ≤ x

theorem real_pos {c : ℝ} (h : 0 < c) : 0 < K.real c :=
  map_zero K.real ▸ K.real_strictMono h

namespace StdPos

variable {x : K}

theorem pos (h : StdPos x) : 0 < x :=
  let ⟨_, hp, hx⟩ := h; (real_pos hp).trans_le hx

theorem real {c : ℝ} (h : 0 < c) : StdPos (K.real c) := ⟨c, h, le_rfl⟩

theorem one : StdPos (1 : K) :=
  map_one K.real ▸ real zero_lt_one

theorem dust (h : StdPos x) : StdPos (x / 1000000) := by
  obtain ⟨v, hv, k⟩ := h
  refine ⟨v / 1000000, by karith [hv], ?_⟩
  rw [map_div₀, map_ofNat]
  karith [k]

theorem low (h : StdPos x) : Low 0 x := by
  obtain ⟨v, hv, k⟩ := h
  apply (ExactPrice.real hv.ne').low.of_abs_le
  rw [abs_of_pos (real_pos hv)]
  exact k.trans (le_abs_self _)

theorem exceeds {z} (h : StdPos x) (hz : High 0 z) : |z| < x :=
  (hz.abs_lt h.low).trans_eq (abs_of_pos h.pos)

end StdPos

namespace LEstd

variable {x y z : K}

theorem loose (h : x ≤ₛ y) (k : StdPos z) : x < y + z := by
  obtain ⟨c, hc, k⟩ := k
  exact lt_of_not_ge fun l => h ⟨c, hc, by karith [k, l]⟩

theorem of_le (g : x ≤ y) : x ≤ₛ y := by
  rintro ⟨c, hc, k⟩
  karith [real_pos hc, g, k]

theorem of_high (g : High 0 (x - y)) : x ≤ₛ y := by
  rintro ⟨c, hc, k⟩
  exact ((le_abs_self _).trans_lt ((StdPos.real hc).exceeds g)).not_ge k

theorem trans (h : x ≤ₛ y) (k : y ≤ₛ z) : x ≤ₛ z := by
  rintro ⟨c, hc, j⟩
  have g := (StdPos.real hc).dust
  karith [j, real_pos hc, h.loose g, k.loose g]

theorem real {a b : ℝ} (h : a ≤ b) : K.real a ≤ₛ K.real b :=
  of_le (K.real_strictMono.monotone h)

theorem real_le {a b : ℝ} (h : K.real a ≤ₛ K.real b) : a ≤ b :=
  le_of_not_gt fun k => h ⟨_, sub_pos.mpr k, (map_sub K.real a b).le⟩

end LEstd

/-! Price bounds in a fixed small range. -/

theorem price_of_abs_le_one {x : K} (h : |x| ≤ 1) : Price 0 x :=
  Price.one.of_abs_le (by simpa only [abs_one])

/-- Sine of colatitude, as a function of the angular coordinates. -/
def lat (x : KV 2) : K := factor x * K.sqrt (x ⬝ᵥ x)

theorem lat_nonneg (x) : 0 ≤ lat x :=
  mul_nonneg (Gnomon.factor_pos x).le (K.sqrt_nonneg _)

theorem lat_sq (x) : lat x ^ 2 * (1 + x ⬝ᵥ x) = x ⬝ᵥ x := by
  rw [lat, mul_pow, K.sq_sqrt (Gnomon.dot_nonneg x), Gnomon.factor_sq, mul_right_comm,
    inv_mul_cancel₀ (Gnomon.den_pos x).ne', one_mul]

theorem lat_small (x) : lat x ^ 2 ≤ x ⬝ᵥ x := by
  karith [lat_sq x, sq_nonneg (lat x) * Gnomon.dot_nonneg x]

/-- Replace actual radius. -/
def withRad (y : KV 4) (r : K) := pt (y 0) (q y) r

@[simp] theorem q_withRad (y r) : q (withRad y r) = q y := q_pt ..

@[simp] theorem withRad_self (y) : withRad y (y 3) = y := pt_q y

namespace Port

variable (e : Port)

/-- Deviation coordinate of a spherical point. -/
def r (y : KV 4) := (y 3 - 3) / e.P.s

/-- Move to specified deviation coordinate, fixing the other coordinates. -/
def setR (y : KV 4) (r : K) := withRad y (3 + e.P.s * r)

def cone := {x | lat x ≤ₛ 0.4 * e.P.p}

def pad := {y | e.r y ∈ e.P.band ∧ q y ∈ e.cone}

def outside := {y ∈ e.pad | 0.225 * e.P.p ≤ₛ lat (q y)}

def box (p : ℝ) (x : KV 4) :=
  {y | High p (y - x) ∧ High p (e.r y - e.r x)}

@[simp] theorem q_setR (y v) : q (e.setR y v) = q y := q_withRad ..

@[simp] theorem setR_setR (y v w) : e.setR (e.setR y v) w = e.setR y w := by
  simp only [setR, withRad, q_pt, pt_0]

theorem box_mono {p p'} {x} (h : p ≤ p') : e.box p' x ⊆ e.box p x :=
  fun _ hy => ⟨hy.1.mono h, hy.2.mono h⟩

theorem box_trans {p} {x y} (h : y ∈ e.box p x) : e.box p y ⊆ e.box p x := by
  intro z hz
  constructor
  · rw [← sub_add_sub_cancel z y x]
    exact hz.1.add h.1
  · rw [← sub_add_sub_cancel _ (e.r y)]
    exact hz.2.add h.2

theorem r_shift (y t) : e.r (AxK.shiftT t y) = e.r y := rfl

theorem pad_shift {y} (h : y ∈ e.pad) (t) : AxK.shiftT t y ∈ e.pad :=
  ⟨h.1, Gnomon.q_shift y t ▸ h.2⟩

namespace Ready
variable {e} (h : e.Ready)
include h

/-! ## Rates -/

theorem T_pos : 0 < e.P.T := by karith [h.A_pos, h.T_room]
theorem G_pos : 0 < e.G := by karith [h.T_pos, h.G_room]
theorem boost_pos : 0 < e.boost := by karith [h.G_pos, h.boost_room]
theorem spin_pos : 0 < e.spin := by karith [h.boost_pos, h.spin_room]
theorem W_pos : 0 < e.W := by karith [h.spin_pos, h.W_room]
theorem H_pos : 0 < e.H := by karith [h.W_pos, h.H_room]

theorem A_le_T : e.A ≤ e.P.T := by karith [h.A_pos, h.T_room]

theorem T_le_spin : e.P.T ≤ e.spin := by
  karith [h.T_pos, h.G_room, h.boost_room, h.spin_room]

theorem pStd : StdPos e.P.p := h.p_lo
theorem epStd : StdPos e.P.ep := h.ep_lo

theorem s_high : High 0 e.P.s := h.s_price.high_iff.mpr h.spin_pos
theorem δ_high : High 0 e.P.δ := h.δ_price.high_iff.mpr h.A_pos

/-! ## Radial control -/

theorem r_setR (y v) : e.r (e.setR y v) = v := by
  change (3 + _ - _) / _ = _
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h.s_pos.ne']

theorem setR_r (y) : e.setR y (e.r y) = y := by
  rw [setR, r, mul_div_cancel₀ _ h.s_pos.ne', add_sub_cancel, withRad_self]

theorem band_price {v} (hv : v ∈ e.P.band) : Price 0 v := by
  have w := LEstd.loose hv (StdPos.one.dust)
  unfold rp at w
  apply price_of_abs_le_one
  rw [abs_le]
  constructor <;> karith [abs_lt.mp w, h.ep_hi]

theorem radial_gap {r : K} (hr : (r - 3) / e.P.s ∈ e.P.band) :
    Price e.spin (r - 3) := by
  have g := (h.band_price hr).mul h.s_price.price
  rw [div_mul_cancel₀ _ h.s_pos.ne', zero_add] at g
  exact g

theorem radial_bounds {r : K} (hr : (r - 3) / e.P.s ∈ e.P.band) :
    2.99 ≤ r ∧ r ≤ 3.01 := by
  have w := StdPos.one.dust.exceeds (show High 0 (r - 3) from
    ⟨_, h.spin_pos, h.radial_gap hr⟩)
  constructor <;> karith [abs_lt.mp w]

theorem radial_price {r : K} (hr : (r - 3) / e.P.s ∈ e.P.band) :
    ExactPrice 0 r := by
  have ht : ExactPrice 0 (3 : K) := by
    simpa only [map_ofNat] using (ExactPrice.real (by norm_num : (3:ℝ) ≠ 0))
  simpa only [add_sub_cancel] using ht.add ⟨_, h.spin_pos, h.radial_gap hr⟩

theorem rad_pos {y} (hy : y ∈ e.pad) : 0 < y 3 :=
  lt_of_lt_of_le (by karith) (h.radial_bounds hy.1).1

theorem rad_price {y} (hy : y ∈ e.pad) : ExactPrice 0 (y 3) :=
  h.radial_price hy.1

theorem pad_setR {y v} (hy : q y ∈ e.cone) (hv : v ∈ e.P.band) :
    e.setR y v ∈ e.pad :=
  ⟨by rwa [h.r_setR], e.q_setR y v ▸ hy⟩

theorem outside_setR {y v} (hy : y ∈ e.outside) (hv : v ∈ e.P.band) :
    e.setR y v ∈ e.outside :=
  ⟨h.pad_setR hy.1.2 hv, by rw [q_setR]; exact hy.2⟩

theorem edge_order : e.P.lowEdge ≤ e.P.highEdge := by
  unfold Pier.lowEdge Pier.highEdge
  karith [h.epStd.pos]

omit h in
theorem band_iff {v} :
    v ∈ e.P.band ↔ (rp - v ≤ₛ 0.605 * e.P.ep) ∧ (v - rp ≤ₛ 0.605 * e.P.ep) := by
  constructor
  · exact fun h => ⟨(LEstd.of_le (by rw [abs_sub_comm]; exact le_abs_self _)).trans h,
      (LEstd.of_le (le_abs_self _)).trans h⟩
  · rintro ⟨a, b⟩
    change |v - rp| ≤ₛ _
    rcases le_total rp v with k|k
    · rwa [abs_of_nonneg (sub_nonneg.mpr k)]
    · rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr k)]

omit h in
theorem band_between {v w} (hv : v ∈ e.P.band) (hw : w ∈ e.P.band) :
    Set.uIcc v w ⊆ e.P.band := by
  intro u hu
  apply band_iff.mpr
  rcases Set.mem_uIcc.mp hu with a|a
  · exact ⟨(LEstd.of_le (sub_le_sub_left a.1 _)).trans (band_iff.mp hv).1,
      (LEstd.of_le (sub_le_sub_right a.2 _)).trans (band_iff.mp hw).2⟩
  · exact ⟨(LEstd.of_le (sub_le_sub_left a.1 _)).trans (band_iff.mp hw).1,
      (LEstd.of_le (sub_le_sub_right a.2 _)).trans (band_iff.mp hv).2⟩

theorem band_interval : Set.uIcc e.P.lowEdge e.P.highEdge ⊆ e.P.band := by
  rw [Set.uIcc_of_le h.edge_order]
  intro _ g
  apply LEstd.of_le
  rw [abs_le]
  obtain ⟨g, k⟩ := g
  unfold Pier.lowEdge at g
  unfold Pier.highEdge at k
  constructor <;> karith [g, k]

omit h in
theorem band_near {v w} (hv : v ∈ e.P.band) (k : High 0 (w - v)) :
    w ∈ e.P.band :=
  (LEstd.of_high (k.of_abs_le (by
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (w-rp) (v-rp)))).trans hv

/-! ## Angular control -/

omit h in
theorem dot_lat {x} (k : lat x ≤ 0.01) : x ⬝ᵥ x ≤ 1.001 * lat x ^ 2 := by
  have f : lat x ^ 2 ≤ 0.0001 := by
    karith [k, k * lat_nonneg x]
  karith [lat_sq x, Gnomon.dot_nonneg x, f * Gnomon.dot_nonneg x]

theorem dot_cone {x} (hx : x ∈ e.cone) : x ⬝ᵥ x ≤ (0.41 * e.P.p)^2 := by
  have k : lat x ≤ 0.401 * e.P.p := by
    karith [LEstd.loose hx h.pStd.dust, h.pStd.pos]
  have f := dot_lat (x := x) (by karith [k, h.p_hi])
  karith [f, k * lat_nonneg x, k * h.pStd.pos, sq_nonneg e.P.p]

theorem cone_of_dot {x} (k : x ⬝ᵥ x ≤ (0.4 * e.P.p)^2) : x ∈ e.cone :=
  LEstd.of_le ((sq_le_sq₀ (lat_nonneg x) (by karith [h.pStd.pos])).mp ((lat_small x).trans k))

theorem cone_price {x} (hx : x ∈ e.cone) : Price 0 x := by
  have k := h.dot_cone hx
  simp only [dotProduct, Fin.sum_univ_two] at k
  have j : (0.41 * e.P.p)^2 ≤ 1 := by
    karith [h.p_hi, h.p_hi * h.pStd.pos]
  intro i
  apply price_of_abs_le_one
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs]
  revert i
  rw [Fin.forall_fin_two]
  constructor <;> karith [j, k, sq_nonneg (x 0), sq_nonneg (x 1)]

theorem pad_price {y} (hy : y ∈ e.pad) : Price 0 (ksp y) := by
  intro i
  fin_cases i
  · exact (h.cone_price hy.2).apply 0
  · exact (h.cone_price hy.2).apply 1
  · exact (h.rad_price hy).price

end Ready
end Port

section Latitude

variable [AxK.Theory]

theorem cyl_scaled (x : KV 2) (t) {r : K} (hr : 0 ≤ r) :
    AxK.cylrad (ktx t (r • unit x)) = r * lat x := by
  apply (sq_eq_sq₀ (AxK.cylrad_nonneg _) (mul_nonneg hr (lat_nonneg x))).mp
  rw [AxK.cylrad_sq, mul_pow, lat, mul_pow, K.sq_sqrt (Gnomon.dot_nonneg x)]
  simp only [dotProduct, Fin.sum_univ_two]
  change (r * (factor x * x 0))^2 + (r * (factor x * x 1))^2 = _
  karith

theorem lat_gap {x y : KV 2} (h : High 0 (y - x)) : High 0 (lat y - lat x) := by
  have f (z) : lat z = AxK.cylrad (ktx 0 (unit z)) := by
    simpa only [one_smul, one_mul] using (cyl_scaled z 0 zero_le_one).symm
  obtain ⟨p, k, h⟩ := h
  rw [f y, f x]
  refine ⟨p, k, AxK.price_cylrad_sub ?_⟩
  rw [← ktx_sub, sub_self]
  exact Price.zero.ktx (Gnomon.price_unit_sub h)

theorem u_embed (b) {y : KV 4} (hy : 0 < y 3) : u (embed b y) = lat (q y) := by
  have g (z) : AxK.cylrad (isom b z) = AxK.cylrad z := by
    cases b
    · rfl
    · exact AxK.cylrad_rev z
  rw [u, Gnomon.srad_embed b hy.le, embed, g, cyl_scaled _ _ hy.le,
    mul_div_cancel_left₀ _ hy.ne']

theorem isom_embed_pos (b) {y : KV 4} (hy : 0 < y 3) : 0 < isom b (embed b y) 3 := by
  rw [embed, Gnomon.isom_isom]
  change 0 < y 3 * (factor _ * 1)
  rw [mul_one]
  exact mul_pos hy (Gnomon.factor_pos _)

theorem u_shift (x t) : u (AxK.shiftT t x) = u x := by
  rw [u, u, AxK.cylrad_shiftT, AxK.srad_shiftT]

theorem Pier.R_shift (P : Pier) (x t) : P.R (AxK.shiftT t x) = P.R x := by
  rw [Pier.R, Pier.R, AxK.srad_shiftT]

theorem Pier.slab_shift {P : Pier} {x} (hx : x ∈ P.slab) (t) :
    AxK.shiftT t x ∈ P.slab :=
  ⟨by rw [P.R_shift]; exact hx.1, by rw [u_shift]; exact hx.2⟩

end Latitude

namespace Port

variable {e : Port}

section
variable [AxK.Theory]

theorem cone_near {x y} (hx : x ∈ e.cone) (k : High 0 (y - x)) :
    y ∈ e.cone :=
  (LEstd.of_high (lat_gap k)).trans hx

theorem pad_near {y} (hy : y ∈ e.pad) : e.box 0 y ⊆ e.pad :=
  fun _ hz => ⟨Ready.band_near hy.1 hz.2, cone_near hy.2 (Gnomon.q_close hz.1)⟩

theorem outside_near {y} (hy : y ∈ e.outside) : e.box 0 y ⊆ e.outside :=
  fun _ hz => ⟨pad_near hy.1 hz, hy.2.trans
    (LEstd.of_high (lat_gap (Gnomon.q_close (by
      obtain ⟨k, _⟩ := hz
      rw [mem_disc, ← neg_sub]
      exact k.neg))))⟩

theorem r_coords (e : Port) (b) (x) : e.r (coords b x) = e.P.R x := by
  rw [r, Gnomon.coords_r, Pier.R]

end

namespace Ready

variable (h : e.Ready)
include h

/-! ## Chart comparison -/

theorem slab_radius {x} (hx : x ∈ e.P.slab) :
    2.99 ≤ AxK.srad x ∧ AxK.srad x ≤ 3.01 :=
  h.radial_bounds hx.1

theorem slab_u {x} (hx : x ∈ e.P.slab) : u x ≤ 0.01 := by
  karith [hx.2.loose StdPos.one.dust, h.p_hi]

variable [AxK.Theory]

theorem R_embed (b) {y} (hy : y ∈ e.pad) : e.P.R (embed b y) = e.r y := by
  rw [Pier.R, Gnomon.srad_embed b (h.rad_pos hy).le, r]

theorem slab_price {x} (hx : x ∈ e.P.slab) : Price 0 (ksp x) :=
  AxK.price_srad_iff.mp (h.radial_price hx.1).price

theorem slab_vertical {x} (hx : x ∈ e.P.slab) : 2 ≤ |x 3| := by
  obtain ⟨a, b⟩ := h.slab_radius hx
  have j := (div_le_iff₀ (show 0 < AxK.srad x by karith [a])).mp (h.slab_u hx)
  have k : AxK.cylrad x ≤ 1 := by karith [j, b]
  apply (sq_le_sq₀ (by karith : (0:K) ≤ 2) (abs_nonneg _)).mp
  rw [sq_abs]
  karith [k, k * AxK.cylrad_nonneg x, AxK.srad_sq' x, a, a * AxK.srad_nonneg x]

theorem vertical_low {x} (hx : x ∈ e.P.slab) : Low 0 (x 3) :=
  ExactPrice.one.low.of_abs_le (by rw [abs_one]; karith [h.slab_vertical hx])

theorem slab_embed (b) {y} (hy : y ∈ e.pad) : embed b y ∈ e.P.slab :=
  ⟨by rw [h.R_embed b hy]; exact hy.1, by rw [u_embed b (h.rad_pos hy)]; exact hy.2⟩

theorem outer_embed (b) {y} (hy : y ∈ e.pad) :
    embed b y ∈ e.P.lines.active ↔ y ∈ e.outside := by
  rw [h.line.active (h.slab_embed b hy), u_embed b (h.rad_pos hy)]
  exact (and_iff_right hy).symm

theorem pad_coords {x b} (hx : x ∈ e.P.slab) (k : 0 < isom b x 3) : coords b x ∈ e.pad := by
  have j : 0 < coords b x 3 := by rw [Gnomon.coords_r]; karith [h.slab_radius hx]
  refine ⟨by rw [r_coords]; exact hx.1, ?_⟩
  change lat _ ≤ₛ _
  rw [← u_embed b j, Gnomon.embed_coords k]
  exact hx.2

theorem exists_side {x} (hx : x ∈ e.P.slab) : ∃ b, 0 < isom b x 3 := by
  rcases (h.vertical_low hx).ne_zero.lt_or_gt with k|k
  · exact ⟨true, neg_pos.mpr k⟩
  · exact ⟨false, k⟩

theorem exists_embed {x} (hx : x ∈ e.P.slab) : ∃ b, ∃ y ∈ e.pad, embed b y = x :=
  let ⟨b, k⟩ := h.exists_side hx
  ⟨b, _, h.pad_coords hx k, Gnomon.embed_coords k⟩

theorem dot_hall {b y} (hy : y ∈ e.pad) (k : embed b y ∈ e.P.hall 17) :
    q y ⬝ᵥ q y ≤ (0.34 * e.P.p)^2 := by
  have i := h.hall.extent k
  rw [u_embed b (h.rad_pos hy)] at i
  karith [dot_lat (x := q y) (by karith [i, h.p_hi]), i * lat_nonneg (q y),
    i * h.pStd.pos, sq_nonneg e.P.p]

theorem embed_maps_box {p : ℝ} (hp : 0 ≤ p) (b) {y} (hy : y ∈ e.pad) :
    Set.MapsTo (embed b) (e.box p y) (e.P.box p (embed b y)) := by
  intro z hz
  refine ⟨?_, ?_⟩
  · obtain ⟨_, g, k⟩ := hz.1
    exact ⟨_, g, Gnomon.price_embed_sub b (h.rad_price hy).price k⟩
  · rw [h.R_embed b (pad_near hy (e.box_mono hp hz)), h.R_embed b hy]
    exact hz.2

theorem coords_maps_box {p : ℝ} (hp : 0 ≤ p) (b) {x} (hx : x ∈ e.P.slab) :
    Set.MapsTo (coords b) (e.P.box p x) (e.box p (coords b x)) := by
  intro z hz
  refine ⟨?_, ?_⟩
  · have k := h.vertical_low hx
    have l : Low 0 (z 3) := by
      rw [← add_sub_cancel (x 3) (z 3)]
      exact k.add ((hz.1.mono hp).apply 3)
    obtain ⟨_, g, r⟩ := hz.1
    exact ⟨_, g, Gnomon.price_coords_sub b k l (h.slab_price hx) r⟩
  · rw [r_coords, r_coords]
    exact hz.2

theorem side_near {x b z} (hx : x ∈ e.P.slab) (k : 0 < isom b x 3) (hz : High 0 (z - x)) :
    0 < isom b z 3 := by
  have w := abs_lt.mp (StdPos.one.exceeds (show High 0 (z 3 - x 3) from hz.apply 3))
  cases b
  · change 0 < x 3 at k
    change 0 < z 3
    karith [w, h.slab_vertical hx, abs_of_pos k]
  · change 0 < -(x 3) at k
    change 0 < -(z 3)
    karith [w, h.slab_vertical hx, abs_of_neg (neg_pos.mp k)]

theorem slab_near {x} (hx : x ∈ e.P.slab) : e.P.box 0 x ⊆ e.P.slab := by
  intro z hz
  obtain ⟨b, k⟩ := h.exists_side hx
  rw [← Gnomon.embed_coords (h.side_near hx k hz.1)]
  exact h.slab_embed b (pad_near (h.pad_coords hx k)
    (h.coords_maps_box le_rfl b hx hz))

end Ready
end Port

/-! ## Stability of the required zones -/

namespace Pier

variable {P : Pier}

theorem box_mono {p p'} {x} (h : p ≤ p') : P.box p' x ⊆ P.box p x :=
  fun _ k => ⟨k.1.mono h, k.2.mono h⟩

theorem box_symm {p x z} (h : z ∈ P.box p x) : x ∈ P.box p z :=
  ⟨by rw [← neg_sub]; exact h.1.neg, by rw [← neg_sub]; exact h.2.neg⟩

theorem box_trans {p x y} (h : y ∈ P.box p x) : P.box p y ⊆ P.box p x := by
  intro _ k
  constructor
  · rw [← sub_add_sub_cancel _ y x]
    exact k.1.add h.1
  · rw [← sub_add_sub_cancel _ (P.R y)]
    exact k.2.add h.2

theorem box_self {p x} : x ∈ P.box p x := ⟨by simp, by simp⟩

theorem hall_mono {a a'} (h : a ≤ a') : P.hall a ⊆ P.hall a' :=
  fun _ k => ⟨k.1, k.2.trans (LEstd.real h)⟩

theorem cold_mono {a a'} (h : a ≤ a') : P.cold a ⊆ P.cold a' :=
  fun _ k => ⟨k.1, k.2.trans (LEstd.real h)⟩

theorem behind_mono {a a'} (h : a ≤ a') : P.behind a' ⊆ P.behind a :=
  fun _ k => ⟨k.1, (LEstd.real h).trans k.2⟩

theorem cold_not_behind {a a' x} (hx : x ∈ P.cold a) (h : a < a') : x ∉ P.behind a' :=
  fun k => h.not_ge (k.2.trans hx.2).real_le

theorem cold_of_not {a x} (hx : x ∈ P.slab) (k : x ∉ P.behind a) : x ∈ P.cold a :=
  ⟨hx, LEstd.of_le (le_of_not_gt fun h => k ⟨hx, LEstd.of_le h.le⟩)⟩

end Pier

namespace Port
variable {e : Port}

theorem box_symm {p x z} (h : z ∈ e.box p x) : x ∈ e.box p z :=
  ⟨by rw [← neg_sub]; exact h.1.neg, by rw [← neg_sub]; exact h.2.neg⟩

theorem box_self {p x} : x ∈ e.box p x := ⟨by simp, by simp⟩

namespace Ready

variable (h : e.Ready)
include h

theorem disc_box (p x) : disc (p + e.spin) x ⊆ e.box p x := by
  intro z hz
  rw [mem_disc] at hz
  refine ⟨hz.mono (by karith [h.spin_pos]), ?_⟩
  rw [r, r, ← sub_div, sub_sub_sub_cancel_right]
  exact ((hz.apply 3).div h.s_price.low).mono (add_sub_cancel_right ..).ge

theorem wide_box (p x) : WideZ (e.box p x) :=
  ⟨_, fun _ k => Set.Subset.trans (h.disc_box _ _) (e.box_trans k)⟩

variable [AxK.Theory]

theorem wide_pad : WideZ e.pad :=
  ⟨_, fun _ k => Set.Subset.trans (h.disc_box _ _) (pad_near k)⟩

theorem wide_outside : WideZ e.outside :=
  ⟨_, fun _ k => Set.Subset.trans (h.disc_box _ _) (outside_near k)⟩

theorem disc_cart (p x) : disc (p + e.spin) x ⊆ e.P.box p x := by
  intro z hz
  rw [mem_disc] at hz
  refine ⟨hz.mono (by karith [h.spin_pos]), ?_⟩
  rw [Pier.R, Pier.R, ← sub_div, sub_sub_sub_cancel_right]
  have w : High (p + e.spin) (AxK.srad z - AxK.srad x) :=
    let ⟨_, g, k⟩ := hz; ⟨_, g, AxK.price_srad_sub k⟩
  exact (w.div h.s_price.low).mono (add_sub_cancel_right ..).ge

theorem hall_near {a x} (hx : x ∈ e.P.hall a) :
    e.P.box e.A x ⊆ e.P.hall a := by
  intro z k
  have g := h.slab_near hx.1 (Pier.box_mono h.A_pos.le k)
  exact ⟨g, (h.hall.meter.fade hx.1 g k.1 k.2).trans hx.2⟩

theorem cold_near {a x} (hx : x ∈ e.P.cold a) :
    e.P.box e.A x ⊆ e.P.cold a := by
  intro z k
  have g := h.slab_near hx.1 (Pier.box_mono h.A_pos.le k)
  exact ⟨g, (h.depth.beta.fade hx.1 g k.1 k.2).trans hx.2⟩

theorem behind_near {a x} (hx : x ∈ e.P.behind a) :
    e.P.box e.A x ⊆ e.P.behind a := by
  intro z k
  have g := h.slab_near hx.1 (Pier.box_mono h.A_pos.le k)
  have m := Pier.box_symm k
  exact ⟨g, hx.2.trans (h.depth.beta.fade g hx.1 m.1 m.2)⟩

theorem hall_shift {a x} (hx : x ∈ e.P.hall a) (t) : AxK.shiftT t x ∈ e.P.hall a :=
  ⟨Pier.slab_shift hx.1 t, (h.hall.meter.shift hx.1 t).trans hx.2⟩

theorem cold_shift {a x} (hx : x ∈ e.P.cold a) (t) : AxK.shiftT t x ∈ e.P.cold a :=
  ⟨Pier.slab_shift hx.1 t, (h.depth.beta.shift hx.1 t).trans hx.2⟩

theorem behind_shift {a x} (hx : x ∈ e.P.behind a) (t) : AxK.shiftT t x ∈ e.P.behind a := by
  have k := Pier.slab_shift hx.1 t
  have f := h.depth.beta.shift k (-t)
  rw [← AxK.shiftT_add, neg_add_cancel, AxK.shiftT_zero] at f
  exact ⟨k, hx.2.trans f⟩

end Ready
end Port

/-! ## Scaling -/

/-- The outward radial basis vector (spherical). -/
def ray : KV 4 := Pi.single 3 1

theorem price_ray : Price 0 ray := Gnomon.price_single _

@[simp] theorem ray_three : ray 3 = 1 := rfl

@[simp] theorem withRad_three (y r) : withRad y r 3 = r := rfl

@[simp] theorem withRad_withRad (y r s) : withRad (withRad y r) s = withRad y s := by
  simp only [withRad, pt_0, q_pt]

theorem pt_sub (t t' x x' r r') :
    pt t x r - pt t' x' r' = pt (t - t') (x - x') (r - r') := by
  funext i; fin_cases i <;> rfl

theorem withRad_add_ray (y r v) : withRad y (r + v) = withRad y r + v • ray := by
  funext i
  fin_cases i
  · exact ((congrArg (y 0 + ·) (mul_zero v)).trans (add_zero _)).symm
  · exact ((congrArg (y 1 + ·) (mul_zero v)).trans (add_zero _)).symm
  · exact ((congrArg (y 2 + ·) (mul_zero v)).trans (add_zero _)).symm
  · exact (congrArg (r + ·) (mul_one v)).symm

section

variable {p : ℝ} {t r : K} {x : KV 2}

theorem price_pt (ht : Price p t) (hx : Price p x) (hr : Price p r) :
    Price p (pt t x r) := by
  intro i
  fin_cases i
  · exact ht
  · exact hx.apply 0
  · exact hx.apply 1
  · exact hr

theorem high_pt (ht : High p t) (hx : High p x) (hr : High p r) :
    High p (pt t x r) := by
  apply high_pi_iff.mpr
  intro i
  fin_cases i
  · exact ht
  · exact hx.apply 0
  · exact hx.apply 1
  · exact hr

theorem disc_rad {y z : KV 4} (k : z ∈ disc p y) (g : High p (r - t)) :
    withRad z r ∈ disc p (withRad y t) := by
  rw [mem_disc, withRad, withRad, pt_sub]
  exact high_pt (High.apply k 0) (Gnomon.q_close k) g

end

section Arc

variable {t r : K → K} {x : K → KV 2} {y : K → KV 4}

theorem arc_q (hy : Arc y) : Arc (fun u => q (y u)) :=
  Gnomon.hol_q hy (Set.mapsTo_univ ..)

theorem arc_pt (ht : Arc t) (hx : Arc x) (hr : Arc r) :
    Arc (fun u => pt (t u) (x u) (r u)) := by
  intro i
  fin_cases i
  · exact ht
  · exact hx.apply 0
  · exact hx.apply 1
  · exact hr

theorem arc_rad (hy : Arc y) (hr : Arc r) :
    Arc (fun u => withRad (y u) (r u)) :=
  arc_pt (hy.apply 0) (arc_q hy) hr

end Arc

section Lifts

variable {A B : Type} [Reps A B] {U : Set A} {t r : A → K} {x : A → KV 2} {y : A → KV 4}

theorem liftsOn_q (hy : LiftsOn y U) : LiftsOn (fun u => q (y u)) U :=
  Gnomon.lifts_q.comp hy (Set.mapsTo_univ ..)

theorem liftsOn_pt (ht : LiftsOn t U) (hx : LiftsOn x U) (hr : LiftsOn r U) :
    LiftsOn (fun u => pt (t u) (x u) (r u)) U := by
  apply LiftsOn.pi
  intro i
  fin_cases i
  · exact ht
  · exact hx.apply 0
  · exact hx.apply 1
  · exact hr

theorem liftsOn_rad (hy : LiftsOn y U) (hr : LiftsOn r U) :
    LiftsOn (fun u => withRad (y u) (r u)) U :=
  liftsOn_pt (hy.apply 0) (liftsOn_q hy) hr

end Lifts

namespace Port

variable (e : Port)

/-- Decode a spherical point written with scaled radius. -/
def thin (x : KV 4) := e.setR x (x 3)

def expand (y : KV 4) := withRad y (e.r y)

@[simp] theorem thin_rad (x v) :
    e.thin (withRad x v) = e.setR x v := withRad_withRad ..

theorem thin_add (x v) :
    e.thin (x + v) = e.thin x + withRad v (e.P.s * v 3) := by
  simp only [thin, setR, Pi.add_apply, mul_add, ← add_assoc]
  funext i
  fin_cases i <;> rfl

theorem hol_thin {U} : Hol e.thin U :=
  fun _ ha _ => arc_rad ha ((Arc.const _).add ((Arc.const _).mul (ha.apply 3)))

theorem lifts_thin : Lifts e.thin :=
  liftsOn_rad .id ((LiftsOn.const _).add ((LiftsOn.const _).mul (LiftsOn.id.apply 3)))

theorem hol_r {U} : Hol e.r U := by
  unfold r
  simp only [div_eq_mul_inv]
  exact ((Hol.id.apply 3).sub (.const _)).mul (.const _)

theorem lifts_r : Lifts e.r := by
  unfold r
  simp only [div_eq_mul_inv]
  exact ((LiftsOn.id.apply 3).sub (.const _)).mul (.const _)

theorem hol_expand {U} : Hol e.expand U :=
  fun _ ha k => arc_rad ha (e.hol_r ha k)

theorem lifts_expand : Lifts e.expand := liftsOn_rad .id e.lifts_r

theorem expand_disc {p} {y z} (k : z ∈ e.box p y) :
    e.expand z ∈ disc p (e.expand y) := disc_rad k.1 k.2

namespace Ready

variable {e} (h : e.Ready)
include h

theorem r_thin (x) : e.r (e.thin x) = x 3 := h.r_setR ..

theorem expand_thin (x) : e.expand (e.thin x) = x := by
  rw [expand, h.r_thin, thin, setR, withRad_withRad, withRad_self]

theorem thin_expand (y) : e.thin (e.expand y) = y := by
  rw [expand, thin_rad, h.setR_r]

theorem expand_setR (y v) : e.expand (e.setR y v) = withRad y v := by
  rw [expand, h.r_setR, setR, withRad_withRad]

theorem thin_box {p x z} (k : z ∈ disc p x) : e.thin z ∈ e.box p (e.thin x) := by
  have a : High p (z 3 - x 3) := High.apply k 3
  refine ⟨disc_rad k ?_, by rw [h.r_thin, h.r_thin]; exact a⟩
  rw [add_sub_add_left_eq_sub, ← mul_sub]
  exact (h.s_high.price.mul_high a).mono (zero_add _).ge

end Ready

theorem dif_thin (x v) :
    difZ e.thin x v = withRad v (e.P.s * v 3) := by
  refine Eq.trans (difZ_congr_line ?_) (difZ_id (e.thin x) _)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [thin_add, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  congr 1
  funext i
  fin_cases i <;> rfl

theorem dif_thin_ray (x) : difZ e.thin x ray = e.P.s • ray := by
  rw [dif_thin]
  funext i
  fin_cases i
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm
  · exact (mul_zero _).symm
  · rfl

theorem dif_r (y v) : difZ e.r y v = v 3 / e.P.s := by
  refine Eq.trans (difZ_congr_line ?_) (difZ_id (e.r y) _)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [r, r, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  karith

theorem setR_add (y u v) : e.setR y (u+v) = e.setR y u + v • e.P.s • ray := by
  rw [setR, setR, mul_add, ← add_assoc, withRad_add_ray, smul_smul, mul_comm v e.P.s]

theorem dif_setR (y u) :
    difZ (e.setR y) u 1 = e.P.s • ray := by
  refine Eq.trans (difZ_congr_line ?_) (difZ_id (e.setR y u) _)
  refine Filter.Eventually.of_forall fun t => ?_
  rw [smul_eq_mul, mul_one, setR_add]

/-! ## Map from scaled-radius coordinates to Cartesian -/

/-- Chart map with radius scaled. -/
def point (b : Bool) (x : KV 4) := embed b (e.thin x)

section
variable [AxK.Theory] [ArcTheory]

theorem hol_point (h : e.Ready) (b) (x) : Hol (e.point b) (disc 0 x) :=
  (Gnomon.hol_embed b (e.thin x)).comp e.hol_thin (fun _ k => (h.thin_box k).1)

omit [ArcTheory] in
theorem lifts_point (b) : Lifts (e.point b) :=
  (Gnomon.lifts_embed b).comp e.lifts_thin (Set.mapsTo_univ ..)

theorem dif_point (b x v) :
    difZ (e.point b) x v = difZ (embed b) (e.thin x) (withRad v (e.P.s * v 3)) := by
  rw [← e.dif_thin x v]
  exact HolAt.difZ_comp ⟨0, Gnomon.hol_embed ..⟩ ⟨0, e.hol_thin⟩ v

namespace Ready
variable {e} (h : e.Ready)
include h

theorem dr_embed (b) {y} (hy : y ∈ e.pad) (v) :
    AxK.dr (embed b y) ⬝ᵥ difZ (embed b) y v = v 3 := by
  have g : HolAt AxK.srad (embed b y) :=
    ⟨0, AxK.hol_srad (by
      rw [Gnomon.srad_embed b (h.rad_pos hy).le]
      exact (h.rad_price hy).low)⟩
  have gp : 0 < AxK.srad (embed b y) := by
    rw [Gnomon.srad_embed b (h.rad_pos hy).le]
    exact h.rad_pos hy
  rw [← AxK.difZ_srad gp, ← g.difZ_comp ⟨0, Gnomon.hol_embed b y⟩]
  refine (difZ_congr ?_ v).trans (Gnomon.dif_coord 3 y v)
  exact Filter.mem_of_superset (f := nhdsZ y) (h.wide_pad.near hy)
    (fun _ k => Gnomon.srad_embed b (h.rad_pos k).le)

theorem dr_point (b) {x} (hx : e.thin x ∈ e.pad) (v) :
    (AxK.dr (e.point b x) ⬝ᵥ difZ (e.point b) x v) / e.P.s = v 3 := by
  rw [dif_point, point, h.dr_embed b hx, withRad_three, mul_div_cancel_left₀ _ h.s_pos.ne']

theorem price_dif_point (b) {x v} (hx : e.thin x ∈ e.pad) (hv : Price 0 v) :
    Price 0 (difZ (e.point b) x v) := by
  rw [dif_point, ← Gnomon.jac_dif ⟨0, Gnomon.hol_embed ..⟩]
  have a := Gnomon.price_jac_embed b (h.rad_price hx).price
  have g := (h.s_high.price.mul (hv.apply 3)).mono (add_zero _).ge
  exact (a.mulVec (price_pt (hv.apply 0) (Gnomon.price_q hv.ksp) g)).mono (add_zero _).ge

theorem dif_ray (b) {y} (hy : y ∈ e.pad) :
    difZ (embed b) y ray = AxK.dr (embed b y) := by
  have z : dUnit (q y) (q ray) = 0 := by
    have zr : q ray = 0 := by funext i; fin_cases i <;> rfl
    have zr' : vec3 (0:K) 0 0 = 0 := by funext i; fin_cases i <;> rfl
    simp only [zr, dUnit, Pi.zero_apply, zr', smul_zero, dotProduct_zero, mul_zero, zero_smul, sub_zero]
  have r : ray 0 = 0 := rfl
  have w (b z) : AxK.dr (isom b z) = isom b (AxK.dr z) := by
    cases b
    · rfl
    · exact AxK.dr_rev _
  rw [Gnomon.dif_embed, dEmbed, r, mul_zero, z, smul_zero, add_zero, ray_three, one_smul]
  rw [embed, w, AxK.dr, Gnomon.srad_scaled _ _ (h.rad_pos hy).le, ksp_ktx,
    inv_smul_smul₀ (h.rad_pos hy).ne']

theorem dif_point_ray (b) {x} (hx : e.thin x ∈ e.pad) :
    difZ (e.point b) x ray = e.P.s • AxK.dr (e.point b x) := by
  have f : HolAt (embed b) (e.thin x) := ⟨0, Gnomon.hol_embed ..⟩
  rw [dif_point, ← e.dif_thin x, dif_thin_ray, f.difZ_dir_smul, h.dif_ray b hx]
  rfl

end Ready
end
end Port

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Room.Polaris
