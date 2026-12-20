module

public import OAI.NumberTheory.BSD.C02.Courier.Harmonica
public import OAI.NumberTheory.BSD.C02.Chime.Tolls
public import OAI.NumberTheory.RankCircuits.Spectrum.Arena
import OAI.NumberTheory.BSD.C02.Courier.Copy
import OAI.NumberTheory.RankCircuits.Place.Basic
import OAI.NumberTheory.RankCircuits.Virtual.Charge

/-!
# Horizontal sensors and bit tests

For arenas we need two-way exact sensing of slab norms and a
finite-subset bit decoder. For shifted sensor additions we pay for
the horizontal first moment times shift, restricted to the region of
positive new demand.
-/

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Courier.Concert

open RankCircuits hiding Config
open Spectrum Mill Bell Timbre Set
open scoped RealInnerProductSpace

attribute [local instance 2000] sigRing sigAdd sigAlg sigMod

variable {p : Nat.Primes} {α : Type} {b : Sound p α} {x : ℝ}

/-- Spectral norm readout. -/
@[expose] public def level [Timbre] (b : Sound p α) (x : ℝ) (w : Wd p α) :=
  ‖play b (spot x) (song w)‖

section
variable [Timbre]

public lemma level_cut (b : Sound p α) (x : ℝ) (w : Wd p α)
    (F : Frame scene) {U} (h : IsCell U) :
    level b x (w.cut F U h) =
      ‖(model b (spot x)).act.e F U (play b (spot x) (song w))‖ := by
  unfold level play song
  rw [Term.ofWord, Term.eval]

public lemma level_leaf (b : Sound p α) (x) (f)
    (F : Frame scene) {U} (h : IsCell U) :
    level b x ((Word.leaf f).cut F U h) =
      ‖(model b (spot x)).act.e F U (val b (spot x) f)‖ := by
  rw [level_cut]
  unfold play song
  rw [Term.ofWord, Term.eval, id]

end

/-! ## Core strokes -/

public abbrev stroke (F : Frame scene) (r : ℝ) := r • F.H

public lemma stroke_site (F : Frame scene) (r) :
    F.site (stroke F r) = loc (spot r) := by
  have e : stroke F r = Scene.xy r 0 := by
    simp [stroke, Frame.H, Scene.up, Scene.xy, ← WithLp.toLp_smul]
  rw [e]
  exact F.apt.site_xy_zero r

public lemma stroke_inner (F : Frame scene) (r) (q : F.M) :
    ⟪stroke F r, q⟫ = r * q.fst := by
  rw [stroke, real_inner_smul_left, F.inner_H]

lemma emit (F : Frame scene) (x y) :
    shift (spot x) (F.site (stroke F (y-x))) = scene.core y := by
  rw [stroke_site, shift_loc, spot_sub, sub_add_cancel]
  rfl

/-! ## Finite probe criterion for copying bits -/

lemma cover (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) (a : ℝ) :
    ∃ bs : Finset Band, ∀ r, d*r ∈ Icc (2*ε) a →
      ∃ i ∈ bs, r ∈ Ioo i.a i.b ∧ d*r < d*i.a + ε := by
  let U (i : Band) := Ioo i.a i.b ∩ {r | d*r < d*i.a + ε}
  have op i : IsOpen (U i) := isOpen_Ioo.inter
    (isOpen_lt (by fun_prop) continuous_const)
  let K := Icc (2*ε/d) (a/d)
  have cov : K ⊆ ⋃ i, U i := by
    intro r hr
    have rp : 0 < r := (show 0 < 2*ε/d by positivity).trans_le hr.1
    obtain ⟨s, lo, hi⟩ := exists_between
      (max_lt rp ((div_lt_iff₀ hd).mpr (by linarith) : (d*r - ε)/d < r))
    obtain ⟨sp, l⟩ := max_lt_iff.mp lo
    rw [div_lt_iff₀ hd] at l
    obtain ⟨t, ht⟩ := exists_gt r
    exact mem_iUnion.mpr ⟨⟨s, t, sp, hi.trans ht⟩, ⟨hi, ht⟩,
      show d*r < d*s + ε by linarith only [l]⟩
  obtain ⟨bs, hbs⟩ := isCompact_Icc.elim_finite_subcover U op cov
  refine ⟨bs, fun r hr => ?_⟩
  rw [mul_comm d r] at hr
  have rk : r ∈ K := ⟨(div_le_iff₀ hd).mpr hr.1, (le_div_iff₀ hd).mpr hr.2⟩
  obtain ⟨i, hi, hir⟩ := mem_iUnion₂.mp (hbs rk)
  exact ⟨i, hi, hir⟩

public lemma bit_tests [Timbre] [Charges] (p : Nat.Primes) (F : Frame scene)
    (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) :
    ∃ bs : Finset Band, ∀ {α : Type} [Finite α]
      {b : Sound p α} {x} {z : α → Bool},
      b.Absorbs (record p z (scene.core x)) →
      (∀ i ∈ bs,
        level b x
          ((Word.leaf (fun j => if z j then 1 else 0)).cut F (F.slab i) (F.slab_cell i)) ≤
          Real.exp (ε - d*i.a)) →
      b * record p z (scene.core (x+d)) ≤ b * cash ε := by
  obtain ⟨a, ha⟩ := bit F (stroke F d) (h := 2*ε) (by positivity) he
  obtain ⟨bs, hbs⟩ := cover d ε hd he a
  use bs
  intro α _ b x z hz tests
  rw [← emit F x, add_sub_cancel_left]
  refine ha z b (spot x) hz fun q hq => ?_
  rw [stroke_inner] at hq ⊢
  obtain ⟨i, hi, hqi, pay⟩ := hbs q.fst hq
  refine ⟨F.slab i, F.slab_cell i, hqi, ?_⟩
  have k := tests i hi
  rw [level_leaf] at k
  exact k.trans (Real.exp_le_exp.mpr (by linarith only [pay]))

/-! ## Solar tent sensing -/

open Lens
variable {K : Type} [Field K] {z : Sensor K α}

public abbrev Inside (z : Sensor K α) := Ioo z.minus z.plus

public lemma size_pos (hx : x ∈ Inside z) : 0 < z.size := by
  have := hx.1.trans hx.2
  unfold Sensor.minus Sensor.plus at this
  linarith

lemma slope_gap (hx : x ∈ Inside z) :
    (down z).depth < 0 ∧ 0 < (up z).depth :=
  ⟨neg_lt_zero.mpr (mul_pos (size_pos hx) z.band.pos), mul_pos (size_pos hx) z.band.pos'⟩

lemma gap (hx : x ∈ Inside z) : (down z).depth < (up z).depth :=
  (slope_gap hx).1.trans (slope_gap hx).2

lemma lo_pos (hx : x ∈ Inside z) : 0 < z.lo x :=
  div_pos (mul_pos z.band.pos (size_pos hx)) (sub_pos.mpr hx.2)

lemma lit (hx : x ∈ Inside z) {r} (h : 0 < z.tent x r) :
    r ∈ Ioo (z.lo x) (z.hi x) := by
  unfold Sensor.tent at h
  obtain ⟨a,b⟩ := lt_min_iff.mp h
  exact ⟨(div_lt_iff₀ (sub_pos.mpr hx.2)).mpr (by linarith only [a]),
    (lt_div_iff₀ (sub_pos.mpr hx.1)).mpr (by linarith only [b])⟩

lemma tent_bound (hx : x ∈ Inside z) (r) : z.tent x r ≤ z.band.b * z.size := by
  rcases le_total 0 r with h | h
  · exact min_le_of_right_le (add_le_of_nonpos_left
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.1.le) h))
  · refine min_le_of_left_le (le_trans ?_ (mul_pos z.band.pos' (size_pos hx)).le)
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr hx.2.le) h).trans (mul_pos z.band.pos (size_pos hx)).le)

lemma stroke_tent (z : Sensor K α) (F : Frame scene) (x) (q : F.M) :
    min (⟪stroke F (z.minus-x), q⟫ + (up z).depth)
        (⟪stroke F (z.plus-x), q⟫ + (down z).depth) = z.tent x q.fst := by
  rw [stroke_inner, stroke_inner, Sensor.tent, min_comm]
  simp only [mul_comm z.size, sub_eq_add_neg]

variable (v : FinEmb K p)

public abbrev ray (z : Sensor K α) (j) := v (z.read j)

section
variable [Finite α]

lemma read_ray (h : b.Absorbs (record p z.read (scene.core x))) :
    b.Absorbs (tap p (ray v z) (loc (spot x)) 0) := by
  refine h.mono (tap_le_record p _ _ _ _ (fun _ _ e => by simp [ray, e]) ?_)
  intro i
  rw [neg_zero, Real.exp_zero]
  exact finEmb_norm_le_one v _

public lemma stock_sensor [Charges] [Chime.API] (hx : x ∈ Inside z) :
    (enc v (Config.sensor z)).Stock := by
  rw [enc_as_mask v z (size_pos hx).le]
  exact stock_mask _ (.inl (gap hx))

lemma sensor_mask [Chime.API] (hx : x ∈ Inside z) (F : Frame scene) :
    enc v (Config.sensor z) = mask p (ray v z)
      ⟨shift (spot x) (F.site (stroke F (z.minus-x))), (up z).depth⟩
      ⟨shift (spot x) (F.site (stroke F (z.plus-x))), (down z).depth⟩ := by
  rw [emit, emit]
  exact enc_as_mask v z (size_pos hx).le

public lemma sun [Chime.API] [Timbre] (hx : x ∈ Inside z)
    (h : b.Absorbs (record p z.read (scene.core x)))
    (hz : b.Absorbs (enc v (Config.sensor z)))
    (F : Frame scene) (i : Band) (t) (ht : ∀ r ∈ Ioo i.a i.b, t ≤ z.tent x r) :
    level b x ((Word.leaf (ray v z)).cut F (F.slab i) (F.slab_cell i)) ≤
      Real.exp (-t) := by
  rw [sensor_mask v hx F] at hz
  rw [level_leaf]
  refine mask_sound ⟨_, read_ray v h⟩ F (F.slab_cell i) (gap hx) hz fun q hq => ?_
  rw [stroke_tent]
  exact ht _ hq

end

public abbrev loss (z : Sensor K α) (x d : ℝ) : ℝ :=
  d * max 0 (Real.log (z.hi x / z.lo x))

open Virtual (charge charge_info charge_nn)
open Momentum MeasureTheory

lemma shade (hx : x ∈ Inside z) (F : Frame scene) {d : ℝ} (hd : 0 ≤ d) :
    ∃ H, Integrable H (Λ F.M) ∧ (∫ q, H q ∂Λ F.M) ≤ loss z x d ∧
      (∀ q, 0 ≤ H q) ∧
      ∀ q, q.fst ∈ Ioo (z.lo x) (z.hi x) → H q = d * q.fst := by
  rcases lt_or_ge (z.lo x) (z.hi x) with hz | hz
  · let i : Band := ⟨_, _, lo_pos hx, hz⟩
    obtain ⟨hi, eq⟩ := charge_info (F.slab_window i) 0 d
    refine ⟨_, hi, ?_, charge_nn (fun q hq => ?_), fun q hq => ?_⟩
    · rw [eq, Virtual.fee, mul_zero, zero_add, F.moment_slab, mul_comm]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) hd
    · rw [zero_add]
      exact mul_nonneg hd (i.pos.trans hq.1).le
    · rw [charge, indicator_of_mem (show q ∈ F.slab i from hq), zero_add]
  · refine ⟨fun _ => 0, integrable_zero .., ?_, fun _ => le_rfl,
      fun _ hq => (hz.not_gt (hq.1.trans hq.2)).elim⟩
    rw [integral_zero]
    exact mul_nonneg hd (le_max_left ..)

lemma near_band {l h r : ℝ} {P : ℝ → Prop} (pl : 0 < l) (hr : r ∈ Ioo l h)
    (op : IsOpen {t | P t}) (hp : P r) :
    ∃ i : Band, l ≤ i.a ∧ i.b ≤ h ∧ r ∈ Ioo i.a i.b ∧ ∀ t ∈ Ioo i.a i.b, P t := by
  obtain ⟨u, v, _, mem, sub⟩ := exists_Icc_mem_subset_of_mem_nhds
    ((isOpen_Ioo.inter op).mem_nhds ⟨hr, hp⟩)
  rw [← mem_interior_iff_mem_nhds, interior_Icc] at mem
  have uv := mem.1.trans mem.2
  have lu := (sub (left_mem_Icc.mpr uv.le)).1.1
  exact ⟨⟨_, _, pl.trans lu, uv⟩, lu.le,
    (sub (right_mem_Icc.mpr uv.le)).1.2.le, mem,
    fun _ ht => (sub (Ioo_subset_Icc_self ht)).2⟩

variable [Chime.API] [Timbre] [Finite α]

lemma buy_sun (hx : x ∈ Inside z)
    (h : b.Absorbs (record p z.read (scene.core x)))
    (F : Frame scene) {d : ℝ} (hd : 0 ≤ d)
    (tests : Slabs (level b x) (.leaf (ray v z)) F (z.lo x) (z.hi x)
      (fun r => z.tent x r - d*r)) :
    b * enc v (Config.sensor z) ≤ b * cash (loss z x d) := by
  obtain ⟨H, hi, cost, nn, eq⟩ := shade hx F hd
  rw [sensor_mask v hx F]
  refine (mask_cost F _ _ (gap hx) (read_ray v h) (slope_gap hx).1 ?_ hi ?_).trans
    (mul_le_mul_right (cash_le cost) b)
  · use z.band.b * z.size
    rintro _ ⟨q,rfl⟩
    dsimp only
    rw [stroke_tent]
    exact tent_bound hx _
  refine .of_forall fun q => ⟨nn q, fun r hr => ?_⟩
  rw [stroke_tent] at hr
  rcases le_or_gt r 0 with le | pos
  · exact .inl le
  have bright := lit hx ((pos.trans hr).trans_le (sub_le_self _ (nn q)))
  rw [eq q bright] at hr
  obtain ⟨i, il, iu, qi, good⟩ := near_band
    (P := fun t => r < z.tent x t - d*t) (lo_pos hx) bright
    (isOpen_lt continuous_const (by unfold Sensor.tent; fun_prop)) hr
  have k := tests i il iu r (fun _ ht => (good _ ht).le)
  rw [level_leaf] at k
  exact .inr ⟨_, F.slab_cell i, qi, k⟩

public lemma free_sun (hx : x ∈ Inside z)
    (h : b.Absorbs (record p z.read (scene.core x))) (F : Frame scene)
    (tests : Slabs (level b x) (.leaf (ray v z)) F (z.lo x) (z.hi x) (z.tent x)) :
    b.Absorbs (enc v (Config.sensor z)) := by
  simpa only [loss, zero_mul, cash_zero, mul_one, Bell.Absorbs] using
    buy_sun v hx h F (d := 0) le_rfl (by simpa only [zero_mul, sub_zero])

public abbrev moved (z : Sensor K α) (d : ℝ) := { z with center := z.center + d }

omit [Chime.API] [Timbre] [Finite α] in
lemma tent_moved (z : Sensor K α) (x d t) :
    (moved z d).tent x t - d*t = z.tent x t := by
  unfold Sensor.tent Sensor.plus Sensor.minus
  dsimp only [moved]
  rw [← min_sub_sub_right]
  congr 1 <;> ring

public lemma buy_moved (hx : x ∈ Inside z)
    (h : b.Absorbs (record p z.read (scene.core x)))
    (hz : b.Absorbs (enc v (Config.sensor z)))
    (F : Frame scene) {d : ℝ} (hd : 0 ≤ d) (hy : x ∈ Inside (moved z d)) :
    b * enc v (Config.sensor (moved z d)) ≤ b * cash (loss (moved z d) x d) := by
  refine buy_sun v hy h F hd ?_
  simp_rw [tent_moved]
  intro i _ _ t ht
  exact sun v hx h hz F i t ht

end OAI.NumberTheory.BSD.C02.Courier.Concert
