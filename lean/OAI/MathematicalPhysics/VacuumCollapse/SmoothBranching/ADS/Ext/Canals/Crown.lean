module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.Walk
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomCarapace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals.RRoomHelpers
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice

/-!
# A basin behind a screen

From an inner screen point, head radially to an interior sphere,
then to the equator. Voxelizing gives the desired clearance. We also
record scale facts for use at the station.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals

set_option autoImplicit false

@[expose] public section
noncomputable section

set_option genSizeOf false
set_option genInjectivity false

section
open Ultra ZoomCalc Ell AxK

variable [Zoom] {x y : KV 4} {X Y : Hy (V 4)}

theorem reads_toeK [AxK.Theory] (r : Reads x X) : Reads (toeK x) (toe X) := by
  intro i
  fin_cases i
  · exact Reads.zero
  · exact model_cylrad trivial r
  · exact Reads.zero
  · exact (r.apply 3).abs

variable [AxK.Theory]

theorem toeK_srad (x : KV 4) : srad (toeK x) = srad x :=
  ((model_srad trivial (reads_toeK (.rep x))).congr (.of_forall (toe_srad _))).uniq
    (model_srad trivial (.rep x))

theorem dir_unit (p : 0 < srad x) : sdir x ⬝ᵥ sdir x = 1 := by
  have u := dr_dot_self p
  rw [dr, ktx_dotProduct, zero_mul, zero_add] at u
  exact u

theorem rad_lip (x y : KV 4) : |srad x - srad y| ≤ 2 * Cart.size (x-y) :=
  ((model_srad trivial (.rep x)).sub (model_srad trivial (.rep y))).abs.le
    ((Reads.ofNat 2).mul ((Reads.rep x).sub (.rep y)).size)
    (.of_forall ((abs_srad_sub ..).trans (rad_le_norm _)))

namespace Screen

variable {H : KV 3 → K} {θ gap : K} (screen : Screen θ H gap)
include screen

private theorem toe_dir_pos (p : 0 < srad x) (g : 0 ≤ x 3) :
    H (sdir (toeK x)) = H (sdir x) := by
  obtain ⟨z, e⟩ := presentK x
  have k : shiftT (x 0) (rot z (toeK x)) = x := by
    rw [toeK, abs_of_nonneg g]; exact e
  have d := congrArg dr k
  rw [dr_shiftT, dr_rot] at d
  have u := screen.axial _ z (dir_unit (x:=toeK x) ((toeK_srad _).symm ▸ p))
  change H (ksp (rot z (dr (toeK x)))) = _ at u
  rw [d, dr, ksp_ktx] at u
  exact u.symm

theorem toe_dir (p : 0 < srad x) : H (sdir (toeK x)) = H (sdir x) := by
  rcases le_total 0 (x 3) with g|g
  · exact screen.toe_dir_pos p g
  have s : srad (-x) = srad x := by rw [srad, srad, ksp_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have e := screen.toe_dir_pos (x := -x) (s.symm ▸ p) (neg_nonneg.mpr g)
  have t : toeK (-x) = toeK x := by simp [toeK, cylrad]
  rw [t, show sdir (-x) = -sdir x by rw [sdir, sdir, s, ksp_neg, smul_neg]] at e
  exact e.trans (screen.even _ (dir_unit p))

private theorem reservoir {l δ : K} :
    ∃ S : Hy (Set (V 4)), Ev (Region S) ∧ hull S ⊆ zone H l δ ∧
      ∀ x, srad x ∈ Set.Ioo 2.6 4 →
        l < srad x → srad x < 3 + H (sdir x) + δ → x ∈ kernel S := by
  obtain ⟨G, m⟩ := screen.lifts
  let R : Hy (V 4 → ℝ) := fun x =>
    3 + G ((Ax.srad (toe x))⁻¹ • sp (toe x)) + rep δ
  have rtop {x} {X : Hy (V 4)} (p : 0 < srad x) (r : Reads x X) :
      Reads (3 + H (sdir x) + δ) (R X) := by
    rw [← screen.toe_dir p]
    have q : 0 < srad (toeK x) := by rwa [toeK_srad]
    have t := reads_toeK r
    exact ((Reads.ofNat 3).add (m (dir_unit q)
      (((model_srad trivial t).inv q.ne').smul t.ksp))).add (.rep _)
  let S : Hy (Set (V 4)) :=
    {x | Ax.srad x ∈ Set.Icc 2.6 4 ∧ rep l ≤ Ax.srad x ∧ Ax.srad x ≤ R x}
  have low : Reads (2.6 : K) (fun [_] => (2.6 : ℝ)) := by
    norm_num
    exact (Reads.ofNat 13).div (.ofNat 5) (by norm_num)
  refine ⟨S, .of_forall ?_, ?_, ?_⟩

  · intro
    refine Symm.region (symm_of_spin ?_) (fun _ h => h.1)
    intro a x h
    have e : R (a.fn x) = R x := by simp only [R, toe, a.cyl, a.height]
    change Ax.srad _ ∈ _ ∧ _ ∧ _
    rw [a.srad_eq, e]
    exact h
  · rintro x ⟨X, r, g⟩
    have v := model_srad trivial r
    have p := (show (0:K) < 2.6 by norm_num).trans_le (low.le v (g.mono fun h => h.1.1))
    exact ⟨(Reads.rep l).le v (g.mono fun h => h.2.1),
      v.le (rtop p r) (g.mono fun h => h.2.2)⟩
  · rintro x ⟨a, b⟩ u t X r
    have p := (show (0:K) < 2.6 by norm_num).trans a
    have v := model_srad trivial r
    exact (((low.ev_lt v a).and (v.ev_lt (.ofNat 4) b)).and
      (((Reads.rep l).ev_lt v u).and (v.ev_lt (rtop p r) t))).mono fun g =>
      ⟨⟨g.1.1.le, g.1.2.le⟩, g.2.1.le, g.2.2.le⟩

variable {l L δ Δ h : K}

omit screen [AxK.Theory] in
private theorem radial {r t : K} {n : KV 3} (p : 0 < r) (u : n ⬝ᵥ n = 1) :
    srad (ktx t (r • n)) = r ∧ sdir (ktx t (r • n)) = n := by
  have a : srad (ktx t (r • n)) = r := by
    rw [srad, ksp_ktx, smul_dotProduct, dotProduct_smul, u, smul_eq_mul, smul_eq_mul, mul_one,
      ← sq, K.sqrt_sq p.le]
  exact ⟨a, by rw [sdir, a, ksp_ktx, inv_smul_smul₀ p.ne']⟩

private theorem ceil (p : 0 < srad x) (D : δ ≤ 0.01) : 3 + H (sdir x) + δ ≤ 3.5 :=
  (add_le_add (add_le_add le_rfl (abs_le.mp (screen.bound _ (dir_unit p))).2) D).trans (by norm_num)

private theorem floor (p : 0 < srad x) (d : -0.01 ≤ δ) : 2.9 ≤ 3 + H (sdir x) + δ :=
  le_trans (by norm_num) (add_le_add (add_le_add le_rfl (abs_le.mp (screen.bound _ (dir_unit p))).1) d)

/-- Head vertically to an interior sphere. -/
private theorem trail_zone [StairTheory] (hh : h ∈ Set.Ioc 0 0.0001)
    (Ll : 2.61 ≤ L) (Lh : L ≤ 2.8) (d : -0.01 ≤ δ) (D : δ ≤ 0.01)
    (g : x ∈ zone H L δ) :
    ∃ z, z 3 = 0 ∧ Trail h (zone H L δ) x z 200 := by
  obtain ⟨a, b⟩ := g
  have one : 1 ≤ L := (show (1:K) ≤ 2.61 by norm_num).trans Ll
  have pos := zero_lt_one.trans_le one
  have p : 0 < srad x := pos.trans_le a
  have u := dir_unit p
  let f (r : K) := ktx (x 0) (r • sdir x)
  have mid := Lh.trans (by norm_num : (2.8 : K) ≤ 2.9)
  have sph : (2.9:K) ∈ Set.Icc 1 5 := ⟨one.trans mid, by norm_num⟩
  have i : Set.uIcc (srad x) 2.9 ⊆ Set.Icc L (3 + H (sdir x) + δ) :=
    Set.uIcc_subset_Icc ⟨a, b⟩ ⟨mid, screen.floor p d⟩
  have t : Trail h (zone H L δ) (f (srad x)) (f 2.9) 100 := by
    refine trail_radial hh ⟨one.trans a, (b.trans (screen.ceil p D)).trans (by norm_num)⟩ sph u ?_
    intro r hr
    obtain ⟨v, w⟩ := i hr
    obtain ⟨e, q⟩ := radial (t:=x 0) (pos.trans_le v) u
    exact ⟨v.trans_eq e.symm, by rw [e, q]; exact w⟩
  have v : srad (f 2.9) = 2.9 := (radial (pos.trans_le mid) u).1
  obtain ⟨z, hz, -, g⟩ := trail_equator (U := zone H L δ) hh (x := f 2.9) (by rw [v]; exact sph) (fun y hy =>
    have w := hy.1.trans v
    have r := mid.trans_eq w.symm
    ⟨r, w.trans_le (screen.floor (pos.trans_le r) d)⟩)
  have start : f (srad x) = x := by simp [f, sdir, p.ne']
  rw [start] at t
  exact ⟨z, hz, (t.trans g).raise (by norm_num)⟩

private theorem basin [Canals.Theory] [StairTheory] {hr θr : Hy ℝ} (t : DawnScales h θ hr θr)
    (ll : 2.61 ≤ l) (level : gap ≤ L-l) (Lh : L ≤ 2.8)
    (d : -0.01 ≤ δ) (step : gap ≤ Δ-δ) (D : Δ ≤ 0.01) :
    ∃ W : Hy (Set (V 4)), Ev (Basin hr θr W (terminus W)) ∧
      zone H L δ ⊆ kernel W ∧ hull W ⊆ zone H l Δ := by
  have a := K.sqrt_pos.mpr t.θ_pos
  have b := screen.gap_lead
  have feePos : 0 ≤ gap := (mul_nonneg (by norm_num) a.le).trans b
  have Ll : 2.61 ≤ L := ll.trans (sub_nonneg.mp (feePos.trans level))
  have δh : δ ≤ 0.01 := (sub_nonneg.mp (feePos.trans step)).trans D
  obtain ⟨S, s, outer, inner⟩ := screen.reservoir (l:=l) (δ:=Δ)
  have sub : zone H L δ ⊆ {x | cube x (K.sqrt θ) ⊆ kernel S} := by
    rintro x ⟨m, n⟩ y g
    have p : 0 < (2.61 : K) := by norm_num
    have k := screen.ceil (p.trans_le (Ll.trans m)) δh
    have hot : |srad x - 3| ≤ 0.5 := abs_sub_le_iff.mpr ⟨
      sub_le_iff_le_add.mpr ((n.trans k).trans (by norm_num)),
      sub_le_comm.mpr ((by norm_num : (3:K)-0.5 ≤ 2.61).trans (Ll.trans m))⟩
    have osc := (abs_le.mp (screen.osc _ _ hot g)).1
    have lip := abs_le.mp ((rad_lip y x).trans
      (mul_le_mul_of_nonneg_left g (by norm_num)))
    have low : l < srad y := by linear_combination lip.1 + m + level + b + 998*a
    have upper : srad y < 3 + H (sdir y) + Δ := by
      linear_combination lip.2 + n + osc + step + 0.9*b + 898*a
    exact inner _ ⟨((show (2.6:K) ≤ 2.61 by norm_num).trans ll).trans_lt low,
      (upper.trans_le (screen.ceil (p.trans (ll.trans_lt low)) D)).trans_le (by norm_num)⟩ low upper
  obtain ⟨W, basin, sits, capture⟩ :=
    voxel (B := Set.univ) t.toScales t.infinitesimal s
      (.of_forall (symm_of_spin (fun _ _ _ => trivial)))
  refine ⟨W, basin.mono (fun g => ?_), fun x hx => capture _ ?_ (cube_center ?_),
    (hull_mono sits).trans outer⟩
  · simpa only [Set.inter_univ] using g
  · have small : h < (1/10000) := by
      simpa only [map_div₀, map_one, map_ofNat] using t.infinitesimal (1/10000) (by norm_num)
    obtain ⟨z, e, k⟩ := screen.trail_zone ⟨t.h_pos, by linarith only [small]⟩ Ll Lh d δh hx
    exact ⟨z, e, (fun _ _ _ _ => .of_forall trivial), _, k.mono sub⟩
  · exact mul_nonneg a.le (K.sqrt_nonneg _)

end Screen

omit [AxK.Theory] in
private theorem sync_time {W W' : Hy (Set (V 4))}
    (w : Ev (Region W)) (time : Ev (∀ t, Set.MapsTo (Ax.shiftT t) W' W'))
    (sub : hull W ⊆ kernel W') : Ev (W ⊆ W') := by
  refine ev_forall.mpr fun X => ev_imp.mpr fun m => ?_
  let Y : Hy (V 4) := Ax.shiftT (-X 0) X
  have n : Ev (Y ∈ W) := (w.and m).mono fun g => g.1.time _ g.2
  obtain ⟨y, r⟩ := bounded (X:=Y) (Reads.ofNat 4) ((w.and n).mono fun g => by
    have z : Y 0 = 0 := add_neg_cancel _
    have e : rad Y = Ax.srad Y := by
      rw [← sq_eq_sq₀ (rad_nonneg _) (Ax.srad_nonneg _), rad_sq4, z]; ring
    exact (norm_le_rad _).trans (e.trans_le (g.1.radial _ g.2).2))
  exact (time.and (sub ⟨_, r, n⟩ r)).mono fun g => by
    have v : Ax.shiftT (X 0) (Ax.shiftT (-X 0) X) ∈ W' := g.1 _ g.2
    rwa [← Ax.shiftT_add, add_neg_cancel, Ax.shiftT_zero] at v

omit [Zoom] in
theorem screenTheory [Canals.Theory] [StairTheory] : ScreenTheory where
  behind s i k := k.basin ⟨s, i⟩
  ev_subset := sync_time

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Canals.screenTheory

end

section
open Ultra ZoomCalc Ell
open Room Room.Station Stage

/-! ## Dawn scales -/

variable [Request] [Design] [Block]

theorem fee_big : 10 * T.hVal ≤ clearanceFee := by
  simp only [clearanceFee, T.hVal, Lane.startWt]
  eprice []

theorem fee_pos : 0 < clearanceFee :=
  (mul_pos (by norm_num) (Nat.cast_pos.mpr (s_pos (by decide)))).trans_le fee_big

theorem hVal_pos : 0 < T.hVal :=
  Nat.cast_pos.mpr (s_pos (by decide))

set_option exponentiation.threshold 5000 in
theorem tiny_all [UIdx] : Tiny h clearance where
  hpos := h_pos
  pos := Real.rpow_pos_of_pos d_pos _
  small := by
    rw [h, ← Real.rpow_mul_natCast d_pos.le]
    exact Real.rpow_le_rpow_of_exponent_ge d_pos d_lt_one.le
      (by rw [mul_comm]; norm_num; exact fee_big)
  log := by
    have a : (10:ℕ)^200 ≤ Slot.step Request.k :=
      le_trans (by decide : (10:ℕ)^200 ≤ 2^4096) (Slot.base_step _).le
    have b : (10:ℝ)^200 ≤ (s 400 : ℝ) := by
      exact_mod_cast a.trans (s_start (q:=400) (by decide))
    have z : 1 ≤ -Real.log d := by
      have l := Scene.tiny.log (Nat.zero_le _)
      rw [pow_zero] at l; exact l
    rw [h, Real.log_rpow d_pos, ← mul_neg]
    exact b.trans (le_mul_of_one_le_right (by positivity) z)

theorem dawn : DawnScales T.hZ (mon clearanceFee) h clearance where
  h_pos := mon_pos _
  θ_pos := mon_pos _
  reads_h := T.hZ_reads
  reads_θ := T.mon_reads _
  small := .of_forall tiny_all.small
  tiny := .of_forall tiny_all.log
  infinitesimal r p := by
    have g := ((Price.mon _).high hVal_pos).abs_lt (ExactPrice.real p.ne').low
    have a := K.real_strictMono p
    rw [map_zero] at a
    rwa [abs_of_pos (mon_pos _), abs_of_pos a] at g

end

section
open Ultra ZoomCalc Ell AxK

variable [Zoom]

theorem abs_lt_real {x : K} (h : High 0 x) (r : ℝ) (p : 0 < r) :
    |x| < K.real r := by
  have g := h.abs_lt (ExactPrice.real p.ne').low
  have a := K.real_strictMono p
  rw [map_zero] at a
  rwa [abs_of_pos a] at g

theorem abs_lt_one {x : K} (h : High 0 x) : |x| < 1 :=
  mon_zero ▸ h.abs_lt_mon

theorem low_zero_of_one {x : K} (p : 1 ≤ x) : Low 0 x :=
  (ExactPrice.mon 0).low.of_abs_le (by rw [mon_zero, abs_one]; exact p.trans (le_abs_self x))

theorem price_cube [GenericTheory] {x y : KV 4} {a : K} {p : ℝ} (h : Price p a)
    (g : y ∈ cube x a) : Price p (y-x) :=
  Cart.price_size.mp (h.of_le (Cart.size_nonneg _) g)

variable [AxK.Theory]

theorem high_srad_sub {x y : KV 4} {p : ℝ} (h : High p (x-y)) :
    High p (srad x - srad y) :=
  let ⟨_, g, t⟩ := h
  (price_srad_sub t).high g

theorem one_srad_disc {x y : KV 4} (p : 2 ≤ srad x) (g : y ∈ disc 0 x) : 1 ≤ srad y := by
  linarith only [p, abs_lt.mp (abs_lt_one (high_srad_sub g))]

/-- Measuring height variations directly in Cartesian coordinates. -/
private theorem oscillation [ArcTheory] {H : KV 3 → K} {p w b : ℝ} {x y : KV 4}
    (ww : 0 ≤ w) (wb : w < b)
    (hf : ∀ n, n ⬝ᵥ n = 1 → Price p (H n) ∧ Hol H (disc w n))
    (hx : 2 ≤ srad x) (near : Price b (y-x)) :
    Price (p + b - w) (H (sdir y) - H (sdir x)) := by
  have p₁ : 1 ≤ srad x := one_srad_disc hx mem_disc_self
  have r := hol_dr (low_zero_of_one p₁)
  have j : Hol sdir (disc 0 x) := by
    rw [show sdir = fun z => ksp (dr z) by funext z; rw [dr, ksp_ktx]; rfl]
    exact fun _ a m => (r a m).ksp
  have jp : ∀ z ∈ disc 0 x, Price 0 (sdir z) := fun z _ => by
    have a := (price_dr z).ksp
    rw [dr, ksp_ktx] at a
    exact a
  have sub : disc w x ⊆ disc 0 x := fun _ h => High.mono h ww
  have k := (hf _ (dir_unit (zero_lt_one.trans_le p₁))).2.comp (j.mono sub) (by
    intro z hz
    have u := j.high_sub_disc jp (sub hz) mem_disc_self (mem_disc.mp hz)
    rw [zero_add, sub_zero] at u
    exact u)
  exact k.price_sub_disc (fun _ h =>
    (hf _ (dir_unit (zero_lt_one.trans_le (one_srad_disc hx (sub h))))).1)
    (near.high wb) mem_disc_self near

end

section
open Ultra ZoomCalc Ell AxK Room Room.Station Stage

variable [Request] [Design] [Block]

private def fee : ℝ := T.sVal + s 268

private def offset (a : ℝ) : K := K.real a * T.sZ * mon (s 268)

private theorem offset_eq (a : ℝ) : offset a = K.real a * mon fee := by
  rw [offset, mul_assoc, fee, mon_add]

private theorem s_pos' : 0 < T.sVal := by
  simp only [T.sVal, T.hVal, T.εVal]
  eprice []

private theorem fee_le : fee < clearanceFee / 2 := by
  simp only [fee, T.sVal, T.hVal, T.εVal, clearanceFee, Lane.startWt]
  eprice []

private theorem room_width : (s 271 : ℝ) < clearanceFee / 2 ∧
    fee < T.sVal + clearanceFee / 2 - s 271 := by
  simp only [fee, clearanceFee, Lane.startWt]
  constructor <;> eprice []

private theorem off_high (a : ℝ) : High 0 (offset a) := by
  rw [offset_eq]
  have p : 0 < fee := add_pos_of_pos_of_nonneg s_pos' (Nat.cast_nonneg _)
  exact ((Price.real a).mul (Price.mon _)).high (by rwa [zero_add])

private theorem tiny {x : K} (h : High 0 x) : |x| ≤ 0.01 := by
  have a := abs_lt_real h (1/100) (by norm_num)
  rw [map_div₀, map_one, map_ofNat] at a
  linarith only [a]

private theorem off_diff {x : K} {p a b : ℝ} (h : Price p x) (u : fee < p)
    (l : a < b) : x ≤ offset b - offset a := by
  rw [offset_eq, offset_eq, ← sub_mul, ← map_sub]
  have s := sub_pos.mpr l
  have k := ((ExactPrice.real s.ne').mul (ExactPrice.mon fee)).low
  rw [zero_add] at k
  have v := K.real_strictMono s
  rw [map_zero] at v
  exact (le_abs_self _).trans (((h.high u).abs_lt k).le.trans_eq
    (abs_of_pos (mul_pos v (mon_pos _))))

private theorem crown_screen [AxK.Theory] [ArcTheory] [GenericTheory]
    {Hr : Hy (V 3 → ℝ)} {H : KV 3 → K} (c : Harbor.CrownHeight Hr H)
    {a b : ℝ} (l : a < b) :
    Screen (mon clearanceFee) H (offset b - offset a) := by
  have dom {x} (g : x ⬝ᵥ x = 1) : x ∈ heightDom := by
    change High 0 _
    rw [g, sub_self]
    exact .zero
  have root := (Price.mon clearanceFee).sqrt
  refine ⟨off_diff ((Price.ofNat 1000).mul root) (by rw [zero_add]; exact fee_le) l,
    fun n g => tiny ((c.price _ (dom g)).high s_pos'),
    fun _ _ g => c.spin _ (dom g) _, fun _ g => c.even _ (dom g),
    c.reg.lifts.mono (fun _ g => dom g), fun x y hx hy => ?_⟩
  have k := oscillation c.reg.width room_width.1
    (fun n g => And.intro (c.price n (dom g)) (c.reg.hol n (dom g)))
    (by linarith only [abs_le.mp hx]) (price_cube root hy)

  exact (le_div_iff₀' (by norm_num)).mpr
    (off_diff ((Price.ofNat 10).mul k.abs) (by rw [zero_add]; exact room_width.2) l)

end

open Ultra ZoomCalc

theorem carapaceTheory [AxK.Theory] [ArcTheory] [GenericTheory] [ScreenTheory] :
    CarapaceTheory where
  carapace _ _ _ _ {Hr H l₁ l₂ a b} c p q r d := by
    refine behind dawn.toScales dawn.infinitesimal (crown_screen c d) ?_ ?_ ?_
      (abs_le.mp (tiny (off_high a))).1 le_rfl (abs_le.mp (tiny (off_high b))).2
    · have g := K.real_strictMono.monotone (show 261/100 ≤ l₁ by linarith only [p])
      rw [map_div₀, map_ofNat, map_ofNat] at g
      linarith only [g]
    · rw [← map_sub]
      exact (le_abs_self _).trans
        (abs_lt_real ((off_high b).sub (off_high a)) _ (sub_pos.mpr q)).le
    · have g := K.real_strictMono.monotone (show l₂ ≤ 28/10 by linarith only [r])
      rw [map_div₀, map_ofNat, map_ofNat] at g
      linarith only [g]

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Canals.carapaceTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Canals
