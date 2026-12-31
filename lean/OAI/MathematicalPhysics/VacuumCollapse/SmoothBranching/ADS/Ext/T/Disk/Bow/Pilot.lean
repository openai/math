module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow.Flat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.BowAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Ray extension and inversion

For ADS (`tprivate`), from local beams (`Helm`) over warm geometry we
make charts with good global extension (`Pilot`). We stay in belt
coordinates throughout.

The map label → position will be the linear reference (`rail`)
composed with id plus a small displacement. The displacement only
needs to look at the label through a smooth saturation: where
saturation is idle, we choose the displacement so that we get
actual rays. The global Lipschitz constant of the displacement
will be small, giving inversion.

* First we prepare: saturation estimates, linear reference
  bounds, flat comparison, translation of rays.
* After this preparation we treat this mechanism generally, including the width
  estimates and rendering.
* Then we construct the extension (`trim`).
* We compare the result with the rays, and obtain also the
  geometric guarantees on coverage of a particular scene via
  true rays of the chart.
* Finally we package this as tools including compatibility with
  fiber translation.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section
open scoped KArith

section
open scoped KSolve ZoomCalc.KRing
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

open Set ZoomCalc.BigZ

/-! ## Saturation

The profile `x(1−g(x))`, with `g(x)=exp(−1/x)` glued at zero,
saturates on the right with slopes between 0 and 1.
-/

namespace Satin

variable {u v : K}

/-- Right saturation profile. -/
def tip (u : K) := u * (1 - u.flatGlue)

theorem left (hu : u ≤ 0) : tip u = u := by
  rw [tip, K.flatGlue_zero hu, sub_zero, mul_one]

private theorem ok (hu : 0 < u) : ExpOK (-u⁻¹) :=
  .of_nonpos (neg_nonpos.mpr (inv_nonneg.mpr hu.le))

theorem le_one (u) : tip u ≤ 1 := by
  rcases le_or_gt u 0 with hu|hu
  · exact (left hu).trans_le (hu.trans zero_le_one)
  rw [tip, K.flatGlue_pos_case hu]
  apply le_trans _ (mul_inv_cancel₀ hu.ne').le
  exact mul_le_mul_of_nonneg_left (by karith [K.add_one_le_exp (ok hu)]) hu.le

private theorem slope (hv : 0 < v) : v.flatGlue * (v⁻¹ + 1) ≤ 1 := by
  rw [K.flatGlue_pos_case hv]
  rcases (K.exp_nonneg (ok hv)).eq_or_lt with h|h
  · rw [← h, zero_mul]; exact zero_le_one
  have op : ExpOK v⁻¹ := by
    simpa only [neg_neg] using (K.exp_pos_iff (ok hv)).mp h
  apply le_trans (mul_le_mul_of_nonneg_left (K.add_one_le_exp op) h.le)
  rw [← K.exp_add (ok hv) op, neg_add_cancel, K.exp_zero]

theorem sec (h : u ≤ v) : 0 ≤ tip v - tip u ∧ tip v - tip u ≤ v-u := by
  rcases le_or_gt v 0 with hv|hv
  · rw [left hv, left (h.trans hv)]
    exact ⟨sub_nonneg.mpr h, le_rfl⟩
  have up : tip v ≤ v :=
    (mul_le_of_le_one_right hv.le (sub_le_self _ (K.flatGlue_nonneg v)))
  rcases le_or_gt u 0 with hu|hu
  · rw [left hu]
    exact ⟨sub_nonneg.mpr (hu.trans (mul_nonneg hv.le
      (sub_nonneg.mpr (K.flatGlue_le v)))), sub_le_sub up le_rfl⟩
  unfold tip
  constructor
  · have e : ExpOK (v⁻¹-u⁻¹) := .of_nonpos (sub_nonpos.mpr ((inv_le_inv₀ hv hu).mpr h))
    have f : v.flatGlue * ((v⁻¹-u⁻¹)+1) ≤ u.flatGlue := by
      apply le_trans (mul_le_mul_of_nonneg_left (K.add_one_le_exp e) (K.flatGlue_nonneg v))
      rw [K.flatGlue_pos_case hv, ← K.exp_add (ok hv) e, ← add_sub_assoc, neg_add_cancel,
        zero_sub, K.flatGlue_pos_case hu]
    karith [mul_le_mul_of_nonneg_left f hu.le,
      mul_le_mul_of_nonneg_left (slope hv) (sub_nonneg.mpr h),
      congrArg (v.flatGlue * ·) (mul_inv_cancel₀ hu.ne'),
      congrArg (v.flatGlue * ·) (mul_inv_cancel₀ hv.ne')]
  · karith [mul_le_mul h (K.flatGlue_mono h) (K.flatGlue_nonneg _) hv.le]

theorem lip (u v : K) : |tip u - tip v| ≤ |u-v| := by
  rcases le_total u v with h|h
  · rw [abs_sub_comm, abs_sub_comm u, abs_of_nonneg (sec h).1]
    exact (sec h).2.trans (le_abs_self _)
  · rw [abs_of_nonneg (sec h).1]
    exact (sec h).2.trans (le_abs_self _)

/-- Saturate on the right preserving values through b, with margin d. -/
def brim (d b u : K) := b + d * tip ((u-b)/d)

def rawBrim (d b u : ℝ) :=
  let z := (u-b)/d
  b + d * (z * (1 - expNegInvGlue z))

/-- Saturate on both ends of [a,b]. -/
def cap (d a b u : K) := -brim d (-a) (-brim d b u)
def rawCap (d a b u : ℝ) := -rawBrim d (-a) (-rawBrim d b u)

structure Margin (p : ℝ) (d : K) : Prop where
  pos : 0 < d
  low : Low p d

namespace Margin

variable {p : ℝ} {d a b : K} (h : Margin p d)
include h

theorem brim_le (b u) : brim d b u ≤ b+d :=
  add_le_add le_rfl (mul_le_of_le_one_right h.pos.le (le_one _))

theorem brim_left (hu : u ≤ b) : brim d b u = u := by
  rw [brim, left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) h.pos.le),
    mul_div_cancel₀ _ h.pos.ne', add_sub_cancel]

theorem brim_mono (b) : Monotone (brim d b) :=
  fun _ _ g => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sub_nonneg.mp (sec (div_le_div_of_nonneg_right (sub_le_sub g le_rfl) h.pos.le)).1)
    h.pos.le)

theorem brim_lip (b u v) : |brim d b u - brim d b v| ≤ |u-v| := by
  rw [brim, brim, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos h.pos]
  apply le_trans (mul_le_mul_of_nonneg_left (lip ..) h.pos.le)
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos h.pos,
    mul_div_cancel₀ _ h.pos.ne']

theorem read_brim {d' b' u' : Hy ℝ} (hd : Reads d d') (hb : Reads b b') (hu : Reads u u') :
    Reads (brim d b u) (rawBrim d' b' u') :=
  let hz := (hu.sub hb).div hd h.pos.ne'
  hb.add (hd.mul (hz.mul (Reads.one.sub hz.flatGlue)))

theorem stable_brim [ArcTheory] [ElemTheory] (b u) :
    Stable p u (brim d b) := by
  constructor
  · let f x := (x-b)/d
    have hf : Hol f (disc p u) := by
      simp only [f, div_eq_mul_inv]
      exact (.mul (.sub .id (.const b)) (.const _))
    have hm : MapsTo f (disc p u) (disc 0 (f u)) := by
      intro x hx
      rw [mem_disc]
      simpa only [f, ← sub_div, sub_sub_sub_cancel_right, sub_self] using
        (mem_disc.mp hx).div h.low
    exact .add (.const b) (.mul (.const d)
      (hf.mul (.sub (.const 1) ((hol_flatGlue _).comp hf hm))))
  · exact fun _ hv => (mem_disc.mp hv).of_abs_le (h.brim_lip b _ u)

theorem range (hab : a ≤ b) (u) : cap d a b u ∈ Icc (a-d) (b+d) := by
  unfold cap
  constructor
  · karith [h.brim_le (-a) (-brim d b u)]
  · have := h.brim_mono (-a) (neg_le_neg (h.brim_le b u))
    rw [h.brim_left (by karith [hab,h.pos])] at this
    karith [this]

theorem pass (hl : a ≤ u) (hr : u ≤ b) : cap d a b u = u := by
  rw [cap,h.brim_left hr,h.brim_left (neg_le_neg hl),neg_neg]

theorem lip_cap (a b u v) : |cap d a b u - cap d a b v| ≤ |u-v| := by
  rw [cap,cap,neg_sub_neg]
  apply le_trans (h.brim_lip ..)
  rw [neg_sub_neg]
  exact h.brim_lip b u v

theorem stable [ArcTheory] [ElemTheory] (a b u) : Stable p u (cap d a b) :=
  ((h.stable_brim (-a) _).comp (h.stable_brim b u).neg).neg

theorem reads {d' a' b' u' : Hy ℝ} (hd : Reads d d') (ha : Reads a a')
    (hb : Reads b b') (hu : Reads u u') :
    Reads (cap d a b u) (rawCap d' a' b' u') :=
  (h.read_brim hd ha.neg (h.read_brim hd hb hu).neg).neg

end Margin
end Satin

open OfScientific in
theorem reads_dec {n d : ℕ} {b : Bool} :
    Reads (ofScientific n b d : K) (ofScientific n b d) := by
  have h : K.real (ofScientific n b d) = ofScientific n b d := by
    simpa only [Rat.cast_ofScientific] using map_ratCast K.real (ofScientific n b d)
  rw [← h]
  exact .real _

theorem reads_branch {i : Bool} {I : Hy Bool} (hi : Ev (I = i)) {x y : K} {X Y : Hy ℝ}
    (hx : Reads x X) (hy : Reads y Y) :
    Reads (if i then x else y) (if I then X else Y) := by
  cases i
  · exact hy.congr (hi.mono fun e => (ite_eq_right (by rw [e]; decide)).symm)
  · exact hx.congr (hi.mono fun e => (ite_eq_left e).symm)

theorem Mount.renderer (m : Mount K) : ∃ M, m.Renders M :=
  ⟨⟨m.inner, rep m.ℓ, rep m.b⟩, .of_forall rfl, .rep _, .rep _⟩

namespace Mount

def latchLow {A : Type} [Field A] (m : Mount A) :=
  if m.inner then -(0.56 * m.ℓ) else -0.85

def latchHigh {A : Type} [Field A] (m : Mount A) :=
  if m.inner then 0.56 * m.ℓ else -(1.55 * m.ℓ)

/-- Saturation of impact and time labels. It preserves fibers,
in particular commuting with deck shifts. -/
def latch (m : Mount K) (a : Space K) : Space K :=
  ![a 0, a 1,
    Satin.cap m.allowance m.latchLow m.latchHigh (a 2),
    Satin.cap m.allowance (-2.15) 2.15 (a 3)]

def rawLatch (m : Mount ℝ) (a : Space ℝ) : Space ℝ :=
  let d := 0.00001 * m.ℓ
  ![a 0, a 1,
    Satin.rawCap d m.latchLow m.latchHigh (a 2),
    Satin.rawCap d (-2.15) 2.15 (a 3)]

def passStamp (m : Mount K) := m.stamp 0.56 1.55 0.85 2.15

theorem mem_passStamp {m : Mount K} {a} :
    a ∈ m.passStamp ↔ (m.latchLow ≤ a 2 ∧ a 2 ≤ m.latchHigh) ∧ |a 3| ≤ 2.15 := by
  apply and_congr_left'
  unfold Band latchLow latchHigh
  split
  · exact abs_le
  · rw [mem_Icc,and_comm]
    constructor <;> intro g <;> ksolve [g]

theorem latch_shift (m : Mount K) (a) (t z) :
    m.latch (a + shift t z) = m.latch a + shift t z := by
  have e₂ : (a + shift t z) 2 = a 2 := add_zero _
  have e₃ : (a + shift t z) 3 = a 3 := add_zero _
  rw [latch,latch,e₂,e₃]
  exact funext (four rfl rfl (add_zero _).symm (add_zero _).symm)

end Mount

variable {w p : ℝ} {g : Grade} {m : Mount K} {a : Space K}

namespace Tuned
variable (h : Tuned w g m)
include h

theorem ℓ_low : Low w m.ℓ :=
  h.low.of_abs_le (by ksolve [g.pos,h.small])

theorem margin : Satin.Margin (width w) m.allowance :=
  ⟨h.allowance.1, by simpa only [zero_add] using!
    (low_of_pos (c := 0.00001) (by karith)).mul (h.ℓ_low.mono h.wide)⟩

theorem latch_stamp (a) : m.latch a ∈ m.stamp 0.565 1.53 0.88 2.17 := by
  have he : m.latchLow ≤ m.latchHigh := by
    unfold Mount.latchLow Mount.latchHigh
    split <;> ksolve [h.length]
  have hi : m.latchLow - m.allowance ≤ m.latch a 2 ∧
      m.latch a 2 ≤ m.latchHigh + m.allowance := h.margin.range he (a 2)
  have hs : -2.15 - m.allowance ≤ m.latch a 3 ∧ m.latch a 3 ≤ 2.15 + m.allowance :=
    h.margin.range (by karith) (a 3)
  refine ⟨?_, by ksolve [hs,h.allowance]⟩
  unfold Mount.latchLow Mount.latchHigh Mount.allowance at hi
  unfold Mount.Band
  split at hi <;> rename_i hi'
  · rw [ite_eq_left hi']
    ksolve [h.length,hi]
  · rw [ite_eq_right hi',mem_Icc]
    ksolve [h.length,hi]

theorem latch_range (a) : m.latch a ∈ m.range :=
  h.stamp_mono (h.latch_stamp a) (by ksolve [])

theorem latch_pad [GenericTheory] (a) : disc (width w) (m.latch a) ⊆ m.range :=
  fun _ hx => h.stamp_more (h.latch_stamp a) (h.disc_small hx) (by ksolve [])

theorem latch_pass (ha : a ∈ m.passStamp) : m.latch a = a := by
  rcases Mount.mem_passStamp.mp ha with ⟨⟨l,r⟩,s⟩
  obtain ⟨t,u⟩ := abs_le.mp s
  exact funext (four rfl rfl (h.margin.pass l r) (h.margin.pass t u))

theorem line_pass [GenericTheory] (ha : m.Line a) :
    disc (width w) a ⊆ m.passStamp :=
  fun _ hx => h.stamp_more ha (h.disc_small hx) (by ksolve [])

theorem stable_latch [ArcTheory] [ElemTheory] (a) :
    Stable (width w) a m.latch :=
  .vec (.apply .id 0) (.apply .id 1)
    ((h.margin.stable ..).comp (.apply .id 2))
    ((h.margin.stable ..).comp (.apply .id 3))

theorem lip_latch [GenericTheory] (a b) :
    size (m.latch a - m.latch b) ≤ size (a-b) :=
  size_pi_le_iff.mpr (by
    have e i : |a i - b i| ≤ size (a-b) := abs_apply_le_size (a-b) i
    simp only [Cart.size_k]
    exact four (e 0) (e 1) ((h.margin.lip_cap ..).trans (e 2)) ((h.margin.lip_cap ..).trans (e 3)))

theorem models_latch {M} (hm : m.Renders M) : Models m.latch M.rawLatch := by
  intro a _ A ha
  have hd : Reads m.allowance (0.00001 * M.ℓ) := reads_dec.mul hm.ℓ
  exact reads_vec (ha.apply 0) (ha.apply 1)
    (h.margin.reads hd (reads_branch hm.inner (reads_dec.mul hm.ℓ).neg reads_dec.neg)
      (reads_branch hm.inner (reads_dec.mul hm.ℓ) (reads_dec.mul hm.ℓ).neg) (ha.apply 2))
    (h.margin.reads hd reads_dec.neg reads_dec (ha.apply 3))

theorem lifts_latch : Lifts m.latch :=
  let ⟨_,hm⟩ := m.renderer
  (h.models_latch hm).lifts

end Tuned

/-! ## Linear reference -/

/-- Reference map of labels to positions. -/
def rail {A : Type} [Add A] (a : Space A) : Space A :=
  ![a 0 + a 3, a 1, a 3, a 2]

def off {A : Type} [Sub A] (U : Space A) : Space A :=
  ![U 0 - U 2, U 1, U 3, U 2]

variable {U : Space K}

theorem off_rail (a : Space K) : off (rail a) = a :=
  funext (four (add_sub_cancel_right ..) rfl rfl rfl)

theorem rail_off (U : Space K) : rail (off U) = U :=
  funext (four (sub_add_cancel ..) rfl rfl rfl)

theorem off_add (x y : Space K) : off (x+y) = off x + off y :=
  funext (four (add_sub_add_comm ..) rfl rfl rfl)

theorem off_sub (x y : Space K) : off (x-y) = off x - off y :=
  funext (four (sub_sub_sub_comm ..) rfl rfl rfl)

theorem off_shift (t z) : off (shift t z) = shift t z :=
  funext (four (sub_zero _) rfl rfl rfl)

theorem rail_shift (a : Space K) (t z) :
    rail (a + shift t z) = rail a + shift t z :=
  ((Function.LeftInverse.injective rail_off) (by rw [off_rail, off_add, off_rail, off_shift]))

theorem reads_off {u : Hy (Space ℝ)} (hu : Reads U u) : Reads (off U) (off u) :=
  reads_vec ((hu.apply 0).sub (hu.apply 2)) (hu.apply 1) (hu.apply 3) (hu.apply 2)

theorem reads_rail {u : Hy (Space ℝ)} (hu : Reads U u) : Reads (rail U) (rail u) :=
  reads_vec ((hu.apply 0).add (hu.apply 3)) (hu.apply 1) (hu.apply 3) (hu.apply 2)

theorem lifts_off : Lifts (off : Space K → Space K) :=
  ⟨off, fun _ _ _ => reads_off⟩

theorem lifts_rail : Lifts (rail : Space K → Space K) :=
  ⟨rail, fun _ _ _ => reads_rail⟩

theorem stable_off : Stable p U off :=
  .vec (.sub (.apply .id 0) (.apply .id 2)) (.apply .id 1) (.apply .id 3) (.apply .id 2)

theorem stable_rail : Stable p U rail :=
  .vec (.add (.apply .id 0) (.apply .id 3)) (.apply .id 1) (.apply .id 3) (.apply .id 2)

theorem size_off [GenericTheory] (U : Space K) : size (off U) ≤ 2 * size U := by
  have h := abs_apply_le_size U
  have g i : |U i| ≤ 2 * size U := by ksolve [h i]
  exact size_vec (by ksolve [h 0,h 2]) (g 1) (g 3) (g 2)

theorem has_off {x : Space K → Space K} {v b} (hd : HasDifZ x a v b) :
    HasDifZ (fun t => off (x t)) a v (off b) :=
  has_vec ((hd.apply 0).sub (hd.apply 2)) (hd.apply 1) (hd.apply 3) (hd.apply 2)

namespace Tuned
variable (h : Tuned w g m)
include h

theorem range_abs (ha : a ∈ m.range) : |a 2| ≤ 1 :=
  (h.band_abs ha.1 (by ksolve [])).trans (by karith)

theorem line_abs (ha : m.Line a) : |a 2| ≤ 1 :=
  h.range_abs (h.line_range ha)

theorem vel_y (ha : |a 2| ≤ 1) : |m.vel a 3| ≤ 0.001 := by
  change |m.speed * a 2 / radius (a 2)| ≤ _
  ksolve [ha,h.speed,radius_lower (a 2)]

variable [GenericTheory]

theorem spread {y} (hy : |y| ≤ 1) : size (m.spread y) ≤ 0.001 := by
  have hb := radius_bound (hy.trans (by karith))
  have hs := h.speed
  have hd : |1000 * m.speed / radius y ^ 2| ≤ 0.001 := by ksolve [hb,hs]
  simp only [Mount.spread]
  apply size_vec
  · ksolve []
  · ksolve []
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by ksolve [hy,hb])).trans hd
  · rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by ksolve [hb])).trans hd

private theorem drift (ha : |a 2| ≤ 1) (v) :
    size (off (launch v + v 3 • m.vel a) - v) ≤ |v 3| * 0.08 := by
  let d := ![1 - m.vel a 2, m.b, m.vel a 3, m.vel a 2 - 1]
  have e : off (launch v + v 3 • m.vel a) - v = v 3 • d := by
    refine funext (four ?_ ?_ ?_ ?_)
    · change v 0 + v 3 * 1 - (0 + v 3 * m.vel a 2) - v 0 = v 3 * (1 - m.vel a 2)
      kring
    · exact add_sub_cancel_left ..
    · exact add_sub_cancel_left ..
    · change 0 + v 3 * m.vel a 2 - v 3 = v 3 * (m.vel a 2 - 1)
      kring
  have hx := h.vel_x (ha.trans (by karith))
  have hd : size d ≤ 0.08 :=
    size_vec (by ksolve [hx,(h.vel_box a).1]) (by ksolve [h.pitch])
      (by ksolve [h.vel_y ha]) (by ksolve [hx,(h.vel_box a).1])
  rw [e,Cart.size_smul]
  exact mul_le_mul_of_nonneg_left hd (abs_nonneg _)

end Tuned

private theorem drift_move [GenericTheory] (x y v : Space K) :
    size (off x - v) ≤ 2 * size (x-y) + size (off y - v) := by
  have h := Cart.size_add_le (off x-off y) (off y-v)
  rw [sub_add_sub_cancel, ← off_sub] at h
  exact h.trans (add_le_add (size_off _) le_rfl)

namespace Tuned
variable (h : Tuned w g m) [GenericTheory] {G : Metric K} {x : Space K → Space K}
include h

theorem drift_ray (ha : a ∈ m.range) (hr : Ray g.ε m G x a) : size (off (x a) - a) ≤ 0.2 := by
  have d : size (off (m.flat a) - a) ≤ |a 3| * 0.08 := h.drift (h.range_abs ha) a
  have n := (hr.near.trans_eq (g.nat 100).symm).trans (g.thin (i := 100) (by decide))
  karith [d, ha.2, n, drift_move (x a) (m.flat a) a]

variable [ElemTheory]

private theorem drift_pd_flat (ha : a ∈ m.range) (i) :
    size (off (pd i m.flat a) - Pi.single i 1) ≤ 0.09 := by
  let v := (Pi.single i 1 : Space K)
  let y := launch v + v 3 • m.vel a
  have hv j : |v j| ≤ 1 := (abs_apply_le_size v j).trans_eq (size_axis i)
  have n : size (pd i m.flat a - y) ≤ 0.003 := by
    change size (difZ m.flat a v - (launch v + v 3 • m.vel a)) ≤ _
    rw [(m.has_flat a v).difZ, ← add_assoc, add_sub_cancel_left, Cart.size_smul, Cart.size_smul]
    ksolve [h.spread (h.range_abs ha),Cart.size_nonneg (m.spread (a 2)),ha.2,hv 2]
  have d : size (off y - v) ≤ |v 3| * 0.08 := h.drift (h.range_abs ha) v
  change size (off (pd i m.flat a) - v) ≤ _
  karith [drift_move (pd i m.flat a) y v, n,d,hv 3]

variable [ArcTheory]

theorem drift_pd (ha : a ∈ m.range) (hr : Ray g.ε m G x a) (hx : HolAt x a) (i) :
    size (pd i (fun t => off (x t) - t) a) ≤ 0.1 := by
  have n := ((hr.near_pd i).trans_eq (g.nat 100).symm).trans (g.thin (by decide))
  rw [pd, ((has_off (has_pd hx i)).sub .id).difZ]
  karith [drift_move (pd i x a) (pd i m.flat a) (Pi.single i 1), n,h.drift_pd_flat ha i]

end Tuned

/-! ## Flat inversion -/

def impact (U : Space K) := 1000 * U 3 / (1000 + U 2)

namespace Mount
variable (m : Mount K)

def run (U : Space K) := U 2 * radius (impact U) / (m.speed * 1000)

theorem flatBack_vec (U : Space K) :
    m.flatBack U = ![U 0 - m.run U, U 1 - m.b * m.run U, impact U, m.run U] :=
  rfl

theorem flat₃ (a) :
    m.flat a 3 = a 2 + a 3 * (m.speed * a 2 / radius (a 2)) :=
  rfl

theorem x_flat (a) :
    m.flat a 2 = a 3 * (m.speed * 1000 / radius (a 2)) :=
  m.flat₂ a

/-- Slightly inset from the lines. -/
def landing : Set (Space K) :=
  m.stamp 0.554 1.6 0.815 2.05

end Mount

namespace Tuned
variable (h : Tuned w g m)
include h

theorem impact_flat (ha : |a 3| ≤ 3) : impact (m.flat a) = a 2 := by
  rw [impact,m.y_ray,m.x_ray]
  kring [(h.ratio_pos ha).ne']

theorem run_flat (ha : |a 3| ≤ 3) : m.run (m.flat a) = a 3 := by
  rw [Mount.run,h.impact_flat ha,m.x_flat]
  kring [(radius_pos (a 2)).ne',h.speed_pos.ne']

theorem flatBack_flat (ha : |a 3| ≤ 3) : m.flatBack (m.flat a) = a := by
  rw [m.flatBack_vec,h.run_flat ha,h.impact_flat ha,m.flat₀,m.flat₁,mul_comm m.b]
  exact funext (four (add_sub_cancel_right ..) (add_sub_cancel_right ..) rfl rfl)

theorem flat_flatBack (hu : mer U ≤ 10) : m.flat (m.flatBack U) = U := by
  have hx : 0 < 1000 + U 2 := by ksolve [(mer_box hu).1]
  have hr := (radius_pos (impact U)).ne'
  have hs := h.speed_pos.ne'
  refine funext (four ?_ ?_ ?_ ?_)
  · rw [m.flat₀]
    exact sub_add_cancel _ _
  · rw [m.flat₁, mul_comm]
    exact sub_add_cancel _ _
  · rw [m.x_flat]
    change m.run U * (m.speed * 1000 / radius (impact U)) = _
    rw [Mount.run]
    kring +merge [hr,hs]
  · rw [m.flat₃]
    change impact U + m.run U * (m.speed * impact U / radius (impact U)) = _
    calc
      _ = impact U * (1000 + U 2) / 1000 := by rw [Mount.run]; kring +merge [hr,hs]
      _ = _ := by rw [impact]; kring +merge [hx.ne']

theorem landing_line (ha : a ∈ m.landing) : m.Line a :=
  h.stamp_mono ha (by ksolve [])

theorem land (hu : m.Scene U) : m.flatBack U ∈ m.landing := by
  refine ⟨hu.1,?_⟩
  have hi : |impact U| ≤ 10 :=
    (h.band_abs hu.1 (by ksolve [])).trans (by karith)
  change |m.run U| ≤ 2.05
  unfold Mount.run
  ksolve [(mer_box hu.2).1, radius_bound hi, h.speed]

variable [GenericTheory]

theorem land_close (ha : a ∈ m.landing) (hb : Bound g 2 (U-a)) : m.Line U :=
  h.stamp_more ha (by karith [hb.1,h.small_pow le_rfl,h.allowance.1]) (by ksolve [])

theorem flatBack_gap {x y δ} (hx : mer x ≤ 10) (hy : mer y ≤ 10)
    (hd : Gap g δ 0 x y) : Gap g δ (-40) (m.flatBack x) (m.flatBack y) := by
  obtain ⟨bx,cx⟩ := mer_box hx
  obtain ⟨by',cy⟩ := mer_box hy
  have a := (hd.apply 2).small bx by'
  have b := (hd.apply 3).small cx cy
  have c : Pair g δ (-1) (1000:K) 1000 := .basic g hd.nn (by ksolve [])
  have i : Pair g δ (-7) (impact x) (impact y) :=
    (c.mul b).div (c.add a) (by ksolve [bx]) (by ksolve [by'])
  have r := (c.sq.plus i.sq).sqrt (by ksolve []) (by ksolve [])
  have s := (Pair.basic g hd.nn h.speed_basic).mul c
  have lo : 0.01 ≤ m.speed * 1000 := by ksolve [h.speed]
  have t : Pair g δ (-24) (m.run x) (m.run y) :=
    (a.mul r).div s lo lo
  have z := (Pair.basic g hd.nn h.b_basic).mul t
  rw [m.flatBack_vec,m.flatBack_vec]
  exact .vec (((hd.apply 0).minus t.toGap).weaken (by decide))
    (((hd.apply 1).minus z.toGap).weaken (by decide))
    (i.toGap.weaken (by decide)) (t.toGap.weaken (by decide))

theorem flatBack_ray {G : Metric K} {x : Space K → Space K}
    (ha : m.Line a) (hr : Ray g.ε m G x a) :
    size (a - m.flatBack (x a)) ≤ g.ε ^ 10 := by
  have b := station_broad (h.range_station (h.line_range ha))
  have d := Gap.one (g := g) (i := 100) ⟨hr.near.trans_eq (g.nat 100).symm⟩
  have e := (h.flatBack_gap (hr.bound.trans (by karith))
    ((h.flat_mer b).trans (by karith)) d.normalize).scale.bound
  rw [h.flatBack_flat (ha.2.trans (by karith))] at e
  rw [size_sub_rev, ← g.nat]
  exact (e.weaken (by decide)).1

end Tuned

/-! ## Compatibility with fiber translation -/

theorem mer_shift (U t z) : mer (U + shift t z) = mer U := by
  rw [mer, show (U + shift t z) 2 = U 2 from add_zero _,
    show (U + shift t z) 3 = U 3 from add_zero _]
  rfl

theorem shift_y (a t z) : (a + shift t z) 2 = a 2 := add_zero _
theorem shift_s (a t z) : (a + shift t z) 3 = a 3 := add_zero _

theorem range_shift (ha : a ∈ m.range) (t z) : a + shift t z ∈ m.range := by
  exact ⟨by rw [shift_y]; exact ha.1, by rw [shift_s]; exact ha.2⟩

theorem launch_shift (a t z) : launch (a + shift t z) = launch a + shift t z :=
  funext (four rfl rfl (add_zero _).symm rfl)

theorem abs_prefix {u s : K} (hs : s ∈ uIcc 0 u) : |s| ≤ |u| :=
  abs_le.mpr (ordConnected_Icc.uIcc_subset
    (abs_le.mp (abs_zero.trans_le (abs_nonneg _))) (abs_le.mp le_rfl) hs)

theorem range_time (ha : a ∈ m.range) {s} (hs : s ∈ uIcc 0 (a 3)) :
    setTime a s ∈ m.range :=
  ⟨ha.1,(abs_prefix hs).trans ha.2⟩

theorem pd_shift {A : Type} [AddCommGroup A] [SMul K A] [Prices A] [PriceGroup A]
    (i) (f : Space K → A) (x y) :
    pd i f (x+y) = pd i (fun t => f (t+y)) x := by
  unfold pd
  conv_lhs => rw [← difZ_line]
  conv_rhs => rw [← difZ_line]
  simp only [add_right_comm x y]

structure Copied (G G' : Metric K) (t z : K) : Prop where
  at_belt (U : Space K) : mer U < 3 → G' (U + shift t z) = G U

namespace Copied

variable {G G' : Metric K} {t z : K}
variable (h : Copied G G' t z)
include h

theorem momentum (m : Mount K) (ha : mer (launch a) < 3) :
    m.momentum G' (a+shift t z) = m.momentum G a := by
  have v : m.vel (a+shift t z) = m.vel a := by
    rw [Mount.vel,shift_y]; rfl
  rw [Mount.momentum,v,launch_shift,h.at_belt _ ha]
  rfl

variable [GenericTheory]

theorem field_eq (y : Phase) (hy : mer y.1 ≤ 2.8) :
    field G' (y+(shift t z,0)) = field G y := by
  have e (i) : pd i (ham G' · y.2) (y.1+shift t z) = pd i (ham G · y.2) y.1 := by
    rw [pd_shift]
    apply pd_congr ⟨0, subset_refl _⟩
    intro x hx
    have hx' : mer x < 3 := by
      karith [tiny_size (mem_disc.mp hx) ExactPrice.one.low zero_le_one,
        mer_move x y.1, hy]
    change ham G' (x+shift t z) _ = _
    rw [ham,h.at_belt _ hx']; rfl
  rw [field, Prod.fst_add, Prod.snd_add, add_zero, h.at_belt y.1 (by karith [hy])]
  exact Prod.ext rfl (congrArg Neg.neg (funext e))

theorem solves {I} {f : K → Phase} (hf : SolvesZ (fun _ => field G) f I)
    (hb : ∀ s ∈ I, mer (f s).1 ≤ 2.8) :
    SolvesZ (fun _ => field G') (fun s => f s + (shift t z,0)) I := by
  refine ⟨hf.lifts.add (.const _),
    hf.lifts_rhs.congr (fun s hs => (h.field_eq _ (hb s hs)).symm), ?_⟩
  intro c d hd
  rw [add_sub_add_right_eq_sub,hf.sub hd]
  apply integralZ_congr'
  rw [boxZ_set_k]
  exact fun s hs => (h.field_eq _ (hb s (hd hs))).symm

/-- Ray positions respect fiber translation. Only a local
metric identity is needed. -/
theorem ray {ε ε'} {x x' : Space K → Space K}
    (hr : ∀ b ∈ m.range, Ray ε m G x b)
    (hr' : ∀ b ∈ m.range, Ray ε' m G' x' b)
    (ha : a ∈ m.range) :
    x' (a + shift t z) = x a + shift t z := by
  have r := hr a ha
  have s := hr' _ (range_shift ha t z)
  have f := s.flow
  rw [shift_s] at f
  have b u (hu : u ∈ uIcc 0 (a 3)) : mer (x (setTime a u)) ≤ 2.8 :=
    (hr _ (range_time ha hu)).bound
  have low : mer (launch a) < 3 := by
    have e : x (setTime a 0) = launch a := congrArg Prod.fst r.launch_eq
    exact ((congrArg mer e).symm.trans_le (b _ left_mem_uIcc)).trans_lt (by karith)
  have eq := f.unique (subset_refl _) (h.solves r.flow.toSolvesZ b) (by
    rw [r.launch_eq,s.launch_eq,h.momentum m low,launch_shift]
    exact Prod.ext rfl (add_zero _))
  have label : setTime (a + shift t z) (a 3) = a + shift t z := by
    simpa only [shift_s] using setTime_self (a + shift t z)
  rw [label,setTime_self] at eq
  exact congrArg Prod.fst eq.symm

end Copied

end

section
open Ultra ZoomCalc
open ZoomCalc.Cart (size)
open scoped Matrix

variable [Zoom]

open Set ZoomCalc.BigZ

/-! ## Reach and inversion -/

open Function (uncurry)

def balloting {A : Type} [Sub A] (d : Space A → Space A) (U a : Space A) :=
  off U - d a

/-- Atlas by small displacement d from the rail. -/
def atlas (d : Space K → Space K) : Charting K where
  trail a := rail (a + d a)
  back U := fixedZ (balloting d U) univ

def rawAtlas (d : Space ℝ → Space ℝ) : Charting ℝ where
  trail a := rail (a + d a)
  back U := Render.fixed (balloting d U) (off U)

variable {ρ : Type}
local notation "V" => (ρ → K)

/-- Family displacement conditions. -/
structure Reach (p : ℝ) (d : V → Space K → Space K) : Prop where
  bound (v a) : Cart.size (d v a) ≤ 0.2
  lip (v) : SizeLip 0.4 (d v) univ
  lifts : Lifts (uncurry d)
  stable (x) : Stable p x (uncurry d)

variable {p : ℝ}

namespace Reach

variable {d : (ρ → K) → Space K → Space K}
variable (h : Reach p d)
include h

theorem trail_lifts : Lifts (fun x : V × Space K => (atlas (d x.1)).trail x.2) :=
  (LiftsOn.id.snd.add h.lifts).post lifts_rail

theorem trail (x) :
    Stable p x (fun x : V × Space K => (atlas (d x.1)).trail x.2) :=
  stable_rail.comp (.add (.snd .id) (h.stable x))

variable [GenericTheory]

theorem ballot (v U) : SizeLip 0.4 (balloting (d v) U) univ := by
  intro a ha b hb
  rw [balloting,balloting,sub_sub_sub_cancel_left,size_sub_rev]
  exact h.lip v a ha b hb

theorem shrinks (v U) : ShrinksZ (balloting (d v) U) univ :=
  (h.ballot v U).shrinks (by karith)

private theorem render_back {v U} {D : Hy (Space ℝ → Space ℝ)} (hD : Models (d v) D)
    {X : Hy (Space ℝ)} (hx : Reads U X) :
    balloting (d v) U ((atlas (d v)).back U) = (atlas (d v)).back U ∧
      Reads ((atlas (d v)).back U) ((rawAtlas D).back X) := by
  let f := balloting (d v) U
  let B := {a : Space K | size (a-off U) ≤ 1}
  have hb : off U ∈ B := by
    change size _ ≤ _
    rw [sub_self,Cart.size_zero]; exact zero_le_one
  have hg : GuardZ (f '' B) B := by
    apply (GuardZ.ball (off U) 1).mono_left
    rintro _ ⟨a,_,rfl⟩
    change size (off U - d v a - off U) < _
    rw [sub_right_comm,sub_self,zero_sub,Cart.size_neg]
    exact (h.bound v a).trans_lt (by karith)
  have hf : ModelsOn f (balloting D X) B :=
    fun _ _ _ ha => (reads_off hx).sub (hD trivial ha)
  exact ((h.shrinks v U).spec_render (subset_univ B) hg hf hb (reads_off hx)).2

theorem renders {v} {D : Hy (Space ℝ → Space ℝ)} (hD : Models (d v) D) :
    (atlas (d v)).Renders (rawAtlas D) :=
  ⟨fun _ _ _ ha => reads_rail (ha.add (hD trivial ha)), fun _ _ _ hx => (h.render_back hD hx).2⟩

theorem back_lifts : Lifts (fun x : V × Space K => (atlas (d x.1)).back x.2) := by
  obtain ⟨D,hD⟩ := h.lifts
  refine ⟨fun x => (rawAtlas (fun a => D (x.1,a))).back x.2, ?_⟩
  intro x _ X hx
  have hd : Models (d x.1) (fun a => D (X.1,a)) :=
    fun a _ _ ha => hD (a := (x.1,a)) trivial (hx.fst.pair ha)
  exact (h.renders hd).back trivial hx.snd

theorem fixed (v U) :
    balloting (d v) U ((atlas (d v)).back U) = (atlas (d v)).back U :=
  let hl : Lifts (d v) := ((LiftsOn.const v).pair .id).post h.lifts
  (h.render_back hl.models (.rep U)).1

omit h [GenericTheory] in
theorem residual (e : Space K → Space K) (U a) :
    balloting e U a - a = off (U - (atlas e).trail a) := by
  rw [balloting,off_sub,show (atlas e).trail a = rail _ from rfl,off_rail,
    sub_sub,add_comm (e a) a]

theorem right (v U) : (atlas (d v)).trail ((atlas (d v)).back U) = U := by
  let a := (atlas (d v)).back U
  change rail (a + d v a) = U
  rw [← (sub_eq_iff_eq_add.mp (h.fixed v U)), rail_off]

theorem left (v a) : (atlas (d v)).back ((atlas (d v)).trail a) = a :=
  (h.shrinks v _).eq trivial (by
    rw [balloting]
    change off (rail _) - _ = _
    rw [off_rail,add_sub_cancel_right])

theorem error (v U a) :
    size ((atlas (d v)).back U - a) ≤ 4 * size (U - (atlas (d v)).trail a) := by
  apply le_trans ((h.ballot v U).error (by karith) trivial trivial (h.fixed v U))
  rw [residual,div_le_iff₀ (by karith)]
  karith [size_off (U - (atlas (d v)).trail a), Cart.size_nonneg (U - (atlas (d v)).trail a)]

theorem back [ArcTheory] (x) :
    Stable p x (fun x : V × Space K => (atlas (d x.1)).back x.2) := by
  let f (x : V × Space K) := balloting (d x.1) x.2
  let b (x : V × Space K) := (atlas (d x.1)).back x.2
  let a := b x
  have hf : Stable p (x,a) (uncurry f) :=
    (stable_off.comp (.snd (.fst .id))).sub
      ((h.stable _).comp (.pair (.fst (.fst .id)) (.snd .id)))
  have hw y (hy : y ∈ disc p x) : WeakDisc p (f y) a := by
    apply WeakDisc.of_sizeLip _ ((h.ballot y.1 y.2).mono (subset_univ _))
      (by karith) (by karith) (low_of_pos (by karith))
    · have e : f x a = a := h.fixed x.1 x.2
      have he : (y,a) ∈ disc p (x,a) := by rw [disc_prod]; exact ⟨hy,mem_disc_self⟩
      have := hf.maps he
      change f y a ∈ disc p (f x a) at this
      rwa [e] at this
    · exact .sub (.const _) (((LiftsOn.const y.1).pair .id).post h.lifts)
  have eq : EqOn (fun y => fixedZ (f y) (disc p a)) b (disc p x) :=
    fun y hy => ((h.shrinks _ _).eq trivial (hw y hy).fixed).symm
  have hol : Hol (fun y => fixedZ (f y) (disc p a)) (disc p x) :=
    WeakDisc.hol_fixedZ hw (.const a) (by
      have := hf.hol
      rw [disc_prod] at this
      exact this)
  refine ⟨hol.congr eq, ?_⟩
  intro y hy
  change b y ∈ disc p a
  rw [← eq hy]
  exact (hw y hy).mem

end Reach

section

variable [ArcTheory] {f g : Space K → Space K} {a : Space K}

theorem Stable.price_jac (hf : Stable p a f) : Price 0 (jac f a) :=
  fun i j => (hf.deriv (price_axis j)).apply i

theorem jac_comp (hf : HolAt f a) (hg : HolAt g (f a)) :
    jac (fun x => g (f x)) a = jac g (f a) * jac f a := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_vec (hg.comp hf), hg.difZ_comp hf, ← Matrix.mulVec_mulVec,
    jac_vec hg, jac_vec hf]

theorem jac_id (a : Space K) : jac (fun x => x) a = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [jac_vec .id, difZ_id, Matrix.one_mulVec]

theorem low_jac (hf : Stable p a f) (hg : Stable p (f a) g)
    (e : Function.LeftInverse g f) : Low 0 (jac f a).det := by
  refine (det_exact hf.price_jac hg.price_jac (mul_eq_one_comm.mp ?_)).low
  rw [← jac_comp hf.holAt hg.holAt, show (fun x => g (f x)) = _ from funext e, jac_id]

end

namespace Reach

variable {d : (ρ → K) → Space K → Space K}
variable (h : Reach p d)
include h

variable [Finite ρ]

theorem trail_slice (v a) : Stable p a (atlas (d v)).trail :=
  (h.trail (v,a)).comp (.pair (.const v) .id)

variable [GenericTheory] [ArcTheory]

theorem back_slice (v U) : Stable p U (atlas (d v)).back :=
  (h.back (v,U)).comp (.pair (.const v) .id)

theorem trail_low (v a) : Low 0 (jac (atlas (d v)).trail a).det :=
  low_jac (h.trail_slice v a) (h.back_slice v _) (h.left v)

theorem back_low (v U) : Low 0 (jac (atlas (d v)).back U).det :=
  low_jac (h.back_slice v U) (h.trail_slice v _) (h.right v)

end Reach

/-! ## Extension of a shooter -/

def trim (m : Mount K) (x : Space K → Space K) (a) :=
  off (x (m.latch a)) - m.latch a

def rawTrim (m : Mount ℝ) (x : Space ℝ → Space ℝ) (a) :=
  off (x (m.rawLatch a)) - m.rawLatch a

theorem trim_pass {m : Mount K} {a} (ha : m.latch a = a) (x) :
    (atlas (trim m x)).trail a = x a := by
  change rail (a + trim m x a) = x a
  rw [trim, ha, add_sub_cancel, rail_off]

namespace Shooter

/-- Chart made by extending the rays. -/
def extend (d : Shooter) : Tool where
  sim m G := atlas (trim m (d.sim m G))
  real t M G := rawAtlas (rawTrim M (d.real t M G))
  cut := min d.cut (1 / 10^30)

end Shooter

theorem line_time {m : Mount K} {a} (ha : m.Line a) {s} (hs : s ∈ uIcc 0 (a 3)) :
    m.Line (setTime a s) :=
  ⟨ha.1,(abs_prefix hs).trans ha.2⟩

theorem Ray.congr {m : Mount K} {a ε} {G : Metric K} {x y : Space K → Space K}
    (hr : Ray ε m G x a) (ha : m.Line a)
    (h : ∀ b, m.Line b → EqOn y x (disc p b)) :
    Ray ε m G y a := by
  have d b (hb : m.Line b) i : EqOn (pd i y) (pd i x) (disc p b) :=
    fun _ hc => pd_congr ⟨p,disc_subset hc⟩ (h _ hb) i
  have r b (hb : m.Line b) : lifted G y b = lifted G x b := by
    rw [lifted,lifted,h b hb mem_disc_self,d b hb 3 mem_disc_self]
  have e : y a = x a := h a ha mem_disc_self
  have dy i : pd i y a = pd i x a := d a ha i mem_disc_self
  exact {
    launch_eq := (r _ (line_time ha left_mem_uIcc)).trans hr.launch_eq
    flow := hr.flow.congr fun _ hs => (r _ (line_time ha hs)).symm
    dual i := by rw [dy,dy,e]; exact hr.dual i
    bound := by rw [e]; exact hr.bound
    near := by rw [e]; exact hr.near
    near_pd i := by rw [dy]; exact hr.near_pd i
    near_vel := by rw [dy]; exact hr.near_vel
    near_pd_vel i := by
      rw [pd_congr ⟨p,subset_refl _⟩ (d a ha 3)]
      exact hr.near_pd_vel i }

/-- Local shooter over a tuned mount. -/
structure Course (d : Shooter) (w : ℝ) (g : Grade) (m : Mount K)
    (γ : V → Metric K) : Prop where
  tune : Tuned w g m
  shoot : Shoot d w g.ε m γ

variable {d : Shooter} {w : ℝ} {g : Grade} {m : Mount K}
variable {γ : (ρ → K) → Metric K}

namespace Course
variable (h : Course d w g m γ)
include h

local notation "x" => fun v => d.sim m (γ v)
local notation "del" => fun v => trim m (d.sim m (γ v))
local notation "chart" => fun v => d.extend.sim m (γ v)

theorem width_le : width w ≤ 10^30 * w := by
  unfold width
  karith [h.tune.nonneg]

theorem lifts : Lifts (uncurry del) := by
  have hl : Lifts (fun z : V × Space K => m.latch z.2) :=
    .post (.snd .id) h.tune.lifts_latch
  have hx := h.shoot.lifts.comp ((LiftsOn.id.fst).pair hl)
    (fun _ _ => h.tune.latch_range _)
  exact (hx.post lifts_off).sub hl

variable [GenericTheory]

theorem ray (v) {a} (ha : m.Line a) :
    Ray g.ε m (γ v) (chart v).trail a :=
  (h.shoot.ray v (h.tune.line_range ha)).congr (p := width w) ha fun _ hb _ hc =>
    trim_pass (h.tune.latch_pass (h.tune.line_pass hb hc)) _

variable [Finite ρ] [ArcTheory] [ElemTheory]

omit [ElemTheory] in
theorem stable_shoot (v a) :
    Stable (width w) (v,m.latch a) (uncurry x) := by
  apply Stable.of_deriv (h.shoot.hol _ (h.tune.latch_range a))
  intro z hz _ hc
  rw [disc_prod] at hz
  exact h.shoot.rate _ (h.tune.latch_pad _ hz.2) hc

theorem stable (z) : Stable (width w) z (uncurry del) :=
  let hd := (h.tune.stable_latch z.2).comp (.snd (.id («x» := z)))
  (stable_off.comp ((h.stable_shoot z.1 z.2).comp
    («x» := z) (f := fun t => (t.1,m.latch t.2)) ((Stable.id.fst).pair hd))).sub hd

omit [GenericTheory] [ElemTheory] in
private theorem slice_hol (v) {a} (ha : a ∈ m.range) : HolAt (x v) a :=
  (show HolAt (uncurry x) (v,a) from ⟨_, h.shoot.hol v ha⟩).comp
    (.pair (.const v) .id)

variable [IntegrationTheory]

omit h [ElemTheory] in
private theorem tip_lip {S} {f : Space K → Space K} (hl : LiftsOn f S)
    (hh : ∀ c ∈ S, HolAt f c) (cv : Convex K S)
    (hd : ∀ c ∈ S, ∀ i, size (pd i f c) ≤ 0.1) :
    SizeLip 0.4 f S := by
  rw [show (0.4:K) = 4*0.1 by karith]
  exact fun _ ha _ hb => mvt_size hl hh (fun _ => cv.add_smul_sub_mem hb ha)
    (fun c hc => dif_size (hh c hc) _ (hd c hc))

theorem drift_lip (v) :
    SizeLip 0.4 (fun a => off (x v a) - a) m.range := by
  have hl : LiftsOn (x v) m.range :=
    h.shoot.lifts.comp (.pair (.const v) .id) (fun _ ha => ha)
  have ho (b) : HolAt off b := (stable_off (p := 0)).holAt
  have hh c (hc : c ∈ m.range) : HolAt (fun a => off (x v a) - a) c :=
    ((ho _).comp (h.slice_hol v hc)).sub .id
  exact tip_lip ((hl.post lifts_off).sub .id) hh convex_stamp
    (fun c hc => h.tune.drift_pd hc (h.shoot.ray _ hc) (h.slice_hol v hc))

theorem reach : Reach (width w) del where
  bound v a := h.tune.drift_ray (h.tune.latch_range a) (h.shoot.ray v (h.tune.latch_range a))
  lip v := fun a _ b _ =>
    ((h.drift_lip v).bound (h.tune.latch_range a) (h.tune.latch_range b)).trans
      (mul_le_mul_of_nonneg_left (h.tune.lip_latch ..) (by karith))
  lifts := h.lifts
  stable := h.stable

theorem scene (v) {U} (hu : m.Scene U) : m.Line ((chart v).back U) := by
  have land := h.tune.land hu
  have close := (h.ray v (h.tune.landing_line land)).near
  rw [h.tune.flat_flatBack (hu.2.trans (by karith)), size_sub_rev] at close
  apply h.tune.land_close land
  refine ⟨(h.reach.error v U (m.flatBack U)).trans ?_⟩
  apply le_trans (mul_le_mul_of_nonneg_left
    (close.trans_eq (g.nat 100).symm) (by karith))
  karith [g.drop (show (2:ℤ)<↑(100:ℕ) by decide), g.nn ↑(100:ℕ)]

theorem slice (v) : Charting.Slice g.ε m (γ v) (chart v) where
  ray := h.ray v
  left := h.reach.left v
  right := h.reach.right v
  scene := h.scene v
  near_back {U} hu := by
    have e : (chart v).trail ((chart v).back U) = U := h.reach.right ..
    have := h.tune.flatBack_ray hu (h.ray v hu)
    rwa [e] at this
  trail_low := h.reach.trail_low v
  back_low := h.reach.back_low v

theorem law : Charting.Law w g.ε m γ chart where
  slice := h.slice
  trail := ⟨h.reach.trail_lifts,fun y => ((h.reach.trail y).mono h.width_le).hol⟩
  back := ⟨h.reach.back_lifts,fun y => ((h.reach.back y).mono h.width_le).hol⟩
  trail_rate y := (h.reach.trail y).deriv
  back_rate y := (h.reach.back y).deriv

theorem renders (v) {τ : K} {T : Hy ℝ} {M : Hy (Mount ℝ)} {G : Hy (Metric ℝ)}
    (tiny : High (10 ^ 30 * w) τ) (pos : 0 < τ)
    (ht : Reads τ T) (hm : m.Renders M) (hg : Models (γ v) G) :
    (chart v).Renders (d.extend.real T M G) := by
  have hd : Models (del v) (rawTrim M (d.real T M G)) := by
    intro a _ A ha
    have hb := h.tune.models_latch hm trivial ha
    exact (reads_off (h.shoot.render v (tiny.mono h.width_le) pos ht hm hg
      (h.tune.latch_range a) hb)).sub hb
  exact h.reach.renders hd

theorem translate {ρ' : Type} [Finite ρ'] {γ' : (ρ' → K) → Metric K}
    {w' g'} (h' : Course d w' g' m γ') {v v' t z}
    (hc : Copied (γ v) (γ' v') t z) :
    Charting.Shift t z (chart v) (d.extend.sim m (γ' v')) := by
  let f := chart v
  let f' := d.extend.sim m (γ' v')
  let x' := d.sim m (γ' v')
  let del' := trim m x'
  have copy a (ha : a ∈ m.range) : x' (a + shift t z) = x v a + shift t z :=
    hc.ray (fun _ => h.shoot.ray v) (fun _ => h'.shoot.ray v') ha
  have drift a : del' (a + shift t z) = del v a := by
    rw [show del' = trim m x' from rfl, trim, m.latch_shift,
      copy _ (h.tune.latch_range a), off_add, off_shift, add_sub_add_right_eq_sub]
    rfl
  have trail a : f'.trail (a + shift t z) = f.trail a + shift t z := by
    change rail (a + shift t z + del' _) = rail (a + del v a) + _
    rw [drift,add_right_comm,rail_shift]
  refine ⟨trail,?_⟩
  intro U
  have eu : f.trail (f.back U) = U := h.reach.right ..
  calc
    _ = f'.back (f'.trail (f.back U + shift t z)) := by rw [trail,eu]
    _ = _ := h'.reach.left ..

end Course

/-! ## The positioning tool -/

theorem take_course [Finite ρ] (hd : d.Sound) {ε}
    (hw : Warm w ε m γ) (he : ε ≤ K.real d.extend.cut) :
    ∃ g : Grade, g.ε = ε ∧ Course d w g m γ := by
  have head := he.trans (K.real_strictMono.monotone
    (show d.extend.cut ≤ d.cut from min_le_left ..))
  have tiny := he.trans (K.real_strictMono.monotone
    (show d.extend.cut ≤ 1/10^30 from min_le_right ..))
  rw [map_div₀,map_pow,map_one,map_ofNat] at tiny
  exact ⟨⟨ε,hw.ready.pos,tiny⟩, rfl, ⟨hw.ready⟩, hd.2 hw head⟩

variable [GenericTheory] [ArcTheory] [IntegrationTheory] [ElemTheory]

omit [Zoom] in
theorem extend_sound (hd : d.Sound) : d.extend.Sound := by
  refine ⟨lt_min hd.1 (by karith), ?_⟩
  intro _ ρ _ w ε m γ hw he
  obtain ⟨g,rfl,h⟩ := take_course hd hw he
  refine ⟨h.law, fun v _ tiny pos T M G =>
    h.renders v (T := @T) (M := @M) (G := @G) tiny pos, ?_⟩
  intro v _ _ _ _ _ hw' he' v' t z e
  obtain ⟨_,_,h'⟩ := take_course hd hw' he'
  exact h.translate h' ⟨e⟩

omit [Zoom] in
theorem makePilot [Helm] : Pilot :=
  let ⟨d,hd⟩ := Helm.shoot
  ⟨d.extend, extend_sound hd⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Bow.makePilot

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Bow
