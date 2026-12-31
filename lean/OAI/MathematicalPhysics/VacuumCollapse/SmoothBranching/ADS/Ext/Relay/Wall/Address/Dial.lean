module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.BigZ
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Pole.Basis
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.AxK.ExteriorEllAxialKAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedImplicit
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Frames and labels at the wall

## Normalized coordinates at the wall and cap

Physical-to-state on the wall, including the photon-width rescaling of
the radial variable. The corresponding frame in the pole layer is
`level`. `express` on tangents becomes inverse to its derivative.

Introduce the precision hypothesis `Plumb` for courses (trajectory
charts), and verify some of the pose claims in `Address` under it.
These include:

* motion in chart passing to physical space and back
* derivative compatibility and inverse bounds
* position/velocity relations to the pole frame

Also useful: `dock_motion` to read a small position residual as a
controlled change of trench coordinates.

## Finding the label

Assume a course with injectivity, inverse existence over unit directions,
and estimates (`Plumb`). Here we also allow analytic dependence on a
spectator. We show the inverse is analytic. The analyticity width matters
and we use the quantitative residual version `arc_implicit`.

The construction provides lookup (`dial`) and a readout in the pole
trench (`flare`); for both we get analytic costs. The longitude-deck
ambiguity is irrelevant. In physical coordinates there can be a further
cost of the exponent of the photon width s; in normalized coordinates and
for the trench readout there is no such cost.

Also do some normal algebra, in particular giving exact relations for the
small yaw and time components.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped KArith KArith.Vector

section

open Ultra ZoomCalc
open Pole ZoomCalc.Cart ZoomCalc.BigZ AxK
open Set

variable [Zoom]

section Frame
variable {x y : Pt K} {p s : K} {e : Bool}

/-! ## Physical points -/

theorem flip_flip (e : Bool) (x : Pt K) : flip e (flip e x) = x :=
  (cape 0 0 e).orient_orient x

theorem flip_sub (e : Bool) (x y : Pt K) : flip e (x - y) = flip e x - flip e y := by
  cases e
  · rfl
  · exact ext4 (neg_sub' ..) rfl (neg_sub' ..) (neg_sub' ..)

theorem all_le_flip (e : Bool) (x : Pt K) (i : Fin 4) : |flip e x i| = |x i| := by
  cases e
  · rfl
  · fin_cases i
    exact abs_neg _
    rfl
    exact abs_neg _
    exact abs_neg _

theorem hol_flip (e : Bool) (S : Set (Pt K)) : Hol (flip e) S :=
  fun _ hx _ => flipArc hx e

theorem srad_flip [AxK.Theory] (e : Bool) (x : Pt K) : srad (flip e x) = srad x := by
  have hi (i : Fin 4) : flip e x i ^ 2 = x i ^ 2 := by
    rw [← sq_abs, all_le_flip, sq_abs]
  apply (sq_eq_sq₀ (srad_nonneg _) (srad_nonneg _)).mp
  simp only [srad_sq, hi]

theorem sp_cart (s : K) (q : State K) :
    ksp (cart s q) = (3 + s * q.2.2) • q.2.1 := by
  funext i
  rw [ksp_apply, cart, Matrix.cons_val_succ]

theorem cart_zero (s : K) (q : State K) : cart s q 0 = q.1 := rfl

theorem frame_left (hs : s ≠ 0) (hr : srad x ≠ 0) (e : Bool) :
    flip e (cart s (frame s e x)) = x := by
  convert flip_flip e x using 2
  refine ktx_ext rfl ?_
  rw [sp_cart]
  dsimp only [frame]
  rw [mul_div_cancel₀ _ hs, add_sub_cancel, smul_inv_smul₀ hr]

def Spherical (q : State K) : Prop := q.2.1 ⬝ᵥ q.2.1 = 1

variable {q : State K}

theorem norm_coord' {n : ℕ} (x : KV n) (d : K) (hd : 0 ≤ d)
    (h : x ⬝ᵥ x ≤ d ^ 2) (i : Fin n) : |x i| ≤ d := by
  apply abs_le_of_sq_le_sq _ hd
  rw [sq]
  exact le_trans (Finset.single_le_sum (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)) h

theorem Spherical.le [GenericTheory] (h : Spherical q) : size q.2.1 ≤ 1 :=
  size_vector_le zero_le_one (norm_coord' _ _ zero_le_one (by rw [show _ = _ from h, one_pow]))

theorem spherical_frame [AxK.Theory] (h : srad x ≠ 0) (s : K) (e : Bool) :
    Spherical (frame s e x) := by
  have hq (y : Pt K) : ksp y ⬝ᵥ ksp y = srad y ^ 2 :=
    (K.sq_sqrt (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)).symm
  unfold Spherical
  dsimp only [frame]
  rw [smul_dotProduct, dotProduct_smul, hq, srad_flip, smul_eq_mul, smul_eq_mul]
  karith [mul_inv_cancel₀ h * ((srad x)⁻¹ * srad x + 1)]

theorem Spherical.srad_cart [AxK.Theory] (h : Spherical q) (hr : 0 ≤ 3 + s * q.2.2)
    (e : Bool) : srad (flip e (cart s q)) = 3 + s * q.2.2 := by
  rw [srad_flip, srad, sp_cart, smul_dotProduct, dotProduct_smul,
      show _ = _ from h, smul_eq_mul, smul_eq_mul, mul_one, ← sq, K.sqrt_sq hr]

theorem Spherical.frame_cart [AxK.Theory] (h : Spherical q) (hs : s ≠ 0)
    (hr : 0 < 3 + s * q.2.2) (e : Bool) :
    frame s e (flip e (cart s q)) = q := by
  rw [frame, h.srad_cart hr.le, flip_flip, cart_zero, sp_cart,
    inv_smul_smul₀ hr.ne', add_sub_cancel_left, mul_div_cancel_left₀ _ hs]

/-! ## Estimates -/

section Estimate

def Scale (s : K) : Prop := 0 < s ∧ s ≤ 1

theorem Scale.price (hs : Scale s) : Price 0 s :=
  Price.one.of_abs_le (by simpa only [abs_one, abs_of_pos hs.1] using hs.2)

theorem low_one {x : K} (h : 1 ≤ x) : Low 0 x :=
  ExactPrice.one.low.of_abs_le ((abs_one.le.trans h).trans (le_abs_self _))

theorem high_le_one {x : K} (h : High 0 x) : |x| ≤ 1 :=
  (h.abs_lt (low_one le_rfl)).le.trans (abs_one.le)

theorem high_rad [AxK.Theory] {T} (h : High T (y - x)) : High T (srad y - srad x) :=
  let ⟨_, ht, hp⟩ := h; ⟨_, ht, price_srad_sub hp⟩

theorem near_rad [AxK.Theory] (hx : 2 ≤ srad x) (hy : High 0 (y - x)) :
    1 ≤ srad y := by
  karith [hx, abs_le.mp (high_le_one (high_rad hy))]

theorem frame_rad (hs : s ≠ 0) (e : Bool) (x y : Pt K) :
    srad y - srad x = s * (frame s e y - frame s e x).2.2 := by
  dsimp [frame]
  rw [← sub_div, sub_sub_sub_cancel_right, mul_div_cancel₀ _ hs]

theorem frame_near_rad (hs : Scale s) (hx : 2 ≤ srad x)
    (hy : |(frame s e y - frame s e x).2.2| ≤ 1) :
    1 ≤ srad y := by
  karith [frame_rad hs.1.ne' e x y, hx, hs.2, hs.1 * (abs_le.mp hy).1]

variable [GenericTheory]

theorem flip_le (e : Bool) (x : Pt K) : size (flip e x) ≤ size x :=
  size_vector_le (size_nonneg _) fun _ => (all_le_flip ..).le.trans (abs_apply_le_size _ _)

theorem frame_near_rad' (hs : Scale s) (hx : 2 ≤ srad x)
    (hy : size (frame s e y - frame s e x) ≤ 1) : 0 < srad y :=
  one_pos.trans_le (frame_near_rad hs hx
    (by rw [← size_k]; exact (size_snd_le _).trans ((size_snd_le _).trans hy)))

theorem frame_motion [AxK.Theory] (hs : Scale s) (hx : 2 ≤ srad x)
    (hy : |(frame s e y - frame s e x).2.2| ≤ 1) :
    size (frame s e y - frame s e x) ≤ size (y - x) + |(frame s e y - frame s e x).2.2| := by
  let d := frame s e y - frame s e x
  have hxy : size (flip e y - flip e x) ≤ size (y - x) := by
    rw [← flip_sub]
    exact flip_le ..
  refine size_prod_le ?_ (size_prod_le ?_ ?_)
  · exact le_add_of_le_of_nonneg ((size_apply_le _ 0).trans hxy) (abs_nonneg _)
  · have nx : 0 < srad x := by karith [hx]
    have ly := frame_near_rad hs hx hy
    have ny := one_pos.trans_le ly
    have eq (z : Pt K) (nz : 0 < srad z) :
        srad z • (frame s e z).2.1 = ksp (flip e z) := smul_inv_smul₀ nz.ne' _
    calc
      size d.2.1 ≤ size (srad y • d.2.1) := by
        rw [size_smul]
        exact le_mul_of_one_le_left (size_nonneg _) (ly.trans (le_abs_self _))
      _ = size (ksp (flip e y - flip e x) - (s * d.2.2) • (frame s e x).2.1) := by
        unfold d
        rw [ksp_sub, ← eq x nx, ← eq y ny, ← frame_rad hs.1.ne']
        congr 1
        rw [Prod.snd_sub, Prod.fst_sub]
        kmodule K
      _ ≤ _ := (size_sub_le ..).trans (add_le_add ?_ ?_)
    · exact size_pi_le (size_nonneg _) (fun i => (size_apply_le _ i.succ).trans hxy)
    · rw [size_smul, abs_mul, abs_of_pos hs.1]
      exact (mul_le_of_le_one_right (mul_nonneg hs.1.le (abs_nonneg _))
        (spherical_frame nx.ne' s e).le).trans (mul_le_of_le_one_left (abs_nonneg _) hs.2)
  · rw [size_k]; exact le_add_of_nonneg_left (size_nonneg _)

theorem high_size_bound {T : ℝ} {r : K} {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {z : A} (h : High T r) (hz : size z ≤ r) :
    High T z :=
  high_size.mp (h.of_abs_le ((abs_of_nonneg (size_nonneg _)).le.trans
    (hz.trans (le_abs_self _))))

theorem frame_finer [AxK.Theory] (hs : Scale s) (hx : 2 ≤ srad x)
    (e : Bool) {T a : ℝ} (hT : 0 ≤ T) (ha : 0 ≤ a) (hl : Low a s)
    (hy : High (T + a) (y - x)) :
    High T (frame s e y - frame s e x) := by
  have hr : High T (frame s e y - frame s e x).2.2 := by
    dsimp [frame]
    rw [← sub_div, sub_sub_sub_cancel_right]
    simpa only [add_sub_cancel_right] using (high_rad hy).div hl
  exact high_size_bound
    ((high_size.mpr (hy.mono (le_add_of_nonneg_right ha))).add hr.abs)
    (frame_motion hs hx (high_le_one (hr.mono hT)))

theorem frame_coarser [AxK.Theory] (hs : Scale s) (hx : srad x ∈ Icc 2 4)
    {T : ℝ} (hT : 0 ≤ T) (h : High T (frame s e y - frame s e x)) :
    High T (y - x) := by
  have nx : 0 < srad x := by karith [hx.1]
  have ny := one_pos.trans_le (frame_near_rad hs hx.1 (high_le_one (h.snd.snd.mono hT)))
  have pr : Price 0 (srad x) :=
    (Price.ofNat 4).of_abs_le
      ((abs_of_pos nx).le.trans (hx.2.trans (le_abs_self _)))
  have pv : Price 0 (frame s e y).2.1 := by
    apply price_size.mp
    exact Price.one.of_abs_le (by
      rw [abs_one, abs_of_nonneg (size_nonneg _)]
      exact (spherical_frame ny.ne' s e).le)
  have hr : High T (srad y - srad x) := by
    rw [frame_rad hs.1.ne' e]
    exact (hs.price.mul_high h.snd.snd).mono (zero_add _).ge
  rw [← flip_flip e (y - x)]
  apply high_size_bound _ (flip_le ..)
  rw [high_size, flip_sub, ← ktx_ksp (flip e y - flip e x)]
  refine High.ktx h.fst ?_
  have eq (z : Pt K) (nz : 0 < srad z) :
      srad z • (frame s e z).2.1 = ksp (flip e z) := smul_inv_smul₀ nz.ne' _
  rw [ksp_sub, ← eq y ny, ← eq x nx]
  exact High.sub_trans
    (by rw [← sub_smul]; exact (hr.smul_price pv).mono (add_zero _).ge)
    (b := srad x • (frame s e y).2.1)
    (by rw [← smul_sub]; exact (pr.smul_high h.snd.fst).mono (zero_add _).ge)

end Estimate

section Lens

variable [ArcTheory] [AxK.Theory] (hx : srad x ∈ Icc 2 4)

include hx in
theorem hol_frame (s : K) (e : Bool) : Hol (frame s e) (disc 0 x) := by
  have he : ExactPrice 0 (srad x) :=
    ⟨(Price.ofNat 4).of_abs_le (by
        rw [abs_of_nonneg (srad_nonneg _)]
        exact hx.2.trans (le_abs_self _)),
      low_one (by karith [hx.1])⟩
  have hr := hol_srad he.low
  have hi := hr.inv (p := 0) (fun y hy => by
    simpa only [add_sub_cancel] using he.add (high_rad (show High 0 (y - x) from hy)))
  have hf := hol_flip e (disc 0 x)
  have hv : Hol (fun y => ksp (flip e y)) (disc 0 x) :=
    hol_pi_iff.mpr fun i => hf.apply i.succ
  unfold frame
  simp only [div_eq_mul_inv]
  exact (hf.apply 0).pair ((hi.smul hv).pair ((hr.sub (.const 3)).mul (.const _)))

theorem lens [GenericTheory] (hs : Scale s) (hx : srad x ∈ Icc 2 4) (e : Bool) :
    Lens s e x where
  rad := hx
  hol := hol_frame hx s e
  left := frame_left hs.1.ne' (by karith [hx.1]) _
  dif u := by
    let d := sdir x ⬝ᵥ ksp u
    have nx : 0 < srad x := by karith [hx.1]
    have tr : Tip x u srad d :=
      (Tip.ofHol ⟨_, hol_srad (low_one (by karith [hx.1]))⟩ _).set (by
        rw [difZ_srad nx, dr]
        nth_rw 1 [← ktx_ksp u]
        rw [ktx_dotProduct, zero_mul, zero_add]; rfl)
    have tf : Tip x u (flip e) (flip e u) :=
      (Tip.id x u).orient (cape 0 0 e)
    have tv : Tip x u (fun y => ksp (flip e y)) (ksp (flip e u)) :=
      Tip.array fun i => tf.atIdx i.succ
    have tb := ((tf.atIdx 0).pair (((tr.inv nx.ne').smul tv).pair
      ((tr.subConst 3).divConst s))).val
    refine tb.trans (Prod.ext rfl (Prod.ext ?_ rfl))
    dsimp only [frame, d]
    rw [div_eq_mul_inv, ← inv_pow]
    kmodule K
  motion h := (frame_motion hs hx.1 h).trans
    (le_mul_of_one_le_left (add_nonneg (size_nonneg _) (abs_nonneg _)) (by karith))
  finer h a l := fun _ => frame_finer hs hx.1 e h a l
  coarser := frame_coarser hs hx

end Lens

end Frame

/-! ## Grain and cap -/

structure Fine (p : K) : Prop where
  pos : 0 < p
  small : p ≤ 1e-120
  exact : ExactPrice 0 p

variable {p s : K} {e : Bool} {q : State K} {b : Pt K}

abbrev height (p : K) : K := K.sqrt p * p

theorem ht_pos (hp : 0 < p) : 0 < height p :=
  mul_pos (K.sqrt_pos.mpr hp) hp

namespace Fine
variable (hp : Fine p)
include hp

theorem one : p ≤ 1 := by karith [hp.small]

theorem sqrt_pos : 0 < K.sqrt p := K.sqrt_pos.mpr hp.pos

theorem sqrt_sq : K.sqrt p ^ 2 = p := K.sq_sqrt hp.pos.le

theorem sqrt_one : K.sqrt p ≤ 1 := by
  karith [hp.sqrt_sq, hp.one, sq_nonneg (K.sqrt p - 1)]

theorem height_pos : 0 < height p := ht_pos hp.pos

theorem height_le : height p ≤ p := mul_le_of_le_one_left hp.pos.le hp.sqrt_one

theorem sq_height : p ^ 2 ≤ height p := by
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ hp.pos.le
  karith [hp.sqrt_sq, hp.sqrt_one * hp.sqrt_pos]

theorem pow_pos (n : ℕ) : 0 < p ^ n := _root_.pow_pos hp.pos n

theorem pow_le {m n : ℕ} (h : m ≤ n) : p ^ n ≤ p ^ m :=
  pow_le_pow_of_le_one hp.pos.le hp.one h

theorem pow_exact (n : ℕ) : ExactPrice 0 (p ^ n) := by
  simpa only [mul_zero] using hp.exact.pow n

theorem high_le {x : K} (h : High 0 x) (n : ℕ) : |x| ≤ p ^ n :=
  (h.abs_lt (hp.pow_exact n).low).le.trans (abs_of_pos (hp.pow_pos n)).le

theorem high_size_le [GenericTheory] {A : Type} [AddCommGroup A] [Module K A]
    [Prices A] [Arcs A] [Cart A] {x : A} (h : High 0 x) (n : ℕ) : size x ≤ p ^ n :=
  (le_abs_self _).trans (hp.high_le (high_size.mpr h) n)

theorem tiny_pow {n : ℕ} (h : 0 < n) : p ^ n ≤ p :=
  (hp.pow_le (show 1 ≤ n from h)).trans (pow_one _).le

end Fine

theorem cape_pos (hp : 0 < p) (hs : Scale s) (e : Bool) : (cape p s e).Positive :=
  ⟨hs.1, hp, K.sqrt_pos.mpr hp⟩

def flat (n : KV 3) : V2 K := ![n 0, n 1]

def tip (v : V2 K) : KV 3 := ![v 0, v 1, 1]

theorem flat_smul (c : K) (n : KV 3) : flat (c • n) = c • flat n := ext2 rfl rfl

theorem flat_add (n m : KV 3) : flat (n + m) = flat n + flat m := ext2 rfl rfl

theorem flat_sub (n m : KV 3) : flat (n - m) = flat n - flat m := ext2 rfl rfl

theorem flat_tip (v : V2 K) : flat (tip v) = v := ext2 rfl rfl

theorem tip_end (v : V2 K) : tip v 2 = 1 := rfl

theorem flat_ext {n m : KV 3} (h : flat n = flat m) (h2 : n 2 = m 2) : n = m := by
  funext i
  fin_cases i
  exact congrFun h 0
  exact congrFun h 1
  exact h2

theorem dot_flat (n m : KV 3) :
    n ⬝ᵥ m = flat n ⬝ᵥ flat m + n 2 * m 2 := by
  rw [dot2, dotProduct, Fin.sum_univ_three]
  rfl

theorem sec_sq (p : K) (v : V2 K) : sec p v ^ 2 = 1 + (p • v) ⬝ᵥ (p • v) :=
  secant_sq (p • v)

theorem sec_ge (p : K) (v : V2 K) : 1 ≤ sec p v := secant_ge (p • v)

theorem sec_pos (p : K) (v : V2 K) : 0 < sec p v := one_pos.trans_le (sec_ge ..)

theorem sec_exact (p : K) (v : V2 K) (hv : Price 0 (p • v)) :
    ExactPrice 0 (sec p v) := by
  constructor
  · let u := p • v
    have hp : Price 0 (1 + u ⬝ᵥ u) := Price.one.add (by
      rw [dot2]
      simpa only [add_zero] using ((hv.apply 0).mul (hv.apply 0)).add
        ((hv.apply 1).mul (hv.apply 1)))
    -- use 1 ≤ sec
    exact hp.of_abs_le (by
      dsimp [u]
      rw [abs_of_pos (sec_pos ..), ← sec_sq]
      calc
        _ ≤ sec p v ^ 2 := by karith [sec_ge p v * sec_pos p v]
        _ ≤ _ := le_abs_self _)
  · exact low_one (sec_ge ..)

theorem sec_a (p : K) (b : Pt K) : sec p (y b) ^ 2 = 1 + (p * a b) ^ 2 := by
  rw [sec_sq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_pow,
    a, norm_sq]
  karith

theorem level_n (p : K) (b : Pt K) :
    (level p b).2.1 = (sec p (y b))⁻¹ • tip (p • y b) := rfl

theorem level_last (p : K) (b : Pt K) :
    (level p b).2.1 2 = (sec p (y b))⁻¹ := by
  rw [level_n, Pi.smul_apply, tip_end, smul_eq_mul, mul_one]

theorem level_flat (p : K) (b : Pt K) :
    flat (level p b).2.1 = (sec p (y b))⁻¹ • (p • y b) := by
  rw [level_n, flat_smul, flat_tip]

theorem level_R (p : K) (b : Pt K) : (level p b).2.2 = rp + height p * b 1 := rfl

theorem level_first (p : K) (b : Pt K) : (level p b).1 = b 0 := rfl

theorem level_spherical (p : K) (b : Pt K) : Spherical (level p b) := by
  rw [Spherical, level_n, smul_dotProduct, dotProduct_smul, dot_flat,
    flat_tip, tip_end, one_mul, add_comm, ← sec_sq, smul_eq_mul, smul_eq_mul,
    sq, inv_mul_cancel_left₀ (sec_pos ..).ne', inv_mul_cancel₀ (sec_pos ..).ne']

theorem cape_cart (p s : K) (e : Bool) (b : Pt K) :
    (cape p s e).cart gloss b = flip e (cart s (level p b)) := by
  apply congrArg (flip e)
  refine ktx_ext rfl ?_
  rw [sp_cart, level_n, smul_smul, ← div_eq_mul_inv]
  refine flat_ext (ext2 rfl rfl) ?_
  symm
  rw [Pi.smul_apply, tip_end, smul_eq_mul, mul_one]; rfl

theorem cape_level [AxK.Theory] (hs : Scale s) (hr : 0 < (cape p s e).r (b 1)) :
    frame s e ((cape p s e).cart gloss b) = level p b := by
  rw [cape_cart]
  exact (level_spherical ..).frame_cart hs.1.ne' hr _

/-- Inverse to level (where appropriate). -/
def dock (p : K) (q : State K) : Pt K :=
  put q.1 ((q.2.2 - rp) / height p)
    (p⁻¹ • ((q.2.1 2)⁻¹ • flat q.2.1))

theorem dock_level (hp : 0 < p) (b : Pt K) : dock p (level p b) = b := by
  rw [dock, level_first, level_R, add_sub_cancel_left, mul_div_cancel_left₀ _ (ht_pos hp).ne',
    level_last, level_flat, inv_inv, smul_inv_smul₀ (sec_pos ..).ne',
    inv_smul_smul₀ hp.ne', put_split]

theorem level_dock (hp : 0 < p) (hq : Spherical q) (h : 0 < q.2.1 2) :
    level p (dock p q) = q := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · let k := q.2.1 2
    let v := y (dock p q)
    have eq : k • tip (p • v) = q.2.1 := by
      apply flat_ext
      · dsimp only [v]
        rw [flat_smul, flat_tip, dock, y_put, smul_inv_smul₀ hp.ne',
          smul_inv_smul₀ h.ne']
      · rw [Pi.smul_apply, tip_end, smul_eq_mul, mul_one]
    have hk : k * sec p v = 1 := by
      apply (sq_eq_sq₀ (mul_pos h (sec_pos ..)).le zero_le_one).mp
      rw [Spherical, ← eq, smul_dotProduct, dotProduct_smul, dot_flat, flat_tip, tip_end,
        one_mul, add_comm, ← sec_sq, smul_eq_mul, smul_eq_mul] at hq
      karith [hq]
    rw [level_n, ← eq_inv_of_mul_eq_one_left hk]
    exact eq
  · rw [level_R, dock, put_one, mul_div_cancel₀ _ (ht_pos hp).ne', add_sub_cancel]

/-! ## Tangents -/

theorem express_y (p : K) (v : V2 K) (k : State K) :
    y (express p v k) =
      (sec p v / p) • (flat k.2.1 - (k.2.1 2 * p) • v) :=
  y_put ..

theorem express_first (p : K) (v : V2 K) (k : State K) : express p v k 0 = k.1 := rfl

theorem express_x (p : K) (v : V2 K) (k : State K) :
    express p v k 1 = k.2.2 / height p := rfl

theorem dock_tip [ArcTheory] (p : K) (b : Pt K) (k : State K) :
    Tip (level p b) k (dock p) (express p (y b) k) := by
  have t := Tip.id (level p b) k
  have tv := t.snd.fst
  have f : Tip (level p b) k (fun q => flat q.2.1) (flat k.2.1) :=
    (tv.atIdx 0).vec2 (tv.atIdx 1)
  have h : (level p b).2.1 2 ≠ 0 :=
    level_last p b ▸ inv_ne_zero (sec_pos ..).ne'
  refine (t.fst.build ((t.snd.snd.subConst rp).divConst (height p))
    ((((tv.atIdx 2).inv h).smul f).constSmul (p⁻¹))).set ?_
  -- not rfl: avoid kernel comparing `put` arguments in unused entries
  refine ext4' (express_first ..).symm (express_x ..).symm ?_
  rw [express_y, y_put, level_flat, level_last, div_eq_mul_inv, ← inv_pow, inv_inv,
    smul_smul]
  -- combine s² and s⁻¹
  rw [sq, mul_assoc, mul_assoc, mul_inv_cancel₀ (sec_pos ..).ne']
  kmodule K

theorem dif_cap_through [ArcTheory] [AxK.Theory]
    (hp : 0 < p) (hs : Scale s) (hr : (cape p s e).r (b 1) ∈ Icc 2 4)
    (v : Pt K) :
    let B := cape p s e
    difZ (B.cap gloss) (B.cart gloss b) v =
      express p (y b) (difZ (frame s e) (B.cart gloss b) v) := by
  -- test on cart velocities; simpler local factorization dock frame
  intro B
  let x := B.cart gloss b
  have pos := cape_pos hp hs e
  have h0 : 0 < B.r (b 1) := by karith [hr.1]
  have hx : srad x ∈ Icc 2 4 := by
    unfold x B
    rw [cape_cart, (level_spherical ..).srad_cart (s := s) h0.le]
    exact hr
  have f := Tip.ofHol ⟨_, hol_frame hx s e⟩ v
  have d : Tip (frame s e x) (difZ (frame s e) x v) (dock p)
      (express p (y b) (difZ (frame s e) x v)) := by
    rw [show frame s e x = level p b from cape_level hs h0]
    exact dock_tip ..
  have xo : 0 < B.orient x 3 := by
    rw [B.orient_cart_third]
    exact div_pos h0 (secant_pos _)
  have ho := ((hol_flip e univ).apply 3).atZ_of_univ (x := x)
  refine ((f.thenTip d).congr (g := B.cap gloss) ?_).val
  filter_upwards [near_pos ho xo] with z hz
  have hg : 0 < B.r (B.cap gloss z 1) := by
    rw [pos.r_cap z]
    exact hz.trans_le (B.radius_ge _)
  have l := cape_level hs (p := p) (e := e) hg
  rw [pos.cart_cap z hz] at l
  rw [l, dock_level hp]

theorem velocity_through [ArcTheory] [ElemTheory] [AxK.Theory]
    (hp : 0 < p) (hs : Scale s) (hr : (cape p s e).r (b 1) ∈ Icc 2 4)
    (v : Pt K) :
    let B := cape p s e
    let k := difZ (frame s e) (B.cart gloss b) v
    B.velocity gloss b (put k.1 (s * k.2.2) (p • y (express p (y b) k))) = v := by
  intro B k
  let x := B.cart gloss b
  have h0 : 0 < B.r (b 1) := by karith [hr.1]
  have pos : B.Positive := cape_pos hp hs e
  have xo : 0 < B.orient x 3 := by
    rw [B.orient_cart_third]
    exact div_pos h0 (secant_pos _)
  have f : express p (y b) k = B.scale (B.pull x v) :=
    (dif_cap_through hp hs hr v).symm.trans (B.dif_cap x v xo)
  have hx := pos.velocity_pull x v xo
  rw [show B.cap gloss x = b from pos.cap_cart b h0,
    ← pos.unscale_scale (B.pull x v), ← f, Bay.unscale, express_first, express_x] at hx
  have eq : B.s * B.h * (k.2.2 / height p) = s * k.2.2 := by
    change s * height p * _ = _
    rw [mul_assoc, mul_div_cancel₀ _ (ht_pos hp).ne']
  rw [eq] at hx
  exact hx
/-! ## Analyticity of levels -/

section Hol

theorem high_y {T : ℝ} (h : High T b) : High T (y b) :=
  high_pi_iff.mpr (by
    intro i; fin_cases i
    exact h.apply 2
    exact h.apply 3)

theorem near_y (v : Price 0 (y b)) {b'} (h : High 0 (b' - b)) : Price 0 (y b') := by
  simpa only [y_sub, add_sub_cancel] using v.add (high_y h).price

theorem hol_y {A : Type} [Arcs A] {S : Set A} {f : A → Pt K} (h : Hol f S) :
    Hol (fun x => y (f x)) S :=
  hol_pi_iff.mpr (by
    intro i; fin_cases i
    exact h.apply 2
    exact h.apply 3)

variable [ArcTheory] [ElemTheory]

theorem hol_exact_sqrt (r : ℝ) : Hol K.sqrt {x | ExactPrice r x} := by
  intro f h d
  have p : ∀ t ∈ delta, ExactPrice r (f t) := fun _ ht => d ht
  exact (hol_sqrt (p 0 (by simp)).low).arc h (fun _ ht =>
    h.high_sub (fun t ht => (p t ht).price) ht (by simp))

variable {A : Type} [Arcs A] {S : Set A}

theorem hol_sec {f : A → V2 K} (h : Hol f S)
    (hv : ∀ x ∈ S, Price 0 (p • f x)) : Hol (fun x => sec p (f x)) S := by
  let u x := p • f x
  have g : Hol u S := (.smul (.const p) h)
  have k : Hol (fun x => 1 + u x ⬝ᵥ u x) S := by
    simp only [dot2]
    exact Hol.add (.const _) (((g.apply 0).mul (g.apply 0)).add ((g.apply 1).mul (g.apply 1)))
  apply (hol_exact_sqrt 0).comp k
  intro x hx
  show ExactPrice 0 (1 + (p • f x) ⬝ᵥ (p • f x))
  rw [← sec_sq]
  simpa only [mul_zero] using (sec_exact _ _ (hv x hx)).pow 2

theorem hol_level (hp : Fine p) (v : Price 0 (y b)) :
    Hol (level p) (disc 0 b) := by
  have h : Hol (fun x => x) (disc 0 b) := .id
  have hv (x) (hx : x ∈ disc 0 b) : Price 0 (p • y x) := by
    simpa only [add_zero] using hp.exact.price.smul (near_y v hx)
  have k := (hol_sec (hol_y h) hv).inv (fun x hx => sec_exact _ _ (hv x hx))
  have j : Hol (fun x => ![p * x 2, p * x 3, 1]) (disc 0 b) :=
    hol_pi_iff.mpr (by
      intro i; fin_cases i
      exact Hol.mul (.const p) (h.apply 2)
      exact Hol.mul (.const p) (h.apply 3)
      exact Hol.const 1)
  exact (h.apply 0).pair ((k.smul j).pair
    (Hol.add (.const rp) (Hol.mul (.const (height p)) (h.apply 1))))

theorem high_level [GenericTheory] (hp : Fine p) (v : Price 0 (y b))
    {b' T} (hT : 0 ≤ T) (h : High T (b' - b)) :
    High T (level p b' - level p b) := by
  have w := (hol_level hp v).snd.fst
  have price (z) : Price 0 (level p z).2.1 :=
    price_size.mp (Price.one.of_abs_le (by
      rw [abs_one, abs_of_nonneg (size_nonneg _)]
      exact (level_spherical ..).le))
  have ht := w.high_sub_disc (fun z _ => price z)
    (show b' ∈ disc 0 b from h.mono hT) mem_disc_self h
  rw [sub_zero, zero_add] at ht
  refine (h.apply 0).pair (ht.pair (show High T ((level p b').2.2 - (level p b).2.2) from ?_))
  have ph : Price 0 (height p) := Price.one.of_abs_le (by
    rw [abs_one, abs_of_pos hp.height_pos]
    exact hp.height_le.trans hp.one)
  rw [level_R, level_R, add_sub_add_left_eq_sub, ← mul_sub]
  exact (ph.mul_high (h.apply 1)).mono (zero_add _).ge

theorem express_level (hp : Fine p) (v : Price 0 (y b)) (u : Pt K) :
    express p (y b) (difZ (level p) b u) = u := by
  have t := Tip.ofHol ⟨_, hol_level hp v⟩ u
  exact ((t.thenTip (dock_tip ..)).congr
    (g := fun x => x) (Filter.Eventually.of_forall (dock_level hp.pos))).val.symm.trans
      (Tip.id b u).val

end Hol
/-! ## Extra room near the trench -/

/-- Buffer used for derivatives and comparison. -/
def yard : Set (Pt K) :=
  {b | |b 1| ≤ 1.10 ∧ a b ∈ Icc 0.14 0.73}

/-- A smaller buffer. -/
def belt : Set (Pt K) :=
  {b | |b 1| ≤ 1.05 ∧ a b ∈ Icc 0.145 0.725}

theorem trench_belt : trench ⊆ belt :=
  fun _ h => ⟨by karith [h.1], by karith [h.2.1], by karith [h.2.2]⟩

theorem belt_yard : belt ⊆ yard :=
  fun _ h => ⟨by karith [h.1], by karith [h.2.1], by karith [h.2.2]⟩

theorem trench_yard : trench ⊆ yard := trench_belt.trans belt_yard

theorem cape_radius (hp : Fine p) (hs : Scale s) (e : Bool) (hb : b ∈ yard) :
    (cape p s e).r (b 1) ∈ Icc 2 4 := by
  have h : |height p * b 1| ≤ 0.1 := by
    rw [abs_mul, abs_of_pos hp.height_pos]
    karith [hp.height_pos * hb.1, hp.height_le, hp.small]
  change 3 + s * (0.116 + height p * b 1) ∈ Icc _ _
  exact ⟨by karith [hs.1 * (abs_le.mp h).1, hs.1],
    by karith [hs.1 * (abs_le.mp h).2, hs.2]⟩

section Buffer

variable [GenericTheory]

theorem y_le (b : Pt K) : size (y b) ≤ size b :=
  size_pi_le (size_nonneg _) (by
    intro i; fin_cases i
    exact size_apply_le b 2
    exact size_apply_le b 3)

theorem yard_y (hb : b ∈ yard) : size (y b) ≤ 1 :=
  (size_vector_le (norm_nn _) (norm_coord _)).trans
    (show a b ≤ 1 by karith [hb.2.2])

theorem yard_price (hb : b ∈ yard) : Price 0 (y b) :=
  price_size.mp (Price.one.of_abs_le (by
    rw [abs_one, abs_of_nonneg (size_nonneg _)]
    exact yard_y hb))

theorem norm_size (v : V2 K) : gloss.norm v ≤ 2 * size v := by
  have h := (le_abs_self _).trans (BigZ.abs_dotProduct_le v v)
  rw [Fintype.card_fin, Nat.cast_ofNat] at h
  apply le_of_sq_le_sq _ (by karith [size_nonneg v])
  karith [norm_sq v, h, sq_nonneg (size v)]

theorem a_sub_le (b b' : Pt K) : |a b - a b'| ≤ 2 * size (b - b') := by
  calc
    _ ≤ gloss.norm (y b - y b') := by
      unfold a
      apply abs_le_of_sq_le_sq _ (norm_nn _)
      rw [sub_sq, norm_sq, norm_sq, norm_sq, dotProduct_sub, sub_dotProduct, sub_dotProduct,
        dotProduct_comm (y b') (y b)]
      karith [(abs_le.mp (dot_bound (y b) (y b'))).2]
    _ ≤ 2 * size (y b - y b') := norm_size _
    _ ≤ _ := by rw [← y_sub]; karith [y_le (b - b')]

theorem trench_near (hb : b ∈ trench) {b'} (h : size (b' - b) ≤ 0.001) :
    b' ∈ belt := by
  have h' : |b' 1 - b 1| ≤ _ := (abs_apply_le_size _ 1).trans h
  have k := abs_le.mp (a_sub_le b' b)
  refine ⟨abs_le.mpr ?_, by karith [k.1, h, hb.2.1], by karith [k.2, h, hb.2.2]⟩
  constructor <;> karith [abs_le.mp h', abs_le.mp hb.1]

theorem belt_near (hb : b ∈ belt) {b'} (h : size (b' - b) ≤ 0.001) :
    b' ∈ yard := by
  have h' : |b' 1 - b 1| ≤ _ := (abs_apply_le_size _ 1).trans h
  have k := abs_le.mp (a_sub_le b' b)
  refine ⟨abs_le.mpr ?_, by karith [k.1, h, hb.2.1], by karith [k.2, h, hb.2.2]⟩
  constructor <;> karith [abs_le.mp h', abs_le.mp hb.1]

theorem belt_disc (hp : Fine p) (hb : b ∈ belt) : disc 0 b ⊆ yard :=
  fun _ h => belt_near hb ((hp.high_size_le h 1).trans (by rw [pow_one]; karith [hp.small]))

end Buffer

theorem yard_sec (hp : Fine p) (hb : b ∈ yard) : sec p (y b) ≤ 2 := by
  have ht : (p * a b) ^ 2 ≤ 1 :=
    pow_le_one₀ (mul_nonneg hp.pos.le (norm_nn _))
      ((mul_le_of_le_one_right hp.pos.le (by karith [hb.2.2])).trans hp.one)
  apply le_of_sq_le_sq _ (by karith)
  karith [sec_a p b, ht]

theorem yard_level_last (hp : Fine p) (hb : b ∈ yard) :
    2⁻¹ ≤ (level p b).2.1 2 := by
  rw [level_last]
  exact inv_anti₀ (sec_pos ..) (yard_sec hp hb)

theorem dock_balance (hp : Fine p) (hq : q.2.1 2 ≠ 0) :
    (p * q.2.1 2) • y (dock p q) = flat q.2.1 := by
  rw [dock, y_put, smul_smul, smul_smul]
  have h : p * q.2.1 2 * p⁻¹ * (q.2.1 2)⁻¹ = 1 := by
    karith [mul_inv_cancel₀ hp.pos.ne' * (q.2.1 2 * (q.2.1 2)⁻¹), mul_inv_cancel₀ hq]
  rw [h, one_smul]

section Motion

variable [GenericTheory]

theorem flat_le (n : KV 3) : size (flat n) ≤ size n :=
  size_pi_le (size_nonneg _) (by
    intro i; fin_cases i
    exact size_apply_le n 0
    exact size_apply_le n 1)

theorem size4 {d : K} (h : |b 0| ≤ d) (k : |b 1| ≤ d) (l : size (y b) ≤ d) :
    size b ≤ d :=
  size_vector_le ((abs_nonneg _).trans h) (by
    intro i; fin_cases i
    exact h
    exact k
    exact (abs_apply_le_size (y b) 0).trans l
    exact (abs_apply_le_size (y b) 1).trans l)

/-- Small residual in normalized trench coordinates. -/
theorem dock_motion (hp : Fine p) (hb : b ∈ yard) {δ : K}
    (hd : δ ≤ 0.1) (h : size (q - level p b) ≤ δ) :
    0 < q.2.1 2 ∧ size (dock p q - b) ≤ δ / p ^ 2 := by
  let q₀ := level p b
  let r := q.2.1 2
  let r₀ := q₀.2.1 2
  have k : size (q.2.1 - q₀.2.1) ≤ δ :=
    (size_fst_le (q - q₀).2).trans ((size_snd_le _).trans h)
  have g : |r - r₀| ≤ δ := (abs_apply_le_size (q.2.1 - q₀.2.1) 2).trans k
  have u : 2⁻¹ ≤ r₀ := yard_level_last hp hb
  have w : 0.4 ≤ r := by karith [abs_le.mp g, u, hd]
  have nr : 0 < r := by karith [w]
  refine ⟨nr, size4 ?_ ?_ ?_⟩
  · apply le_trans (b := δ)
    · rw [← size_k]; exact (size_fst_le (q - q₀)).trans h
    · rw [le_div_iff₀ (hp.pow_pos _)]
      exact mul_le_of_le_one_right ((size_nonneg _).trans h) (pow_le_one₀ hp.pos.le hp.one)
  · have eq : (dock p q - b) 1 = (q.2.2 - q₀.2.2) / height p := by
      rw [Pi.sub_apply, dock, put_one, div_sub' hp.height_pos.ne']
      unfold q₀; rw [level_R]
      karith
    rw [eq, abs_div, abs_of_pos hp.height_pos]
    refine div_le_div₀ ((size_nonneg _).trans h) ?_ (hp.pow_pos _) hp.sq_height
    rw [← size_k]; exact (size_snd_le (q - q₀).2).trans ((size_snd_le _).trans h)
  · let v := y (dock p q) - y b
    have eq : (p * r) • v = flat (q.2.1 - q₀.2.1) - (p * (r - r₀)) • y b := by
      rw [flat_sub, ← dock_balance hp (q := q) nr.ne',
        ← dock_balance hp (q := q₀) (show r₀ ≠ 0 by karith [u]),
        show dock p q₀ = b from dock_level hp.pos _]
      unfold v r r₀
      kmodule K

    have hk : p * r * size v ≤ δ + δ := by
      rw [← abs_of_pos (mul_pos hp.pos nr), ← size_smul, eq]
      apply (size_sub_le ..).trans (add_le_add ((flat_le _).trans k) _)
      rw [size_smul, abs_mul, abs_of_pos hp.pos]
      exact (mul_le_of_le_one_right (by exact mul_nonneg hp.pos.le (abs_nonneg _))
        (yard_y hb)).trans ((mul_le_of_le_one_left (abs_nonneg _) hp.one).trans g)
    have sm : 2 * p ≤ r := by karith [w, hp.small]
    rw [y_sub, le_div_iff₀ (hp.pow_pos _)]
    change size v * _ ≤ δ
    karith [hk, sm * hp.pos * size_nonneg v]

end Motion

/-! ## The (longitude-periodic) sheet -/

variable {c : Course K} {z z' : Param K}

open Course (sheet)

/-- Cut used in a bounded search for pose labels. -/
def cut (p : K) : Set (Param K) :=
  {z | z.1 1 ∈ Icc (0.07 * p) (1.13 * p) ∧ |z.2| ≤ 1.157}

namespace Fine

variable (hp : Fine p)
include hp

theorem inset_core : inset p ⊆ core p :=
  fun _ h => ⟨⟨by karith [hp.pos, h.1.1], by karith [hp.pos, h.1.2]⟩, by karith [h.2]⟩

theorem core_cut : core p ⊆ cut p :=
  fun _ h => ⟨⟨by karith [hp.pos, h.1.1], by karith [hp.pos, h.1.2]⟩, by karith [h.2]⟩

theorem cut_sheet : cut p ⊆ sheet p :=
  fun _ h => ⟨⟨by karith [hp.pos, h.1.1], by karith [hp.pos, h.1.2]⟩, by karith [h.2]⟩

theorem sheet_band : sheet p ⊆ band p :=
  fun _ h => ⟨⟨by karith [hp.pos, h.1.1], by karith [hp.pos, h.1.2]⟩, by karith [h.2]⟩

theorem core_sheet : core p ⊆ sheet p := hp.core_cut.trans hp.cut_sheet

theorem inset_sheet : inset p ⊆ sheet p := hp.inset_core.trans hp.core_sheet

theorem tiny_label (h : High 0 (z' - z)) :
    (∀ i, |z'.1 i - z.1 i| ≤ 0.0001 * p) ∧ |z'.2 - z.2| ≤ 0.0001 := by
  constructor
  · intro i
    exact (hp.high_le (h.fst.apply i) 2).trans (by karith [hp.small * hp.pos, hp.pos])
  · exact (hp.high_le h.snd 1).trans (by karith [hp.small])

theorem cut_disc (hz : z ∈ cut p) : disc 0 z ⊆ sheet p := by
  intro z' h
  have t := hp.tiny_label h
  have u := abs_le.mp (t.1 1)
  refine ⟨⟨by karith [hz.1.1, hp.pos, u.1], by karith [hz.1.2, hp.pos, u.2]⟩, abs_le.mpr ?_⟩
  constructor <;> karith [abs_le.mp hz.2, abs_le.mp t.2]

theorem sheet_disc (hz : z ∈ sheet p) : disc 0 z ⊆ band p := by
  intro z' h
  have t := hp.tiny_label h
  have u := abs_le.mp (t.1 1)
  refine ⟨⟨by karith [hz.1.1, hp.pos, u.1], by karith [hz.1.2, hp.pos, u.2]⟩, abs_le.mpr ?_⟩
  constructor <;> karith [abs_le.mp hz.2, abs_le.mp t.2]

end Fine

theorem deck (d : decked z z') : z'.1 1 = z.1 1 ∧ z'.2 = z.2 := by
  obtain ⟨_, _, rfl⟩ := d
  simp [shift, axis]

theorem wrap_core (h : z ∈ core p) (d : decked z z') : z' ∈ core p :=
  ⟨(deck d).1 ▸ h.1, (deck d).2 ▸ h.2⟩

theorem wrap_exists (z : Param K) : ∃ z', decked z z' ∧ |z'.1 0| ≤ K.pi := by
  obtain ⟨k, hk, l⟩ := IntK.exists_nearest (z.1 0 / (2 * K.pi))
  refine ⟨_, ⟨-k, hk.neg, rfl⟩, ?_⟩
  change |z.1 0 + -k * (2 * K.pi) * 1| ≤ _
  have e := div_mul_cancel₀ (z.1 0) (show 2 * K.pi ≠ 0 by karith [K.pi_pos])
  exact abs_le.mpr ⟨by karith [e, (abs_le.mp l).1 * K.pi_pos],
    by karith [e, (abs_le.mp l).2 * K.pi_pos]⟩

theorem pi_ge_two : 2 ≤ K.pi := by
  simpa only [map_ofNat, K.pi] using K.real_strictMono.monotone Real.two_le_pi

theorem pi_le_four : K.pi ≤ 4 := by
  simpa only [map_ofNat, K.pi] using K.real_strictMono.monotone Real.pi_le_four

theorem holAt_place (hc : HolAt c z) (s : K) (e : Bool) : HolAt (c.place s e) z := by
  apply (hol_flip e univ).comp_atZ
  obtain ⟨r, k⟩ := hc
  have g := ((Hol.const 3).add ((Hol.const s).mul k.snd.snd)).smul k.snd.fst
  refine ⟨r, hol_pi_iff.mpr ?_⟩
  intro i
  fin_cases i
  exact k.fst
  exact g.apply 0
  exact g.apply 1
  exact g.apply 2

open Filter in
theorem dif_frame_place [ArcTheory] [AxK.Theory]
    (hc : HolAt c z) (hs : s ≠ 0) (hr : 3 + s * (c z).2.2 ∈ Icc 2 4)
    (unit : ∀ᶠ x in nhdsZ z, Spherical (c x))
    (e : Bool) (u : Param K) :
    difZ (frame s e) (c.place s e z) (difZ (c.place s e) z u) = difZ c z u := by
  have pos : 0 < 3 + s * (c z).2.2 := by karith [hr.1]
  have hd : srad (c.place s e z) ∈ Icc 2 4 := by
    have uz := mem_of_mem_nhdsZ unit
    rw [Course.place, uz.srad_cart pos.le]
    exact hr
  have g := (Tip.ofHol (holAt_place hc s e) u).through ⟨_, hol_frame hd s e⟩
  refine (g.congr (g := c) ?_).val.symm
  have r := (HolAt.const (3 : K)).add ((HolAt.const s).mul hc.snd.snd)
  filter_upwards [near_pos r pos, unit] with y hy hy'
  exact hy'.frame_cart hs hy e

/-- Some upper sizes and two-sided estimates for a course. -/
structure Plumb (p s : K) (c : Course K) : Prop where
  fine : Fine p
  fit : ∃ w, Fit p s w c
  radial {z : Param K} : z ∈ sheet p → 3 + s * (c z).2.2 ∈ Icc 2 4
  sound : c.Sound p s
  upper {z v : Param K} : z ∈ sheet p → size v ≤ 1 → Price 0 (difZ c z v)
  lips {z z' : Param K} : z ∈ sheet p → z' ∈ sheet p → |z'.1 0 - z.1 0| ≤ K.pi →
    size (z' - z) ≤ size (c z' - c z) / p ^ 6
  inverse {z : Param K} {q : State K} : z ∈ sheet p → Spherical q → size (q - c z) ≤ p ^ 25 →
    ∃ z' ∈ band p, c z' = q ∧ size (z' - z) ≤ size (q - c z) / p ^ 6

namespace Plumb

variable (h : Plumb p s c)
include h

theorem sc : Scale s :=
  let ⟨_, hx⟩ := h.fit; ⟨hx.1, hx.2.1⟩

theorem ready : ∃ w err tiny, c.Ready p w err tiny :=
  let ⟨_, hx⟩ := h.fit; let ⟨_, _, t, _⟩ := hx.2.2; ⟨_, _, _, t⟩

theorem temper : ∃ r, ∀ z ∈ band p, Hol c (disc r z) :=
  let ⟨_, _, _, t⟩ := h.ready; t.temper

theorem lifts : LiftsOn c (band p) :=
  let ⟨_, _, _, t⟩ := h.ready; t.lifts

theorem spherical (hz : z ∈ band p) : Spherical (c z) :=
  let ⟨_, _, _, t⟩ := h.ready; t.unit _ hz

theorem hol (hz : z ∈ sheet p) : HolAt c z :=
  let ⟨_, k⟩ := h.temper; ⟨_, k _ (h.fine.sheet_band hz)⟩

theorem periodic (hz : z ∈ band p) (d : decked z z') : c z' = c z :=
  let ⟨_, _, _, t⟩ := h.ready; t.periodic hz d

theorem dated [GenericTheory] (hz : z ∈ sheet p) : |z.1 2 - (c z).1| ≤ 10 := by
  obtain ⟨w, t⟩ := h.fit
  obtain ⟨_, _, r, he, _⟩ := t.2.2
  have err : |(c z).1 - (z.1 2 + K.sqrt 27 * z.2)| ≤ 1 := by
    rw [← size_k]
    exact (size_fst_le (c z - orbit p w z)).trans
      ((r.pos z (h.fine.sheet_band hz)).trans (he.2.trans (pow_le_one₀ h.fine.pos.le h.fine.one)))
  have bound : |K.sqrt 27 * z.2| ≤ 6 * 1.158 := by
    rw [abs_mul]
    refine mul_le_mul ?_ hz.2 (abs_nonneg _) (by karith)
    apply abs_le_of_sq_le_sq _ (by karith)
    rw [K.sq_sqrt (by karith)]
    karith
  apply abs_le.mpr
  constructor <;> karith [abs_le.mp err, abs_le.mp bound]

section Pose

variable [ArcTheory]

theorem periodic_dif (hz : z ∈ sheet p) (hz' : z' ∈ sheet p)
    (d : decked z z') (v : Param K) :
    difZ c z' v = difZ c z v := by
  obtain ⟨k, hk, rfl⟩ := d
  let a := (k * (2 * K.pi)) • axis (A := K) 0
  have t : Tip z v (fun x => x + a) v :=
    ((Tip.id z v).add (.const a)).set (add_zero _)
  refine ((t.through (h.hol hz')).congr (g := c) ?_).val.symm
  filter_upwards [disc_mem_nhdsZ 0] with y hy
  exact h.periodic (h.fine.sheet_disc hz hy) ⟨k, hk, rfl⟩

end Pose

theorem hol_place (hz : z ∈ sheet p) (e : Bool) : HolAt (c.place s e) z :=
  holAt_place (h.hol hz) s e

variable [AxK.Theory]

theorem frame_place (hz : z ∈ sheet p) (e : Bool) :
    frame s e (c.place s e z) = c z :=
  (h.spherical (h.fine.sheet_band hz)).frame_cart h.sc.1.ne'
    (by karith [(h.radial hz).1]) e

theorem radius_place (hz : z ∈ sheet p) (e : Bool) :
    srad (c.place s e z) ∈ Icc 2 4 := by
  rw [Course.place, (h.spherical (h.fine.sheet_band hz)).srad_cart (s := s)
    (by karith [(h.radial hz).1])]
  exact h.radial hz

section Pose

variable [ArcTheory]

theorem dif_place (hz : z ∈ sheet p) (e : Bool) (u : Param K) :
    difZ (frame s e) (c.place s e z) (difZ (c.place s e) z u) = difZ c z u := by
  refine dif_frame_place (h.hol hz) h.sc.1.ne' (h.radial hz) ?_ e u
  filter_upwards [disc_mem_nhdsZ 0] with y hy
  exact h.spherical (h.fine.sheet_disc hz hy)

theorem moving (hz : z ∈ sheet p) (e : Bool) (v : Pt K) :
    ∃ u, difZ (c.place s e) z u = v ∧
      difZ c z u = difZ (frame s e) (c.place s e z) v := by
  let f := (h.hol_place hz e).difZLinear
  let M := jacobian f
  have det : IsUnit M.det :=
    isUnit_iff_ne_zero.mpr (abs_pos.mp
      ((mul_pos h.sc.1 (h.fine.pow_pos 2)).trans_le (h.sound.jac e z hz).1))
  let w := M⁻¹.mulVec v
  let u := ∑ i, w i • axis (A := K) i
  have eq : f u = v := calc
    _ = M.mulVec w := by
      rw [show u = ∑ i, w i • axis (A := K) i from rfl, map_sum]
      funext i
      rw [Finset.sum_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
      rfl
    _ = v := by
      unfold w
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M det, Matrix.one_mulVec]
  change difZ (c.place s e) z u = v at eq
  exact ⟨u, eq, by rw [← eq, h.dif_place hz]⟩

end Pose

theorem motion [GenericTheory] (hz : z ∈ sheet p) {y : Pt K}
    (d : size (frame s e y - c z) ≤ p ^ 25) :
    ∃ z' ∈ band p, c.place s e z' = y ∧
      size (z' - z) ≤ size (frame s e y - c z) / p ^ 6 := by
  have r : 0 < srad y :=
    frame_near_rad' h.sc (h.radius_place hz e).1 (e := e) (by
      rw [h.frame_place hz]
      exact d.trans (pow_le_one₀ h.fine.pos.le h.fine.one))
  obtain ⟨y', hy, eq, dy⟩ := h.inverse hz (spherical_frame r.ne' s e) d
  exact ⟨y', hy, by rw [Course.place, eq, frame_left h.sc.1.ne' r.ne'], dy⟩

theorem inlet_iff (hz : z ∈ sheet p) (hb : b ∈ yard) :
    inlet p s e c b z ↔ c z = level p b := by
  constructor
  · intro t
    rw [← h.frame_place hz e, show _ = _ from t]
    exact cape_level h.sc (by karith [(cape_radius h.fine h.sc e hb).1])
  · intro t
    rw [inlet, cape_cart, Course.place, t]

theorem inlet_dif [ArcTheory] (hz : z ∈ sheet p) (hb : b ∈ yard)
    (t : inlet p s e c b z) (u : Param K) :
    difZ ((cape p s e).cap gloss) ((cape p s e).cart gloss b)
      (difZ (c.place s e) z u) =
    express p (y b) (difZ c z u) := by
  have eq := dif_cap_through h.fine.pos h.sc (cape_radius h.fine h.sc e hb)
    (difZ (c.place s e) z u)
  refine eq.trans ?_
  rw [← show _ = _ from t, h.dif_place hz]

theorem inlet_velocity [ArcTheory] [ElemTheory] (hz : z ∈ sheet p) (hb : b ∈ yard)
    (t : inlet p s e c b z) :
    difZ (c.place s e) z (0, 1) =
    (cape p s e).velocity gloss b
      (put (c.speed z).1 (s * (c.speed z).2.2)
        (p • y (express p (y b) (c.speed z)))) := by
  have eq := velocity_through h.fine.pos h.sc (cape_radius h.fine h.sc e hb)
    (difZ (c.place s e) z (0, 1))
  dsimp only at eq
  rw [← show _ = _ from t, h.dif_place hz] at eq
  exact eq.symm

end Plumb

end

open Ultra ZoomCalc
open Pole ZoomCalc.Cart ZoomCalc.BigZ AxK
open Set

open Course (sheet)

variable [Zoom]
variable {p s : K} {z z' : Param K} {T : ℝ}

/-! ## Price motion -/

section
variable [GenericTheory] {A B : Type}
  [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
  [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  {v : A} {w : B}

theorem Fine.inverse_price (hp : Fine p) {n : ℕ} (h : Price T v)
    (d : size w ≤ size v / p ^ n) : Price T w :=
  price_size.mp (by
    have k := (price_size.mpr h).div (hp.pow_exact n).low
    rw [sub_zero] at k
    exact k.of_abs_le (by
      rw [abs_of_nonneg (size_nonneg _)]
      exact d.trans (le_abs_self _)))

theorem Fine.inverse_high (hp : Fine p) {n : ℕ} (h : High T v)
    (d : size w ≤ size v / p ^ n) : High T w :=
  let ⟨_, ht, hv⟩ := h
  ⟨_, ht, hp.inverse_price hv d⟩

theorem price_unit (f : A →ₗ[K] B) (hw : ∀ v, size v ≤ 1 → Price 0 (f v))
    (v) (hv : Price 0 v) : Price 0 (f v) := by
  let d := 1 + size v
  have n : 0 < d := add_pos_of_pos_of_nonneg one_pos (size_nonneg _)
  have k : size (d⁻¹ • v) ≤ 1 := by
    rw [size_smul, abs_of_pos (inv_pos.mpr n)]
    rw [inv_mul_le_iff₀ n]
    unfold d; karith
  have dp : Price 0 d := Price.one.add (price_size.mpr hv)
  rw [← smul_inv_smul₀ n.ne' v, map_smul]
  exact (dp.smul (hw _ k)).mono (add_zero _).ge

end

/-- Fixed-course fee from width. -/
theorem Plumb.stationary [ArcTheory] [GenericTheory] {c : Course K} (h : Plumb p s c)
    (hz : z ∈ core p) (hT : 0 ≤ T) (hw : Hol c (disc T z)) (v : K) :
    Fee (fun _ => c) T v z := by
  refine ⟨hw.comp Hol.id.snd (fun _ (t : High T _) => t.snd), ?_⟩
  intro x hx
  change High T (x - _) at hx
  have k (y) (hy : y ∈ disc T z) (b) (hb : Price 0 b) : Price 0 (difZ c y b) := by
    have a := h.fine.cut_disc (h.fine.core_cut hz) (High.mono hy hT)
    exact price_unit (h.hol a).difZLinear (fun _ => h.upper a) b hb
  exact (hw.high_sub_of_difZ k hx.snd mem_disc_self hx.snd).mono (zero_add _).ge

theorem Plumb.return [GenericTheory] {c : Course K} (h : Plumb p s c)
    (hz : z ∈ cut p) (hT : 0 ≤ T) {q} (hq : Spherical q)
    (hm : High T (q - c z)) :
    ∃ z' ∈ sheet p, c z' = q ∧ High T (z' - z) := by
  obtain ⟨z', _, eq, d⟩ := h.inverse (h.fine.cut_sheet hz) hq
    (h.fine.high_size_le (hm.mono hT) _)
  have k := h.fine.inverse_high hm d
  exact ⟨_, h.fine.cut_disc hz (k.mono hT), eq, k⟩

theorem Plumb.internal [GenericTheory] {c : Course K} (h : Plumb p s c)
    (hz : z ∈ sheet p) (hz' : z' ∈ sheet p) (d : High 0 (z' - z))
    (g : Price T (c z' - c z)) :
    Price T (z' - z) :=
  h.fine.inverse_price g (h.lips hz hz'
    ((high_le_one (d.fst.apply 0)).trans (by karith [pi_ge_two])))

/-! ## The decoder in spherical coordinates -/

section Decoder

def pool (T : ℝ) (v : K) (q : State K) : Set (K × State K) :=
  {x | High T (x - (v, q)) ∧ Spherical x.2}

structure MapBack (p : K) (c : K → Course K) (T : ℝ) (v : K) (z : Param K)
    (g : K × State K → Param K) : Prop where
  hol : Hol g (pool T v (c v z))
  pose {x} : x ∈ pool T v (c v z) → g x ∈ sheet p ∧
    c x.1 (g x) = x.2 ∧ High T (g x - z)
  center : g (v, c v z) = z

variable [GenericTheory] [ArcTheory]
variable {c : K → Course K} {v : K}

theorem mapBack (h : ∀ v, Plumb p s (c v))
    (hz : z ∈ core p) (hT : 0 ≤ T) (hw : Fee c T v z) :
    ∃ g, MapBack p c T v z g := by
  have hp := (h v).fine
  have cutz := hp.core_cut hz
  let S := pool T v (c v z)
  let residual (x : K × State K) y := c x.1 y - x.2
  have cost (x) (hx : x ∈ S) (y) (hy : High T (y - z)) : High T (residual x y) := by
    have k : High T (c x.1 y - c v z) :=
      hw.2 (show (x.1, y) ∈ disc T (v, z) from hx.1.fst.pair hy)
    exact k.sub_trans hx.1.snd.sub_symm
  have lift (x) (hx : x ∈ S) : ∃ y ∈ sheet p, c x.1 y = x.2 ∧ High T (y - z) :=
    (h _).return cutz hT hx.2
      (High.sub_symm (cost x hx z mem_disc_self))
  choose! g pose using lift
  refine ⟨g, ?_, fun hx => pose _ hx, ?_⟩
  · intro x ha hx
    refine arc_implicit T T (fun t => residual (x t)) (Arc.const z)
      (pose _ (hx zero_mem_delta)).2.2 (fun t ht => sub_eq_zero.mpr (pose _ (hx ht)).2.1)
      ?_ (fun t ht y hy => (cost _ (hx ht) y hy).price) ?_
    · intro y hy hd
      exact (hw.1.arc (ha.fst.pair hy) (fun t ht => (hx ht).1.fst.pair (hd t ht))).sub ha.snd
    · intro t ht y hy q _ e
      obtain ⟨inS, eq, j⟩ := pose _ (hx ht)
      have sy := hp.cut_disc cutz (High.mono hy hT)
      exact (h (x t).1).internal sy inS ((j.sub_trans (High.sub_symm hy)).mono hT)
        (by rw [eq]; exact Price.sub_symm e)
  · have zs := hp.core_sheet hz
    obtain ⟨gs, eq, j⟩ := pose (v, c v z) ⟨mem_disc_self,
      (h v).spherical (hp.sheet_band zs)⟩
    change c v _ = c v z at eq
    exact sub_eq_zero.mp (zero_of_price fun _ =>
      (h v).internal zs gs (j.mono hT) (by rw [eq, sub_self]; exact Price.zero))

theorem decoder [Theory] (h : ∀ v, Plumb p s (c v))
    (hz : z ∈ core p) (hT : 0 ≤ T) (hw : Fee c T v z) (e : Bool) :
    ∃ g, Decoder p s e c T v z g := by
  obtain ⟨g, back⟩ := mapBack h hz hT hw
  let x := (v, (c v).place s e z)
  let f (y : K × Pt K) := (y.1, frame s e y.2)
  have sheet := (h v).fine.core_sheet hz
  have eq : frame s e x.2 = c v z := (h v).frame_place sheet e
  have lc := lens (h v).sc ((h v).radius_place sheet e) e
  have r {y} (hy : y ∈ pace s e T x) : High 0 (y.2 - x.2) :=
    (lc.coarser hT hy.2).mono hT
  have n {y} (hy : y ∈ pace s e T x) : srad y.2 ≠ 0 :=
    (one_pos.trans_le (near_rad lc.rad.1 (r hy))).ne'
  have send : MapsTo f (pace s e T x) (pool T v (c v z)) := by
    intro y hy
    rw [← eq]
    exact ⟨hy.1.pair hy.2, spherical_frame (n hy) s e⟩
  refine ⟨fun y => g (f y), ?_, ?_, back.hol.comp ?_ send,
    fun _ hy => (back.pose (send hy)).2.2⟩
  · intro y hy
    obtain ⟨iny, state, _⟩ := back.pose (send hy)
    change c y.1 _ = frame s e y.2 at state
    exact ⟨iny, by rw [Course.place, state, frame_left (h v).sc.1.ne' (n hy)]⟩
  · change g (v, frame s e x.2) = z
    rw [eq, back.center]
  · exact Hol.id.fst.pair (lc.hol.comp Hol.id.snd (fun _ hy => r hy))

end Decoder

/-! ## The taper -/

abbrev stamp (p : K) (z : Param K) : Seal K := formula p (z.1 1) z.2

section Stamp

private def wave (p l u r : K) (z : Param K) : K :=
  K.smoothTransition (1000 * (z.1 1 / p - l)) *
    K.smoothTransition (1000 * (u - z.1 1 / p)) *
    K.smoothTransition (10000 * (r + z.2)) *
    K.smoothTransition (10000 * (r - z.2))

private theorem stamp_eq :
    stamp p z = (wave p 0.090 1.110 1.154 z,
      wave p 0.085 1.115 1.155 z * z.1 1, wave p 0.085 1.115 1.155 z * z.2) := rfl

theorem stamp_bound : (stamp p z).1 ∈ Icc 0 1 := by
  have h {x y : K} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) : x * y ∈ Icc 0 1 :=
    ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_right hx.1 hy.2).trans hx.2⟩
  have g (x : K) : K.smoothTransition x ∈ Icc 0 1 :=
    ⟨K.smoothTransition.nonneg x, K.smoothTransition.le_one x⟩
  rw [stamp_eq]
  exact h (h (h (g _) (g _)) (g _)) (g _)

private theorem wave_support {l u r} (hw : wave p l u r z ≠ 0) :
    z.1 1 / p ∈ Icc l u ∧ |z.2| ≤ r := by
  have h {x : K} (hx : K.smoothTransition x ≠ 0) : 0 < x :=
    lt_of_not_ge fun k => hx (K.smoothTransition.zero_of_nonpos k)
  simp only [wave, ne_eq, mul_eq_zero, not_or] at hw
  obtain ⟨⟨⟨l', u'⟩, a⟩, b⟩ := hw
  exact ⟨⟨by karith [h l'], by karith [h u']⟩, abs_le.mpr ⟨by karith [h a], by karith [h b]⟩⟩

private theorem wave_full {l u r} (hl : l + 0.001 ≤ z.1 1 / p)
    (hu : z.1 1 / p ≤ u - 0.001) (hr : |z.2| ≤ r - 0.0001) : wave p l u r z = 1 := by
  unfold wave
  have t {x y : K} (a : x = 1) (b : y = 1) : x * y = 1 := by rw [a, b, one_mul]
  refine t (t (t ?_ ?_) ?_) ?_ <;>
    apply K.smoothTransition.one_of_one_le
  · karith [hl]
  · karith [hu]
  · karith [(abs_le.mp hr).1]
  · karith [(abs_le.mp hr).2]

private theorem wave_used (h : wave p 0.090 1.110 1.154 z ≠ 0) :
    wave p 0.085 1.115 1.155 z = 1 :=
  have k := wave_support h
  wave_full (by karith [k.1.1]) (by karith [k.1.2]) (by karith [k.2])

theorem stamp_used (h : (stamp p z).1 ≠ 0) : (stamp p z).2 = (z.1 1, z.2) := by
  rw [stamp_eq, wave_used h, one_mul, one_mul]

theorem stamp_core (hp : Fine p) (h : stamp p z ≠ 0) : z ∈ core p := by
  have g : wave p 0.085 1.115 1.155 z ≠ 0 := by
    intro e
    by_cases e' : wave p 0.090 1.110 1.154 z = 0
    · exact h (by rw [stamp_eq, e, e', zero_mul, zero_mul]; rfl)
    · exact zero_ne_one (e.symm.trans (wave_used e'))
  have k := wave_support g
  exact ⟨⟨(le_div_iff₀ hp.pos).mp k.1.1, (div_le_iff₀ hp.pos).mp k.1.2⟩, k.2⟩

theorem stamp_full (hp : Fine p) (h : z ∈ inset p)
    (d : High 0 (z' - z)) : stamp p z' = (1, z'.1 1, z'.2) := by
  obtain ⟨a, b⟩ := hp.tiny_label d
  have l := abs_le.mp (a 1)
  have k : (stamp p z').1 = 1 := by
    rw [stamp_eq]
    apply wave_full
    · rw [le_div_iff₀ hp.pos]
      karith [hp.pos, h.1.1, l.1]
    · rw [div_le_iff₀ hp.pos]
      karith [hp.pos, h.1.2, l.2]
    · apply abs_le.mpr; constructor <;> karith [abs_le.mp h.2, abs_le.mp b]
  exact Prod.ext k (stamp_used (k.symm ▸ one_ne_zero))

theorem stamp_deck (d : decked z z') (p : K) : stamp p z' = stamp p z := by
  unfold stamp
  rw [(deck d).1, (deck d).2]

theorem hol_stamp [ElemTheory] (hp : Fine p) (z : Param K) :
    Hol (stamp p) (disc 0 z) := by
  have t {f : Param K → K} (hf : Hol f (disc 0 z)) {d : K} (pd : Price 0 d)
      (df : ∀ y ∈ disc 0 z, High 0 (f y - f z)) :
      Hol (fun y => K.smoothTransition (d * f y)) (disc 0 z) := by
    apply (hol_smoothTransition (d * f z)).comp (Hol.mul (.const d) hf)
    intro y hy
    change High 0 (d * f y - d * f z)
    rw [← mul_sub]
    simpa only [add_zero] using pd.mul_high (df y hy)
  have i : Hol (fun x => x) (disc 0 z) := .id
  have a := i.fst.apply 1
  have b := i.snd
  have c : Hol (fun x => x.1 1 / p) (disc 0 z) := by
    simp only [div_eq_mul_inv]
    exact a.mul (.const _)
  have r {y} (hy : High 0 (y - z)) : High 0 (y.1 1 / p - z.1 1 / p) := by
    rw [← sub_div]
    exact ((hy.fst.apply 1).div hp.exact.low).mono (sub_zero _).ge
  have w (l u d) : Hol (wave p l u d) (disc 0 z) := by
    refine Hol.mul (.mul (.mul (t (c.sub (.const l)) (.ofNat _) ?_)
      (t (Hol.sub (.const u) c) (.ofNat _) ?_))
      (t (Hol.add (.const d) b) (.ofNat _) ?_))
      (t (Hol.sub (.const d) b) (.ofNat _) ?_) <;> intro y hy
    · rw [sub_sub_sub_cancel_right]
      exact r hy
    · rw [sub_sub_sub_cancel_left]
      exact (r hy).sub_symm
    · rw [add_sub_add_left_eq_sub]
      exact High.snd hy
    · rw [sub_sub_sub_cancel_left]
      exact High.sub_symm (High.snd hy)
  rw [show stamp p = _ from funext (fun _ => stamp_eq)]
  exact (w ..).pair (((w ..).mul a).pair ((w ..).mul b))

end Stamp
/-! ## Seal -/

open Classical in
def dial (p s : K) (e : Bool) (c : Course K) (x : Pt K) : Seal K :=
  if h : ∃ z ∈ sheet p, c.place s e z = x then stamp p h.choose else 0

section Fixed
variable {e : Bool} {c : Course K} {x : Pt K}

theorem dial_bound : (dial p s e c x).1 ∈ Icc 0 1 := by
  unfold dial
  split
  · exact stamp_bound
  · exact ⟨le_rfl, zero_le_one⟩

theorem dial_find (hp : Fine p) (g : dial p s e c x ≠ 0) :
    ∃ z ∈ core p, c.place s e z = x := by
  unfold dial at g
  split at g
  · rename_i h
    exact ⟨_, stamp_core hp g, h.choose_spec.2⟩
  · exact False.elim (g rfl)

theorem dial_lookup (h : Plumb p s c) (hz : z ∈ sheet p) (e : Bool) :
    dial p s e c (c.place s e z) = stamp p z := by
  have l : ∃ z' ∈ sheet p, c.place s e z' = c.place s e z := ⟨_, hz, rfl⟩
  rw [dial, dite_eq_left l]
  exact stamp_deck (h.sound.inj e hz l.choose_spec.1 l.choose_spec.2) p

end Fixed

section
variable [ArcTheory] [GenericTheory] [ElemTheory] [Theory]

theorem dial_wet {c : K → Course K} (h : ∀ v, Plumb p s (c v)) {v}
    (hz : z ∈ core p) (hT : 0 ≤ T) (hw : Fee c T v z) (e : Bool) :
    Hol (fun y => dial p s e (c y.1) y.2) (pace s e T (v, (c v).place s e z)) := by
  obtain ⟨g, d⟩ := decoder h hz hT hw e
  refine ((hol_stamp (h v).fine z).comp d.hol (fun _ hy => High.mono (d.into hy) hT)).congr ?_
  intro y hy
  obtain ⟨mem, eq⟩ := d.pose hy
  exact (dial_lookup (h y.1) mem e).symm.trans (congrArg _ eq)

theorem dial_width {c : K → Course K} (h : ∀ v, Plumb p s (c v))
    {a} (hT : 0 ≤ T) (ha : 0 ≤ a) (hl : Low a s)
    (hw : ∀ v, ∀ z ∈ core p, Fee c T v z) (e : Bool) (x : K × Pt K) :
    Hol (fun y => dial p s e (c y.1) y.2) (disc (T + a) x) := by
  by_cases g : ∃ y ∈ disc (T + a) x, dial p s e (c y.1) y.2 ≠ 0
  · obtain ⟨⟨v, b⟩, hy, d⟩ := g
    change dial p s e (c v) b ≠ 0 at d
    obtain ⟨z, hz, rfl⟩ := dial_find (h v).fine d
    have l := lens (h v).sc ((h v).radius_place ((h v).fine.core_sheet hz) e) e
    refine (dial_wet h hz hT (hw v z hz) e).mono ?_
    intro z' h'
    have j := High.sub_trans h' (High.sub_symm hy)
    exact ⟨j.fst.mono (le_add_of_nonneg_right ha), l.finer hT ha hl j.snd⟩
  · exact (Hol.const 0).congr (fun y hy => (not_ne_iff.mp (fun n => g ⟨y, hy, n⟩)).symm)

theorem dial_width_fixed {c : Course K} (h : Plumb p s c) {a}
    (hT : 0 ≤ T) (ha : 0 ≤ a) (hl : Low a s)
    (hw : ∀ z ∈ sheet p, Hol c (disc T z)) (e : Bool) (x : Pt K) :
    Hol (dial p s e c) (disc (T + a) x) := by
  have g (v : K) (z) (hz : z ∈ core p) : Fee (fun _ => c) T v z :=
    h.stationary hz hT (hw _ (h.fine.core_sheet hz)) v
  exact (dial_width (fun _ => h) hT ha hl g e (0, x)).comp
    ((Hol.const 0).pair Hol.id) (fun _ hy => High.pair mem_disc_self hy)

theorem dial_hol {c : Course K} (h : Plumb p s c) (e : Bool) (x : Pt K) :
    HolAt (dial p s e c) x := by
  obtain ⟨a, ha⟩ := exists_low h.sc.1.ne'
  obtain ⟨r, hw⟩ := h.temper
  refine ⟨_, dial_width_fixed h (le_max_left 0 r) (le_max_left 0 a)
    (ha.mono (le_max_right ..)) (fun z hz => ?_) e x⟩
  exact (hw z (h.fine.sheet_band hz)).mono (fun _ hy => High.mono hy (le_max_right ..))

theorem dial_dif {c : Course K} (h : Plumb p s c) (hz : z ∈ inset p) (e : Bool)
    (u : Param K) :
    difZ (dial p s e c) (c.place s e z) (difZ (c.place s e) z u) = (0, u.1 1, u.2) := by
  have w := (Tip.ofHol (h.hol_place (h.fine.inset_sheet hz) e) u).through (dial_hol h e _)
  have i := Tip.id z u
  have j := (Tip.const (1 : K)).pair ((i.fst.atIdx 1).pair i.snd)
  let f (y : Param K) : Seal K := (1, y.1 1, y.2)
  have jv : difZ f z u = (0, u.1 1, u.2) := j.val
  rw [← jv]
  refine (w.congr (g := f) ?_).val.symm
  filter_upwards [disc_mem_nhdsZ 0] with y hy
  rw [dial_lookup h (h.fine.cut_disc (h.fine.core_cut (h.fine.inset_core hz)) hy),
    stamp_full h.fine hz hy]

end

/-! ## Reading the conduit -/

def feed {A : Type} [Field A] [Ops A] (p : A) (w : Copy) (y : V2 A) (a : A)
    (speed yaw time : State A) : Sparks A :=
  ((a - low p w) / p, normal p y speed yaw time, heading p y speed)

def atPose (p : K) (w : Copy) (c : Course K) (b : Pt K) (z : Param K) : Sparks K :=
  feed p w (y b) (z.1 1) (c.speed z) (difZ c z (axis 0)) (difZ c z (axis 2))

def Meets (p : K) (c : Course K) (b : Pt K) (z : Param K) : Prop :=
  z ∈ sheet p ∧ c z = level p b

open Classical in
def flare (p : K) (w : Copy) (c : Course K) (b : Pt K) : Sparks K :=
  if h : ∃ z, Meets p c b z then atPose p w c b h.choose else 0

variable {b : Pt K} {c : Course K}

theorem flare_meet [ArcTheory] (h : Plumb p s c)
    (m : Meets p c b z) (w : Copy) : flare p w c b = atPose p w c b z := by
  have ex : ∃ z, Meets p c b z := ⟨_, m⟩
  rw [flare, dite_eq_left ex]
  have d := h.sound.inj false m.1 ex.choose_spec.1 (by
    rw [Course.place, Course.place, m.2, ex.choose_spec.2])
  unfold atPose Course.speed
  simp only [(deck d).1, h.periodic_dif m.1 ex.choose_spec.1 d]
/-- Projected velocity to be normalized into a heading. -/
abbrev aim (p : K) (v : V2 K) (speed : State K) : V2 K :=
  p • y (express p v speed)

/-- Hypotheses for the reading. In particular the heading is well-defined
on the enlarged trench. -/
structure Deep (p s : K) (c : Course K) : Prop extends Plumb p s c where
  enter {b : Pt K} : b ∈ yard → ∃ z ∈ inset p, c z = level p b
  len {b : Pt K} {z : Param K} : b ∈ yard → Meets p c b z →
    gloss.norm (aim p (y b) (c.speed z)) ∈ Icc 0.9 1.1

theorem len_exact {x : K} (h : x ∈ Icc 0.9 1.1) : ExactPrice 0 x := by
  constructor
  · exact (Price.ofNat 2).of_abs_le (by
      rw [abs_of_pos (show 0 < x by karith [h.1])]
      exact le_trans (by change x ≤ 2; karith [h.2]) (le_abs_self _))
  · have t := ExactPrice.real (show (1 : ℝ) / 2 ≠ 0 by norm_num)
    rw [map_div₀, map_one, map_ofNat] at t
    exact t.low.of_abs_le ((abs_of_pos (by karith)).le.trans
      ((show 1 / 2 ≤ x by karith [h.1]).trans (le_abs_self _)))

/-! ## Holomorphy of the conduit -/

section Algebra

variable {A : Type} [Arcs A] {S : Set A} {Y : A → V2 K} {V : A → State K}

theorem hol_flat {N : A → KV 3} (h : Hol N S) : Hol (fun x => flat (N x)) S :=
  hol_pi_iff.mpr (by
    intro i; fin_cases i
    exact h.apply 0
    exact h.apply 1)

theorem hol_put {t d : A → K} (ht : Hol t S) (hd : Hol d S) (h : Hol Y S) :
    Hol (fun x => put (t x) (d x) (Y x)) S :=
  hol_pi_iff.mpr (by
    intro i; fin_cases i
    exact ht
    exact hd
    exact h.apply 0
    exact h.apply 1)

theorem hol_cst_div {f : A → K} (hf : Hol f S) (d : K) :
    Hol (fun x => f x / d) S := by
  simp only [div_eq_mul_inv]
  exact hf.mul (.const _)

theorem hol_cofactor {t x u : A → Pt K} (ht : Hol t S) (hx : Hol x S) (hu : Hol u S) :
    Hol (fun a => cofactor (t a) (x a) (u a)) S := by
  have m (i j k) : Hol (fun a => minor i j k (t a) (x a) (u a)) S :=
    let r := fun i j k => (ht.apply i).mul
      (((hx.apply j).mul (hu.apply k)).sub ((hx.apply k).mul (hu.apply j)))
    ((r i j k).add (r j k i)).add (r k i j)
  apply hol_pi_iff.mpr
  intro i; fin_cases i
  exact m 1 2 3
  exact (m 0 2 3).neg
  exact m 0 1 3
  exact (m 0 1 2).neg

variable [ElemTheory] [ArcTheory]

theorem hol_express (hy : Hol Y S) (py : ∀ x ∈ S, Price 0 (p • Y x)) (hv : Hol V S) :
    Hol (fun x => express p (Y x) (V x)) S :=
  let v := hv.snd.fst
  hol_put hv.fst (hol_cst_div hv.snd.snd _)
    ((hol_cst_div (hol_sec hy py) _).smul
      ((hol_flat v).sub (((v.apply 2).mul (.const _)).smul hy)))

theorem hol_normalize (h : Hol Y S) (l : ∀ x ∈ S, ExactPrice 0 (gloss.norm (Y x))) :
    Hol (fun x => (gloss.norm (Y x))⁻¹ • Y x) S := by
  have n : Hol (fun x => gloss.norm (Y x)) S := by
    have d : Hol (fun x => Y x ⬝ᵥ Y x) S := by
      simp only [dot2]
      exact ((h.apply 0).mul (h.apply 0)).add ((h.apply 1).mul (h.apply 1))
    apply (hol_exact_sqrt 0).comp d
    intro x hx
    change ExactPrice _ (_ ⬝ᵥ _)
    rw [← norm_sq]
    simpa only [mul_zero] using (l x hx).pow 2
  exact (n.inv l).smul h

theorem hol_feed {P R : A → State K} {f : A → K}
    (hy : Hol Y S) (py : ∀ x ∈ S, Price 0 (p • Y x))
    (hf : Hol f S) (hv : Hol V S) (hp : Hol P S) (hr : Hol R S)
    (hl : ∀ x ∈ S, ExactPrice 0 (gloss.norm (aim p (Y x) (V x)))) (w : Copy) :
    Hol (fun x => feed p w (Y x) (f x) (V x) (P x) (R x)) S :=
  let v := hol_express hy py hv
  (hol_cst_div (hf.sub (.const _)) _).pair ((hol_cofactor (hol_express hy py hr)
    ((Hol.const _).smul v) (hol_express hy py hp)).pair
    (hol_normalize ((Hol.const p).smul (hol_y v)) hl))

end Algebra

section Hol

variable [ElemTheory] [ArcTheory] [GenericTheory]
variable {C : K → Course K} {v : K}

theorem follow (h : ∀ v, Plumb p s (C v))
    (hb : b ∈ yard) (hz : z ∈ core p) (hm : C v z = level p b)
    (hT : 0 ≤ T) (hw : Fee C T v z) :
    ∃ g, Hol g (disc T (v, b)) ∧ g (v, b) = z ∧
      ∀ x ∈ disc T (v, b), Meets p (C x.1) x.2 (g x) ∧ High T (g x - z) := by
  obtain ⟨f, r⟩ := mapBack h hz hT hw
  let j (x : K × Pt K) := (x.1, level p x.2)
  have k := (h v).fine
  have m := yard_price hb
  have i : Hol (fun x => x) (disc T (v, b)) := .id
  have jh : Hol j (disc T (v, b)) :=
    i.fst.pair ((hol_level k m).comp i.snd (fun _ hx => (High.snd hx).mono hT))
  have send : MapsTo j (disc T (v, b)) (pool T v (C v z)) := by
    rw [hm]
    intro x hx
    exact ⟨(High.fst hx).pair (high_level k m hT (High.snd hx)), level_spherical ..⟩
  refine ⟨fun x => f (j x), r.hol.comp jh send, ?_, ?_⟩
  · change f (v, level p b) = z
    rw [← hm, r.center]
  · intro x hx
    obtain ⟨n, e, d⟩ := r.pose (send hx)
    exact ⟨⟨n, e⟩, d⟩

omit [GenericTheory] [ElemTheory] in
theorem fee_columns (hw : Fee C T v z) (d : Param K) :
    Hol (fun x => difZ (C x.1) x.2 d) (disc T (v, z)) := by
  refine (hw.1.hol_difZ_const (.disc ..) (0, d)).congr ?_
  rintro ⟨t, a⟩ hx
  exact (((Tip.const t).pair (Tip.id a d)).through (hw.1.at_disc hx)).val.symm

theorem wet_flare (h : ∀ v, Deep p s (C v))
    (hb : b ∈ belt) (hz : z ∈ core p) (hm : C v z = level p b)
    (hT : 0 ≤ T) (hw : Fee C T v z) (w : Copy) :
    Hol (fun x => flare p w (C x.1) x.2) (disc T (v, b)) := by
  obtain ⟨g, hg, _, r⟩ := follow (fun v => (h v).toPlumb) (belt_yard hb) hz hm hT hw
  have i : Hol (fun x => x) (disc T (v, b)) := .id
  have send : MapsTo (fun x => (x.1, g x)) (disc T (v, b)) (disc T (v, z)) := by
    intro x hx
    change High T (x - _) at hx
    exact hx.fst.pair (r x hx).2
  have t := fun d => (fee_columns hw d).comp (i.fst.pair hg) send
  have hp := (h v).fine
  have hy (x) (hx : x ∈ disc T (v, b)) : x.2 ∈ yard :=
    belt_disc hp hb ((High.snd hx).mono hT)
  have py (x) (hx : x ∈ disc T (v, b)) : Price 0 (p • y x.2) :=
    (hp.exact.price.smul (yard_price (hy x hx))).mono (add_zero _).ge
  have a : Hol (fun x => atPose p w (C x.1) x.2 (g x)) (disc T (v, b)) := by
    have r0 := fun x hx => len_exact ((h _).len (hy x hx) (r x hx).1)
    exact hol_feed (hol_y i.snd) py (hg.fst.apply 1)
      (t (0, 1)) (t (axis 0)) (t (axis 2)) r0 w
  exact a.congr (fun x hx => (flare_meet (h _).toPlumb (r x hx).1 w).symm)

theorem flare_hol (h : Deep p s c) (hb : b ∈ belt) (w : Copy) :
    HolAt (flare p w c) b := by
  obtain ⟨z, hz, m⟩ := h.enter (belt_yard hb)
  obtain ⟨T, hT⟩ := h.temper
  have k := h.fine.inset_core hz
  have hw := h.stationary k (le_max_left 0 T)
    ((hT z (h.fine.sheet_band (h.fine.core_sheet k))).mono
      (fun _ d => High.mono d (le_max_right ..))) 0
  have i := wet_flare (fun _ => h) hb k m (le_max_left 0 T) hw w
  exact ⟨max 0 T, i.comp ((Hol.const 0).pair Hol.id)
    (fun _ hy => High.pair mem_disc_self hy)⟩

end Hol

/-! ## A pose varying near a trench point -/

open Filter

structure Trace (p : K) (c : Course K) (b : Pt K) (g : Pt K → Param K) : Prop where
  hol : HolAt g b
  meets : ∀ᶠ x in nhdsZ b, Meets p c x (g x)

namespace Trace

variable {g : Pt K → Param K} (t : Trace p c b g)

include t

theorem center : Meets p c b (g b) := let ⟨_, d⟩ := t.meets; d mem_disc_self

theorem state : (fun x => c (g x)) =ᶠ[nhdsZ b] level p :=
  t.meets.mono (fun _ h => h.2)

theorem flare_eq [ArcTheory] (h : Plumb p s c) (w : Copy) :
    flare p w c =ᶠ[nhdsZ b] fun x => atPose p w c x (g x) :=
  t.meets.mono (fun _ m => flare_meet h m w)

variable [ArcTheory] [ElemTheory] [GenericTheory]

omit [ElemTheory] [GenericTheory] in
theorem tangent (h : Plumb p s c) (u : Pt K) :
    difZ c (g b) (difZ g b u) = difZ (level p) b u :=
  (((Tip.ofHol t.hol u).through (h.hol t.center.1)).congr t.state).val.symm

theorem inverse (h : Plumb p s c) (hb : b ∈ yard) (u : Pt K) :
    express p (y b) (difZ c (g b) (difZ g b u)) = u := by
  rw [t.tangent h, express_level h.fine (yard_price hb)]

omit t in
theorem at_meet (h : Plumb p s c) (hb : b ∈ yard)
    (hz : z ∈ core p) (hm : c z = level p b) :
    ∃ g, Trace p c b g ∧ g b = z := by
  obtain ⟨T, hT⟩ := h.hol (h.fine.core_sheet hz)
  have f := h.stationary hz (le_max_left 0 T) (hT.mono
    (fun _ d => High.mono d (le_max_right ..))) 0
  obtain ⟨g, k, eq, r⟩ := follow (fun _ => h) hb hz hm (le_max_left 0 T) f
  have m : MapsTo (fun x => ((0 : K), x)) (disc (max 0 T) b) (disc (max 0 T) (0, b)) :=
    fun _ hx => High.pair mem_disc_self hx
  exact ⟨fun x => g (0, x), ⟨⟨_, k.comp ((Hol.const 0).pair .id) m⟩,
    ⟨_, fun _ hx => (r _ (m hx)).1⟩⟩, eq⟩

end Trace

/-! ## Some frame algebra -/

def push (p : K) (v : V2 K) : State K →ₗ[K] Pt K where
  toFun := express p v
  map_add' k l := by
    refine ext4' rfl (add_div ..) ?_
    rw [y_add, express_y, express_y, express_y]
    dsimp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
    rw [flat_add]; kmodule K
  map_smul' r k := by
    change express p v (r • k) = r • express p v k
    refine ext4' rfl (mul_div_assoc ..) ?_
    rw [y_smul, express_y, express_y]
    dsimp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
    rw [flat_smul]; kmodule K

theorem cofactor_kill (t x u : Pt K) :
    cofactor t x u ⬝ᵥ t = 0 ∧ cofactor t x u ⬝ᵥ x = 0 ∧ cofactor t x u ⬝ᵥ u = 0 := by
  rw [dot4, dot4, dot4]
  simp [cofactor, minor]
  exact ⟨by karith, by karith, by karith⟩

theorem cofactor_limit (v : V2 K) :
    cofactor (put 1 0 0) (put 0 1 0) (put 0 0 (J v)) = put 0 0 v := by
  apply ext4 <;> simp [cofactor, minor, put, J]

theorem kill (hp : Fine p) (v : V2 K) (speed yaw time : State K) :
    let F := normal p v speed yaw time
    F ⬝ᵥ express p v time = 0 ∧ F ⬝ᵥ express p v speed = 0 ∧ F ⬝ᵥ express p v yaw = 0 := by
  intro F
  obtain ⟨i, j, k⟩ := cofactor_kill (express p v time) (across p v speed) (express p v yaw)
  change F ⬝ᵥ ((10000 * height p) • express p v speed) = 0 at j
  rw [dotProduct_smul, smul_eq_mul] at j
  exact ⟨i, (mul_eq_zero.mp j).resolve_left (by karith [hp.height_pos]), k⟩

theorem time_push (p : K) (v : V2 K) :
    push p v (1, 0, 0) = put 1 0 0 := by
  change express _ _ _ = _
  refine ext4' (express_first ..) (zero_div _) ?_
  have f : flat 0 = 0 := ext2 rfl rfl
  rw [express_y, y_put]
  simp [f]

theorem yaw_push (hp : Fine p) (b : Pt K) :
    push p (y b) (0, spin (level p b).2.1, 0) = put 0 0 (J (y b)) := by
  change express _ _ _ = _
  refine ext4' (express_first ..) (zero_div _) ?_
  have f (n : KV 3) : flat (spin n) = J (flat n) := ext2 rfl rfl
  have z (n : KV 3) : spin n 2 = 0 := rfl
  rw [express_y, y_put]
  dsimp only
  rw [f, z, zero_mul, zero_smul, sub_zero, level_flat, J_smul, J_smul, smul_smul,
    div_mul_eq_mul_div, mul_inv_cancel₀ (sec_pos ..).ne', smul_smul,
    one_div, inv_mul_cancel₀ hp.pos.ne', one_smul]

abbrev pin (p : K) (c : Course K) (b : Pt K) (z : Param K) :=
  normal p (y b) (c.speed z) (difZ c z (axis 0)) (difZ c z (axis 2))

theorem pin_time (hp : Fine p) (b : Pt K) (c : Course K) (z : Param K) :
    pin p c b z 0 = -(pin p c b z ⬝ᵥ express p (y b) (c.timeError z)) := by
  let F := pin p c b z
  have k : F ⬝ᵥ push p (y b) (difZ c z (axis 2)) = 0 :=
    (kill hp _ _ _ _).1
  change F 0 = -(F ⬝ᵥ push _ _ _)
  rw [Course.timeError, map_sub, time_push, dotProduct_sub, k, dot4]
  simp [put]

theorem pin_yaw (hp : Fine p) (m : Meets p c b z) :
    pin p c b z ⬝ᵥ put 0 0 (J (y b)) =
      -(pin p c b z ⬝ᵥ express p (y b) (c.yawError z)) := by
  let F := pin p c b z
  have k : F ⬝ᵥ push p (y b) (difZ c z (axis 0)) = 0 :=
    (kill hp _ _ _ _).2.2
  change F ⬝ᵥ _ = -(F ⬝ᵥ push _ _ _)
  rw [Course.yawError, m.2, map_sub, yaw_push hp, dotProduct_sub, k, zero_sub, neg_neg]

theorem split_axes (u : Param K) :
    u.1 0 • axis 0 + u.1 1 • axis 1 + u.1 2 • axis 2 + u.2 • axis 3 = u := by
  apply Prod.ext
  · funext i; fin_cases i <;> simp [axis]
  · simp [axis]

/-- The cofactor is proportional to the differential of depth. -/
theorem normal_depth [GenericTheory] [ElemTheory] [ArcTheory]
    {g : Pt K → Param K} (t : Trace p c b g) (h : Plumb p s c) (hb : b ∈ yard) :
    ∃ a : K, ∀ u, pin p c b (g b) ⬝ᵥ u = a * ((difZ g b u).1 1 / p) := by
  let F := pin p c b (g b)
  let L := (push p (y b)).comp (h.hol t.center.1).difZLinear
  have kill' :
      F ⬝ᵥ L (axis 2) = 0 ∧ F ⬝ᵥ L (axis 3) = 0 ∧ F ⬝ᵥ L (axis 0) = 0 :=
    kill h.fine _ _ _ _
  refine ⟨(F ⬝ᵥ L (axis 1)) * p, fun u => ?_⟩
  have r : L (difZ g b u) = u := t.inverse h hb u
  rw [← split_axes (difZ g b u)] at r
  change F ⬝ᵥ u = _
  nth_rw 1 [← r]
  simp only [map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    kill'.1, kill'.2.1, kill'.2.2, mul_zero, add_zero, zero_add]
  rw [mul_assoc, mul_div_cancel₀ _ h.fine.pos.ne', mul_comm]

theorem aim_eq {v : V2 K} {speed : State K} (h : gloss.norm (aim p v speed) ≠ 0) :
    aim p v speed = gloss.norm (aim p v speed) • heading p v speed :=
  (smul_inv_smul₀ h _).symm

theorem heading_unit {v : V2 K} {speed : State K} (h : gloss.norm (aim p v speed) ≠ 0) :
    heading p v speed ⬝ᵥ heading p v speed = 1 := by
  let q := aim p v speed
  have e : heading p v speed = (gloss.norm q)⁻¹ • q := rfl
  rw [e, smul_dotProduct, dotProduct_smul, ← norm_sq, smul_eq_mul, smul_eq_mul,
    sq, inv_mul_cancel_left₀ h, inv_mul_cancel₀ h]

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Wall.Address
