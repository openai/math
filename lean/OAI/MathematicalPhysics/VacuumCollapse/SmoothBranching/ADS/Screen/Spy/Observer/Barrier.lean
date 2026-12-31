module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer.Average
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EE.Rel

/-!
# Normal-gauge estimate for the radial Hessian

Here we make the principal, pointwise estimate for the radial
Cauchy problem in the filtered angular band. It is important that
the constant be limited (bounded by an integer), not just of price
zero.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer

set_option autoImplicit false

@[expose] public section

noncomputable section
section
open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

open Matrix

variable [Zoom]

abbrev M0 := KMat 4 4
abbrev M1 := Fin 4 → M0
abbrev M2 := Fin 4 → M1

variable {w : ℝ} {x : KV 4} {h : Ten} {g H : M0}

def limitedRel : EE.Rel K K where
  r _ a _ := Limited a
  mono h _ := h
  add := Limited.add
  mul := Limited.mul
  neg := Limited.neg
  zero := .zero
  one := .one
  half := by
    rw [EE.half, map_inv₀, map_ofNat]
    exact ((Shadows.ofNat 2).inv (by norm_num)).limited

theorem relM (h : Limited g) : limitedRel.mat 0 g g := limited_matrix_iff.mp h

theorem unrelM (h : limitedRel.mat 0 g g) : Limited g := limited_matrix_iff.mpr h

theorem limited_E {u : M0} {a c : M1} {b d : M2}
    (hg : Limited g) (hu : Limited u) (ha : Limited a) (hb : Limited b)
    (hh : Limited H) (hc : Limited c) (hd : Limited d) :
    Limited (EE.linEinstein 0 g u a b H c d) :=
  unrelM (limitedRel.linEinstein limitedRel.zero (relM hg) (relM hu)
    (fun i => relM (limited_pi_iff.mp ha i))
    (fun i j => relM (limited_pi_iff.mp (limited_pi_iff.mp hb i) j)) (relM hh)
    (fun i => relM (limited_pi_iff.mp hc i))
    (fun i j => relM (limited_pi_iff.mp (limited_pi_iff.mp hd i) j)))

def side (n v : KV 4) := v - (n ⬝ᵥ v) • n

theorem side_tangent {n : KV 4} (hn : n ⬝ᵥ n = 1) (v) :
    n ⬝ᵥ side n v = 0 := by rw [side, dotProduct_sub, dotProduct_smul, hn, smul_eq_mul, mul_one, sub_self]

theorem limited_side {n v} (hn : Limited n) (hv : Limited v) : Limited (side n v) :=
  hv.sub ((limited_dot hn hv).smul hn)

theorem symbol_side {n : KV 4} (hn : n ⬝ᵥ n = 1) (hh : H.IsSymm)
    (h0 : H *ᵥ n = 0) (v w : KV 4) :
    side n v ⬝ᵥ (EE.ricciSymbol g n H *ᵥ side n w) =
      (n ⬝ᵥ (g *ᵥ n)) * (v ⬝ᵥ (H *ᵥ w)) := by
  have e (u : KV 4) : EE.sym n u = vecMulVec n u + vecMulVec u n := rfl
  rw [EE.ricciSymbol, e, sub_mulVec, add_mulVec, vmv, vmv, side_tangent hn, zero_smul,
    add_zero, dotProduct_sub, dotProduct_smul, dotProduct_comm _ n, side_tangent hn,
    smul_zero, sub_zero, smul_mulVec, dotProduct_smul]
  simp only [side, mulVec_sub, mulVec_smul, h0, smul_zero, sub_zero]
  rw [sub_dotProduct, smul_dotProduct, adj n H, hh.eq, h0, zero_dotProduct, smul_zero, sub_zero]
  rfl

theorem limited_plane {n} (hn : Limited n) (hh : Limited H) :
    Limited (EE.plane n H) :=
  limited_pi_iff.mpr fun i => limited_pi_iff.mpr fun j =>
    (((limited_pi_iff.mp hn i).mul (limited_pi_iff.mp hn j)).neg).smul hh

namespace Beyond

variable [AxK.Theory]

theorem metric (hx : Beyond x) : EE.IsMetric (schwarzPilot.g x) := by
  refine ⟨by rw [hx.schwarz_loom]; exact loom_symm .., isUnit_iff_ne_zero.mpr ?_⟩
  refine left_ne_zero_of_mul (b := (schwarzPilot.g x)⁻¹.det) ?_
  rw [← det_mul, hx.inv_schwarz_loom, hx.schwarz_loom, hx.loom_mul, neg_mul_neg,
    mul_inv_cancel₀ hx.lapse_pos.ne', inv_mul_cancel₀ hx.lapse_pos.ne']
  simp [loom]

theorem of_symbol (hx : Beyond x) (hh : H.IsSymm) (h0 : H *ᵥ dr x = 0)
    (hs : Limited (EE.ricciSymbol (schwarzPilot.g x)⁻¹ (dr x) H)) : Limited H := by
  refine limited_matrix_iff.mpr fun i j => ?_
  have s (i) := limited_side hx.limited_dr (limited_basis i)
  have t := hx.limited_inv_lapse.mul (limited_dot (s i) (limited_vec hs (s j)))
  rwa [symbol_side hx.unit hh h0, hx.inv_schwarz_dr, dotProduct_smul, hx.unit,
    smul_eq_mul, mul_one, inv_mul_cancel_left₀ hx.lapse_pos.ne', single_dotProduct,
    one_mul, mulVec_single_one] at t

theorem of_equation (hx : Beyond x) (hh : H.IsSymm) (h0 : H *ᵥ dr x = 0)
    {a cd : M1} {b d : M2} {v : M0}
    (ha : Limited a) (hb : Limited b) (hv : Limited v) (hc : Limited cd)
    (hd : Limited (d + EE.plane (dr x) H))
    (he : Limited (EE.linEinstein 0 (schwarzPilot.g x) (schwarzPilot.g x)⁻¹ a b v cd d)) :
    Limited d := by
  have t := (limited_E hx.limited_g hx.limited_inv_g ha hb hv hc hd).sub he
  rw [← (EE.linEinstein_linear ..).sub, sub_self, sub_self, add_sub_cancel_left,
    EE.linEinstein_plane _ _ hx.metric.inv_isSymm a b (dr x) hh] at t
  have r := (show Limited (2:K) from (Shadows.ofNat 2).limited).smul t
  rw [smul_smul, EE.half, map_inv₀, map_ofNat, mul_inv_cancel₀ (by norm_num), one_smul] at r
  have s := unrelM (limitedRel.rev (relM hx.limited_g) (relM hx.limited_inv_g) (relM r))
  rw [hx.metric.rev_rev (by simp)] at s
  have p := hd.sub (Observer.limited_plane hx.limited_dr (hx.of_symbol hh h0 s))
  rwa [add_sub_cancel_right] at p

variable [AFTheory] [ArcTheory]
open Ext.EE.Spot

theorem scaled (hx : Beyond x) (hh : H.IsSymm) (h0 : H *ᵥ dr x = 0)
    {c : K} (hv : Limited (c • h x)) (hd : Limited ((c*srad x) • dm h x))
    (hdd : Limited ((c*srad x^2) • ddm h x + EE.plane (dr x) H))
    (he : Limited ((c*srad x^2) • A schwarzPilot h x)) :
    Limited ((c*srad x^2) • ddm h x) := by
  refine hx.of_equation hh h0 hx.limited_dm hx.limited_ddm hv hd hdd ?_
  have t := EE.linEinstein_rescale (one_mul (1:K)) (srad x) 0 (schwarzPilot.g x)
    (schwarzPilot.g x)⁻¹ (dm schwarzPilot.g x) (ddm schwarzPilot.g x)
    (h x) (dm h x) (ddm h x)
  simp only [one_mul, mul_zero, one_smul] at t
  rw [← smul_smul c, ← smul_smul c, (EE.linEinstein_linear ..).smul, t, smul_smul]
  exact he

end Beyond

/-! ### Limited estimates with vector directions -/

open Ext.EE.Spot

variable {u v : KV 4} {c : K} {d : ℕ}

theorem leg_sum (u : KV 4) : ∑ i, u i • leg i = u := by
  simpa only [leg, ← Pi.single_smul, smul_eq_mul, mul_one] using Finset.univ_sum_single u

def diff (h : Ten) (v : KV 4) : Ten := fun x => difZ h x v

def hess (h : Ten) (x u v : KV 4) := difZ (diff h v) x u

section
variable [ArcTheory]

theorem dif_entry (ha : HolAt h x) (i j v) :
    difZ (fun x => h x i j) x v = difZ h x v i j :=
  ha.difZ_linear (entryLinearMap K K i j) v

theorem dif_lim (ha : HolAt h x) (hd : ∀ i, Limited (c • difZ h x (leg i))) (hv : Limited v) :
    Limited (c • difZ h x v) := by
  rw [← leg_sum v, ha.difZ_dir_sum, Finset.smul_sum]
  refine limited_sum fun i _ => ?_
  rw [ha.difZ_dir_smul, smul_comm]
  exact (limited_pi_iff.mp hv i).smul (hd i)

theorem dm_lim (ha : HolAt h x) (hd : Limited (c • dm h x)) (hv : Limited v) :
    Limited (c • difZ h x v) :=
  dif_lim ha (fun i => by rw [← dm_eq ha]; exact limited_pi_iff.mp hd i) hv

theorem hess_comm (ha : HolAt h x) (u v) : hess h x u v = hess h x v u :=
  ha.difZ_comm ..

variable [AFTheory]

theorem ddm_lim (hw : 0 ≤ w) (H : RegAF w h) (hx : x ∈ extAF w)
    (hd : Limited (c • ddm h x)) (hu : Limited u) (hv : Limited v) :
    Limited (c • hess h x u v) := by
  refine dif_lim ((H.dif hw v).holAt hx) (fun i => ?_) hu
  change Limited (_ • hess h x _ _)
  rw [hess_comm (H.holAt hx)]
  refine dif_lim ((H.dif hw (leg i)).holAt hx) (fun j => ?_) hv
  unfold diff
  rw [← ddm_eq hw H hx]
  exact limited_pi_iff.mp (limited_pi_iff.mp hd j) i

theorem TOrbit.diff (hw : 0 ≤ w) (H : RegAF w h) (hh : TOrbit w d h) (v) :
    TOrbit w (d+1) (diff h v) := by
  intro i j x hx
  exact ((hh i j).dif hw (fun _ hy =>
    (H.holAt hy).linear (entryLinearMap K K i j)) v x hx).congr fun q =>
      dif_entry (H.holAt (R_ext q hx)) i j v

theorem hess_symm (hw : 0 ≤ w) (H : TenOK w h) (hx : x ∈ extAF w) (u v) :
    (hess h x u v).IsSymm := by
  have ha : HolAt (diff h v) x := (H.toRegAF.dif hw v).holAt hx
  ext i j
  rw [transpose_apply, hess, ← dif_entry ha, ← dif_entry ha]
  exact difZ_congr (Filter.eventually_of_mem (extAF_mem hw hx) fun _ hy =>
    (dif_symm hw H hy v).apply i j) u

variable [AxK.Theory]

theorem TOrbit.tangent (hw : 0 ≤ w) (hh : TOrbit w d h) (hx : x ∈ extAF w) (ha : HolAt h x)
    (ht : difZ h x dt = 0) (hp : ∀ q, Limited (c • h (R q *ᵥ x))) (hv : Limited v) :
    Limited ((c * srad x) • difZ h x (side (dr x) v)) := by
  have b := beyond hw hx
  refine limited_matrix_iff.mpr fun i j => ?_
  rw [Matrix.smul_apply, ← dif_entry ha]
  exact (hh i j).bound_tangent hw hx (ha.linear (entryLinearMap K K i j))
    (by rw [dif_entry ha, ht]; rfl) c (fun q => limited_matrix_iff.mp (hp q) i j)
    _ (side_tangent b.unit _) (limited_side b.limited_dr hv)

theorem hess_normal (hw : 0 ≤ w) (H : RegAF w h) (N : Normal w h) (hx : x ∈ extAF w) :
    hess h x (dr x) (dr x) *ᵥ dr x = 0 := by
  obtain ⟨n, en, e⟩ := as_place hw hx
  let f := diff h (dr x)
  let l := (mulVecBilin (m := Fin 4) K K).flip (dr x)
  let p := place (x 0) n
  have hp : HolAt p (srad x) := ⟨0, (hol_place _ n).mono (Set.subset_univ _)⟩
  change p _ = _ at e
  have hf : HolAt f (p (srad x)) := by rw [e]; exact (H.dif hw (dr x)).holAt hx
  have eq : Filter.EventuallyEq (nhdsZ (srad x)) (fun r => l (f (p r))) (fun _ => 0) := by
    refine Filter.eventually_of_mem (seat_near (srad_seat hx)) fun r hr => ?_
    have he := normal_dif hw H N (place_ext (x 0) n hw hr)
    rw [place_dr _ _ (seat_pos hw hr), en] at he
    exact he
  have d := difZ_congr eq 1
  have dp : difZ p (srad x) 1 = dr x := (dif_place ..).trans en
  rw [(hf.comp hp).difZ_linear, hf.difZ_comp hp, dp, e, difZ_const] at d
  exact d

end

structure Radial (w : ℝ) (d : ℕ) (h : Ten) : Prop where
  width : 0 ≤ w
  ok : TenOK w h
  normal : Normal w h
  low : TOrbit w d h

namespace Radial

variable [AxK.Theory]

theorem time (H : Radial w d h) (hx : x ∈ extAF w) : difZ h x dt = 0 := by
  refine (difZ_congr_line (g := fun _ => h x) (y := x) (w := dt) ?_).trans (difZ_const ..)
  refine Filter.Eventually.of_forall fun t => ?_
  have : x + t • dt = shiftT t x := by
    ext i; cases i using Fin.cases <;> simp [dt_eq, shiftT, ksp]
  rw [this]; exact H.ok.sta _ hx t

variable [AFTheory] [ArcTheory]

theorem time2 (H : Radial w d h) (hx : x ∈ extAF w) (v) :
    difZ (diff h v) x dt = 0 :=
  (hess_comm (H.ok.holAt hx) dt v).trans
    ((difZ_congr (Filter.eventually_of_mem (extAF_mem H.width hx) (fun _ => H.time)) v).trans
      (difZ_const ..))

theorem mixed (H : Radial w d h) (hx : x ∈ extAF w)
    (hp : ∀ q, Limited ((c * srad x) • dm h (R q *ᵥ x))) (hu : Limited u) (hv : Limited v) :
    Limited ((c*srad x^2) • (hess h x u v - (dr x ⬝ᵥ u) • hess h x (dr x) v)) := by
  have ha : HolAt (diff h v) x := (H.ok.toRegAF.dif H.width v).holAt hx
  have t := (H.low.diff H.width H.ok.toRegAF v).tangent H.width hx ha (H.time2 hx v)
    (fun q => dm_lim (H.ok.holAt (R_ext q hx)) (hp q) hv) hu
  rw [side, ha.difZ_dir_sub, ha.difZ_dir_smul, mul_assoc, ← sq] at t
  exact t

theorem split_ddm (H : Radial w d h) (hx : x ∈ extAF w)
    (hp : ∀ q, Limited ((c * srad x) • dm h (R q *ᵥ x))) :
    Limited ((c*srad x^2) • ddm h x +
      EE.plane (dr x) ((c*srad x^2) • hess h x (dr x) (dr x))) := by
  have hn := (beyond H.width hx).limited_dr
  refine limited_pi_iff.mpr fun i => limited_pi_iff.mpr fun j => ?_
  have E1 := H.mixed hx hp (limited_basis i) (limited_basis j)
  have E2 := H.mixed hx hp (limited_basis j) hn
  rw [hess_comm (H.ok.holAt hx)] at E2
  simp only [dotProduct_single, mul_one] at E1 E2
  have z := E1.add ((limited_pi_iff.mp hn i).smul E2)
  simp only [Pi.add_apply, Pi.smul_apply, EE.plane, ddm_eq H.width H.ok.toRegAF hx]
  rw [smul_comm (dr x i), ← smul_add, smul_sub (dr x i), smul_smul, sub_add_sub_cancel,
    smul_sub, smul_comm] at z
  rw [neg_smul, ← sub_eq_add_neg]
  exact z

theorem estimate (H : Radial w d h) (hx : x ∈ extAF w)
    (hv : Limited (c • h x))
    (hp : ∀ q, Limited ((c * srad x) • dm h (R q *ᵥ x)))
    (he : Limited ((c*srad x^2) • A schwarzPilot h x)) :
    Limited ((c*srad x^2) • ddm h x) := by
  refine (beyond H.width hx).scaled ((hess_symm H.width H.ok hx _ _).smul _) ?_
    hv (by simpa using hp 1) (H.split_ddm hx hp) he
  rw [smul_mulVec, hess_normal H.width H.ok.toRegAF H.normal hx, smul_zero]

theorem initial (H : Radial w d h) (hw : ∀ i n, Limited (c • cauchy h i n)) (n) :
    Limited (c • h (Kin.face 0 n)) ∧ Limited ((c*3) • dm h (Kin.face 0 n)) := by
  have h0 (n) : Limited (c • h (Kin.face 0 n)) := hw 0 n
  refine ⟨h0 n, limited_pi_iff.mpr fun i => ?_⟩
  have s : Limited scaleJ :=
    ((show Limited (3:K)⁻¹ from ((Shadows.ofNat 3).inv (by norm_num)).limited)).smul limited_spatial
  have hn := ((hw 1 n).sub ((h0 n).mul s)).sub (s.mul (h0 n))
  simp only [cauchy, show (1:Fin 2) ≠ 0 by decide, ite_false, smul_add,
    smul_mul_assoc, mul_smul_comm, add_sub_cancel_right, ← face_needle] at hn
  have x := face_ext w n
  have ha := H.ok.holAt x
  have t := H.low.tangent H.width x ha (H.time x) (c := c)
    (fun q => by rw [R_face]; exact h0 _) (limited_basis i)
  have p := limited_pi_iff.mp (beyond H.width x).limited_dr i
  have u := p.smul ((show Limited (3:K) from (Shadows.ofNat 3).limited).smul hn)
  rw [smul_smul 3, mul_comm, smul_comm] at u
  rw [side, ha.difZ_dir_sub, ha.difZ_dir_smul, dotProduct_single, mul_one, face_srad] at t
  have v := t.add u
  rw [← smul_add, sub_add_cancel] at v
  rw [Pi.smul_apply, dm_eq ha]
  exact v

end Radial

end

/-!
# A radial Gronwall argument for regular fields

We formulate the control hypothesis with limited quantities,
passing to a genuine uniform bound by compactness in the zoom
calculus. The leading degree is supplied by the ear, not by
Gronwall.
-/

open ZoomCalc hiding wide
open AxK Ext SS Kiosk
open scoped Matrix FastAdd

variable [Zoom]

section Fermat
variable [ArcTheory]

theorem toward {f : K → K} {x y : K}
    (hf : HolAt f x) (hg : ∀ z ∈ Set.uIcc x y, f z ≤ f x) :
    (y-x) * difZ f x 1 ≤ 0 := by
  rw [← smul_eq_mul, ← hf.difZ_eq_smul]
  by_contra! h
  refine h.ne' (zero_of_price fun p => ?_)
  obtain ⟨r, hr⟩ := hf.hasDifZ (y-x) p
  let t := min (mon r) (1 : K)
  have ht : 0 < t := lt_min (mon_pos _) zero_lt_one
  have ht' : t ≤ 1 := min_le_right ..
  refine (hr t ((Price.mon r).of_le ht.le (min_le_left ..)) ht.ne').neg.of_le h.le ?_
  rw [smul_eq_mul, smul_eq_mul, neg_sub]
  rw [le_sub_comm, sub_self]
  refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hg _ ?_))
  rcases le_total x y with e|e
  · rw [Set.uIcc_of_le e]; constructor <;> nlinarith only [e, ht, ht']
  · rw [Set.uIcc_of_ge e]; constructor <;> nlinarith only [e, ht, ht']

end Fermat

structure Envelope (w : ℝ) (m : K → K) : Prop where
  width : 0 ≤ w
  lifts : LiftsOn m (seat w)
  touch (b) : b ∈ seat w →
    ∃ n : ℕ, ∀ r ∈ Set.uIcc 3 b, ∃ f : K → K,
      (∀ z ∈ seat w, f z ≤ m z) ∧ f r = m r ∧ HolAt f r ∧ |r * difZ f r 1| < n * f r

variable {w p q : ℝ} {r b : K} {m : K → K}

def exponent (b : K) (n : ℕ) : ℤ := if 3 ≤ b then -n else n

namespace Envelope

theorem euler_pow [ArcTheory] (r : K) (n : ℕ) :
    r * difZ (fun r => r^n) r 1 = n * r^n := by
  rw [HolAt.id.difZ_pow, difZ_id]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring

theorem lift_zpow {s : Set K} (hs : ∀ r ∈ s, r ≠ 0) (j : ℤ) :
    LiftsOn (fun r => r^j) s := by
  cases j with
  | ofNat n => simpa using (show LiftsOn (fun r => r^n) s from LiftsOn.id.pow n)
  | negSucc n =>
    simp only [zpow_negSucc]
    exact (LiftsOn.id.pow (n+1)).inv (fun r hr => pow_ne_zero _ (hs _ hr))

variable [ArcTheory]

theorem zpow_dif (hr : r ≠ 0) (j : ℤ) :
    HolAt (fun r => r^j) r ∧ r * difZ (fun r => r^j) r 1 = j * r^j := by
  cases j with
  | ofNat n => simpa using And.intro (HolAt.id.pow (x := r) n) (euler_pow r n)
  | negSucc n =>
    have h := HolAt.id.pow (x := r) (n+1)
    simp only [zpow_negSucc]
    refine ⟨h.inv (pow_ne_zero _ hr), ?_⟩
    rw [h.difZ_inv (pow_ne_zero _ hr), Int.cast_negSucc]
    field_simp
    rw [euler_pow]
    simp [mul_comm]

theorem contact (n : ℕ) (hr : r ∈ Set.uIcc 3 b) (hpos : 0 < r)
    (f : K → K) (hf : HolAt f r) (hd : |r * difZ f r 1| < n * f r)
    (hm : ∀ z ∈ Set.uIcc r 3, f z * z ^ exponent b n ≤ f r * r ^ exponent b n) :
    r = 3 := by
  let j := exponent b n
  obtain ⟨hp, ep⟩ := zpow_dif hpos.ne' j
  have t := mul_nonpos_of_nonneg_of_nonpos hpos.le (toward (hf.mul hp) hm)
  rw [hf.difZ_mul hp] at t
  have h : (3-r) * (r * difZ f r 1 + j * f r) ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ (zpow_pos hpos j)
    linear_combination t - (3-r) * f r * ep
  rw [abs_lt] at hd
  by_contra ne
  apply not_lt_of_ge h
  dsimp [j, exponent]
  split
  · rename_i e
    rw [Set.uIcc_of_le e] at hr
    rw [Int.cast_neg, Int.cast_natCast]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr (lt_of_le_of_ne hr.1 (Ne.symm ne))) (by linarith only [hd.2])
  · rename_i e
    rw [Set.uIcc_of_ge (le_of_not_ge e)] at hr
    rw [Int.cast_natCast]
    exact mul_pos (sub_pos.mpr (lt_of_le_of_ne hr.2 ne)) (by linarith only [hd.1])

variable [GenericTheory]

theorem barrier (H : Envelope w m) (hb : b ∈ seat w) :
    ∃ n, ∀ r ∈ Set.uIcc 3 b, m r * r ^ exponent b n ≤ m 3 * 3 ^ exponent b n := by
  have sub := seat_interval hb
  have pos r (hr : r ∈ Set.uIcc 3 b) := seat_pos H.width (sub hr)
  obtain ⟨n, hn⟩ := H.touch b hb
  have hc : CompactZ (Set.uIcc 3 b) := KModel.compactZ_Icc ..
  obtain ⟨r, hr, hm⟩ := hc.exists_isMaxOn Set.nonempty_uIcc ((H.lifts.mono sub).mul
    (lift_zpow (fun r hr => (pos r hr).ne') (exponent b n)))
  obtain ⟨f, hf, he, ha, hd⟩ := hn _ hr
  have eq : r = 3 := by
    refine contact n hr (pos _ hr) f ha hd (fun z hz => ?_)
    rw [he]
    have hz' := Set.uIcc_subset_uIcc hr Set.left_mem_uIcc hz
    exact le_trans (mul_le_mul_of_nonneg_right (hf _ (sub hz')) (zpow_pos (pos _ hz') _).le) (hm hz')
  subst r
  exact ⟨n, fun _ hz => hm hz⟩

omit [GenericTheory] [ArcTheory] in
theorem pos (H : Envelope w m) (hr : r ∈ seat w) : 0 < m r := by
  obtain ⟨n, hn⟩ := H.touch r hr
  obtain ⟨f, _, he, _, hd⟩ := hn _ Set.right_mem_uIcc
  rw [← he]
  exact pos_of_mul_pos_right ((abs_nonneg _).trans_lt hd) (Nat.cast_nonneg n)

theorem inward (H : Envelope w m) (ha : Price p (m 3)) (hr : r ∈ seat w) (hl : r < 3) :
    Price p (m r) := by
  have s := hr.resolve_left (not_le.mpr hl)
  have e := (Shadows.ofNat 3).add (s.mono H.width).shadows
  rw [add_sub_cancel, add_zero] at e
  have h : 1 ≤ r := (Shadows.one.lt e (by norm_num)).le
  obtain ⟨n, hn⟩ := H.barrier hr
  have l := hn _ Set.right_mem_uIcc
  rw [exponent, ite_eq_right (not_le.mpr hl), zpow_natCast, zpow_natCast] at l
  exact ((ha.mul ((Price.ofNat 3).pow n)).mono (by simp)).of_le (H.pos hr).le
    ((le_mul_of_one_le_right (H.pos hr).le (one_le_pow₀ h)).trans l)

theorem sentinel (H : Envelope w m) (ha : Price p (m 3)) (hq : q < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ seat w, Price (-δ) r → Price q (m r) := by
  have u := (show High (-1) (3:K) from (Price.ofNat 3).high (by norm_num)).abs_lt_mon
  have he := ((le_abs_self _).trans_lt u).le
  obtain ⟨n, hn⟩ := H.barrier (Or.inl he)
  obtain ⟨δ, hδ, g⟩ := exists_between (show (0:ℝ) < min 1 ((p-q)/(n+1)) from
    lt_min one_pos (div_pos (sub_pos.mpr hq) (by positivity)))
  rw [lt_min_iff, lt_div_iff₀ (by positivity)] at g
  refine ⟨δ, hδ, fun r hr hp => ?_⟩
  rcases lt_or_ge r 3 with h|h
  · exact (H.inward ha hr h).mono hq.le
  have l := hn r (by rw [Set.uIcc_of_le he]; exact ⟨h, (le_abs_self r).trans
    (hp.high (neg_lt_neg g.1)).abs_lt_mon.le⟩)
  simp only [exponent, ite_eq_left he, zpow_neg, zpow_natCast, ← div_eq_mul_inv] at l
  refine ((ha.mul (hp.pow n)).mono (by linarith [g.2])).of_le (H.pos hr).le ?_
  exact (div_le_iff₀ (pow_pos (seat_pos H.width hr) n)).mp (l.trans
    (div_le_self (H.pos (Or.inl le_rfl)).le (one_le_pow₀ (by norm_num))))

end Envelope

variable {ι : Type}

section
variable {X S : Type} [Reps X S] {s : Set X} {f : ι → X → K}

theorem peak [Finite ι] [Nonempty ι] (h : ∀ i, LiftsOn (f i) s) :
    ∃ g : X → K, LiftsOn g s ∧ (∀ x, ∃ i, g x = f i x) ∧ ∀ i x, f i x ≤ g x := by
  let := Fintype.ofFinite ι
  have h' {t : Finset ι} (ht : t.Nonempty) :
      LiftsOn (fun x => t.sup' ht (fun i => f i x)) s := by
    induction ht using Finset.Nonempty.cons_induction with
    | singleton i => simpa only [Finset.sup'_singleton] using h i
    | cons i _ _ ht ih => simp only [Finset.sup'_cons ht]; exact (h i).max ih
  exact ⟨_, h' Finset.univ_nonempty,
    fun x => let ⟨i, _, e⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => f i x); ⟨i, e⟩,
    fun i x => Finset.le_sup' (fun i => f i x) (Finset.mem_univ i)⟩

theorem uniform [Finite ι] [Nonempty ι] [GenericTheory] (hc : CompactZ s) (hne : s.Nonempty)
    (h : ∀ i, LiftsOn (f i) s) (hl : ∀ i x, x ∈ s → Limited (f i x)) :
    ∃ n : ℕ, ∀ i x, x ∈ s → |f i x| < n := by
  obtain ⟨g, hg, eq, le⟩ := peak fun i => (h i).abs
  obtain ⟨x, hx, m⟩ := hc.exists_isMaxOn hne hg
  obtain ⟨i, e⟩ := eq x
  obtain ⟨r, hr⟩ := hl i x hx
  obtain ⟨n, hn⟩ := exists_nat_gt |r|
  have l : g x < n := e.trans_lt (hr.abs.lt (.natCast n) hn)
  exact ⟨n, fun i y hy => ((le i y).trans (m hy)).trans_lt l⟩

end

/-- Pebble system on the radial/angular cylinder. -/
structure Pebbles (w p : ℝ) (f : ι → K → KS2 → K) : Prop where
  width : 0 ≤ w
  hol : ∀ i n r, r ∈ seat w → HolAt (fun r => f i r n) r
  lifts : ∀ i, LiftsOn (Function.uncurry (f i)) (seat w ×ˢ Set.univ)
  d_lifts : ∀ i, LiftsOn (fun z => difZ (fun r => f i r z.2) z.1 1) (seat w ×ˢ Set.univ)
  start (i n) : Price p (f i 3 n)
  positive : ∀ r ∈ seat w, ∃ i n, 0 < f i r n
  step : ∀ r ∈ seat w, ∀ c : K, (∀ i n, Limited (c * f i r n)) →
    ∀ i n, Limited (c * r * difZ (fun r => f i r n) r 1)

local instance : Nonempty KS2 := ⟨⟨Pi.single 0 1, by simp⟩⟩

namespace Pebbles

variable [GenericTheory] [Finite ι] [Nonempty ι] {f : ι → K → KS2 → K}

structure Cover (w : ℝ) (f : ι → K → KS2 → K) (m : K → K) : Prop where
  lifts : LiftsOn m (seat w)
  pos : ∀ r ∈ seat w, 0 < m r
  bound : ∀ r ∈ seat w, ∀ i n, |f i r n| ≤ m r
  hit : ∀ r ∈ seat w, ∃ i n, m r = |f i r n|

theorem cover (H : Pebbles w p f) : ∃ m, Cover w f m := by
  have cc : CompactZ (Set.univ : Set KS2) := compactZ_ksph _
  obtain ⟨g, hg, eq, le⟩ := peak fun i => (H.lifts i).abs
  have h (r) (hr : r ∈ seat w) := cc.exists_isMaxOn Set.univ_nonempty
    (hg.comp (f := fun n => (r, n)) (.pair (.const r) .id) (fun _ _ => ⟨hr, trivial⟩))
  choose! n _ hn using h
  let m := fun r => g (r, n r)
  have hle (r) (hr : r ∈ seat w) (i k) : |f i r k| ≤ m r :=
    (le i (r, k)).trans (hn r hr (Set.mem_univ k))
  refine ⟨m, ?_, ?_, hle, ?_⟩
  · exact LiftsOn.maxOn (f := fun r n => g (r, n)) hg cc (fun r hr =>
      ⟨⟨n r, trivial, rfl⟩, fun _ ⟨k, _, e⟩ => e ▸ hn r hr (Set.mem_univ k)⟩)
  · intro r hr
    obtain ⟨i, k, p⟩ := H.positive r hr
    exact (p.trans_le (le_abs_self _)).trans_le (hle r hr i k)
  · intro r _
    obtain ⟨i, e⟩ := eq (r, n r)
    exact ⟨i, n r, e⟩

variable [ArcTheory]

theorem envelope (H : Pebbles w p f) (C : Cover w f m) : Envelope w m where
  width := H.width
  lifts := C.lifts
  touch b hb := by
    let s := Set.uIcc 3 b ×ˢ (Set.univ : Set KS2)
    have sub : s ⊆ seat w ×ˢ Set.univ := fun _ hx => ⟨seat_interval hb hx.1, trivial⟩
    let g := fun i (z : K × KS2) =>
      (m z.1)⁻¹ * z.1 * difZ (fun r => f i r z.2) z.1 1
    have lifts i : LiftsOn (g i) s :=
      (((C.lifts.inv (fun _ hx => (C.pos _ hx).ne')).comp
        LiftsOn.id.fst (fun _ hx => (sub hx).1)).mul LiftsOn.id.fst).mul ((H.d_lifts i).mono sub)
    have lim i z (hz : z ∈ s) : Limited (g i z) := by
      have hr := (sub hz).1
      refine H.step z.1 hr _ (fun j n => ?_) i z.2
      refine Limited.one.of_abs_le ?_
      rw [abs_mul, abs_inv, abs_of_pos (C.pos _ hr), abs_one, inv_mul_le_iff₀ (C.pos _ hr), mul_one]
      exact C.bound _ hr j n
    obtain ⟨k, hk⟩ := uniform ((KModel.compactZ_Icc _ _).prod (compactZ_ksph _))
      (Set.nonempty_uIcc.prod Set.univ_nonempty) lifts lim
    refine ⟨k, fun r hr => ?_⟩
    have hs := seat_interval hb hr
    obtain ⟨i, n, e⟩ := C.hit r hs
    have ha := H.hol i n r hs
    have h := hk i (r, n) ⟨hr, trivial⟩
    dsimp only [g] at h
    rw [mul_assoc, abs_mul, abs_inv, abs_of_pos (C.pos _ hs),
      inv_mul_lt_iff₀ (C.pos _ hs), mul_comm (m r), e] at h
    rcases le_total 0 (f i r n) with hp|hp
    · rw [abs_of_nonneg hp] at e h
      exact ⟨_, fun z hz => (le_abs_self _).trans (C.bound z hz i n), e.symm, ha, h⟩
    rw [abs_of_nonpos hp] at e h
    refine ⟨_, fun z hz => (neg_le_abs _).trans (C.bound z hz i n), e.symm, ha.neg, ?_⟩
    rwa [ha.difZ_neg, mul_neg, abs_neg]

theorem sentinel (H : Pebbles w p f) (hq : q < p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ seat w, Price (-δ) r → ∀ i n, Price q (f i r n) := by
  obtain ⟨m, C⟩ := H.cover
  obtain ⟨i, n, e⟩ := C.hit 3 (Or.inl le_rfl)
  obtain ⟨δ, hδ, g⟩ := (H.envelope C).sentinel (by rw [e]; exact (H.start i n).abs) hq
  exact ⟨δ, hδ, fun r hr hp i n => (g r hr hp).of_abs_le
    ((C.bound r hr i n).trans (le_abs_self _))⟩

end Pebbles

/-- Finite system for envelope control. -/
structure Juggle (w : ℝ) (k : ℤ) (p : ℝ) (f : ι → KV 4 → K) : Prop where
  width : 0 ≤ w
  ear : ∀ i, Ear w w 1 k (f i)
  start : ∀ i n, Price p (f i (Kin.face 0 n))
  positive : ∀ x ∈ extAF w, ∃ i, 0 < f i x
  step : ∀ x ∈ extAF w, ∀ c : K, (∀ i t, Limited (c * f i (R t *ᵥ x))) →
    ∀ i, Limited (c * srad x * difZ (f i) x (dr x))

namespace Juggle

variable [ArcTheory] [AFTheory] [AxK.Theory] {l : ℤ} {f : ι → KV 4 → K}

theorem pebbles (H : Juggle w l p f) : Pebbles w p (fun i r n => f i (place 0 n r)) := by
  let s := seat w ×ˢ (Set.univ : Set KS2)
  have nl : LiftsOn (fun z => needle z.2) s := by
    refine .pi fun i => ?_
    cases i using Fin.cases with
    | zero => exact .const 0
    | succ i => exact LiftsOn.id.snd.ksph_val.apply i
  have pl : LiftsOn (fun z => place 0 z.2 z.1) s := by
    simp only [place_zero]; exact .smul LiftsOn.id.fst nl
  have maps : Set.MapsTo (fun z => place 0 z.2 z.1) s (extAF w) :=
    fun _ hz => place_ext _ _ H.width hz.1
  have ph n r : HolAt (place 0 n) r := ⟨0, (hol_place ..).mono (Set.subset_univ _)⟩
  have h i n r (hr : r ∈ seat w) := (H.ear i).reg.holAt (place_ext 0 n H.width hr)
  refine ⟨H.width, fun i n r hr => (h i n r hr).comp (ph n r),
    fun i => (H.ear i).reg.lifts.comp pl maps, ?_, ?_, ?_, ?_⟩
  · intro i
    refine (LiftsOn.sum (s := Finset.univ) fun j _ =>
      (nl.apply j).smul (((H.ear i).reg.dif H.width (leg j)).lifts.comp pl maps)).congr (fun z hz => ?_)
    beta_reduce
    have ha := h i z.2 z.1 hz.1
    rw [ha.difZ_comp (ph ..), dif_place]
    conv => rhs; rw [← leg_sum (needle z.2), ha.difZ_dir_sum]
    simp only [ha.difZ_dir_smul]
  · intro i n; rw [place_eq]; exact H.start i n
  · intro r hr
    obtain ⟨n⟩ := (inferInstance : Nonempty KS2)
    obtain ⟨i, e⟩ := H.positive _ (place_ext 0 n H.width hr)
    exact ⟨i, n, e⟩
  · intro r hr c hl i n
    have g := H.step _ (place_ext 0 n H.width hr) c
      (fun i t => by rw [R_place]; exact hl _ _) i
    have hp := seat_pos H.width hr
    rw [(h i n r hr).difZ_comp (ph ..), dif_place]
    rwa [place_srad _ _ hp, place_dr _ _ hp] at g

variable [Tip.EarTheory] [GenericTheory] [Finite ι] [Nonempty ι]

theorem bound (H : Juggle w l p f) (hl : 0 ≤ l) (i) : BoundAF w 0 (-(l:ℝ)) p (f i) := by
  refine (H.ear i).sentinel (tuned H.width) (fun q hq => ?_)
  obtain ⟨δ, hδ, g⟩ := H.pebbles.sentinel hq
  refine ⟨δ, hδ, fun x hx hp => ?_⟩
  rw [div_one] at hp
  obtain ⟨n, _, e⟩ := as_place H.width hx
  have v := g _ hx hp i n
  have t := (H.ear i).sta _ (place_ext 0 n H.width (srad_seat hx)) (x 0)
  have e0 : shiftT (x 0) (place 0 n (srad x)) = x := by
    rw [shiftT, place_eq, ktx_zero, ksp_ktx, zero_add, ← place_eq, e]
  rw [e0] at t
  have ir : Price 0 (srad x ^ (-l)) := by
    rw [← Int.toNat_of_nonneg hl, zpow_neg, zpow_natCast, ← inv_pow]
    exact ((beyond H.width hx).limited_inv.price.pow _).mono (by simp)
  rw [t]
  exact (ir.smul v).mono (by simp)

end Juggle

/-! ### Two derivatives -/

open Ext.EE.Spot

variable {x : KV 4} {h : Ten} {d : ℕ} {s : ℝ}

section
variable [ArcTheory]

theorem dif_price (ha : HolAt h x) (hp : ∀ i, Price p (difZ h x (leg i)))
    {v : KV 4} (hv : Price 0 v) : Price p (difZ h x v) := by
  rw [← leg_sum v, ha.difZ_dir_sum]
  exact .sum fun i _ => by rw [ha.difZ_dir_smul]; exact ((hv i).smul (hp i)).mono (by simp)

variable [AFTheory]

theorem hess_price (hw : 0 ≤ w) (ha : RegAF w h) (hx : x ∈ extAF w)
    (hp : ∀ i j, Price p (hess h x (leg i) (leg j)))
    {u v : KV 4} (hu : Price 0 u) (hv : Price 0 v) : Price p (hess h x u v) := by
  refine dif_price ((ha.dif hw v).holAt hx) (fun i => ?_) hu
  change Price _ (hess h x _ _)
  rw [hess_comm (ha.holAt hx)]
  exact dif_price ((ha.dif hw _).holAt hx) (fun j => hp j i) hv

theorem through_two (hw : 0 ≤ w) (ha : RegAF w h) {b : ℝ}
    (hp : ∀ x ∈ extAF w, ∀ s : ℝ, ExactPrice (-s) (srad x) →
      Price (p+b*s) (h x) ∧ (∀ i, Price (p+(b+1)*s) (diff h (leg i) x)) ∧
      (∀ i j, Price (p+(b+2)*s) (hess h x (leg i) (leg j)))) :
    BoundAF w 2 b p h := by
  intro x hx s hs n hn v hv
  obtain ⟨a, c, d⟩ := hp x hx s hs
  interval_cases n
  · simpa using a
  · rw [iterZ]; simp only [iterZ, Nat.cast_one]
    exact dif_price (ha.holAt hx) c (hv 0)
  · rw [iterZ]; simp only [iterZ, Nat.cast_ofNat]
    exact hess_price hw ha hx d (hv _) (hv _)

variable [AxK.Theory]

theorem Radial.estimate_price (H : Radial w d h) (hx : x ∈ extAF w)
    (hr : ExactPrice (-s) (srad x)) (hv : Price p (h x))
    (hp : ∀ t, Price (p+s) (dm h (R t *ᵥ x)))
    (he : Price (p+2*s) (A schwarzPilot h x)) : Price (p+2*s) (ddm h x) := by
  refine Price.close fun q hq => ?_
  let c := mon (2*s-q)
  have hc : ExactPrice (2*s-q) c := .mon _
  have a : High 0 (c • h x) := (hc.price.smul hv).high (by linarith)

  have b (t) : High 0 ((c * srad x) • dm h (R t *ᵥ x)) :=
    ((hc.price.mul hr.price).smul (hp t)).high (by linarith)
  have cr : ExactPrice (-q) (c*srad x^2) := by
    convert hc.mul (hr.pow 2) using 1; push_cast; ring
  have d : High 0 ((c*srad x^2) • A schwarzPilot h x) := (cr.price.smul he).high (by linarith)
  have l := (H.estimate hx a.shadows.limited (fun t => (b t).shadows.limited)
    d.shadows.limited).price
  zprice [cr, l]

end

abbrev Slots := Option ((Fin 4 × Fin 4) × Option (Fin 4))

def driver (k : ℤ) (q : ℝ) (x : KV 4) := mon q * srad x ^ k

def run (h : Ten) (i : Fin 4) (x) := srad x • diff h (leg i) x

def pebble (k : ℤ) (q : ℝ) (h : Ten) : Slots → KV 4 → K
| none => driver k q
| some ((a, b), none) => fun x => h x a b
| some ((a, b), some i) => fun x => run h i x a b

variable {k : ℤ}

theorem exact_zpow {x : K} (hx : ExactPrice p x) (k : ℤ) : ExactPrice (k*p) (x^k) := by
  cases k with
  | ofNat n => simpa using hx.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    convert (hx.pow (n+1)).inv using 1
    push_cast; ring

theorem driver_price (hx : ExactPrice (-s) (srad x)) :
    ExactPrice (q+ -(k:ℝ)*s) (driver k q x) := by
  rw [neg_mul, ← mul_neg]
  exact (ExactPrice.mon q).mul (exact_zpow hx k)

namespace Radial
variable [ArcTheory] [AFTheory] [AxK.Theory]

theorem driver_dif (hx : Beyond x) :
    srad x * difZ (driver k q) x (dr x) = k * driver k q x := by
  obtain ⟨h, e⟩ := Envelope.zpow_dif hx.pos.ne' k
  have a := h.comp hx.hol_r
  change _ * difZ (fun x => mon q • srad x ^ k) _ _ = _ * (_ * _)
  rw [a.difZ_const_smul, h.difZ_comp hx.hol_r, difZ_srad hx.pos, hx.unit, smul_eq_mul]
  linear_combination mon q * e

theorem face (H : Radial w d h) (hw : ∀ i n, Price p (cauchy h i n)) (hq : q < p)
    (slot) (n) : Price q (pebble k q h slot (Kin.face 0 n)) := by
  have ha := H.ok.holAt (face_ext w n)
  obtain ⟨a, b⟩ := H.initial (c := mon (-q)) (fun i n =>
    (((Price.mon (-q)).smul (hw i n)).high (show 0 < _ by linarith)).shadows.limited) n
  match slot with
  | none =>
    have h3 : ExactPrice (-0) (srad (Kin.face 0 n)) := by rw [face_srad]; zprice []
    exact (driver_price h3).price.mono (by simp)
  | some ((i, j), none) =>
    have : Price q (h (Kin.face 0 n)) := by zprice [a.price]
    exact this.entry i j
  | some ((i, j), some k) =>
    have hp : Price 0 (mon (-q) • run h k (Kin.face 0 n)) := by
      rw [run, diff, face_srad, ← dm_eq ha, smul_smul]
      exact b.price k
    have : Price q (run h k (Kin.face 0 n)) := by zprice [hp]
    exact this.entry i j

theorem step (H : Radial w d h) (he : BoundAF w 0 (-(k:ℝ)+2) p (A schwarzPilot h))
    (hq : q < p) (hx : x ∈ extAF w) (c : K)
    (hp : ∀ i t, Limited (c * pebble k q h i (R t *ᵥ x))) (slot) :
    Limited (c * srad x * difZ (pebble k q h slot) x (dr x)) := by
  have ha := H.ok.holAt hx
  have b := beyond H.width hx
  have l (i) : Limited (c * pebble k q h i x) := by simpa using hp i 1
  have hd (t) : Limited ((c * srad x) • dm h (R t *ᵥ x)) := by
    refine limited_pi_iff.mpr fun i => ?_
    rw [Pi.smul_apply, dm_eq (H.ok.holAt (R_ext t hx)), ← smul_smul, ← R_rad t x]
    exact limited_matrix_iff.mpr fun a b => hp (some ((a, b), some i)) t
  have d0 : Limited ((c*srad x) • dm h x) := by simpa using hd 1
  match slot with
  | none =>
    change Limited (_ * difZ (driver k q) x _)
    rw [mul_assoc, driver_dif b, mul_left_comm]
    exact (Shadows.intCast k).limited.mul (l none)
  | some ((i, j), none) =>
    rw [pebble, dif_entry ha]
    exact limited_matrix_iff.mp (dm_lim ha d0 b.limited_dr) i j
  | some ((i, j), some u) =>
    obtain ⟨s, _, hs⟩ := exists_cost H.width hx
    have lo : Price 0 (c * driver k q x) := (l none).price
    have cp : Price (-(q + -(k:ℝ)*s)) c := by zprice [lo, driver_price (q := q) (k := k) hs]
    have ht : High 0 ((c*srad x^2) • A schwarzPilot h x) :=
      ((cp.mul (hs.price.pow 2)).smul (he.val hx hs)).high (by push_cast; linarith)
    have v : Limited (c • h x) :=
      limited_matrix_iff.mpr fun a b => l (some ((a, b), none))
    have t := H.estimate hx v hd ht.shadows.limited
    have hd : HolAt (diff h (leg u)) x := (H.ok.toRegAF.dif H.width _).holAt hx
    have hr : HolAt (run h u) x := b.hol_r.smul hd
    have g : Limited ((c*srad x) • difZ (run h u) x (dr x)) := by
      unfold run; rw [b.hol_r.difZ_smul hd, difZ_srad b.pos, b.unit, one_smul,
        smul_add, smul_smul, mul_assoc, ← sq]
      exact (dm_lim ha d0 (limited_basis _)).add
        (ddm_lim H.width H.ok.toRegAF hx t b.limited_dr (limited_basis _))
    rw [pebble, dif_entry hr]
    exact limited_matrix_iff.mp g i j

variable [Tip.EarTheory]

theorem juggle (H : Radial w d h) (ha : Ear w w 1 k h)
    (he : BoundAF w 0 (-(k:ℝ)+2) p (A schwarzPilot h))
    (hw : ∀ i n, Price p (cauchy h i n)) (hq : q < p) :
    Juggle w k q (pebble k q h) where
  width := H.width
  start := H.face hw hq
  positive x hx := ⟨none, mul_pos (mon_pos q) (zpow_pos (srad_pos H.width hx) _)⟩
  step _ := H.step he hq
  ear slot := by
    have r (l) : Ear w w 1 l (fun x => srad x ^ l) :=
      (Note.rad H.width l).ear (tuned H.width)
    match slot with
    | none => exact (r k).const_smul _
    | some ((i, j), none) => exact ha.entry i j
    | some ((i, j), some u) =>
      have hr : Ear w w 1 1 srad := by simpa only [zpow_one] using r 1
      have hd : Ear w w 1 (k-1) (diff h (leg u)) := ha.D (tuned H.width) u
      have ht : Ear w w 1 k (run h u) := (show 1 + (k-1) = k by ring) ▸ hr.smul hd
      exact ht.entry i j

variable [GenericTheory]

theorem propagate (H : Radial w d h) (ha : Ear w w 1 k h) (hk : 0 ≤ k)
    (he : BoundAF w 0 (-(k:ℝ)+2) p (A schwarzPilot h))
    (hw : ∀ i n, Price p (cauchy h i n)) :
    BoundAF w 2 (-(k:ℝ)) p h := by
  have both {x s} (hx : x ∈ extAF w) (hs : ExactPrice (-s) (srad x)) :
      Price (p+ -(k:ℝ)*s) (h x) ∧ Price (p + -(k:ℝ)*s + s) (dm h x) := by
    let L := p + -(k:ℝ)*s
    have b {q} (hq : q < L) (slot) : Price q (pebble k (q- -(k:ℝ)*s) h slot x) :=
      ((H.juggle ha he hw (q := q- -(k:ℝ)*s) (by dsimp [L] at hq; linarith)).bound hk slot).val hx hs
      |>.mono (by linarith)
    refine ⟨Price.close (fun q hq i j => b hq (some ((i, j), none))), fun u => ?_⟩
    have c : Price L (srad x • dm h x u) := by
      rw [dm_eq (H.ok.holAt hx)]
      exact Price.close fun q hq i j => b hq (some ((i, j), some u))
    change Price (L + s) _
    zprice [hs, c]
  refine through_two H.width H.ok.toRegAF (fun x hx s hs => ?_)
  obtain ⟨v, hp⟩ := both hx hs
  refine ⟨v, fun i => ?_, fun i j => ?_⟩
  · rw [diff, ← dm_eq (H.ok.holAt hx)]
    exact (hp i).mono (by linarith)
  · have t := H.estimate_price hx hs v
      (fun q => (both (R_ext q hx) (by rw [R_rad]; exact hs)).2)
      ((he.val hx hs).mono (by linarith))
    unfold hess diff
    rw [← ddm_eq H.width H.ok.toRegAF hx]
    exact (t i j).mono (by linarith)

end Radial

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Screen.Spy.Observer
