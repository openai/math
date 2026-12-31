module
public import OAI.MathematicalPhysics.NewtonianGravity.LegDefs
public import OAI.MathematicalPhysics.NewtonianGravity.Y.Split

/-!
# Straight leg, in the full vector space

Paper I §§B.1–B.4.

At given duration a leg's departure split, arrival join and endpoint velocities
are linear functions of the departure sticking data. In `LegDefs` we defined them
explicitly; here we characterize them by the free flight (`flight_iff`). Immediate
consequences include time reversal and change of units.

Among the invariant formulas we include cross-time identities for transfer: for
two inputs, transport with possibly different durations. Since the traveler is joined
at both ends with zero offset in position, the mixed position-momentum pairing
before and after each split is unchanged. Its evolution across the transfer records
kinetic action, and the transfer is symplectic; we can later use these formulas to
differentiate in duration.
-/

public section

namespace OAI.MathematicalPhysics.NewtonianGravity
open scoped FastNormed RealInnerProductSpace

/-! ### Contact data -/

namespace Y

variable {κ : Type} {d : ℕ}

lemma collapse_station (i j : Option κ) : collapse i (station j) = j :=
  labelCases_station i _ j

lemma collapse_traveler (i : Option κ) : collapse i traveler = i := rfl

lemma collapse_none (i : Option κ) : collapse i none = none := rfl

variable [Fintype κ]

lemma scale_comm (a b c d' : ℝ) (y : Y κ d) :
    scale a b (scale c d' y) = scale c d' (scale a b y) := by
  rw [scale_scale, scale_scale, mul_comm a, mul_comm b]

lemma rev_scale (a b : ℝ) (y : Y κ d) :
    rev (scale a b y) = scale a b (rev y) :=
  scale_comm ..

variable {m : Mass (Option (Option κ))} (hm : m.Pos) (i : Option κ)
include hm

lemma gap_split (y : Y κ d) (v : V d) (j : Option (Option κ)) :
    gap j (split m i y 0 v) = gap (collapse i j) y := by
  induction j using cases_split
  · exact gap_split_traveler hm ..
  · rw [collapse_station, gap_split_station hm]

lemma pairing_contact (x y : Y κ d) (v w : V d) :
    pairing (Option κ) d (split m i x 0 v) (split m i y 0 w) = pairing κ d x y := by
  rw [pairing_split hm, inner_zero_left, mul_zero, add_zero]

lemma omega_contact (x y : Y κ d) (v w : V d) :
    omega (Option κ) d (split m i x 0 v) (split m i y 0 w) = omega κ d x y := by
  rw [omega_pairing, pairing_contact hm, pairing_contact hm, omega_pairing]

lemma angular_contact (y : Y κ d) (v : V d) :
    angular (split m i y 0 v) = angular y := by
  rw [angular_split hm, map_zero, zero_apply, smul_zero, add_zero]

end Y

namespace One

variable {p d d' : ℕ}

namespace Leg
open Y

variable (l : Leg p)

lemma out_src (j : Fin p) : (Leg.mk j false).src = none := rfl
lemma out_dst (j : Fin p) : (Leg.mk j false).dst = some j := rfl
lemma back_src (j : Fin p) : (Leg.mk j true).src = some j := rfl
lemma back_dst (j : Fin p) : (Leg.mk j true).dst = none := rfl

lemma dst_ne_src : l.dst ≠ l.src := by
  obtain ⟨j,b⟩ := l
  cases b
  · exact Option.some_ne_none _
  · exact (Option.some_ne_none _).symm

lemma reverse_src : l.reverse.src = l.dst := by
  obtain ⟨j,_|_⟩ := l <;> rfl

lemma reverse_dst : l.reverse.dst = l.src := by
  obtain ⟨j,_|_⟩ := l <;> rfl

lemma reverse_leaf : l.reverse.leaf = l.leaf := rfl

@[simp] lemma reverse_reverse : l.reverse.reverse = l := by
  obtain ⟨j,_|_⟩ := l <;> rfl

lemma reverse_sign : l.reverse.sign = -l.sign := by
  obtain ⟨j,_|_⟩ := l
  · rfl
  · exact (neg_neg 1).symm

lemma sign_abs : |l.sign| = 1 := by
  rw [sign]
  split
  · exact (abs_neg _).trans abs_one
  · exact abs_one

lemma sign_mul_self : l.sign * l.sign = 1 := by
  rw [← sq, ← sq_abs, sign_abs, one_pow]

lemma sign_ne : l.sign ≠ 0 :=
  abs_pos.mp (l.sign_abs.symm ▸ zero_lt_one)

/-! ### Straight flight -/

lemma endV_apply (t : ℝ) (y : Y (Fin p) d) :
    l.endV t y = t⁻¹ • (gap l.dst y - gap l.src y) := rfl

lemma endV_eq (t : ℝ) (y : Y (Fin p) d) :
    l.endV t y = (l.sign / t) • gap (some l.leaf) y := by
  rw [endV_apply]
  obtain ⟨j,_|_⟩ := l
  · rw [out_src, out_dst, gap_none, sub_zero]
    change _ = (1 / t) • gap (some j) y
    rw [one_div]
  · rw [back_src, back_dst, gap_none, zero_sub]
    change _ = (-1 / t) • gap (some j) y
    rw [neg_div, one_div, smul_neg, neg_smul]

lemma smul_endV {t : ℝ} (ht : 0 < t) (y : Y (Fin p) d) :
    t • l.endV t y = gap l.dst y - gap l.src y :=
  smul_inv_smul₀ ht.ne' _

section
variable (m : Mass (SplitIx p))

/-- Relative velocity of destination w.r.t. source in sticking data. -/
@[expose] noncomputable def diffVel : Y (Fin p) d →L[ℝ] V d :=
  (delta l.dst l.src).comp (vel (joined m l.src))

lemma diffVel_apply (y : Y (Fin p) d) :
    l.diffVel m y = vel (joined m l.src) y l.dst - vel (joined m l.src) y l.src := rfl

lemma splitV_apply (t : ℝ) (y : Y (Fin p) d) :
    l.splitV m t y = l.recoil m • (l.endV t y + l.diffVel m y) := rfl

lemma depart_apply (t : ℝ) (y : Y (Fin p) d) :
    l.depart m t y = split m l.src y 0 (l.splitV m t y) := rfl

lemma arrive_apply (t : ℝ) (y : Y (Fin p) d) :
    l.arrive m t y = free m t (l.depart m t y) := rfl

lemma transfer_apply (t : ℝ) (y : Y (Fin p) d) :
    l.transfer m t y = join m l.dst (l.arrive m t y) := rfl

end

variable {m : Mass (SplitIx p)} (hm : m.Pos)
include hm

lemma recoil_pos : 0 < l.recoil m :=
  div_pos (add_pos (hm _) (hm _)) (hm _)

lemma inv_recoil : (l.recoil m)⁻¹ = 1 - fraction m l.src := by
  rw [recoil, inv_div, one_sub_fraction hm]

lemma red_mul_recoil : red m l.src * l.recoil m = m traveler := by
  rw [← mul_one_sub_fraction hm, ← l.inv_recoil hm, mul_assoc,
    inv_mul_cancel₀ (l.recoil_pos hm).ne', mul_one]

lemma offsetVel_dst (y : Y (Fin p) d) (u : V d) :
    offsetVel m l.dst (split m l.src y 0 u) =
      (l.recoil m)⁻¹ • u - l.diffVel m y := by
  rw [offsetVel_apply, vel_split hm, splitCfg_traveler,
    splitCfg_other _ _ _ l.dst_ne_src, diffVel_apply, l.inv_recoil hm,
    sub_sub_eq_add_sub]
  exact congrArg (· - _) (add_comm _ _)

lemma impact (t : ℝ) (y : Y (Fin p) d) (u : V d) :
    offsetPos l.dst (free m t (split m l.src y 0 u)) =
      gap l.src y - gap l.dst y + t • ((l.recoil m)⁻¹ • u - l.diffVel m y) := by
  rw [offsetPos_free, l.offsetVel_dst hm, offsetPos_apply, gap_split_traveler hm,
    gap_split_station hm]

lemma offsetVel_depart (t : ℝ) (y : Y (Fin p) d) :
    offsetVel m l.dst (l.depart m t y) = l.endV t y := by
  rw [depart_apply, l.offsetVel_dst hm, splitV_apply, inv_smul_smul₀ (l.recoil_pos hm).ne',
    add_sub_cancel_right]

lemma gap_depart (t : ℝ) (y : Y (Fin p) d) (j : SplitIx p) :
    gap j (l.depart m t y) = gap (collapse l.src j) y := by
  rw [depart_apply, gap_split hm]

section
variable {t : ℝ} (ht : 0 < t)
include ht

lemma arrive_eq_split (y : Y (Fin p) d) :
    l.arrive m t y = split m l.dst (l.transfer m t y) 0 (l.endV t y) := by
  apply eq_split hm
  · rfl
  · rw [arrive_apply, offsetPos_free, l.offsetVel_depart hm, l.smul_endV ht, offsetPos_apply,
      l.gap_depart hm, l.gap_depart hm, collapse_station, collapse_traveler,
      sub_add_sub_cancel, sub_self]
  · rw [arrive_apply, offsetVel_free, l.offsetVel_depart hm]

lemma gap_arrive (y : Y (Fin p) d) (j : SplitIx p) :
    gap j (l.arrive m t y) = gap (collapse l.dst j) (l.transfer m t y) := by
  rw [l.arrive_eq_split hm ht, gap_split hm]

lemma flight (y : Y (Fin p) d) :
    free m t (split m l.src y 0 (l.splitV m t y)) =
      split m l.dst (l.transfer m t y) 0 (l.endV t y) := by
  rw [← l.arrive_eq_split hm ht, arrive_apply, depart_apply]

/-- Straight motion with contact at both ends. -/
lemma flight_iff {y z : Y (Fin p) d} {u v : V d} :
    free m t (split m l.src y 0 u) = split m l.dst z 0 v ↔
    l.splitV m t y = u ∧ l.endV t y = v ∧ l.transfer m t y = z := by
  constructor
  · intro h
    have hu : l.splitV m t y = u := by
      have h₁ := congrArg (offsetPos l.dst) (l.flight hm ht y)
      have h₂ := congrArg (offsetPos l.dst) h
      rw [l.impact hm, offsetPos_split hm] at h₁ h₂
      exact smul_right_injective _ (inv_ne_zero (l.recoil_pos hm).ne') (sub_left_inj.mp
        (smul_right_injective _ ht.ne' (add_left_cancel (h₁.trans h₂.symm))))
    refine ⟨hu, ?_⟩
    rw [← hu, l.flight hm ht] at h
    have h' := congrArg (unsplit m l.dst) h
    rw [split, split, unsplit_splitL hm, unsplit_splitL hm] at h'
    exact ⟨congrArg (fun x => x.2.2) h', congrArg Prod.fst h'⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact l.flight hm ht y

/-! ### Time reversal -/

private lemma reversal (y : Y (Fin p) d) :
    l.reverse.splitV m t (rev (l.transfer m t y)) = -l.endV t y ∧
    l.reverse.endV t (rev (l.transfer m t y)) = -l.splitV m t y ∧
    l.reverse.transfer m t (rev (l.transfer m t y)) = rev y := by
  apply (l.reverse.flight_iff hm ht).mp
  rw [reverse_src, reverse_dst, ← rev_split hm, ← rev_split hm, free_rev, ← l.flight hm ht,
    free_free, neg_add_cancel, free_zero]

lemma splitV_reverse (y : Y (Fin p) d) :
    l.reverse.splitV m t (rev (l.transfer m t y)) = -l.endV t y :=
  (l.reversal hm ht y).1

lemma endV_reverse (y : Y (Fin p) d) :
    l.reverse.endV t (rev (l.transfer m t y)) = -l.splitV m t y :=
  (l.reversal hm ht y).2.1

lemma transfer_reverse (y : Y (Fin p) d) :
    l.reverse.transfer m t (rev (l.transfer m t y)) = rev y :=
  (l.reversal hm ht y).2.2

lemma depart_reverse (y : Y (Fin p) d) :
    l.reverse.depart m t (rev (l.transfer m t y)) = rev (l.arrive m t y) := by
  rw [depart_apply, reverse_src, l.splitV_reverse hm ht, l.arrive_eq_split hm ht, rev_split hm]

lemma arrive_reverse (y : Y (Fin p) d) :
    l.reverse.arrive m t (rev (l.transfer m t y)) = rev (l.depart m t y) := by
  rw [l.reverse.arrive_eq_split hm ht, reverse_dst, l.endV_reverse hm ht,
    l.transfer_reverse hm ht, depart_apply, rev_split hm]

end
end Leg

/-! ### Invariant formulas -/

namespace Leg
open Y

variable (l : Leg p)

lemma kinetic_arrive (m : Mass (SplitIx p)) (t : ℝ) (y : Y (Fin p) d) :
    kinetic m (l.arrive m t y) = l.flightK m t y := by
  rw [arrive_apply, kinetic_free, flightK]

variable {m : Mass (SplitIx p)} (hm : m.Pos)
include hm

lemma flightK_src (t : ℝ) (y : Y (Fin p) d) :
    l.flightK m t y =
    kinetic (joined m l.src) y + red m l.src * ‖l.splitV m t y‖ ^ 2 / 2 := by
  rw [flightK, depart_apply, kinetic_split hm]

section
variable {t : ℝ} (ht : 0 < t)
include ht

lemma flightK_dst (y : Y (Fin p) d) :
    l.flightK m t y =
    kinetic (joined m l.dst) (l.transfer m t y) + red m l.dst * ‖l.endV t y‖ ^ 2 / 2 := by
  rw [← kinetic_arrive, l.arrive_eq_split hm ht, kinetic_split hm]

lemma flightK_reverse (y : Y (Fin p) d) :
    l.reverse.flightK m t (rev (l.transfer m t y)) = l.flightK m t y := by
  rw [flightK, l.depart_reverse hm ht, kinetic_rev, kinetic_arrive]

lemma pairing_transfer {s : ℝ} (hs : 0 < s) (x y : Y (Fin p) d) :
    pairing (Fin p) d (l.transfer m t x) (l.transfer m s y) =
    pairing (Fin p) d x y + t * m.pairing (vel m (l.depart m t x)) (vel m (l.depart m s y)) := by
  have h : pairing (StationIx p) d (l.arrive m t x) (l.arrive m s y) =
      pairing (Fin p) d (l.transfer m t x) (l.transfer m s y) := by
    rw [l.arrive_eq_split hm ht, l.arrive_eq_split hm hs]
    exact pairing_contact hm ..
  rw [← h, arrive_apply, arrive_apply, pairing_free hm]
  refine congrArg (· + _) ?_
  rw [depart_apply, depart_apply]
  exact pairing_contact hm ..

lemma omega_transfer_cross {s : ℝ} (hs : 0 < s) (x y : Y (Fin p) d) :
    Y.omega (Fin p) d (l.transfer m t x) (l.transfer m s y) =
    Y.omega (Fin p) d x y +
      (t-s) * m.pairing (vel m (l.depart m t x)) (vel m (l.depart m s y)) := by
  have h : Y.omega (StationIx p) d (l.arrive m t x) (l.arrive m s y) =
      Y.omega (Fin p) d (l.transfer m t x) (l.transfer m s y) := by
    rw [l.arrive_eq_split hm ht, l.arrive_eq_split hm hs]
    exact omega_contact hm ..
  rw [← h, arrive_apply, arrive_apply, omega_free_cross hm]
  refine congrArg (· + _) ?_
  rw [depart_apply, depart_apply]
  exact omega_contact hm ..

lemma omega_transfer (x y : Y (Fin p) d) :
    Y.omega (Fin p) d (l.transfer m t x) (l.transfer m t y) = Y.omega (Fin p) d x y := by
  rw [l.omega_transfer_cross hm ht ht, sub_self, zero_mul, add_zero]

lemma angular_transfer (y : Y (Fin p) d) :
    angular (l.transfer m t y) = angular y := by
  have h : angular (l.arrive m t y) = angular (l.transfer m t y) := by
    rw [l.arrive_eq_split hm ht]
    exact angular_contact hm ..
  rw [← h, arrive_apply, angular_free hm, depart_apply]
  exact angular_contact hm ..

end
end Leg

/-! ### Cartesian equivariance -/

namespace Leg
open Y

variable (l : Leg p)

section

variable (m : Mass (SplitIx p)) (R : V d →L[ℝ] V d')

lemma endV_act (t : ℝ) (y : Y (Fin p) d) :
    l.endV t (act R y) = R (l.endV t y) := by
  rw [endV_apply, gap_act, gap_act, endV_apply, map_smul, map_sub]

lemma diffVel_act (y : Y (Fin p) d) :
    l.diffVel m (act R y) = R (l.diffVel m y) := by
  rw [diffVel_apply, vel_act, vel_act, diffVel_apply, map_sub]

lemma splitV_act (t : ℝ) (y : Y (Fin p) d) :
    l.splitV m t (act R y) = R (l.splitV m t y) := by
  rw [splitV_apply, endV_act, diffVel_act, splitV_apply, map_smul, map_add]

end

variable {m : Mass (SplitIx p)} (hm : m.Pos) (R : V d →L[ℝ] V d')
include hm

lemma depart_act (t : ℝ) (y : Y (Fin p) d) :
    l.depart m t (act R y) = act R (l.depart m t y) := by
  rw [depart_apply, splitV_act, depart_apply, act_split hm, map_zero]

lemma arrive_act (t : ℝ) (y : Y (Fin p) d) :
    l.arrive m t (act R y) = act R (l.arrive m t y) := by
  rw [arrive_apply, l.depart_act hm, free_act, arrive_apply]

lemma transfer_act (t : ℝ) (y : Y (Fin p) d) :
    l.transfer m t (act R y) = act R (l.transfer m t y) := by
  rw [transfer_apply, l.arrive_act hm, join_act hm, transfer_apply]

variable {R}

lemma flightK_act (hR : ∀ x, ‖R x‖ = ‖x‖) (t : ℝ) (y : Y (Fin p) d) :
    l.flightK m t (act R y) = l.flightK m t y := by
  rw [flightK, l.depart_act hm, kinetic_act _ hR, flightK]

end Leg

/-! ### Change of units -/

namespace Gain

lemma pos_one : Pos 1 := ⟨zero_lt_one, zero_lt_one⟩

lemma Pos.time_pos {g : Gain} (hg : g.Pos) : 0 < g.time := div_pos hg.1 hg.2

lemma Pos.ratio_pos {g : Gain} (hg : g.Pos) : 0 < g.ratio := mul_pos hg.1 (pow_pos hg.2 _)

lemma Pos.multiplier_pos {g : Gain} (hg : g.Pos) : 0 < g.multiplier :=
  mul_pos (inv_pos.mpr hg.1) (inv_pos.mpr hg.2)

lemma Pos.inv {g : Gain} (hg : g.Pos) : Pos g⁻¹ :=
  ⟨inv_pos.mpr hg.1, inv_pos.mpr hg.2⟩

lemma Pos.mul {g h : Gain} (hg : g.Pos) (hh : h.Pos) : Pos (g*h) :=
  ⟨mul_pos hg.1 hh.1, mul_pos hg.2 hh.2⟩

lemma Pos.pow {g : Gain} (hg : g.Pos) (n : ℕ) : Pos (g^n) :=
  ⟨pow_pos hg.1 n, pow_pos hg.2 n⟩

lemma time_one : time 1 = 1 := div_one 1

lemma time_inv (g : Gain) : time g⁻¹ = g.time⁻¹ := by
  change g.1⁻¹ / g.2⁻¹ = (g.1 / g.2)⁻¹
  rw [inv_div, div_eq_mul_inv, inv_inv, mul_comm, div_eq_mul_inv]

lemma time_pow (g : Gain) (n : ℕ) : time (g^n) = g.time ^ n :=
  (div_pow ..).symm

lemma multiplier_one : multiplier 1 = 1 := by
  change (1:ℝ)⁻¹ * 1⁻¹ = _
  rw [inv_one, one_mul]

lemma multiplier_pow (g : Gain) (n : ℕ) : multiplier (g^n) = g.multiplier ^ n := by
  change (g.1 ^ n)⁻¹ * (g.2 ^ n)⁻¹ = (g.1⁻¹ * g.2⁻¹) ^ n
  rw [mul_pow, inv_pow, inv_pow]

/-- Change variables by positive length and speed factors `a,b`, duration t → s. -/
structure Rescale (a b t s : ℝ) : Prop where
  left_pos : 0 < a
  right_pos : 0 < b
  eqn : s * b = a * t

variable {a b t s : ℝ}

lemma Rescale.eq (h : Rescale a b t s) : s = a*t/b :=
  (eq_div_iff h.right_pos.ne').mpr h.eqn

lemma Rescale.pos (h : Rescale a b t s) (ht : 0 < t) : 0 < s :=
  h.eq.symm ▸ div_pos (mul_pos h.left_pos ht) h.right_pos

lemma Rescale.inverse (h : Rescale a b t s) : s⁻¹ * a = b * t⁻¹ := by
  rw [h.eq, inv_div, div_eq_mul_inv, mul_inv_rev, mul_assoc b,
    mul_assoc, inv_mul_cancel₀ h.left_pos.ne', mul_one]

lemma Pos.rescale {g : Gain} (hg : g.Pos) (t : ℝ) :
    Rescale g.1 g.2 t (g.time * t) :=
  ⟨hg.1, hg.2, by rw [mul_right_comm, time, div_mul_cancel₀ _ hg.2.ne']⟩

lemma Pos.rescale_inv {g : Gain} (hg : g.Pos) (t : ℝ) :
    Rescale g.1⁻¹ g.2⁻¹ t (t/g.time) := by
  rw [div_eq_inv_mul, ← time_inv]
  exact hg.inv.rescale t

end Gain

namespace Leg
open Y

variable (l : Leg p) {a b t s : ℝ}

lemma endV_scale (h : Gain.Rescale a b t s) (y : Y (Fin p) d) :
    l.endV s (scale a b y) = b • l.endV t y := by
  rw [endV_apply, gap_scale, gap_scale, ← smul_sub, smul_smul, h.inverse, mul_smul,
    endV_apply]

variable (m : Mass (SplitIx p))

lemma diffVel_scale (a b : ℝ) (y : Y (Fin p) d) :
    l.diffVel m (scale a b y) = b • l.diffVel m y := by
  rw [diffVel_apply, vel_scale, Pi.smul_apply, Pi.smul_apply, diffVel_apply, smul_sub]

lemma splitV_scale (h : Gain.Rescale a b t s) (y : Y (Fin p) d) :
    l.splitV m s (scale a b y) = b • l.splitV m t y := by
  rw [splitV_apply, l.endV_scale h, diffVel_scale, ← smul_add, smul_comm, splitV_apply]

variable {m} (hm : m.Pos) (h : Gain.Rescale a b t s)
include hm h

lemma depart_scale (y : Y (Fin p) d) :
    l.depart m s (scale a b y) = scale a b (l.depart m t y) := by
  rw [depart_apply, l.splitV_scale m h, depart_apply, scale_split hm, smul_zero]

lemma arrive_scale (y : Y (Fin p) d) :
    l.arrive m s (scale a b y) = scale a b (l.arrive m t y) := by
  rw [arrive_apply, l.depart_scale hm h, free_scale _ h.eqn, arrive_apply]

lemma transfer_scale (y : Y (Fin p) d) :
    l.transfer m s (scale a b y) = scale a b (l.transfer m t y) := by
  rw [transfer_apply, l.arrive_scale hm h, join_scale hm, transfer_apply]

lemma flightK_scale (y : Y (Fin p) d) :
    l.flightK m s (scale a b y) = b^2 * l.flightK m t y := by
  rw [flightK, l.depart_scale hm h, kinetic_scale, flightK]

end Leg

/-! ### Steps with gain -/

namespace Leg
open Y

variable (l : Leg p)

lemma step_apply (m : Mass (SplitIx p)) (g : Gain) (t : ℝ) (y : Y (Fin p) d) :
    l.step m g t y = scale g.1⁻¹ g.2⁻¹ (l.transfer m t y) := rfl

lemma step_one (m : Mass (SplitIx p)) (t : ℝ) (y : Y (Fin p) d) :
    l.step m 1 t y = l.transfer m t y := by
  change scale (1:ℝ)⁻¹ (1:ℝ)⁻¹ (l.transfer m t y) = _
  rw [inv_one, scale_same, one_smul]

variable {m : Mass (SplitIx p)} (hm : m.Pos)
include hm

lemma step_act (R : V d →L[ℝ] V d') (g : Gain) (t : ℝ) (y : Y (Fin p) d) :
    l.step m g t (act R y) = act R (l.step m g t y) := by
  rw [step_apply, step_apply, l.transfer_act hm, act_scale]

lemma step_scale {a b t s : ℝ} (h : Gain.Rescale a b t s) (g : Gain) (y : Y (Fin p) d) :
    l.step m g s (scale a b y) = scale a b (l.step m g t y) := by
  rw [step_apply, l.transfer_scale hm h, scale_comm, step_apply]

lemma omega_step (g : Gain) {t : ℝ} (ht : 0 < t) (x y : Y (Fin p) d) :
    Y.omega (Fin p) d (l.step m g t x) (l.step m g t y) =
      g.multiplier * Y.omega (Fin p) d x y := by
  rw [step_apply, step_apply, omega_scale, l.omega_transfer hm ht, Gain.multiplier]

lemma angular_step (g : Gain) {t : ℝ} (ht : 0 < t) (y : Y (Fin p) d) :
    angular (l.step m g t y) = g.multiplier • angular y := by
  rw [step_apply, angular_scale, l.angular_transfer hm ht, Gain.multiplier]

variable {g : Gain} (hg : g.Pos) {t : ℝ} (ht : 0 < t)
include hg ht

omit hg in
lemma scale_arrive (y : Y (Fin p) d) :
    scale g.1⁻¹ g.2⁻¹ (l.arrive m t y) =
    split m l.dst (l.step m g t y) 0 (g.2⁻¹ • l.endV t y) := by
  rw [l.arrive_eq_split hm ht, scale_split hm, smul_zero, step_apply]

lemma splitV_reverse_step (y : Y (Fin p) d) :
    l.reverse.splitV m (t/g.time) (rev (l.step m g t y)) =
      -(g.2⁻¹ • l.endV t y) := by
  rw [step_apply, rev_scale, l.reverse.splitV_scale m (hg.rescale_inv t),
    l.splitV_reverse hm ht, smul_neg]

lemma endV_reverse_step (y : Y (Fin p) d) :
    l.reverse.endV (t/g.time) (rev (l.step m g t y)) =
      -(g.2⁻¹ • l.splitV m t y) := by
  rw [step_apply, rev_scale, l.reverse.endV_scale (hg.rescale_inv t),
    l.endV_reverse hm ht, smul_neg]

lemma step_reverse (y : Y (Fin p) d) :
    l.reverse.step m g⁻¹ (t/g.time) (rev (l.step m g t y)) = rev y := by
  rw [step_apply, step_apply, rev_scale,
    l.reverse.transfer_scale hm (hg.rescale_inv t), l.transfer_reverse hm ht,
    scale_scale]
  change scale (g.1⁻¹⁻¹ * _) (g.2⁻¹⁻¹ * _) (rev y) = _
  rw [inv_inv, inv_inv, mul_inv_cancel₀ hg.1.ne', mul_inv_cancel₀ hg.2.ne', scale_same, one_smul]

end Leg

/-! ### Smooth dependence -/

namespace Leg
open Y

variable (l : Leg p) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {n : WithTop ℕ∞} {x : P} {m : P → Mass (SplitIx p)} {t : P → ℝ} {y : P → Y (Fin p) d}

local notation:50 "C " f:51 => ContDiffAt ℝ n f x

lemma cd_endV (ht : C t) (hy : C y) (hp : 0 < t x) :
    C (fun z => l.endV (t z) (y z)) := by
  simp only [endV_apply]
  exact cd_smul (ht.inv hp.ne') ((cd_map _ hy).sub (cd_map _ hy))

lemma cd_recoil (hm : C m) (hp : (m x).Pos) :
    C (fun z => l.recoil (m z)) :=
  ((cd_eval hm (station l.src)).add (cd_eval hm traveler)).div
    (cd_eval hm _) (hp _).ne'

lemma cd_diffVel (hm : C m) (hy : C y) (hp : (m x).Pos) :
    C (fun z => l.diffVel (m z) (y z)) :=
  cd_map (delta l.dst l.src) (cd_vel (cd_joined _ hm) hy (joined_pos hp l.src))

lemma cd_splitV (hm : C m) (ht : C t) (hy : C y) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun z => l.splitV (m z) (t z) (y z)) := by
  simp only [splitV_apply]
  exact cd_smul (l.cd_recoil hm hp) ((l.cd_endV ht hy hs).add (l.cd_diffVel hm hy hp))

lemma cd_depart (hm : C m) (ht : C t) (hy : C y) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun z => l.depart (m z) (t z) (y z)) := by
  simp only [depart_apply]
  exact cd_split _ hm hy contDiffAt_const (l.cd_splitV hm ht hy hp hs) hp

lemma cd_arrive (hm : C m) (ht : C t) (hy : C y) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun z => l.arrive (m z) (t z) (y z)) := by
  simp only [arrive_apply]
  exact cd_free hm ht (l.cd_depart hm ht hy hp hs) hp

lemma cd_transfer (hm : C m) (ht : C t) (hy : C y) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun z => l.transfer (m z) (t z) (y z)) := by
  simp only [transfer_apply]
  exact cd_join _ hm (l.cd_arrive hm ht hy hp hs) hp

lemma cd_flightK (hm : C m) (ht : C t) (hy : C y) (hp : (m x).Pos) (hs : 0 < t x) :
    C (fun z => l.flightK (m z) (t z) (y z)) :=
  cd_kinetic hm (l.cd_depart hm ht hy hp hs) hp

lemma cd_step {g : P → Gain} (hm : C m) (hg : C g) (ht : C t) (hy : C y)
    (hp : (m x).Pos) (hg' : (g x).Pos) (hs : 0 < t x) :
    C (fun z => l.step (m z) (g z) (t z) (y z)) := by
  simp only [step_apply]
  exact cd_scale (hg.fst.inv hg'.1.ne') (hg.snd.inv hg'.2.ne') (l.cd_transfer hm ht hy hp hs)

end Leg
end One
end OAI.MathematicalPhysics.NewtonianGravity
