module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Disc
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk.Leg

/-!
# Legs of a disk

`Cut p` specifies a rational radius `a` and cutoff `j` with
`p^(j-1) ≤ a < p^j`. We characterize the legs on the corresponding
disk over A_inf, or over a more general base.

The unary disk is `c.D`, with the map `c.of`. It preserves truncations
along `d_j`, along each leg `i < j` and along `z`. Crucially we have
analytic continuation: evaluation even at a single such leg gives an
injection to the positive de Rham period ring (`c.leg`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
open BSD.Common.Hodge AInf BSD.P3

variable (p : Nat.Primes)

lemma zPow_dvd {a b : ℚ≥0} (h : a ≤ b) : zPow p a ∣ zPow p b :=
  ⟨_, by rw [← zPow_add, add_tsub_cancel_of_le h]⟩

lemma zPow_dvd_pow (a : ℚ≥0) {b : ℚ≥0} (hb : 0 < b) :
    ∃ n : ℕ, zPow p a ∣ zPow p b ^ n := by
  obtain ⟨n, h⟩ := exists_nat_gt (a/b)
  refine ⟨n, ?_⟩
  rw [← zPow_mul_natCast]
  exact zPow_dvd p ((div_lt_iff₀' hb).mp h).le

lemma zPow_pair (a : ℚ≥0) : Pair (p : AInf p) (zPow p a) :=
  AInf.pair (red_ne_zero_of_v (by rw [red_zPow, v_pFlatPow]))

variable {p} {R : Type} [CommRing R]

lemma jac_of_pow (p : Nat.Primes) [IsAdicComplete (pIdeal p R) R] (w : R)
    {n : ℕ} (d : (p : R) ∣ w^n) : w ∈ (⊥ : Ideal R).jacobson :=
  Ideal.isRadical_jacobson _ ⟨_, IsAdicComplete.le_jacobson_bot (pIdeal p R)
    (Ideal.mem_span_singleton.mpr d)⟩

section
variable [IsAdicComplete (pIdeal p R) R] (x : AInf p →+* R) {a : ℚ≥0}
  (h : (p : R) ∣ x (zPow p a))
include h

lemma zPow_jac {b : ℚ≥0} (hb : 0 < b) : x (zPow p b) ∈ (⊥ : Ideal R).jacobson := by
  obtain ⟨n, d⟩ := zPow_dvd_pow p a hb
  exact jac_of_pow p _ (n := n) (by rw [← map_pow]; exact h.trans (map_dvd x d))

lemma associated_p {i : ℤ} (hi : a < (p : ℚ≥0)^i) :
    Associated (p : R) (x (xi p i)) := by
  let w := x (zPow p ((p : ℚ≥0)^i - a))
  have hj : w ∈ (⊥ : Ideal R).jacobson := zPow_jac x h (tsub_pos_of_lt hi)
  obtain ⟨b, e⟩ := h
  have u : IsUnit (b*w-1) := by
    simpa [mul_comm, sub_eq_add_neg, add_comm] using (Ideal.mem_jacobson_bot.mp hj (-b)).neg
  apply Associated.trans _ ((associated_xi p i).map x).symm
  refine ⟨u.unit, ?_⟩
  rw [u.unit_spec, mul_sub, mul_one, ← mul_assoc, ←e, map_sub, map_natCast]
  dsimp [w]; rw [← map_mul, ← zPow_add, add_tsub_cancel_of_le hi.le]

end

lemma lift_dvd_red {s t : AInf p} (d : red s ∣ red t) :
    ∃ b, s ∣ t - (p : AInf p)*b := by
  obtain ⟨u, e⟩ := d
  obtain ⟨u, rfl⟩ := red_surjective p u
  obtain ⟨b, hb⟩ := (red_eq_zero (t - s*u)).mp (by rw [map_sub, map_mul, e, sub_self])
  exact ⟨b, u, by rw [← hb, sub_sub_cancel]⟩

lemma red_d_dvd_xi (p : Nat.Primes) (i : ℤ) : red (d p i) ∣ red (xi p i) := by
  rw [red_xi_eq]
  exact dvd_pow_self _ (Nat.sub_ne_zero_of_lt p.2.one_lt)

lemma red_xi_dvd {i : ℤ} {a : ℚ≥0} (ha : (p : ℚ≥0)^i ≤ a) :
    red (xi p i) ∣ red (zPow p a) := by
  have d := map_dvd red (associated_xi p i).dvd
  rw [map_sub, map_natCast, CharP.cast_eq_zero (TiltInt p), sub_zero] at d
  exact d.trans (map_dvd red (zPow_dvd p ha))

lemma p_one_lt (p : Nat.Primes) : (1 : ℚ≥0) < p := by exact_mod_cast p.2.one_lt

lemma freq_pos (p : Nat.Primes) (j : ℤ) : (0 : ℚ≥0) < (p : ℚ≥0)^j :=
  zpow_pos (zero_lt_one.trans (p_one_lt p)) _

/-- Choice of disk size and its frequency index. -/
structure Cut (p : Nat.Primes) where
  a : ℚ≥0
  j : ℤ
  lower : (p : ℚ≥0)^(j-1) ≤ a
  upper : a < (p : ℚ≥0)^j

namespace Cut
variable (c : Cut p)

def least (p : Nat.Primes) (j : ℤ) : Cut p :=
  ⟨_, j, le_rfl, zpow_right_strictMono₀ (p_one_lt p) (by omega)⟩

@[simp] lemma j_least (p : Nat.Primes) (j : ℤ) : (least p j).j = j := rfl

lemma pos : 0 < c.a := (freq_pos p _).trans_le c.lower

lemma le {i : ℤ} (hi : i < c.j) : (p : ℚ≥0)^i ≤ c.a :=
  (zpow_right_mono₀ (p_one_lt p).le (by omega)).trans c.lower

lemma lt {i : ℤ} (hi : c.j ≤ i) : c.a < (p : ℚ≥0)^i :=
  c.upper.trans_le (zpow_right_mono₀ (p_one_lt p).le hi)

abbrev rad := zPow p c.a
lemma pair : Pair (p : AInf p) c.rad := zPow_pair ..

section
variable [IsAdicComplete (pIdeal p R) R] (x : AInf p →+* R) (h : Pair (p : R) (x c.rad))
include h

lemma visible_red {s : AInf p} (hs : red s ∣ red c.rad) :
    Visible p (x s) (Disc.of p (x c.rad)) := by
  obtain ⟨b, d⟩ := lift_dvd_red hs
  have d := map_dvd x d
  rw [map_sub, map_mul, map_natCast] at d
  exact (Disc.visible_sub p _ h _).of_dvd d

lemma visible_xi_x {i : ℤ} (hi : i < c.j) :
    Visible p (x (xi p i)) (Disc.of p (x c.rad)) :=
  c.visible_red x h (red_xi_dvd (c.le hi))

lemma visible_zPow_x (a : ℚ≥0) :
    Visible p (x (zPow p a)) (Disc.of p (x c.rad)) := by
  obtain ⟨n, d⟩ := zPow_dvd_pow p a c.pos
  exact ((Disc.visible p _ h).pow n).of_dvd (by rw [← map_pow]; exact map_dvd x d)

omit [IsAdicComplete (pIdeal p R) R] in
lemma sep_zPow_x (a : ℚ≥0) (ha : 0 < a) :
    Sep (Disc.of p (x c.rad) (x (zPow p a))) := by
  obtain ⟨n, d⟩ := zPow_dvd_pow p c.a ha
  exact (Disc.sep p _ h).mono (by rw [← map_pow, ← map_pow]; exact map_dvd _ (map_dvd x d))

lemma sep_xi_x {i : ℤ} (hi : i < c.j) :
    Sep (Disc.of p (x c.rad) (x (xi p i))) := by
  obtain ⟨n, d⟩ := zPow_dvd_pow p c.a (freq_pos p i)
  have sep := Disc.separated p _ _ (map_dvd x (zPow_dvd p (c.le hi))) h
    (n := n) (by rw [← map_pow]; exact map_dvd x d) 1
  rw [mul_one, ← map_natCast x, ← map_sub] at sep
  exact sep.dvd (map_dvd _ (map_dvd x (associated_xi p i).symm.dvd))

end

/-! ## Unary -/

abbrev D := Disc p c.rad
abbrev of : AInf p →+* c.D := Disc.of p c.rad

lemma unit : IsUnit (p : c.D) := Disc.unit ..

lemma visible_z : Visible p (z p) c.of := c.visible_zPow_x (RingHom.id _) c.pair 1

lemma sep_z : Sep (c.of (z p)) := c.sep_zPow_x (RingHom.id _) c.pair 1 zero_lt_one

lemma visible_xi {i : ℤ} (hi : i < c.j) : Visible p (xi p i) c.of :=
  c.visible_xi_x (RingHom.id _) c.pair hi

lemma sep_xi {i : ℤ} (hi : i < c.j) : Sep (c.of (xi p i)) :=
  c.sep_xi_x (RingHom.id _) c.pair hi

lemma associated_ball {i : ℤ} (hi : c.j ≤ i) :
    Associated (p : Ball p c.rad) (Ball.of p c.rad (xi p i)) :=
  associated_p _ (Ball.dvd_of p c.rad) (c.lt hi)

lemma xi_unit {i : ℤ} (hi : c.j ≤ i) : IsUnit (c.of (xi p i)) := by
  have h := (c.associated_ball hi).map (Disc.inc p _)
  rw [map_natCast] at h
  exact isUnit_of_dvd_unit h.symm.dvd c.unit

lemma visible_d : Visible p (d p c.j) c.of := by
  have h : d p (c.j-1)*xi p (c.j-1) = d p c.j := by rw [d_mul_xi, sub_add_cancel]
  rw [← h]
  exact (c.visible_red (RingHom.id _) c.pair
    ((red_d_dvd_xi ..).trans (red_xi_dvd c.lower))).mul (c.visible_xi (by omega))

lemma d_dvd (i : ℤ) : c.of (d p i) ∣ c.of (d p c.j) := by
  rcases le_total i c.j with h|h
  · exact map_dvd _ (d_dvd_d p h)
  · induction i, h using Int.leInduction with
    | base => exact dvd_rfl
    | succ i hi ih =>
      rw [← d_mul_xi, map_mul]
      exact (c.xi_unit hi).mul_right_dvd.mpr ih

section
variable {i : ℤ} (hi : i < c.j)
include hi

lemma exists_leg : ∃ f : c.D →+* BDRPlus p, f.comp c.of = legPlus p i :=
  (c.visible_xi hi).thick.exists_extend_adic (c.visible_xi hi).reg _ (bdrUnit p)
    (IsLocalRing.maximalIdeal _) (by rw [legPlus_xi, ← BDRPlus.span_xi,
      Ideal.mem_span_singleton])

/-- Evaluation at a leg of the disk. -/
def leg : c.D →+* BDRPlus p := (c.exists_leg hi).choose

lemma leg_of (a) : c.leg hi (c.of a) = legPlus p i a :=
  RingHom.congr_fun (c.exists_leg hi).choose_spec a

lemma visible_leg : Visible p (c.of (xi p i)) (c.leg hi) := by
  apply (c.visible_xi hi).of_comp
  rw [show (c.leg hi).comp _ = _ from (c.exists_leg hi).choose_spec]
  exact ⟨thick_legPlus .., legPlus_xi_regular .., (c.visible_xi hi).reg_src⟩

lemma leg_injective : Function.Injective (c.leg hi) :=
  (c.visible_leg hi).injective (c.sep_xi hi)

lemma leg_unique (f : c.D →+* BDRPlus p) (hf : ∀ a, f (c.of a) = legPlus p i a) :
    c.leg hi = f :=
  (c.visible_xi hi).thick.ext_adic (c.visible_xi hi).reg
    (fun a => (c.leg_of hi a).trans (hf a).symm)
    (IsLocalRing.maximalIdeal _) (by rw [leg_of, legPlus_xi, ← BDRPlus.span_xi,
      Ideal.mem_span_singleton])

lemma leg_algebraMap (x : ℚ_[p]) :
    c.leg hi (algebraMap _ c.D x) = algebraMap _ _ x :=
  commutes_qp p _ (fun a => (c.leg_of hi _).trans (legPlus_algebraMap p i a)) x

/-- Compatibility with an arbitrary test on nilpotent jets. -/
lemma eval_leg {S : Type} [CommRing S] (f : c.D →+* S) (g : BDRPlus p →+* S)
    (e : ∀ a, g (legPlus p i a) = f (c.of a)) (h : IsNilpotent (f (c.of (xi p i)))) (b) :
    g (c.leg hi b) = f b :=
  (RingHom.congr_fun ((c.visible_xi hi).thick.ext_nil (c.visible_xi hi).reg
    (j := g.comp (c.leg hi)) (fun a => by rw [RingHom.comp_apply, leg_of, e]) h) b).symm

end

lemma of_injective : Function.Injective c.of := by
  intro a b e
  have hi : c.j-1 < c.j := by omega
  exact legPlus_injective p _ (by rw [← c.leg_of hi, ← c.leg_of hi, e])

end Cut
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Disk
