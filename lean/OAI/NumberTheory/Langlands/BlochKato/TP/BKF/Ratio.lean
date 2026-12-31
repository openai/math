module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.DiscTest
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.GuardLog

/-!
## Ratio logarithm on the punctured disk

If Z^n−p divides Y^n−p, the ratio to the n-th power
v=(Y/Z)^n has a logarithm of controlled growth.
For any guard h bounding ratio powers, h(v−1)^k not only
belongs to the test ring : it is divisible by (Z^n−p)^k
by transversality to Z. On the open disk this yields
h((v−1)/p)^k in the bounded subring for every k.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {p : ℕ} {R : Type*} [CommRing R]

lemma Closed.range (h : Closed (p : R)) {A : Type*} [CommRing A] (f : R →+* A)
    (hf : Function.Injective f) : Closed (p : f.range) := by
  let e := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  constructor
  · intro x hx
    rw [← map_eq_zero_iff e.symm e.symm.injective]
    exact h.sep _ fun n => by simpa using map_dvd e.symm (hx n)
  · intro x
    obtain ⟨y, hy⟩ := h.solve (fun i => e.symm (x i))
    exact ⟨_, fun i => by simpa using congrArg e (hy i)⟩

lemma Guards.shift {D : Subring R} {v a : R} (h : Guards D v a) :
    Guards D (v - 1) a :=
  fun k => (pow_mem (sub_mem (hull_mem D v) (one_mem _)) k : _ ∈ hull D v) a h

namespace Bench
variable (b : Bench p R) (n : ℕ)

abbrev Punct := Localization.Away (b.i n b.z)
abbrev punch := algebraMap (b.B n) (b.Punct n)
abbrev db := (b.punch n).comp (b.i n)
abbrev tiny := ((b.punch n).comp (b.j n)).range

lemma z_regular : IsRegular (b.i n b.z) :=
  reg_of_zero fun _ h => b.expn_inj n (b.reg.left (by
    dsimp only [Z]; rw [← b.expn_i n, ← map_mul, h, map_zero, mul_zero]))

lemma punch_inj : Function.Injective (b.punch n) := away_inj _ (b.z_regular n)

lemma tiny_closed {n} (hn : 0 < n) : Closed (p : b.tiny n) :=
  (b.pClosedD hn).range _ ((b.punch_inj n).comp (b.j_inj n))

lemma tiny_of_ball {x : b.B n} (h : x ∈ b.ball n) : b.punch n x ∈ b.tiny n :=
  let ⟨_, e⟩ := b.ball_lift h
  ⟨_, congrArg (b.punch n) e⟩

lemma db_tiny (x) : b.db n x ∈ b.tiny n := b.tiny_of_ball n (b.i_ball n x)

lemma shrink : ∃ u ∈ b.tiny n, b.db n (b.z ^ n - p) = p * u := by
  let f := (b.punch n).comp (b.j n)
  refine ⟨f (b.T n - 1), ⟨_, rfl⟩, ?_⟩
  change f (b.inD n _) = _
  rw [map_sub (b.inD n), ← b.ptD, map_natCast, ← map_natCast f p, ← map_mul, mul_sub, mul_one]

lemma db_unit : IsUnit (p : b.Punct n) := by simpa using (b.unit_p n).map (b.punch n)
lemma db_z_unit : IsUnit (b.db n b.z) := by rw [db, RingHom.comp_apply]; exact IsLocalization.Away.algebraMap_isUnit _

end Bench

variable [Fact p.Prime] {T : Test p R}
namespace Test

lemma RatioBound.unit {a} (h : T.RatioBound a) : IsUnit (T.loc a) := by
  obtain ⟨k, hk⟩ := h.1
  exact isUnit_of_dvd_unit (map_dvd _ hk) (by rw [map_pow]; exact T.Z_unit.pow _)

lemma RatioBound.guards {n : ℕ} {a} (h : T.RatioBound a) {v}
    (e : T.loc (T.Z ^ n) * v = T.loc (T.Y ^ n)) :
    Guards T.loc.range v (T.loc a) := by
  intro k
  obtain ⟨b, d⟩ := h.2 (n * k)
  refine ⟨b, (show IsUnit (T.loc (T.Z ^ (n * k))) from by rw [map_pow]; exact T.Z_unit.pow _).mul_left_cancel ?_⟩
  rw [← map_mul, ← d, map_mul, pow_mul, pow_mul, mul_left_comm, map_pow, map_pow T.loc (_ ^ _), ← mul_pow, e]

namespace Sound
variable (h : T.Sound)
include h

lemma pair_hinge {n} (hn : 0 < n) : Pair (T.Z ^ n - p) T.Z := by
  obtain ⟨b, d⟩ := dvd_pow_self T.Z hn.ne'
  exact (h.pair.symm.of_mod h.bench.zClosed.sep (-1) b (by rw [d]; ring)).symm

lemma value_bound {n} (hn : 0 < n) (d : T.Z ^ n - p ∣ T.Y ^ n - p)
    {v} (e : T.loc (T.Z ^ n) * v = T.loc (T.Y ^ n)) {a} (ha : T.RatioBound a) (k : ℕ) :
    ∃ b, T.loc a * (v - 1) ^ k = T.loc ((T.Z ^ n - p) ^ k * b) := by
  have unit : IsUnit (T.loc (T.Z ^ n)) := by rw [map_pow]; exact T.Z_unit.pow _
  have hv : T.loc (T.Z ^ n - p) ∣ v - 1 := by
    have d' : T.loc (T.Z ^ n - p) ∣ T.loc (T.Z ^ n) * (v - 1) := by
      rw [mul_sub, mul_one, e, ← map_sub, ← sub_sub_sub_cancel_right (T.Y ^ n) _ (p : R)]
      exact map_dvd _ (dvd_sub d dvd_rfl)
    obtain ⟨c, r⟩ := unit.exists_left_inv
    simpa only [← mul_assoc, r, one_mul] using dvd_mul_of_dvd_right d' c
  obtain ⟨c, t⟩ := (ha.guards e).shift k
  obtain ⟨b, r⟩ := ((h.pair_hinge hn).pow_left k).dvd_of_away T.S (x := c) (by
    change T.loc _ ∣ T.loc _
    rw [map_pow, t]; exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hv k) _)
  exact ⟨_, by rw [← t, r]⟩

def through (n : ℕ) : T.S →+* h.bench.Punct n :=
  IsLocalization.Away.lift T.Z (h.bench.db_z_unit n)

lemma through_loc (n a) : h.through n (T.loc a) = h.bench.db n a := IsLocalization.Away.lift_eq ..

lemma punct_log {n} (hn : 0 < n) (d : T.Z ^ n - p ∣ T.Y ^ n - p) :
    ∃ v b, h.bench.db n T.Z ^ n * v = h.bench.db n T.Y ^ n ∧ BoundedLog p v b ∧
      ∀ a, T.RatioBound a → Guards (h.bench.tiny n) b (h.bench.db n a) := by
  obtain ⟨v, e⟩ : T.loc (T.Z ^ n) ∣ T.loc (T.Y ^ n) := by rw [map_pow]; exact (T.Z_unit.pow _).dvd
  obtain ⟨s, dv⟩ : (p : h.bench.Punct n) ∣ h.through n v - 1 := (h.bench.db_unit n).dvd
  obtain ⟨u, inU, q⟩ := h.bench.shrink n
  change h.bench.db n (T.Z ^ n -p) = _ at q
  have guard a (ha : T.RatioBound a) : Guards (h.bench.tiny n) s (h.bench.db n a) := by
    intro k
    obtain ⟨r, t⟩ := h.value_bound hn d e.symm ha k
    have w := congrArg (h.through n) t
    rw [map_mul, h.through_loc, h.through_loc, map_mul, map_pow, map_sub, map_one, dv, map_pow, q] at w
    rw [mul_pow, mul_pow, mul_left_comm, mul_assoc] at w
    rw [((h.bench.db_unit n).pow k).mul_left_cancel w]
    exact mul_mem (pow_mem inU _) (h.bench.db_tiny ..)
  obtain ⟨a, ha⟩ := h.ratio
  obtain ⟨b, hb, bound⟩ := BoundedLog.guarded (h.bench.tiny_closed hn) (guard a ha) (by
    rw [← h.through_loc]; exact ha.unit.map _)
  refine ⟨_, _, ?_, hb, fun a ha => bound _ (guard a ha)⟩
  rw [← sub_eq_iff_eq_add'.mp dv, ← map_pow, ← map_pow (h.bench.db n), ← h.through_loc, ← h.through_loc, ← map_mul, ← e]

lemma log_top {i} (hi : T.Clean i) {m} (le : i ≤ height m) :
    ∃ v b, h.bench.db (rad p m) T.Z ^ rad p m * v = h.bench.db (rad p m) T.Y ^ rad p m ∧ BoundedLog p v b ∧
      ∀ a, T.RatioBound a → Guards (h.bench.tiny (rad p m)) b (h.bench.db (rad p m) a) := by
  refine h.punct_log (rad_pos ..) ?_
  have d := (hi (↑(m + 1 : ℕ)) le).dvd
  rwa [ξ_nat, map_sub, map_sub, map_pow, map_pow, map_natCast, map_natCast] at d

end Sound
end Test
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
