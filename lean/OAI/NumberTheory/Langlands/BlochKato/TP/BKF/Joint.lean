module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Gauge
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.DiscTest
public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.GuardLog

/-!
## Gauge evaluations meet on leg probes

Algebraic matching and a logarithm certificate at a probe imply
that the two gauge evaluations match in de Rham coordinates. This
also records gauge evaluation at shifted cutoff, for the wing columns.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.BKF

variable {p : ℕ} [Fact p.Prime]

namespace Surface
variable (S : Surface p)

/-- Normalized coordinate around the special leg. -/
def zoom := S.pt (incQ p (z p)) * Ring.inverse (p : S.O)

lemma zoom_eq : S.zoom * p = S.pt (incQ p (z p)) := by
  rw [zoom, mul_assoc, Ring.inverse_mul_cancel _ S.punit, mul_one]

lemma zoom_xi : S.uniform ∣ 1 - S.zoom := by
  have e : S.uniform = S.pt (incQ p (z p)) - p := by
    rw [uniform, xi, ξ, phi_zero, map_sub, map_sub, map_natCast, map_natCast]
  exact ⟨-Ring.inverse (p : S.O), by rw [e, mul_neg, sub_mul, Ring.mul_inverse_cancel _ S.punit, neg_sub]; rfl⟩

lemma center_early {f : ℤ} (hf : f < 1) :
    S.center f = (p : S.O) ^ (-f).toNat * S.log := by
  rw [center, ← map_natCast S.qp p, ← map_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]

namespace Germ

variable {S} {J : Type*} [CommRing J] {x y : AinfC p →+* J}
    {P Q : S.O →+* J} {f : ℤ} (hx : S.Germ f x P) (hy : S.Germ f y Q)
include hx

lemma zoom_near : Near (P S.zoom) := by
  obtain ⟨k, d⟩ := hx.nil
  have := pow_dvd_pow_of_dvd (map_dvd P S.zoom_xi) k
  rw [d, map_sub, map_one, zero_dvd_iff] at this
  exact ⟨_, this⟩

lemma zoom_log : nilLog (P S.zoom) = P S.log := by
  obtain ⟨k, d⟩ := hx.nil
  have := pow_dvd_pow_of_dvd (map_dvd P S.zoom_xi) k
  rw [d, map_sub, map_one, zero_dvd_iff] at this
  let alg := S.qp.toAlgebra
  rw [nilLog_eq this, ← truncLog_map ℚ_[p]]
  have h := map_dvd P (S.log_mod k)
  rw [map_pow, d, zero_dvd_iff, map_sub, sub_eq_zero] at h
  exact h.symm

lemma zoom_z {m} (hf : f < height m) :
    (P S.zoom * p) ^ (p ^ (height m - f).toNat) = x (z p) ^ rad p m := by
  rw [← map_natCast P p, ← map_mul, S.zoom_eq]
  have t : S.leg f (phi p f (z p)) = S.pt (incQ p (z p)) := by
    change S.pt (phiQ _ _ _) = _
    rw [phiQ_inc, ← phi_add, neg_add_cancel, phi_zero]
  rw [← t, hx.on, ← map_pow, phi_z_pow p hf.le, show height m = ↑(m + 1 : ℕ) from rfl,
    phi_nat_z, map_pow]

lemma center_log {m} (hf : f < height m) :
    nilLog (P S.zoom ^ (p ^ (height m - f).toNat)) = p * P (S.center (f - m)) := by
  let := (P.comp S.qp).toAlgebra
  unfold height at hf
  rw [hx.zoom_near.nilLog_pow ℚ_[p], hx.zoom_log, S.center_early (by omega), map_mul, map_pow, map_natCast, Nat.cast_pow,
    show (height m - f).toNat = (-(f - m)).toNat + 1 by unfold height; omega, pow_succ', mul_assoc]

include hy

lemma center_shift {m} (hf : f < height m) {v b : J}
    (e : x (z p) ^ rad p m * v = y (z p) ^ rad p m)
    (hb : BoundedLog p v b) :
    0 - P (S.center (f - m)) = b - Q (S.center (f - m)) := by
  let n := p ^ (height m - f).toNat
  let := (P.comp S.qp).toAlgebra
  have pu : IsUnit (p : J) := by simpa using S.punit.map P
  rw [← hx.zoom_z hf, ← hy.zoom_z hf, mul_pow, mul_pow, mul_right_comm] at e
  have t : P S.zoom ^ n * v = Q S.zoom ^ n := (pu.pow n).mul_right_cancel e
  have hx' := hx.zoom_near.pow n
  have hv : Near v := Near.of_mul ((t.symm ▸ hy.zoom_near.pow n)) hx'
  have e' := hx'.nilLog_mul ℚ_[p] hv
  rw [t, hy.center_log hf, hx.center_log hf, ← hb.eval ℚ_[p] hv] at e'
  exact pu.mul_left_cancel (by rw [mul_sub, mul_zero, mul_sub, e']; ring)

end Germ

def Drilled (m : ℕ) {J : Type*} [CommRing J] (x : AinfC p →+* J)
    (a : S.shore →+* J) : Prop :=
  ∀ r, a (S.land (incQ p r)) = x (phi p m r)

variable {S}

lemma Drilled.map {J R : Type*} [CommRing J] [CommRing R] {m x} {a : S.shore →+* J}
    (h : S.Drilled m x a) (l : J →+* R) :
    S.Drilled m (l.comp x) (l.comp a) :=
  fun _ => congrArg l (h _)

end Surface

namespace Packet.Frame

variable {S : Surface p} {ι : Type} [Fintype ι] [DecidableEq ι]
variable {V : Packet S ι} {s : V.Size} (F : Frame s) {i j : Cut} {f : ℤ}

variable {m : ℕ} {J : Type*} [CommRing J] {x y : AinfC p →+* J} {P Q : S.O →+* J}
    {a d : S.shore →+* J}

lemma expand (hf : f < height m) (hx : S.Germ f x P) (ha : S.Drilled m x a) (g) (t : J) :
    (F.read f (topCut m)).map P * (F.gauge g).map (ev a t) =
      (V.L (f - m)).map (ev (P.comp (S.change g)) (t - P (S.center (f - m)))) := by
  have hf' : f - m < 1 := by unfold height at hf; omega
  have h := F.read_shift start (f - m) m
  rw [sub_add_cancel, add_comm] at h
  change F.read f (topCut m) = _ at h
  rw [h]
  exact F.gauge_eval hf' _ _ _ (hx.shore _ _ (sub_add_cancel ..) _ _ ha) _

lemma joint (hf : f < height m) (hx : S.Germ f x P) (hy : S.Germ f y Q)
    (ha : S.Drilled m x a) (hd : S.Drilled m y d)
    {v b : J} (e : x (z p) ^ rad p m * v = y (z p) ^ rad p m)
    (hb : BoundedLog p v b)
    (g : Gp p) (hg : ∀ u, P (S.alg (g u)) = Q (S.alg u)) :
    (F.read f (topCut m)).map P * (F.gauge g).map (ev a 0) =
      (F.read f (topCut m)).map Q * (F.gauge 1).map (ev d b) := by
  rw [F.expand hf hx ha, F.expand hf hy hd, hx.center_shift hy hf e hb,
    show P.comp (S.change g) = Q.comp (S.change 1) from RingHom.ext hg]

end Packet.Frame
end OAI.NumberTheory.Langlands.BlochKato.TP.BKF
