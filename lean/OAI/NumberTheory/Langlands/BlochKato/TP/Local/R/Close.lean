module

public import OAI.NumberTheory.Langlands.BlochKato.TP.BKF.Test
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Global
public import OAI.NumberTheory.Langlands.BlochKato.TP.Local.R.Ratio

import Mathlib.RingTheory.WittVector.Complete
import OAI.NumberTheory.Langlands.ValuationFraction

/-!
# Reducing closeness to global root comparisons

It suffices to compare on tilt vectors whose sharp is an algebraic integer.
At each such vector it suffices to test divisibility of powers of the
error by a power of the source-leg equation, after applying a cleared mask.
-/

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local.R

open BKF TopologicalSpace

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

local notation "t" => Tilt.pFlat p
local notation "T" => WittVector.teichmuller p

private lemma propagate (I : Ideal A) {a b r : A} (h : ∀ n : ℕ, r*b^n ∈ I^n) (he : a-b ∈ I)
    (n : ℕ) : r*a^n ∈ I^n := by
  suffices ∀ k : ℕ, r*b^k*a^n ∈ I^(k+n) by simpa using this 0
  induction n with
  | zero => simpa
  | succ n ih =>
    intro k
    rw [show r*b^k*a^(n+1) = r*b^k*a^n*(a-b) + r*b^(k+1)*a^n by ring]
    apply Ideal.add_mem
    · rw [← add_assoc, pow_succ]
      exact Ideal.mul_mem_mul (ih k) he
    · rw [add_comm n, ← add_assoc]
      exact ih _

private lemma teich_mod (x : AinfC p →+* A) {I : Ideal A} {a b : TiltO p}
    (hp : (p:A) ∈ I) (d : ℕ) (hd : x (z p)^d ∈ I) (hab : dist a b ≤ ‖t^d‖) :
    x (T a) - x (T b) ∈ I := by
  obtain ⟨u,hu⟩ : t^d ∣ a-b :=
    unitBall.dvd_iff_norm_le.mpr (by rwa [← dist_eq_norm])
  have he : (p : AinfC p) ∣ T a - T b - (z p)^d * T u := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    rw [map_sub,map_sub,map_mul,map_pow]
    simp [z,hu]
  obtain ⟨v,hv⟩ := he
  rw [← map_sub,sub_eq_iff_eq_add.mp hv,map_add,map_mul,map_mul,map_pow,map_natCast]
  exact I.add_mem (I.mul_mem_right _ hp) (I.mul_mem_right _ hd)

variable (B : Test p A)

private lemma leg_in (i : ℕ) : B.x (ξ p i) ∈ Ideal.span {(p:A), B.Z} := by
  have hp : (p:A) ∈ Ideal.span {(p:A), B.Z} := Ideal.subset_span (by simp)
  have hz : B.x (T t) ∈ Ideal.span {(p:A), B.Z} :=
    show B.Z ∈ _ from Ideal.subset_span (by simp)
  have hn : 0 < p := Nat.Prime.pos Fact.out
  rw [ξ,z,phi_teich,wind_nat,map_pow,map_sub,map_pow,map_natCast]
  exact Ideal.sub_mem _ (Ideal.mem_of_dvd _ (dvd_pow_self _ (by positivity)) hz) hp

private lemma y_deep (hz : IsRegular B.Z) (hratio : ∃ h, B.RatioBound h) :
    ∃ d : ℕ, B.Z ∣ B.Y^(d+1) := by
  obtain ⟨h,⟨d,hd⟩,hr⟩ := hratio
  obtain ⟨s,hs⟩ : B.Z^(d+1) ∣ B.Z^d * B.Y^(d+1) :=
    (hr _).trans (mul_dvd_mul_right hd _)
  rw [pow_succ B.Z, mul_assoc] at hs
  exact ⟨d,s,(hz.pow d).left hs⟩

public lemma Root.back {a : TiltO p} (ha : Root a) (i : ℕ) : Root (wind p (-i) a) := by
  rw [Root, sharp_wind]
  exact ha.val i

public theorem close (i : ℕ) (hz : IsRegular B.Z) (hratio : ∃ h, B.RatioBound h)
    (h : ∀ (a b : TiltO p) (g : Gp p), Root a → b.val = g • a.val →
      ∃ (U : Clopens (Gp p)) (c : ℕ) (m : A), g ∈ U ∧ B.loc m = B.loc (B.Z^c) * B.mask U ∧
        ∀ n : ℕ, B.x (ξ p i)^n ∣ m * (B.y (phi p i (T a)) - B.x (phi p i (T b)))^n) :
    B.Close := by
  intro a b g hba
  obtain ⟨d,hd⟩ := y_deep B hz hratio
  obtain ⟨a',ha',hroot⟩ := Metric.dense_iff.mp root_dense a _ (norm_pos_iff.mpr
    (pow_ne_zero (d+1) (pf_ne (p := p))))
  let x := wind p (-i) a'
  have hx : Root x := Root.back hroot i
  have hx' : wind p i x = a' := by rw [show x = _ from rfl, ← wind_add,
    add_neg_cancel, wind_zero]
  let y : TiltO p := ⟨g • x.val,show ‖g • x.val‖ ≤ 1 by rw [Tilt.norm_smul_galois]; exact x.prop⟩
  obtain ⟨U,c,m,hg,hm,h⟩ := h x y g hx rfl
  have hy : (wind p i y).val = g • a'.val := by
    rw [← hx', wind_nat, wind_nat]
    exact (map_pow (Tilt.galois g) _ _).symm
  have ha : dist a a' ≤ ‖t^(d+1)‖ := (Metric.mem_ball'.mp ha').le
  have hb : dist b (wind p i y) ≤ ‖t^(d+1)‖ := by
    change dist b.val (wind p i y).val ≤ _
    rw [hba,hy,(isometry_smul _ g).dist_eq]
    exact ha
  simp only [phi_teich,hx'] at h
  let I := Ideal.span {(p:A), B.Z}
  have hp : (p:A) ∈ I := Ideal.subset_span (by simp)
  have hz : B.Z ∈ I := Ideal.subset_span (by simp)
  have hy' := teich_mod B.y hp (d+1) (I.mem_of_dvd hd hz) ha
  have hx'' := teich_mod B.x hp (d+1) (I.mem_of_dvd (dvd_pow_self _ (by simp)) hz) hb
  refine ⟨U,hg,c,fun n => ⟨m * (B.y (T a) - B.x (T b))^n,?_,?_⟩⟩
  · refine propagate I (a := B.y (T a) - B.x (T b)) (r := m) (fun k =>
      Ideal.mem_of_dvd _ (h k) (Ideal.pow_mem_pow (leg_in B i) _)) ?_ n
    rw [sub_sub_sub_comm]
    exact I.sub_mem hy' hx''
  · rw [map_mul,hm,map_mul,mul_comm _ (B.mask U),mul_assoc]

end OAI.NumberTheory.Langlands.BlochKato.TP.Local.R
