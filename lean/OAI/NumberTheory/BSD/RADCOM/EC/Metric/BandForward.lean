module
public import OAI.NumberTheory.BSD.RADCOM.EC.Metric.Theta
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Forward conditioning in the recursive list

Each doubling level costs a bounded power of the allowance `M`.
This is because the short prefactor costs a bounded power and the
remaining step is isometric for pointwise norm via duplication.
We include setup of the allowances here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Curve.Lattes

variable {E : Curve} {r : RP} {v : Abs r} {M : ℝ} {h : ℕ} {P : E.Point KB}

/-- Level h grid. -/
abbrev net (E : Curve) (h : ℕ) := E.grid (2^(h+2))

/-- Allowance M works at level h. -/
structure Ready (E : Curve) (v : Abs r) (M : ℝ) (h : ℕ) : Prop where
  geo : E.geoSlack r ≤ M
  arch : archLoss r 24 ≤ M
  two : (v.abs 2)⁻¹ ≤ M
  low : ∀ P ∈ net E h, (E.greenV v P)⁻¹ ≤ M

namespace Ready
variable (t : Ready E v M h)
include t

lemma one : 1 ≤ M := (E.one_le_geoSlack r).trans t.geo
lemma pos : 0 < M := one_pos.trans_le t.one
lemma arch' : archLoss r 2 ≤ M := (archLoss_mono _ (by norm_num)).trans t.arch
lemma g (P) : E.greenV v P ≤ M := (E.greenV_le v P).trans t.geo

lemma lower {j} (hj : j ≤ h) : Ready E v M j :=
  ⟨t.geo, t.arch, t.two, fun P hp =>
    t.low P (E.grid_mono (pow_dvd_pow _ (by omega)) hp)⟩

end Ready

lemma ready_budget (E : Curve) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ h {r} (v : Abs r), Ready E v (E.clip r (C * 2^h)) h := by
  let G := max (2 : ℝ) E.geo.Cgeo
  have hg : 1 ≤ G := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left ..)
  let C := 24 * G
  have hc : 24 ≤ C := le_mul_of_one_le_right (by norm_num) hg
  refine ⟨C, (by norm_num : (1:ℝ) ≤ 24).trans hc, ?_⟩
  intro h r v
  by_cases good : ∃ p, r = some p ∧ E.Good p
  · obtain ⟨p,rfl,hp⟩ := good
    rw [E.clip_good hp]
    refine ⟨(E.geoSlack_good hp).le, by simp, ?_, ?_⟩
    · have := (v.nat_unit 2).mpr (Nat.not_dvd_of_pos_of_lt (by decide)
        ((by decide : 2 < 5).trans_le hp.1))
      rw [Nat.cast_ofNat] at this
      simp [this]
    · intro P hP
      by_cases hn : P = 0
      · simp [hn]
      rw [E.greenV_of_ne _ hn, E.deltaV_dyadic_good hp v (E.grid_le_dyadic _ hP) hn, inv_one]
  have hc' : C ≤ C*2^h :=
    le_mul_of_one_le_right (by dsimp [C,G]; positivity) (one_le_pow₀ (by norm_num))
  have em : E.clip r (C*2^h) = C*2^h := by
    cases r
    · rfl
    · exact E.clip_bad (fun e => good ⟨_,rfl,e⟩) _
  rw [em]

  have hc'' := hc.trans hc'
  constructor
  · have hGC : G ≤ C := le_mul_of_one_le_left (zero_le_one.trans hg) (by norm_num)
    exact (E.geoSlack_max r).trans (hGC.trans hc')
  · exact (archLoss_le _ (by norm_num)).trans hc''
  · refine le_trans (b := 2) ?_ ((by norm_num : (2:ℝ) ≤ 24).trans hc'')
    cases r with
    | none =>
      have := v.nat_none 2
      rw [Nat.cast_ofNat, Nat.cast_ofNat] at this
      rw [this]
      norm_num
    | some p =>
      have := kCost_le (some p) 2
      rwa [v.kCost_eq, Nat.cast_ofNat, Nat.cast_ofNat] at this
  · intro P hP
    by_cases hn : P = 0
    · rw [hn, greenV_zero, inv_one]
      exact (by norm_num : (1:ℝ) ≤ 24).trans hc''
    rw [inv_le_iff_one_le_mul₀ (E.greenV_pos ..)]
    have := E.deltaV_grid v (by positivity) hP hn
    rw [← E.greenV_of_ne _ hn, Nat.cast_pow, Nat.cast_ofNat] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (E.greenV_pos ..).le)
    rw [pow_add, mul_assoc, mul_comm C]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul (by norm_num) (E.geoSlack_max _) (zero_le_one.trans (E.one_le_geoSlack _))
      (by norm_num)

namespace Ready
variable (t : Ready E v M h)

/-- Weighted homogeneous estimate, cost at most M^k. -/
def Bound (_ : Ready E v M h) (P : E.Point KB) (d : ℕ) (x : KB) (k : ℕ) : Prop :=
  E.greenV v P ^ d * v.abs x ≤ M^k

section
variable {x y : KB} {a b d l : ℕ}

lemma const (hx : v.abs x ≤ M) : t.Bound P 0 x 1 := by
  simpa [Bound]

lemma num (P) {n : ℕ} (hn : n ≤ 24) : t.Bound P 0 (n : KB) 1 :=
  t.const ((v.nat_le n).trans ((archLoss_mono _ (by exact_mod_cast hn)).trans t.arch))

variable {t}

lemma Bound.mono (hx : t.Bound P d x a) (h : a ≤ b) : t.Bound P d x b :=
  le_trans hx (pow_le_pow_right₀ t.one h)

lemma Bound.as (hx : t.Bound P d x a) (e : d = l) (h : a ≤ b) :
    t.Bound P l x b :=
  e ▸ hx.mono h

lemma Bound.mul (hx : t.Bound P d x a) (hy : t.Bound P l y b) :
    t.Bound P (d+l) (x*y) (a+b) := by
  have := E.greenV_pos v P
  rw [Bound, pow_add, map_mul, mul_mul_mul_comm, pow_add]
  exact mul_le_mul hx hy (by positivity) (pow_nonneg t.pos.le _)

lemma Bound.pow (hx : t.Bound P d x a) (n : ℕ) :
    t.Bound P (d*n) (x^n) (a*n) := by
  have := E.greenV_pos v P
  rw [Bound, pow_mul, map_pow, ← mul_pow, pow_mul]
  exact pow_le_pow_left₀ (by positivity) hx n

lemma Bound.neg (hx : t.Bound P d x a) : t.Bound P d (-x) a := by
  rw [Bound, AbsoluteValue.map_neg]
  exact hx

lemma Bound.add (hx : t.Bound P d x a) (hy : t.Bound P d y a) :
    t.Bound P d (x+y) (a+1) := by
  have hg := pow_nonneg (E.greenV_pos v P).le d
  refine (mul_le_mul_of_nonneg_left (v.add_le x y) hg).trans ?_
  rw [mul_left_comm, mul_max_of_nonneg _ _ hg, pow_succ']
  exact mul_le_mul t.arch' (max_le hx hy)
    (le_trans (mul_nonneg hg (v.abs.nonneg _)) (le_max_left ..)) t.pos.le

lemma Bound.sub (hx : t.Bound P d x a) (hy : t.Bound P d y a) :
    t.Bound P d (x-y) (a+1) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

end

variable (P : E.Point KB)

lemma x : t.Bound P 2 P.toProj.x 1 := by
  rw [Bound, pow_one]
  exact (mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _)).trans
    ((E.greenV_xz v P).1.trans t.geo)

lemma u : t.Bound P 2 (P.toProj.z ^ 2) 1 := by
  rw [Bound, map_pow, pow_one]
  exact (mul_le_mul_of_nonneg_left (le_max_right ..) (sq_nonneg _)).trans
    ((E.greenV_xz v P).1.trans t.geo)

lemma z : t.Bound P 1 P.toProj.z 1 := by
  induction P using E.cases (F := KB)
  · simpa [Bound] using t.pos.le
  · simpa [Bound] using t.g _

lemma y : t.Bound P 3 P.toProj.y 5 :=
  (E.greenV_y v P).trans (pow_le_pow_left₀ (zero_le_one.trans (E.one_le_geoSlack _)) t.geo _)

lemma quad_bd :
    t.Bound P 4 (quad E P.toProj.x (P.toProj.z ^ 2)) 7 := by
  obtain ⟨ha,hb⟩ := E.geoSlack_coeff v
  have ca := t.const (P := P) (ha.trans t.geo)
  have cb := t.const (P := P) (hb.trans t.geo)
  have c3 := t.num P (show 3 ≤ 24 by decide)
  have c9 := t.num P (show 9 ≤ 24 by decide)
  have c4 := t.num P (show 4 ≤ 24 by decide)
  rw [Nat.cast_ofNat] at c3 c9 c4
  have h1 := (c3.mul ca).mul ((t.x P).pow 2)
  have h2 := ((c9.mul cb).mul (t.x P)).mul (t.u P)
  have h3 := (ca.pow 2).mul ((t.u P).pow 2)
  exact c4.mul ((h1.add h2).sub (h3.mono (by decide)))

lemma pre_bd (d : ℕ) {i : ℕ} (hi : i < 4) :
    t.Bound P (2 * weight d i) (pre E d i P.toProj.x (P.toProj.z ^ 2)) 16 := by
  unfold weight pre
  split
  · exact (((t.x P).pow i).mul ((t.u P).pow (d%4-i))).as (by omega) (by omega)
  · exact ((((t.x P).pow (i-1)).mul ((t.u P).pow (d%4+3-i))).mul
      (t.quad_bd P)).as (by omega) (by omega)

lemma from_dup {d k : ℕ} {c : KB} (hc : t.Bound ((2:ℕ) • P) (2*d) c k) :
    t.Bound P (8*d) (E.dupScalar P ^ d * c) k := by
  rw [Bound, pow_mul, map_mul, map_pow, ← mul_assoc, ← mul_pow, mul_comm (_ ^ 8),
    ← E.greenV_dupScalar, ← pow_mul]
  exact hc

end Ready

lemma step_level {d l : ℕ} (hd : d < 4^(l+1)) (i : ℕ) : step d i < 4^l := by
  rw [pow_succ] at hd
  unfold step
  omega

namespace Ready
variable (t : Ready E v M h) (P : E.Point KB)

lemma row_bd {d j l : ℕ} (hd : d < 4^l) (hj : j ≤ d) :
    t.Bound P (2*d) (row E d j P.toProj.x (P.toProj.z ^ 2)) (16*l) := by
  induction d using Nat.strong_induction_on generalizing P j l with
  | h d ih =>
    by_cases hz : d = 0
    · simp [hz, Bound]
      exact one_le_pow₀ t.one
    cases l with
    | zero => simp at hd; contradiction
    | succ l =>
      have hi := Nat.mod_lt j (by decide : 0 < 4)
      rw [row_rec E hz, num_toProj, den_toProj, row_scale E (block_le_step hj)]
      have hh := t.from_dup P (ih _ (step_lt hz) _ (step_level hd (j%4)) (block_le_step hj))
      have := weight_add hi ((Nat.mod_le ..).trans hj)
      exact ((t.pre_bd P d hi).mul hh).as (by omega) (by omega)

lemma half_bd {n j} (hn : n < 4^h) (hj : j ≤ n/2) :
    t.Bound P n (half E n j P.toProj.x P.toProj.z) (16*h+1) := by
  have hd : n/2 < 4^h := by omega
  exact (((t.z P).pow (n%2)).mul (t.row_bd P hd hj)).as (by omega) (by omega)

lemma form_bd {n j} (hn : n < 4^h) (hj : j < n) :
    t.Bound P n (form E n j P.toProj.x P.toProj.y P.toProj.z) (16*h+6) := by
  unfold form
  split
  · exact (t.half_bd P hn ‹_›).mono (by omega)
  · have hn' : n-3 < 4^h := by omega
    have hj' : j-(n/2+1) ≤ (n-3)/2 := by omega
    exact ((t.y P).mul (t.half_bd P hn' hj')).as (by omega) (by omega)

open AG
include t

lemma band_le {n} (hn : n < 4^h) (j : Fin n) (x) :
    (n • E.theta KB).size v (E.band KB n j) x ≤ M^(16*h+6) := by
  obtain ⟨P,rfl⟩ := (E.project KB).surjective x
  rw [project_apply, size_nsmul_theta, band_apply, mul_comm]
  exact t.form_bd P hn j.isLt

lemma count {n : ℕ} (hn : n < 4^h) : archLoss r n ≤ M^h := by
  have hm : archLoss r 4 ≤ M := (archLoss_mono _ (by norm_num)).trans t.arch
  refine le_trans ?_ (pow_le_pow_left₀ (archLoss_nonneg _ (by norm_num)) hm h)
  rw [← archLoss_pow]
  exact archLoss_mono _ (by exact_mod_cast hn.le)

lemma forward {n} (hn : n < 4^h) {c : Fin n → KB} {B : ℝ}
    (hB : 0 ≤ B) (hc : ∀ j, v.abs (c j) ≤ B) (x) :
    (n • E.theta KB).size v (E.bandSec KB n c) x ≤ M^(17*h+6) * B := by
  have nh := mul_nonneg (pow_nonneg t.pos.le (16*h+6)) hB
  rw [bandSec_eq_sum]
  refine (Line.size_sum_le _ nh ?_).trans ?_
  · intro i _
    rw [Line.size_smul, mul_comm]
    exact mul_le_mul (t.band_le hn i x) (hc i) (v.abs.nonneg _) (pow_nonneg t.pos.le _)
  · rw [Finset.card_univ, Fintype.card_fin, show 17*h+6 = h+(16*h+6) by omega,
      pow_add _ h, mul_assoc]
    exact mul_le_mul_of_nonneg_right (t.count hn) nh

end Ready
end OAI.NumberTheory.BSD.RADCOM.Curve.Lattes
