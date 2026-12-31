module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Toric.SitePrimitive
import OAI.NumberTheory.Langlands.LogProductFormula

/-! Finite sites and their affine coordinates. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Comp
open _root_.NumberField ArithmeticIntersections.Toric
variable {F : LField}

@[ext]
structure Station where
  s : Site
  finite : s ≠ .infinity

namespace Station

abbrev Over (P : Station) := P.s.Over
abbrev height (P : Station) := P.s.height

def zero : Station := ⟨.origin,by simp⟩
def unit (q : ℚ) (hq : 0 < q) (ζ : DyadRoot) : Station := ⟨.unit ⟨q,hq⟩ ζ,by simp⟩
def root (ζ : DyadRoot) : Station := unit 1 one_pos ζ

def rad : Station → ℚ
  | ⟨.unit r _,_⟩ => r
  | _ => 0

def x (P : Station) (F : LField) : F :=
  (P.rad : F) * DyadRoot.eval' F P.s.phase

lemma rad_nonneg (P) : 0 ≤ rad P := by
  rcases P with ⟨(_|_|⟨r,z⟩),_⟩
  · exact le_rfl
  · exact le_rfl
  · exact r.2.le

lemma x_den (P : Station) (F) : P.x F * P.s.den' F = (P.s.num' F : F) := by
  rcases P with ⟨s,h⟩
  cases s with
  | origin => simp [x,rad,Site.num']
  | infinity => contradiction
  | unit r z =>
    simp [x,rad,Site.phase,Site.num',Site.den']
    have e := congrArg (fun y : ℚ => (y : F)) (Rat.mul_den_eq_num r.val)
    push_cast at e
    rw [mul_right_comm,e]

variable (v : FinPlace F)

lemma dist_sub (P Q : Station) :
    Site.dist v P.s Q.s ≤ v.toPlace.abv (P.x F - Q.x F) := by
  unfold Site.dist Site.det'
  push_cast
  change v.toPlace.abv
    ((P.s.num' F : F) * Q.s.den' F - (Q.s.num' F : F) * P.s.den' F) ≤ _
  erw [← P.x_den F, ← Q.x_den F, mul_right_comm (Q.x F), ← sub_mul, ← sub_mul, map_mul,map_mul]
  exact (mul_le_of_le_one_right (mul_nonneg (AbsoluteValue.nonneg ..) (AbsoluteValue.nonneg ..))
    (v.abv_int_le_one _)).trans (mul_le_of_le_one_right (AbsoluteValue.nonneg ..)
    (v.abv_int_le_one _))

lemma dist_infinity (P : Station) :
    Site.dist v P.s .infinity * v.toPlace.abv (P.x F) ≤ 1 := by
  have e : P.s.det' F .infinity = -P.s.den' F := by simp [Site.det',Site.num',Site.den']
  rw [Site.dist,e]
  push_cast
  erw [AbsoluteValue.map_neg,mul_comm,← map_mul,P.x_den F]
  exact v.abv_int_le_one _


def perturb (P : Station) (d : ℚ) (hd : 0 < d) :=
  unit (P.rad + d) (add_pos_of_nonneg_of_pos P.rad_nonneg hd) P.s.phase

lemma perturb_rad (P : Station) (d hd) : (P.perturb d hd).rad = P.rad + d := rfl

lemma over_perturb {P : Station} (hp : P.Over F) (d hd) : (P.perturb d hd).Over F :=
  Site.over_unit.mpr hp.phase

lemma abv_sub_perturb {P : Station} (hp : P.Over F) (w : Place F) (d hd) :
    w.abv ((P.perturb d hd).x F - P.x F) = w.abv d := by
  rw [x,x,perturb_rad,Rat.cast_add]
  change w.abv ((_ + (d:F)) * DyadRoot.eval' F P.s.phase - _) = _
  rw [← sub_mul,add_sub_cancel_left,map_mul,hp.phase.abv_eval',mul_one]

lemma perturb_height_le (P : Station) (d : ℚ) (hd) {M : ℝ} (h : (d : ℝ) ≤ M) :
    (P.perturb d hd).height ≤
      Real.log ((1 + P.rad + M) * P.rad.den * d.den) := by
  let r := P.rad + d
  have h0 : (0:ℝ) ≤ P.rad := by exact_mod_cast P.rad_nonneg
  have hM : 0 ≤ M := (by positivity : (0:ℝ) ≤ d).trans h
  have h1 : (r.den : ℝ) ≤ (P.rad.den : ℝ) * d.den := by
    exact_mod_cast (Nat.le_of_dvd (by positivity) (Rat.add_den_dvd P.rad d))
  change Real.log (max (r.num : ℝ) r.den) ≤ _
  rw [mul_assoc]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · have eq := congrArg (fun x : ℚ => (x:ℝ)) (Rat.mul_den_eq_num r)
    push_cast at eq
    rw [← eq]
    refine mul_le_mul ?_ h1 (by positivity) (by positivity)
    rw [show r = P.rad + d from rfl, Rat.cast_add]
    linarith
  · exact h1.trans (le_mul_of_one_le_left (by positivity) (by linarith))

end Station

/-!
Auxiliary rational scale: for a finite set of bad rational primes,
small at p, large at q and controlled at infinity.
-/

private lemma near_power (p : Nat.Primes) {x : ℝ} (hx : 1 ≤ x) :
    ∃ k : ℕ, x ≤ (p.val : ℝ)^k ∧ (p.val : ℝ)^k < p.val * x := by
  have h : (1:ℝ) < p.val := by exact_mod_cast p.2.one_lt
  rcases hx.eq_or_lt with h1|h1
  · rw [← h1]
    exact ⟨0,by simpa using h⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x h
  induction n with
  | zero => simp at hn; exact (not_lt_of_ge hx hn).elim
  | succ n ih =>
    rcases lt_trichotomy x ((p.val : ℝ)^n) with k|k|k
    · exact ih k
    · exact ⟨n,k.le,k.symm.trans_lt (lt_mul_of_one_lt_left (by linarith) h)⟩
    · exact ⟨n+1,hn.le,by rw [pow_succ']; exact by gcongr⟩


lemma fin_abv_nat (v : FinPlace F) (n : ℕ) : v.toPlace.abv n ≤ 1 := by
  simpa using v.abv_int_le_one n

private lemma bad_den (F : LField) (S : Finset Nat.Primes) {M : ℝ} (hm : 0 < M) :
    ∃ D : ℕ, 0 < D ∧
      (∀ v : FinPlace F, v.p ∈ S → v.toPlace.abv D ≤ M⁻¹) ∧
      (∀ v : FinPlace F, v.p ∉ S → v.toPlace.abv D = 1) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨1,by simp⟩
  | insert p S _ ih =>
    obtain ⟨d,h0,h1,h2⟩ := ih
    have hp : (1:ℝ) < p.val := by exact_mod_cast p.2.one_lt
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M hp
    refine ⟨d * p.val^n, mul_pos h0 (pow_pos p.2.pos _),?_,?_⟩
    · intro v h
      rw [Nat.cast_mul,map_mul]
      rcases Finset.mem_insert.mp h with rfl|hv
      · refine (mul_le_of_le_one_left (AbsoluteValue.nonneg ..) (fin_abv_nat ..)).trans ?_
        rw [Nat.cast_pow,map_pow,v.abv_p,inv_pow]
        exact inv_anti₀ hm hn.le
      · exact (mul_le_of_le_one_right (AbsoluteValue.nonneg ..) (fin_abv_nat ..)).trans (h1 v hv)
    · intro v h
      have h' := not_or.mp (mt Finset.mem_insert.mpr h)
      simp [h2 v h'.2,v.abv_other_prime (Ne.symm h'.1)]


lemma rational_scale (F : LField) {p q : Nat.Primes} (hne : p ≠ q)
    {S : Finset Nat.Primes} (hp : p ∉ S) {M : ℝ} (hm : 1 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H → ∃ d : ℚ,
      M ≤ (d:ℝ) ∧ (d:ℝ) < p.val * M ∧ (d.den : ℝ) ≤ C*H ∧
      (∀ v : FinPlace F, v.p = p → v.toPlace.abv d ≤ H⁻¹) ∧
      (∀ v : FinPlace F, v.p = q → M*H ≤ v.toPlace.abv d) ∧
      (∀ v : FinPlace F, v.p ∈ S → M ≤ v.toPlace.abv d) := by
  have hm0 : 0 < M := lt_of_lt_of_le zero_lt_one hm
  have q0 := q.2.pos
  obtain ⟨D,D0,d1,d2⟩ := bad_den F S hm0
  refine ⟨D*q.val*M,by positivity,?_⟩
  intro H hH
  have H0 : 0 < H := by linarith
  obtain ⟨n,n1,n2⟩ := near_power q (one_le_mul_of_one_le_of_one_le hm hH)
  let B := D * q.val^n
  have b0 : 0 < B := by dsimp [B]; positivity
  have be : (B:ℝ) = (D:ℝ)*q.val^n := by simp [B]
  obtain ⟨k,k1,k2⟩ := near_power p (one_le_mul_of_one_le_of_one_le hm
    (by exact_mod_cast b0 : (1:ℝ) ≤ B))
  let d : ℚ := (p.val:ℚ)^k / B
  have ev (v : FinPlace F) :
      v.toPlace.abv d = (v.toPlace.abv p.val)^k /
        (v.toPlace.abv D * (v.toPlace.abv q.val)^n) := by simp [d,B]
  have away (v : FinPlace F) (hv : p ≠ v.p) {t : ℝ} (ht : 0 < t)
      (h : v.toPlace.abv D * (v.toPlace.abv q.val)^n ≤ t⁻¹) : t ≤ v.toPlace.abv d := by
    rw [ev,v.abv_other_prime hv,one_pow,one_div]
    refine (le_inv_comm₀ ht ?_).mpr h
    exact mul_pos ((AbsoluteValue.pos_iff _).mpr (by exact_mod_cast D0.ne'))
      (pow_pos ((AbsoluteValue.pos_iff _).mpr (by exact_mod_cast q0.ne')) _)
  have de : (d:ℝ) = (p.val:ℝ)^k / B := by simp [d]
  refine ⟨d,by rw [de]; exact (le_div_iff₀ (by positivity)).mpr k1,?_,?_,?_,?_,?_⟩
  · rw [de,div_lt_iff₀ (by positivity),mul_assoc]
    exact k2
  · have z := Rat.den_dvd ((p.val:ℤ)^k) (B:ℤ)
    have hd : (d.den : ℤ) ∣ B := by simpa [Rat.divInt_eq_div,d] using z
    have bd : d.den ≤ B := Nat.le_of_dvd b0 (by exact_mod_cast hd)
    refine le_trans (by exact_mod_cast bd : (d.den:ℝ) ≤ B) ?_
    rw [be]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left n2.le (Nat.cast_nonneg (α:=ℝ) D)
  · rintro v rfl
    rw [ev,d2 v hp,v.abv_other_prime hne.symm,v.abv_p,inv_pow,one_pow,mul_one,div_one]
    refine inv_anti₀ H0 (le_trans ?_ k1)
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hm)
    rw [be]
    exact ((le_mul_of_one_le_left H0.le hm).trans n1).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast D0))
  · rintro v rfl
    apply away v hne (by positivity)
    rw [v.abv_p,inv_pow]
    exact (mul_le_of_le_one_left (by positivity) (fin_abv_nat ..)).trans
      (inv_anti₀ (by positivity) n1)
  · intro v hv
    apply away v (fun eq => hp (eq ▸ hv)) hm0
    exact (mul_le_of_le_one_right (AbsoluteValue.nonneg ..)
      (pow_le_one₀ (AbsoluteValue.nonneg ..) (fin_abv_nat ..))).trans (d1 v hv)

end OAI.NumberTheory.Langlands.FundamentalCurve.Comp
