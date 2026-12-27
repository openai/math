module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Dieudonne
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Test logarithm on p-power torsion

The evaluation is the logarithm of any lift, modulo integral elements;
it makes sense purely algebraically on all tests.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter

namespace BSD.Common.Crystal

variable {p : Nat.Primes} {A B : Test p}

namespace Test

abbrev MP (A : Test p) := primary p (Additive A.Sˣ)
abbrev mc (x : MP A) : A.S := x.val.toMul

lemma power_dvd {x y : A.R} (h : A.red x = A.red y) (n : ℕ) :
    (p:A.R)^n ∣ x^(p.val^n) - y^(p.val^n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ p.val,pow_mul,pow_mul, ← sub_add_cancel (x ^ (p.val^n)) (y ^ (p.val^n))]
    apply p.2.dvd_add_pow_sub_pow_of_dvd
    · cases n with
      | zero =>
        rw [pow_zero,pow_one,pow_one,pow_one]
        obtain ⟨_,_,e⟩ := A.dp (x := x-y) (by rw [map_sub,h,sub_self])
        exact ⟨_,e⟩
      | succ n =>
        refine dvd_trans ?_ (pow_dvd_pow_of_dvd ih p.val)
        rw [← pow_mul]; apply pow_dvd_pow
        have := Nat.mul_le_mul_left (n+1) p.2.two_le; omega
    · rw [pow_succ']; exact mul_dvd_mul_left _ ih

private def inc (u : A.R) (n : ℕ) := u^(p.val^n)-1

private lemma high {x : MP A} {u} (hx : A.red u = mc x) :
    ∀ᶠ n : ℕ in atTop, (p:A.R)^(n/2+1) ∣ inc u n := by
  obtain ⟨m,h⟩ := x.property
  have e : A.red (u^(p.val^m)) = A.red 1 := by
    rw [map_pow,hx,map_one]
    exact congrArg (fun z => z.toMul.val) h
  filter_upwards [eventually_ge_atTop (2*m+2)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ n by omega)
  have := power_dvd e k
  rw [one_pow, ← pow_mul, ← pow_add] at this
  exact dvd_trans (pow_dvd_pow _ (by omega)) this

private lemma taylor (x : A.R) (n : ℕ) :
    (x-1)^2 ∣ x^n-1 - n*(x-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    rw [pow_succ x n,Nat.cast_succ]
    exact ⟨z*x+n, by rw [sub_eq_iff_eq_add.mp (sub_eq_iff_eq_add.mp h)]; ring⟩

private lemma ex (x : MP A) :
    ∃ v, ∀ u : A.R, A.red u = mc x → ∀ᶠ n in atTop, Val.cls p n (inc u n) = v := by
  obtain ⟨u,h⟩ := A.surj (mc x)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (high h)
  have e (n) (hn : k ≤ n) : Val.cls p n (inc u n) = Val.cls p k (inc u k) := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [← ih, ← Val.cls_step p n 1,pow_one,Val.cls_eq,inc,pow_succ p.val,pow_mul]
      refine dvd_trans ?_ (taylor (u^_) p.val)
      refine dvd_trans ?_ (pow_dvd_pow_of_dvd (hk _ hn) 2)
      rw [← pow_mul]; apply pow_dvd_pow; omega
  refine ⟨Val.cls p k (inc u k),fun w hw => eventually_atTop.mpr ⟨k,fun n hn => ?_⟩⟩
  rw [← e n hn, Val.cls_eq,inc,inc,sub_sub_sub_cancel_right]
  exact power_dvd (hw.trans h.symm) n

private def l (x : MP A) := (ex x).choose
private lemma spec {x : MP A} {u} (h : A.red u = mc x) :
    ∀ᶠ n in atTop, Val.cls p n (inc u n) = l x := (ex x).choose_spec _ h

def log (A : Test p) : MP A →+ Val p A.R where
  toFun := l
  map_zero' := by
    obtain ⟨n,h⟩ := (spec (x:=0) (map_one A.red)).exists
    simp [← h,inc]
  map_add' x y := by
    obtain ⟨u,hu⟩ := A.surj (mc x)
    obtain ⟨v,hv⟩ := A.surj (mc y)
    have h : A.red (u*v)=mc (x+y) := by rw [map_mul,hu,hv]; rfl
    obtain ⟨n,eu,ev,e,du,dv⟩ := ((spec hu).and ((spec hv).and ((spec h).and
      ((high hu).and (high hv))))).exists
    rw [← e, ← eu, ← ev, ← map_add,Val.cls_eq,
      show inc (u*v) n - _ = inc u n * inc v n by unfold inc; rw [mul_pow]; ring]
    refine dvd_trans ?_ (mul_dvd_mul du dv)
    rw [← pow_add]; apply pow_dvd_pow; omega

lemma log_spec {x : MP A} {u} (h : A.red u = mc x) :
    ∀ᶠ n in atTop, Val.cls p n (u^(p.val^n)-1) = A.log x :=
  spec h

lemma log_map (i : A.Hom B) {x : MP A} {y : MP B} (h : i.s (mc x) = mc y) :
    B.log y = Val.map p i.r (A.log x) := by
  obtain ⟨u,hu⟩ := A.surj (mc x)
  have e : B.red (i.r u)=mc y := (i.comm u).trans (by rw [hu,h])
  obtain ⟨n,hx,hy⟩ := ((log_spec hu).and (log_spec e)).exists
  rw [← hx, ← hy,Val.map_cls,map_sub i.r,map_pow i.r,map_one i.r]

end Test
end BSD.Common.Crystal

end OAI.NumberTheory.BirchSwinnertonDyer
