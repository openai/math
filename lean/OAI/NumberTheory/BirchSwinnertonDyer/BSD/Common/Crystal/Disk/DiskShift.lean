module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Disk
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal.Tangent

/-!
# Infinitesimal shifts on a crystalline disk

In the PD disk, x maps to an infinitesimal with x^p=0 in S.
Take f in R/p depending only on the reduction, so invariant under
x ↦ x+z with z in J. Use this first with z square-zero. Besides x the
disk has generators j₀=x^p and higher jᵢ (iterates of y ↦ y^p/p on j₀).
The square-zero shift fixes all jᵢ modulo p; f then lives on the
jᵢ-subring, by elementary differentiation.

Next consider x ↦ x+y with y^(p+1)=0, y^p in J. On j₀ this gives
translation by y^p (mod p), and on higher jᵢ the induced "divided
power translation". The invariants are now just constants.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal

variable {p : Nat.Primes} {A B : Test p}

namespace Disk

variable (U : Disk A)

abbrev constants := (U.d.π.comp U.a.r).range

abbrev J (n : ℕ) := U.d.π (U.j n)

def P := Subring.closure ((U.constants:Set _) ∪ Set.range U.J)

variable (i t : U.d.Hom B) (h : U.a.trans i = U.a.trans t)

include h in
private lemma fixed (c) (hc : c ∈ U.constants) : t.m c = i.m c := by
  obtain ⟨a,rfl⟩ := hc
  exact congrArg B.π (congr($(h.symm).r a))

private lemma pow_sq (x e : B.R) (sq : e*e=0) (n : ℕ) :
    (x+e)^n = x^n + n * (e*x^(n-1)) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ,ih,pow_succ x (n+1),pow_succ x n]
      push_cast
      linear_combination ((n+1:B.R)*x^n) * sq

private lemma step {e : B.R} (sq : e*e=0) {n}
    (d : t.m (U.J n) = i.m (U.J n) + B.π e) :
    t.m (U.J (n+1)) = i.m (U.J (n+1)) + B.π e * (i.m (U.J n))^(p.val-1) := by
  simp only [J, Test.m_π] at *
  rw [← map_add, ← sub_eq_zero, ← map_sub, Test.π_zero] at d
  obtain ⟨z,d⟩ := d
  rw [← map_pow, ← map_mul, ← map_add, ← sub_eq_zero, ← map_sub, Test.π_zero]
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le p.2.two_le
  obtain ⟨c,hc⟩ := exists_add_pow_prime_eq p.2 ((p:B.R)*z) (i.r (U.j n)+e)
  rw [← sub_eq_iff_eq_add.mp d,pow_sq _ e sq, ← map_pow t.r, ← map_pow i.r,
    U.pow,map_mul,map_mul,map_natCast,map_natCast,mul_pow] at hc
  have hz : (p:B.R)^p.val = (p:B.R)^2*(p:B.R)^r := by rw [← pow_add,← hr]
  rw [hz] at hc
  refine ⟨p^r * z^p.val + z*(i.r (U.j n)+e)*c, (Regular.isRegular p B.R).left ?_⟩
  change (p:B.R)*_ = _*_
  rw [mul_sub,hc]; ring

private lemma squares (e : B.R) (sq : e*e=0) : B.π e * B.π e = 0 := by rw [← map_mul,sq,map_zero]

include h in
/-- Shift x by square-zero e. -/
lemma horizontal (e : B.R) (sq : e*e=0) (inj : ∀ y, B.π e * i.m y = 0 → y = 0)
    (hx : t.r U.x = i.r U.x + e)
    {f} (hf : t.m f = i.m f) : f ∈ U.P := by
  let s : Shift U.d.T B.T := ⟨i.m,t.m,B.π e,squares _ sq,inj⟩
  have all (n) : t.m (U.J n) = i.m (U.J n) := by
    induction n with
    | zero =>
      rw [J,U.start,Test.m_π,Test.m_π,map_pow,map_pow i.r,hx,pow_sq _ e sq]
      simp
    | succ n ih =>
      rw [U.step i t (e:=0) (by simp) (by simpa),map_zero,zero_mul,add_zero]
  refine Shift.horizontal (s:=s) (x:=U.d.π U.x) p U.d.π_p U.P ?_ ?_ ?_ ?_ hf
  · change U.P ≤ t.m.eqLocus i.m
    exact Subring.closure_le.mpr (by
      rintro _ (m|⟨n,rfl⟩)
      · exact U.fixed i t h _ m
      · exact all n)
  · simp [s,Shift.Der,hx]
  · rw [← map_pow, ← U.start]
    exact Subring.subset_closure (.inr ⟨0,rfl⟩)
  · obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective f
    rw [← Subring.mem_comap]
    refine U.gen _ (fun r => ?_) (fun n => ?_) ?_ g <;> rw [Subring.mem_comap]
    · apply Subring.subset_closure; left; exact Subring.subset_closure (.inl ⟨r,rfl⟩)
    · apply Subring.subset_closure; left; exact Subring.subset_closure (.inr ⟨n,rfl⟩)
    · exact Subring.subset_closure (.inr rfl)

include h in
/-- Shift x by y; work on the j-subring. -/
lemma vertical (y : B.R) (sq : y^p.val * y^p.val = 0)
    (inj : ∀ c, B.π (y^p.val) * i.m c = 0 → c = 0)
    (hx : t.r U.x = i.r U.x + y)
    {f} (mf : f ∈ U.P) (hf : t.m f = i.m f) : f ∈ U.constants := by
  let s : Shift U.d.T B.T := ⟨i.m,t.m,B.π (y^p.val),squares _ sq,inj⟩
  let w : ℕ → U.d.T := Nat.rec 1 fun n z => z * U.J n ^ (p.val-1)
  refine Shift.vertical (s:=s) p U.d.π_p U.J w U.constants (U.fixed i t h)
    (by intro n; rw [J,← map_pow,U.pow]; simp) rfl (fun _ => rfl) ?_ mf hf
  intro n
  change t.m _ = i.m _ + B.π (y^p.val) * i.m (w n)
  induction n with
  | zero =>
    obtain ⟨_,e⟩ := exists_add_pow_prime_eq p.2 (i.r U.x) y
    rw [show w 0=1 from rfl,map_one,mul_one,J,U.start,Test.m_π,Test.m_π,
      map_pow,map_pow i.r,hx,e]
    simp
  | succ n ih =>
    obtain ⟨v,hv⟩ := Ideal.Quotient.mk_surjective (i.m (w n))
    rw [← hv,← map_mul] at ih
    rw [U.step i t (by rw [mul_mul_mul_comm,sq,zero_mul]) ih,
      map_mul,hv,show w (n+1)=w n * _ from rfl,map_mul,map_pow i.m,mul_assoc]

lemma tiny {f} (mf : f ∈ U.P) :
    ∃ a c, ∀ {B} (t : U.d.Hom B),
      t.r U.x ^ p.val * t.r U.x ^ p.val = 0 →
      t.m f = B.π (t.r (U.a.r a) + t.r (U.a.r c)* (t.r U.x)^p.val) := by
  unfold P at mf
  induction mf using Subring.closure_induction with
  | zero => exact ⟨0,0,by simp⟩
  | one => exact ⟨1,0,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨a,c,h⟩ := h
    obtain ⟨b,d,k⟩ := k
    exact ⟨a+b,c+d,fun t e => by rw [map_add,h t e,k t e]; simp only [map_add,map_mul]; ring⟩
  | neg _ _ h =>
    obtain ⟨a,c,h⟩ := h
    exact ⟨-a,-c, fun t e => by simp [h t e]; exact add_comm ..⟩
  | mul _ _ _ _ h k =>
    obtain ⟨a,c,h⟩ := h
    obtain ⟨b,d,k⟩ := k
    refine ⟨a*b,a*d+c*b,fun {B} t e => ?_⟩
    rw [map_mul,h t e,k t e,← map_mul]
    congr 1
    simp only [map_add,map_mul]
    linear_combination (t.r (U.a.r c) * t.r (U.a.r d)) * e
  | mem _ h =>
    rcases h with ⟨a,rfl⟩|⟨n,rfl⟩
    · exact ⟨a,0,by simp⟩
    cases n with
    | zero => exact ⟨0,1,fun t e => by rw [J,U.start,Test.m_π]; simp⟩
    | succ n =>
      refine ⟨0,0,fun {B} t e => ?_⟩
      have z : t.r (U.j (n+1)) = 0 := by
        induction n with
        | zero =>
          apply (Regular.isRegular p B.R).left
          change (p:B.R)*_ = _*_
          rw [mul_zero, ← map_natCast t.r, ← map_mul, ← U.pow, U.start,map_pow,map_pow]
          exact pow_eq_zero_of_le p.2.two_le (by rw [sq,e])
        | succ n ih =>
          apply (Regular.isRegular p B.R).left
          change (p:B.R)*_ = _*_
          rw [mul_zero, ← map_natCast t.r, ← map_mul, ← U.pow,map_pow,ih,zero_pow p.2.ne_zero]
      rw [J,Test.m_π,z]
      simp

end Disk
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Crystal
