module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.MotionEuler

/-! # A truncated path PBW argument -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Adams

open scoped TensorProduct

variable {Z : Type} [TopologicalSpace Z] {a : Z} {d : ℕ}
local notation "R" => P ℚ d a a
variable {x y z : P ℚ d a a}

section Slope
open Polynomial
variable {M : Type} [AddCommGroup M] [Module ℚ M]
  {t : P ℚ d a a →ₗ[ℚ] M} {b : P ℚ d a a →ₗ[ℚ] P ℚ d a a →ₗ[ℚ] M}

lemma power_cls (g : Arc a a) (m : ℕ) :
    ∃ q, cls ℚ d q = cls ℚ d g ^ m := by
  induction m with
  | zero => rw [pow_zero]; exact ⟨_,cls_refl⟩
  | succ m ih =>
    obtain ⟨q,e⟩ := ih
    exact ⟨q.trans g, by rw [pow_succ,← e,mul_def,comp_cls]⟩

local notation "s" => Finset.range (d+1)

lemma bilinear_slope (h : ∀ g, t (cls ℚ d g) = b (cls ℚ d g) (cls ℚ d g)) (g : Arc a a) :
    t (logSlope g) = b (logSlope g) 1 + b 1 (logSlope g) := by
  let p (j : ℕ) := (cls ℚ d g - 1)^j
  have h1 : ∑ j ∈ s, (bin j).coeff 0 • p j = 1 := by
    simpa only [Nat.cast_zero,pow_zero,← coeff_zero_eq_eval_zero] using (bin_power (d := d) g 0).symm

  have bb (i : ℕ) : t (cls ℚ d g ^ (2^i)) = b (cls ℚ d g ^ (2^i)) (cls ℚ d g ^ (2^i)) := by
    obtain ⟨q,e⟩ := power_cls (d := d) g (2^i)
    rw [← e,h]
  calc
    t (logSlope g) = ∑ i ∈ nodes (d+d), weight (d+d) i • t (cls ℚ d g ^ (2^i)) := by
      simp_rw [bin_power,Nat.cast_pow,Nat.cast_ofNat, ← map_smul t, ← map_sum t,
        Finset.smul_sum]
      rw [Finset.sum_comm]
      refine congrArg t (Finset.sum_congr rfl fun j hj => ?_)
      rw [Finset.mem_range] at hj
      simp_rw [← mul_smul]
      rw [← Finset.sum_smul, interp ((bin_deg j).trans (by omega))]
    _ = _ := by
      simp_rw [bb,bin_power,Nat.cast_pow,Nat.cast_ofNat]
      conv_rhs => rw [← h1]
      simp_rw [logSlope,map_sum b,LinearMap.sum_apply,map_sum,Finset.smul_sum,
        ← Finset.sum_add_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp_rw [map_smul b,LinearMap.smul_apply,map_smul,← mul_smul,← Finset.sum_smul]
      unfold p
      rw [← add_smul]
      simp_rw [← eval_mul]
      rw [interp]
      · rw [coeff_mul, show Finset.antidiagonal 1 = ({(1,0),(0,1)} : Finset (ℕ × ℕ)) by decide]
        simp
      · refine natDegree_mul_le.trans ((add_le_add (bin_deg j) (bin_deg k)).trans ?_)
        rw [Finset.mem_range] at hj hk
        omega

/-- Differentiate a linearized quadratic identity. -/
lemma bilinear_lie (hx : x ∈ lie)
    (h : ∀ g, t (cls ℚ d g) = b (cls ℚ d g) (cls ℚ d g)) :
    t x = b x 1 + b 1 x := by
  rw [← euler_eq hx]
  clear hx
  induction x with
  | cls g =>
    have e := euler_logSlope (d := d) g 1
    rw [pow_one,Nat.cast_one,one_smul] at e
    rw [e,bilinear_slope h]
  | zero => simp
  | add _ _ i j =>
    simp only [map_add,i,j,LinearMap.add_apply]
    abel
  | smul _ _ i => simp only [map_smul,LinearMap.smul_apply,i,smul_add]

end Slope

lemma sandwich_lie (hx : x ∈ lie) (y z : R) :
    sandwich (x*y) z = x * sandwich y z + sandwich y (z*x) := by
  let b : R →ₗ[ℚ] R →ₗ[ℚ] R := comp.compl₂ ((sandwich y) ∘ₗ comp z)
  have h (g) : sandwich (cls ℚ d g * y) z = b (cls ℚ d g) (cls ℚ d g) := by
    change _ = cls ℚ d g * sandwich y (z * cls ℚ d g)
    have e := sandwich_diff g y z
    rw [sub_mul,one_mul,map_sub,LinearMap.sub_apply,
      sub_mul,one_mul,mul_sub,mul_one,map_sub] at e
    rw [sub_eq_iff_eq_add.mp e]
    abel
  have e := bilinear_lie (t := (sandwich.flip z) ∘ₗ comp.flip y) (b := b) hx h
  change sandwich (x*y) z = x * sandwich y (z*1) + 1 * sandwich y (z*x) at e
  rwa [mul_one,one_mul] at e

lemma sandwich_unit (x : R) : sandwich 1 x = x := by
  rw [← cls_refl,sandwich_cls,cls_refl,one_mul,mul_one]

lemma square_lie_mul (hx : x ∈ lie) (hy : y ∈ lie) :
    square (x*y) = x*y + x*y + (y*x + x*y) := by
  have h := sandwich_lie hy 1 x
  rw [mul_one,sandwich_unit,sandwich_unit] at h
  change sandwich (x*y) 1 = _
  rw [sandwich_lie hx,one_mul,h]
  change x * square y + _ = _
  rw [(mem_lie _).mp hy,two_smul,mul_add]

def br : R →ₗ[ℚ] R →ₗ[ℚ] R := comp - comp.flip

lemma br_apply (x y : R) : br x y = x*y - y*x := rfl

lemma br_self (x : R) : br x x = 0 := sub_self _

lemma br_skew (x y : R) : br x y = -br y x :=
  (neg_sub _ _).symm

lemma br_mul (x y z : R) : br x (y*z) = br x y * z + y * br x z := by
  simp only [br_apply,sub_mul,mul_sub,mul_assoc]
  abel

lemma br_length {i j} (hx : x ∈ length i) (hy : y ∈ length j) :
    br x y ∈ length (i+j) :=
  sub_mem (mul_length hx hy) (add_comm j i ▸ mul_length hy hx)

lemma br_lie (hx : x ∈ lie) (hy : y ∈ lie) : br x y ∈ lie := by
  rw [mem_lie,br_apply,map_sub,square_lie_mul hx hy,square_lie_mul hy hx,two_smul]
  abel

variable (d a) in
/-- Lie filtration; index zero also set to full Lie part. -/
structure Hue where
  F : ℕ → Submodule ℚ R
  low : ∀ i ≤ 1, F i = lie
  anti : Antitone F
  bracket : ∀ {i j x y}, x ∈ F i → y ∈ F j → br x y ∈ F (i+j)

namespace Hue

variable (G : Hue a d) {i j : ℕ} {m n : ℤ}

lemma first : G.F 1 = lie := G.low _ le_rfl

lemma to_lie (hx : x ∈ G.F i) : x ∈ lie :=
  G.low 0 (by decide) ▸ (G.anti (Nat.zero_le i) hx)

/-- Naive PBW filtration by maximum number of factors; tracking also minimum cost. -/
inductive Limit : ℤ → ℕ → R → Prop
| one : Limit 0 0 1
| cons {m : ℤ} {i j : ℕ} {x y : R} (hx : x ∈ G.F i) (hy : Limit m j y) : Limit (m+1) (i+j) (x*y)
| zero {m : ℤ} {i : ℕ} : Limit m i 0
| add {m : ℤ} {i : ℕ} {x y : R} : Limit m i x → Limit m i y → Limit m i (x+y)
| smul {m : ℤ} {i : ℕ} {x : R} (c : ℚ) : Limit m i x → Limit m i (c • x)
| weaken {m n : ℤ} {i j : ℕ} {x : R} : m ≤ n → j ≤ i → Limit m i x → Limit n j x

variable {G}
namespace Limit

lemma letter (hx : x ∈ G.F i) : G.Limit 1 i x := by
  simpa using cons hx one

lemma neg (hx : G.Limit m i x) : G.Limit m i (-x) := by
  simpa using smul (-1) hx

lemma mul (hx : G.Limit m i x) (hy : G.Limit n j y) :
    G.Limit (m+n) (i+j) (x*y) := by
  induction hx with
  | one => simpa
  | cons h _ ih =>
    rw [mul_assoc,add_assoc _ _ j,add_right_comm _ 1]
    exact cons h ih
  | zero => rw [zero_mul]; exact zero
  | add _ _ p q => rw [add_mul]; exact p.add q
  | smul c _ p => rw [smul_mul_assoc]; exact p.smul c
  | weaken _ _ _ p => exact p.weaken (by omega) (by omega)

lemma deriv (hx : x ∈ G.F i) (hy : G.Limit n j y) :
    G.Limit n (i+j) (br x y) := by
  induction hy with
  | one => simp only [br_apply,mul_one,one_mul,sub_self]; exact zero
  | cons hu hv ih =>
    rw [br_mul]
    apply add
    · rw [← add_assoc]
      exact cons (G.bracket hx hu) hv
    · rw [add_left_comm]
      exact cons hu ih
  | zero => rw [map_zero]; exact zero
  | add _ _ p q => rw [map_add]; exact p.add q
  | smul c _ p => rw [map_smul]; exact p.smul c
  | weaken _ _ _ p => exact p.weaken (by omega) (by omega)

lemma leading (hx : G.Limit m i x) (hy : G.Limit n j y) :
    G.Limit (m+n-1) (i+j) (sandwich x y - (2:ℚ)^m • (y*x)) := by
  induction hx generalizing y n j with
  | one => rw [sandwich_unit,zpow_zero,mul_one,one_smul,sub_self]; exact zero
  | zero =>
    simp only [map_zero,LinearMap.zero_apply,mul_zero,smul_zero,sub_self]
    exact zero
  | add _ _ p q =>
    rw [map_add, LinearMap.add_apply, mul_add, smul_add,add_sub_add_comm]
    exact (p hy).add (q hy)
  | smul c _ p =>
    rw [map_smul,LinearMap.smul_apply,mul_smul_comm,smul_comm (_^_),← smul_sub]
    exact (p hy).smul c
  | @weaken m m' i i' x hm hi hx p =>
    have h : G.Limit (m'+n-1) (i'+j) (sandwich x y - (2:ℚ)^m • (y*x)) :=
      (p hy).weaken (by omega) (by omega)
    rcases hm.eq_or_lt with rfl|hlt
    · exact h
    have k : G.Limit (m'+n-1) (i'+j) (y*x) := (hy.mul hx).weaken (by omega) (by omega)
    have g := h.add (k.smul (2^m-2^m'))
    rwa [sub_smul,sub_add_sub_cancel] at g

  | @cons m k i u x hu hx ih =>
    rw [sandwich_lie (G.to_lie hu),zpow_add₀ (by norm_num),zpow_one,mul_two,
      add_smul,← mul_assoc y u,add_sub_add_comm]
    apply add
    · have v := cons hu (ih hy)
      have w := ((deriv hu hy).mul hx).smul (2^m)
      rw [show n+m=m+n-1+1 by omega, show k+j+i=k+(i+j) by omega,
        br_apply,sub_mul,mul_assoc u y,smul_sub] at w
      have e := v.add w
      rwa [mul_sub,mul_smul_comm,sub_add_sub_cancel,← add_assoc k i,
        show m+n-1+1=m+1+n-1 by omega] at e
    · exact (ih (hy.mul (letter hu))).weaken (by omega) (by omega)

lemma negative (hx : G.Limit m i x) (hm : m < 0) : x = 0 := by
  induction hx with
  | one => omega
  | cons _ _ p => rw [p (by omega),mul_zero]
  | zero => rfl
  | add _ _ p q => simp [p hm,q hm]
  | smul _ _ p => simp [p hm]
  | weaken _ _ _ p => exact p (by omega)

lemma scalar (hx : G.Limit m i x) (hm : m ≤ 0) :
    ∃ c : ℚ, x = c • (1:R) ∧ (0 < i → c = 0) := by
  induction hx with
  | one => exact ⟨1,by simp,by omega⟩
  | cons _ hy _ =>
    rw [hy.negative (by omega),mul_zero]
    exact ⟨0,by simp,fun _ => rfl⟩
  | zero => exact ⟨0,by simp,fun _ => rfl⟩
  | add _ _ p q =>
    obtain ⟨c,rfl,h⟩ := p hm
    obtain ⟨d,rfl,k⟩ := q hm
    exact ⟨c+d,(add_smul ..).symm,fun i => by rw [h i,k i,add_zero]⟩
  | smul d _ p =>
    obtain ⟨c,rfl,h⟩ := p hm
    exact ⟨d*c,(mul_smul ..).symm,fun i => by rw [h i,mul_zero]⟩
  | weaken _ _ _ p =>
    obtain ⟨c,rfl,h⟩ := p (by omega)
    exact ⟨c,rfl,fun _ => h (by omega)⟩

lemma small (hx : G.Limit m i x) (hm : m ≤ 1) (hi : 0 < i) : x ∈ G.F i := by
  induction hx with
  | one => omega
  | @cons m i j x y hx hy _ =>
    obtain ⟨c,rfl,h⟩ := hy.scalar (by omega)
    rcases j.eq_zero_or_pos with rfl|hj
    · rw [mul_smul_comm,mul_one]
      exact Submodule.smul_mem _ _ hx
    · simp [h hj]
  | zero => exact zero_mem _
  | add _ _ p q => exact add_mem (p hm hi) (q hm hi)
  | smul _ _ p => exact Submodule.smul_mem _ _ (p hm hi)
  | weaken _ h _ p => exact G.anti h (p (by omega) (by omega))

lemma projected (hx : G.Limit m i x) : euler x ∈ G.F i := by
  rcases i.eq_zero_or_pos with rfl|hi
  · rw [G.low _ (by decide)]
    exact euler_lie _
  suffices ∀ r : ℕ, ∀ m : ℤ, m ≤ r → ∀ x, G.Limit m i x → euler x ∈ G.F i from
    this m.toNat m (by omega) _ hx
  intro r
  induction r with
  | zero =>
    intro m hm x hx
    have h := hx.small (by omega) hi
    rwa [euler_eq (G.to_lie h)]
  | succ r ih =>
    intro m hm x hx
    rcases le_or_gt m 1 with h|h
    · have e := hx.small h hi
      rwa [euler_eq (G.to_lie e)]

    have p := hx.leading one
    rw [add_zero,add_zero,one_mul] at p
    have e := ih (m-1) (by omega) (square x - (2:ℚ)^m • x) p
    rw [map_sub,map_smul,euler_square,← sub_smul] at e
    have lt := zpow_right_strictMono₀ (by norm_num : (1:ℚ) < 2) h
    simp only [zpow_one] at lt
    exact ((G.F i).smul_mem_iff (sub_ne_zero.mpr lt.ne)).mp e

end Limit

variable (G)

/-- Extension of Lie filtration to associative. -/
def shade (i : ℕ) : Submodule ℚ R where
  carrier := {x | ∃ m, G.Limit m i x}
  zero_mem' := ⟨0,.zero⟩
  add_mem' := by
    rintro x y ⟨m,hx⟩ ⟨n,hy⟩
    exact ⟨max m n,.add (hx.weaken (le_max_left ..) le_rfl)
      (hy.weaken (le_max_right ..) le_rfl)⟩
  smul_mem' := by
    rintro c x ⟨m,hx⟩
    exact ⟨_,hx.smul c⟩

lemma shade_anti : Antitone G.shade := by
  rintro i j h _ ⟨m,hx⟩
  exact ⟨_,hx.weaken le_rfl h⟩

lemma to_shade : G.F i ≤ G.shade i :=
  fun _ hx => ⟨_,.letter hx⟩

lemma shade_mul (hx : x ∈ G.shade i) (hy : y ∈ G.shade j) : x*y ∈ G.shade (i+j) := by
  obtain ⟨m,hx⟩ := hx
  obtain ⟨n,hy⟩ := hy
  exact ⟨_,hx.mul hy⟩

lemma shade_euler (hx : x ∈ G.shade i) : euler x ∈ G.F i := by
  obtain ⟨_,hx⟩ := hx
  exact hx.projected

lemma shade_lie (hx : x ∈ G.shade i) (hl : x ∈ lie) : x ∈ G.F i :=
  euler_eq hl ▸ G.shade_euler hx

end Hue

/-- Span truncated words modulo higher order just from the degree-one condition. -/
lemma spine (S : ℕ → Submodule ℚ R) (unit : (1:R) ∈ S 0)
    (step : ∀ {n x y}, x ∈ S 1 → y ∈ S n → x*y ∈ S (n+1))
    (first : length 1 ≤ S 1 ⊔ length 2) (n) :
    length n ≤ S n ⊔ length (n+1) := by
  induction n with
  | zero =>
    intro x _
    apply Submodule.mem_sup.mpr
    refine ⟨_,(S 0).smul_mem (aug x) unit,x - aug x • 1,?_,by abel⟩
    rw [mem_length_one,map_sub,map_smul]
    simp [← cls_refl]
  | succ n ih =>
    rw [length_succ_le_iff']
    intro x hx y hy
    obtain ⟨x,hx',u,hu,rfl⟩ := Submodule.mem_sup.mp (first hx)
    obtain ⟨y,hy',v,hv,rfl⟩ := Submodule.mem_sup.mp (ih hy)
    have hx0 : x ∈ length 1 := by
      simpa using sub_mem hx (length_anti (by decide : 1≤2) hu)
    apply Submodule.mem_sup.mpr
    refine ⟨_,step hx' hy',x*v + u*(y+v),add_mem ?_ ?_,?_⟩
    · rw [add_comm (n+1)]
      exact mul_length hx0 hv
    · exact (show 2+n=n+1+1 by omega) ▸ mul_length hu hy
    · rw [← mul_def,add_mul,mul_add x,add_assoc]

lemma length_le (S : Submodule ℚ R) (i)
    (h : ∀ n, i ≤ n → n ≤ d → length n ≤ S ⊔ length (n+1)) : length i ≤ S := by
  by_cases hi : d < i
  · rw [length_of_gt hi]; exact bot_le
  suffices ∀ n ≤ d+1, i ≤ n → length n ≤ S from this i (by omega) le_rfl
  intro n hn
  induction hn using Nat.decreasingInduction with
  | self => rw [length_end]; exact fun _ => bot_le
  | of_succ n hn ih =>
    intro hi
    exact (h n hi (by omega)).trans (sup_le le_rfl (ih (by omega)))

lemma euler_first : (length 1 : Submodule ℚ R) ≤ lie ⊔ length 2 := by
  intro x hx
  exact Submodule.mem_sup.mpr
    ⟨_,euler_lie x,_,neg_mem (euler_short hx),by abel⟩

lemma Hue.length_shade (G : Hue a d) (i) : length i ≤ G.shade i := by
  have first : length 1 ≤ G.shade 1 ⊔ length 2 :=
    euler_first.trans (sup_le_sup (G.first ▸ G.to_shade (i := 1)) le_rfl)
  have lead := spine G.shade ⟨_,.one⟩ (fun {n _ _} hx hy =>
    add_comm 1 n ▸ G.shade_mul hx hy) first
  exact length_le _ _ fun n hn _ => (lead n).trans (sup_le_sup (G.shade_anti hn) le_rfl)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TruncPath.Adams
