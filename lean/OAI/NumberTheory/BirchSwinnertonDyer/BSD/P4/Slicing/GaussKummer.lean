module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Slicing.Gauss.Gauss
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Tactic.LinearCombination

/-!
# Implicit Gauss bound for Kummer roots
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.BirchSwinnertonDyer

open PowerSeries

namespace BSD.P4.Slicing

/-- An ultrametric absolute value and target radius. -/
structure Probe (A : Type) [CommRing A] where
  v : AbsoluteValue A ℝ
  nonarch : IsNonarchimedean v
  r : ℝ
  pos : 0 < r

namespace Probe

variable {A : Type} [CommRing A]
variable (p : Probe A)

/-- Truncated series estimate. -/
structure Bound (f : A⟦X⟧) (n : ℕ) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  coeff : ∀ i, i < n → p.v (f.coeff i) * p.r^i ≤ a

variable {n : ℕ} {a b : ℝ}

lemma const (x : A) : p.Bound (C x) n (p.v x) := by
  refine ⟨p.v.nonneg _,?_⟩
  rintro (_ | i) h
  · simp
  · simp

lemma zero : p.Bound 0 n 0 := by simpa using (p.const (n := n) 0)

lemma one [Nontrivial A] : p.Bound 1 n 1 := by simpa using (p.const (n := n) 1)

namespace Bound

variable {p} {f g : A⟦X⟧}

lemma mono (h : p.Bound f n a) (hab : a ≤ b) : p.Bound f n b :=
  ⟨h.nonneg.trans hab,fun i hi => (h.coeff i hi).trans hab⟩


lemma add (h : p.Bound f n a) (k : p.Bound g n a) : p.Bound (f+g) n a := by
  refine ⟨h.nonneg,fun i hi => ?_⟩
  rw [map_add]
  apply le_trans (mul_le_mul_of_nonneg_right (p.nonarch ..) (pow_nonneg p.pos.le _))
  rw [max_mul_of_nonneg _ _ (pow_nonneg p.pos.le _)]
  exact max_le (h.coeff i hi) (k.coeff i hi)

lemma neg (h : p.Bound f n a) : p.Bound (-f) n a := by
  refine ⟨h.nonneg,fun i hi => ?_⟩
  rw [map_neg,p.v.map_neg]
  exact h.coeff i hi

lemma sub (h : p.Bound f n a) (k : p.Bound g n a) : p.Bound (f-g) n a := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

/-- Product for two different truncations. -/
lemma mul_of {m k : ℕ} (h : p.Bound f n a) (j : p.Bound g m b)
    (he : ∀ i l, i + l < k → f.coeff i ≠ 0 → g.coeff l ≠ 0 → i < n ∧ l < m) :
    p.Bound (f*g) k (a*b) := by
  have nn := mul_nonneg h.nonneg j.nonneg
  refine ⟨nn, fun t ht => ?_⟩
  rw [coeff_mul,← le_div_iff₀ (pow_pos p.pos _)]
  have ne : (Finset.antidiagonal t).Nonempty := ⟨(t,0),by simp⟩
  apply (p.nonarch.apply_sum_le_sup ne).trans
  apply Finset.sup'_le

  rintro ⟨i,l⟩ hil
  have e : i+l=t := Finset.mem_antidiagonal.mp hil
  subst t
  dsimp
  rw [le_div_iff₀ (pow_pos p.pos _)]
  by_cases h₁ : f.coeff i = 0
  · simpa [h₁]
  by_cases h₂ : g.coeff l = 0
  · simpa [h₂]
  obtain ⟨hi,hl⟩ := he _ _ ht h₁ h₂
  rw [map_mul,pow_add,mul_mul_mul_comm]
  exact mul_le_mul (h.coeff i hi) (j.coeff l hl)
    (mul_nonneg (p.v.nonneg _) (pow_nonneg p.pos.le _)) h.nonneg

lemma mul (h : p.Bound f n a) (k : p.Bound g n b) : p.Bound (f*g) n (a*b) :=
  h.mul_of k (by intros;omega)

lemma mul_succ (h : p.Bound f n a) (k : p.Bound g n b)
    (hf : f.constantCoeff = 0) (hg : g.constantCoeff = 0) :
    p.Bound (f*g) (n+1) (a*b) := by
  apply h.mul_of k
  intro i l _ h₁ h₂
  have : i ≠ 0 := by rintro rfl; simp [hf] at h₁
  have : l ≠ 0 := by rintro rfl; simp [hg] at h₂
  omega

lemma pow [Nontrivial A] (h : p.Bound f n a) (q : ℕ) : p.Bound (f^q) n (a^q) := by
  induction q with
  | zero => simpa using (p.one (n := n))
  | succ q ih => rw [pow_succ, pow_succ]; exact ih.mul h


variable [Nontrivial A] {u : A} {δ : ℝ}

lemma pow_sub (h : p.Bound (f - C u) n (δ * p.v u))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (q : ℕ) :
    p.Bound (f^q - (C u)^q) n (δ * (p.v u)^q) := by
  have hf : p.Bound f n (p.v u) := by
    simpa using (h.mono (mul_le_of_le_one_left (p.v.nonneg _) hδ')).add (p.const _)
  induction q with
  | zero => simpa using (p.zero (n := n)).mono hδ
  | succ q ih =>
    rw [pow_succ,pow_succ,pow_succ,
      show f^q * f - (C u)^q * (C u) =
        (f^q - (C u)^q) * f + (f - C u)*(C u)^q by ring]
    apply add
    · rw [← mul_assoc]
      exact ih.mul hf
    · rw [mul_comm _ (p.v u),← mul_assoc]
      exact h.mul ((p.const _).pow q)

lemma pow_error (h : p.Bound (f - C u) n (δ * p.v u))
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (he : f.constantCoeff = u)
    (q : ℕ) (hq : 0 < q) :
    p.Bound (f^q - (C u)^q - (q : A⟦X⟧) * (C u)^(q-1)*(f-C u))
      (n+1) (δ^2 * (p.v u)^q) := by
  induction q,hq using Nat.le_induction with
  | base =>
    simp only [pow_one,Nat.cast_one,tsub_self,pow_zero,one_mul,sub_self]
    exact p.zero.mono (mul_nonneg (sq_nonneg _) (p.v.nonneg _))

  | succ q hq ih =>
    have hu : C u ^ (q-1) * C u = C u ^ q := by rw [← pow_succ,Nat.sub_add_cancel hq]
    have eq : f^(q+1) - (C u)^(q+1) -
        (↑(q+1) : A⟦X⟧)*(C u)^(q+1-1)*(f-C u) =
        (f^q - (C u)^q)*(f - C u) +
          (f^q - (C u)^q - (q : A⟦X⟧) * (C u)^(q-1)*(f-C u)) * C u := by
      rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
      linear_combination (q : A⟦X⟧) * (f - C u) * hu
    rw [eq,pow_succ (p.v u)]
    apply add
    · rw [sq,mul_mul_mul_comm]
      exact (h.pow_sub hδ hδ' q).mul_succ h (by simp [he]) (by simp [he])
    · rw [← mul_assoc]
      exact ih.mul (p.const _)

end Bound


lemma root_estimate [Nontrivial A] {u : A} {f : A⟦X⟧} (he : f.constantCoeff = u)
    (hu : 0 < p.v u) {q : ℕ} (hq : 0 < q)
    (hqpos : 0 < p.v q) (hqle : p.v q ≤ 1)
    (bound : ∀ n, p.Bound (f^q - (C u)^q) n (p.v q ^ 2 * p.v u ^ q))
    (m : ℕ) :
    p.v (f.coeff m) * p.r^m ≤ p.v u := by
  have H (n : ℕ) : p.Bound (f - C u) n (p.v q * p.v u) := by
    have nn : 0 ≤ p.v q * p.v u := by positivity
    induction n with
    | zero => exact ⟨nn, fun _ h => by omega⟩
    | succ n ih =>
      have err := (bound _).sub (ih.pow_error hqpos.le hqle he q hq)
      rw [sub_sub_cancel,
        show (q : A⟦X⟧)* (C u)^(q-1) = C ((q : A) * u^(q-1)) by simp] at err
      refine ⟨nn, fun i hi => ?_⟩
      have e := err.coeff i hi
      rw [coeff_C_mul,map_mul,map_mul,map_pow,mul_assoc _ _ (p.r^i)] at e
      apply (mul_le_mul_iff_right₀ (mul_pos hqpos (pow_pos hu (q-1)))).mp
      rw [mul_mul_mul_comm _ _ (p.v q), ← pow_succ,Nat.sub_add_cancel hq,← sq]
      exact e

  have hf := ((H (m+1)).mono (mul_le_of_le_one_left hu.le hqle)).add (p.const _)
  rw [sub_add_cancel] at hf
  exact hf.coeff _ (Nat.lt_succ_self _)

end Probe

namespace Gauss


open DiskSeries

variable {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] {R : ℝ}

omit [IsUltrametricDist K] [CharZero K] in
local instance : Nontrivial (DiskSeries K R) := val.toRingHom.domain_nontrivial

lemma taylor_root_estimate (r : Radius R) {u : DiskSeries K R}
    {g : PowerSeries (DiskSeries K R)} {q : ℕ} (hq : 0 < q) (hu : u ≠ 0)
    (hg : g.constantCoeff = u)
    (h : ∀ i, (g^q).coeff i = u^(q-1) * diskHasse i u)
    (n : ℕ) :
    absVal K r (g.coeff n) * ((r : ℝ) * ‖(q : K)‖^2)^n ≤ absVal K r u := by
  have hr := r.property.1
  have hq0 : 0 < ‖(q : K)‖ := norm_pos_iff.mpr (by exact_mod_cast hq.ne')
  have hq1 := IsUltrametricDist.norm_natCast_le_one K q
  let p : Probe (DiskSeries K R) :=
    ⟨absVal K r, absVal_nonarch r, (r : ℝ) * ‖(q : K)‖^2, by positivity⟩
  have vq : p.v q = ‖(q : K)‖ := absVal_natCast r q
  have vu : 0 < p.v u := N_pos r hu
  refine p.root_estimate hg vu hq (vq.symm ▸ hq0) (vq.symm ▸ hq1) ?_ n
  intro m
  have nn : 0 ≤ p.v q ^ 2 * p.v u ^ q := by positivity
  refine ⟨nn,fun i hi => ?_⟩
  cases i with
  | zero =>
    simpa [coeff_zero_eq_constantCoeff,hg] using nn

  | succ i =>
    have hd : p.v (diskHasse (i+1) u) * (r : ℝ)^(i+1) ≤ p.v u :=
      (le_div_iff₀ (by positivity)).mp (diskHasse_le ..)
    rw [map_sub,h,← map_pow C,coeff_succ_C,sub_zero,map_mul,map_pow,vq]
    change _ * ((r : ℝ) * ‖(q : K)‖^2)^(i+1) ≤ _
    rw [mul_pow, ← mul_assoc,mul_assoc _ (p.v _), mul_comm (‖(q : K)‖^2)]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · exact (mul_le_mul_of_nonneg_left hd (pow_nonneg vu.le (q-1))).trans_eq
        (by rw [← pow_succ,Nat.sub_add_cancel hq])
    · exact pow_le_of_le_one (by positivity) (pow_le_one₀ hq0.le hq1) (by omega)


/-- Disk convergence for Kummer eigenfunctions.

We don't assume an equation with unit RHS: it's enough that all the Hasse
derivatives are eigen too, as reflected in the convergence hypotheses.
-/
theorem converges_kummer {f : K⟦X⟧} {q : ℕ} (hq : 0 < q)
    (hp : ∀ i, Converges ((hasse i f)^q) R)
    (hc : ∀ i, Converges (f^(q-1) * hasse i f) R) :
    Converges f (R * ‖(q : K)‖^2) := by
  by_cases hf : f = 0
  · subst f; exact (algebra K (R * ‖(q : K)‖^2)).zero_mem
  let u : DiskSeries K R := ⟨f^q,by change Converges _ _; simpa using hp 0⟩
  have eu : u.val = f^q := rfl
  have hu : u ≠ 0 := ne_zero_of_map (f := val) (pow_ne_zero q hf)
  let g : PowerSeries (DiskSeries K R) := PowerSeries.mk fun i => ⟨_,hc i⟩
  have eg (i) : (g.coeff i).val = f^(q-1) * hasse i f := by
    rw [show g = _ from rfl, coeff_mk]
    rfl
  have hg : g.constantCoeff = u := by
    apply val_injective
    rw [← coeff_zero_eq_constantCoeff_apply, eg,hasse_zero,eu,
      ← pow_succ,Nat.sub_add_cancel hq]
  have hm : g.map val.toRingHom = C (f^(q-1)) * expandSeries f := by
    ext1
    rw [coeff_map,coeff_C_mul,coeff_expandSeries]
    exact eg _

  have he (i) : (g^q).coeff i = u^(q-1) * diskHasse i u := by
    apply val_injective
    rw [_root_.map_mul, _root_.map_pow val,diskHasse_val,eu]
    change val.toRingHom _ = _
    rw [← coeff_map, _root_.map_pow (PowerSeries.map _),hm,mul_pow,← expandSeries_pow_pos _ _ hq,
      ← _root_.map_pow C,coeff_C_mul,coeff_expandSeries,pow_right_comm f]
  apply converges_bound
  intro ρ
  have d : 0 < ‖(q : K)‖^2 := pow_pos (norm_pos_iff.mpr (by exact_mod_cast hq.ne')) _
  let r : Radius R := ⟨(ρ : ℝ)/‖(q : K)‖^2,div_pos ρ.property.1 d,
    (div_lt_iff₀ d).mpr ρ.property.2⟩
  have eq : (r : ℝ)*‖(q : K)‖^2 = ρ := div_mul_cancel₀ _ d.ne'
  have vu : 0 < absVal K r u := N_pos r hu
  refine ⟨max 1 (absVal K r u), fun i => ?_⟩
  have hb := taylor_root_estimate r hq hu hg he i
  rw [eq] at hb
  let w : DiskSeries K R := ⟨_,hp i⟩
  have ew : w.val = (hasse i f)^q := rfl
  have hw : u^(q-1) * w = (g.coeff i)^q := by
    apply val_injective
    rw [_root_.map_mul,_root_.map_pow,eu,ew,_root_.map_pow,eg,mul_pow,pow_right_comm f]

  have hcc := constant_le r w
  rw [ew,_root_.map_pow,constant_hasse,norm_pow] at hcc
  rcases le_total (‖f.coeff i‖ * (ρ : ℝ)^i) 1 with h|h
  · exact h.trans (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply (le_self_pow₀ h hq.ne').trans
  rw [mul_pow]
  have hr := ρ.property.1
  apply (mul_le_mul_of_nonneg_right hcc (by positivity : 0 ≤ ((ρ:ℝ)^i)^q)).trans
  apply (mul_le_mul_iff_right₀ (pow_pos vu (q-1))).mp
  rw [← mul_assoc, ← pow_succ,Nat.sub_add_cancel hq, ← _root_.map_pow, ← _root_.map_mul,
    hw,_root_.map_pow,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg ((absVal K r).nonneg _) (by positivity)) hb q

end Gauss
end BSD.P4.Slicing

end OAI.NumberTheory.BirchSwinnertonDyer
