module

public import OAI.NumberTheory.Langlands.AG.Grass
public import OAI.NumberTheory.Langlands.AG.TotalChern
public import OAI.NumberTheory.Langlands.AG.Integrate
public import OAI.Algebra.Langlands.SegreRecursion

/-! # Segre classes, quotient convention -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Algebra.Langlands

section
variable {C : Type 1} [Category.{1} C] [HasPullbacks C] [BM C] [Biv C]
    {X Y : C} {f : Y ⟶ X}

lemma Op.ProjLaw.integral_pow {α : Op f} {ξ : A Y} {n : ℕ}
    (h : ProjLaw α ξ n) {i : ℕ} (hi : i < n) :
    α.integral (ξ ^ i) = if i+1=n then 1 else 0 := by
  apply A.ext
  intro T _ u x
  obtain ⟨U,v,p,s⟩ := obtain_pb f u
  have := h.proper.rep s
  rw [α.cap_integral h.proper s]
  have e := (h.basis s).pair (i:=i) (j:=0) hi x
  simp only [Nat.add_zero, projGet, projPut, LinearMap.comp_apply,
    pow_zero, map_one, Module.End.one_apply] at e
  rw [e]
  split <;> simp

end

open Finset PowerSeries

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    {X : Space k} {E : QC X} {n : ℕ}

/-- Segre class **of dual**: inverse the sign-adjusted total Chern
class of E, so that the degree-one term has positive sign. -/
def segreDual (E : QC X) : PowerSeries (A X) :=
  invOfUnit (rescale (-1) (totalChern E)) 1

@[simp] lemma constantCoeff_segreDual (E : QC X) :
    constantCoeff (segreDual E) = 1 := by simp [segreDual]

lemma segreDual_mul [ChernAPI k] (h : E.IsBundle) :
    segreDual E * rescale (-1) (totalChern E) = 1 := by
  apply invOfUnit_mul
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_totalChern,
    chern_zero h, pow_zero, mul_one]
  rfl

variable [ProjChowAPI k]

lemma integral_hyperplane_small (h : E.HasRank n) {i : ℕ} (hi : i < n-1) :
    (flatOp (Grass.π E 1)).integral (hyperplane E ^ i) = 0 := by
  rw [(projLaw h).integral_pow (by omega), ite_eq_right (by omega)]

private lemma proj_signed (h : E.HasRank n) :
    ∑ i ∈ range (n+1), A.pull (Grass.π E 1) (coeff i (rescale (-1) (totalChern E))) *
      (hyperplane E)^(n-i) = 0 := by
  rw [← mul_zero ((-1 : A _)^n), ← proj_relation h, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have e : i + (n-i) = n := Nat.add_sub_of_le (by rw [mem_range] at hi; omega)
  rw [coeff_rescale, coeff_totalChern, map_mul, map_pow, map_neg, map_one,
    show (-1 : A (ProjB E))^n = (-1)^i * (-1)^(n-i) by rw [← pow_add, e],
    mul_assoc, mul_assoc, mul_left_comm ((-1)^(n-i)),
    ← mul_pow, neg_one_mul, neg_neg]

lemma integral_hyperplane [ChernAPI k] (h : E.HasRank n) (hn : 0 < n) (i : ℕ) :
    (flatOp (Grass.π E 1)).integral (hyperplane E ^ (n-1+i)) =
      coeff i (segreDual E) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hw := projLaw h
  let f := Grass.π E 1
  let tr := (flatOp f).integral
  have recu := segre_recursion (A.pull f) tr.toAddMonoidHom
    (Op.integral_pull_mul _ hw.proper) (hyperplane E) n
    (rescale (-1) (totalChern E)) (fun _ => integral_hyperplane_small h)
    (fun j hj => by rw [coeff_rescale, coeff_totalChern, chern_above h hj, mul_zero])
    (proj_signed h)
  have e : tr.toAddMonoidHom (hyperplane E ^ n) = 1 :=
    (hw.integral_pow (Nat.lt_succ_self n)).trans (ite_eq_left rfl)
  rw [coeff_rescale, pow_zero, coeff_totalChern, chern_zero h.isBundle, e, one_mul,
    one_mul, map_one] at recu
  rw [← one_mul (segreDual E), ← recu, mul_comm _ (segreDual E),
    ← mul_assoc, segreDual_mul h.isBundle, one_mul, coeff_mk]
  rfl

end OAI.NumberTheory.Langlands.AG
