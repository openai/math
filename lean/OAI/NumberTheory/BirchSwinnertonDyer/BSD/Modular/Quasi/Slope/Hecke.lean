module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope.Change
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope.Tidy

/-!
Hecke recurrences lifted through the derivations.

For the weight derivative the recurrence is unchanged. For the
lowering derivative there is an extra factor of q on the projected
coefficient and a factor q⁻¹ on the correction. Nonvanishing
would now force unbounded denominators.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Slope

open HahnSeries Filter

variable {S U : Finset Nat.Primes} {a : ℕ → ℤ} (h : Eigen S U a)

private def correction (U : Finset Nat.Primes) (q : Nat.Primes) : ℂ :=
  if q ∉ U then q.val else 0

include h

private theorem delete (q) (hq : q ∈ S) : project q.val (LF a) = 0 := by
  apply ls_ext
  · intro n
    rw [project_nat,LF_coeff,coeff_zero]
    split
    · rename_i t
      obtain ⟨m,rfl⟩ := t
      rw [h.delete q hq, Int.cast_zero]
    · rfl
  · intro n hn
    rw [project_coeff,LF_neg _ hn,ite_self,coeff_zero]


private theorem hecke (q) (hq : q ∉ S) :
    (a q : ℂ) • stretch q.val (LF a) =
      project q.val (LF a) + correction U q • stretch (q.val*q.val) (LF a) := by
  apply ls_ext
  · intro n
    rw [coeff_smul,coeff_add,project_nat,coeff_smul,stretch_mul,
      stretch_nat,stretch_nat,smul_eq_mul,smul_eq_mul]
    by_cases hn : q.val ∣ n
    · rw [_root_.ite_eq_left hn,_root_.ite_eq_left hn,_root_.ite_eq_left hn]
      obtain ⟨m,rfl⟩ := hn
      rw [Nat.mul_div_cancel_left _ q.prop.pos,stretch_nat,
        LF_coeff,LF_coeff,LF_coeff, ← Int.cast_mul,h.prime q hq,correction]
      by_cases hu : q ∈ U <;> by_cases hm : q.val ∣ m <;> simp [hu,hm]
    · simp [hn]
  · intro n hn
    rw [coeff_smul,coeff_add,project_coeff,coeff_smul,
      stretch_neg _ (fun _ => LF_neg _) hn,stretch_neg _ (fun _ => LF_neg _) hn,
      LF_neg _ hn,ite_self,smul_zero,smul_zero,add_zero]


variable (l : Tie (LF a)) (z : Wheel)
include l

private theorem del (q) (hq : q ∈ S) (n : ℤ) :
    (z.W (LF a)).coeff (q.val*n) = 0 ∧ (z.L (LF a)).coeff (q.val*n) = 0 := by
  have t := z.project q.val l (regular h)
  rw [delete h q hq,map_zero,map_zero] at t
  have k {x} (e : 0 = project q.val x) : x.coeff (q.val*n) = 0 := by
    have := congrArg (fun v : LS => v.coeff (q.val*n)) e.symm
    simpa [project_coeff] using this
  exact ⟨k t.1,k t.2⟩

private theorem ordinary (q) (hq : q ∉ S) (n : ℤ) :
    let x := z.W (LF a)
    (a q : ℂ) * x.coeff n = x.coeff (q.val*n) +
      correction U q * (stretch q.val x).coeff n := by
  have r := regular h
  have t := congrArg z.W (hecke h q hq)
  rw [z.W.map_smul,map_add,z.W.map_smul,
    ((compatible_stretch _).transfer l r z).1,
    ((compatible_stretch _).transfer l r z).1,
    (z.project _ l r).1,stretch_mul] at t
  have := congrArg (fun v : LS => v.coeff (q.val*n)) t
  simpa [coeff_smul,stretch_hit,project_coeff] using this


private theorem lowered (q) (hq : q ∉ S) (hu : q ∉ U) (n : ℤ) :
    let x := z.L (LF a)
    (a q : ℂ) * x.coeff n =
      q.val * x.coeff (q.val*n) + (stretch q.val x).coeff n := by
  have r := regular h
  have t := congrArg z.L (hecke h q hq)
  rw [z.L.map_smul,map_add,z.L.map_smul,
    ((compatible_stretch _).transfer l r z).2,
    ((compatible_stretch _).transfer l r z).2,
    (z.project _ l r).2,stretch_mul,correction,_root_.ite_eq_left hu] at t
  have k := congrArg (fun v : LS => v.coeff (q.val*n)) t
  simp [coeff_smul,stretch_hit,project_coeff] at k
  have nz : (q.val:ℂ) ≠ 0 := by exact_mod_cast q.prop.ne_zero
  field_simp at k
  exact k


omit h l in
private theorem outside :
    ∀ᶠ q : Nat.Primes in cofinite, q ∉ S ∧ q ∉ U :=
  (S.finite_toSet.eventually_cofinite_notMem).and (U.finite_toSet.eventually_cofinite_notMem)

private theorem no_pole {n : ℤ} (hn : n < 0) : (z.W (LF a)).coeff n = 0 := by
  let x := z.W (LF a)
  rcases eq_or_ne x 0 with e|e
  · change x.coeff n = 0
    rw [e,coeff_zero]
  apply coeff_eq_zero_of_lt_order
  by_contra! g
  have neg : x.order < 0 := lt_of_le_of_lt g hn
  obtain ⟨q,hq,hu⟩ := (outside (S:=S) (U:=U)).exists
  have lt {n : ℤ} (h : n < 0) : q.val*n < n := by
    have := mul_lt_mul_of_neg_right (by exact_mod_cast q.prop.one_lt : (1:ℤ) < q.val) h
    rwa [one_mul] at this
  have t := ordinary h l z q hq (q.val*x.order)
  dsimp only at t
  rw [coeff_eq_zero_of_lt_order (lt neg),
    coeff_eq_zero_of_lt_order ((lt ((lt neg).trans neg)).trans (lt neg)),
    mul_zero,zero_add,stretch_hit,correction,_root_.ite_eq_left hu] at t
  exact mul_ne_zero (by exact_mod_cast q.prop.ne_zero) (coeff_order_eq_zero.not.mpr e) t.symm


theorem Wheel.eigen : ∃ k : ℂ, z.W (LF a) = k • LF a := by
  use (z.W (LF a)).coeff 1
  apply ls_ext
  · intro n
    rw [coeff_smul,LF_coeff,smul_eq_mul,mul_comm, ← zsmul_eq_mul]
    refine h.determine (fun n => (z.W (LF a)).coeff n) ?_ ?_ n
    · intro q hq n
      rw [Nat.cast_mul]; exact (del h l z q hq n).1
    · intro q hq n
      rw [zsmul_eq_mul,ordinary h l z q hq,stretch_nat,correction,Nat.cast_mul]
      by_cases hu : q ∈ U <;> by_cases hd : q.val ∣ n <;> simp [hu,hd]
  · intro n hn
    rw [no_pole h l z hn,coeff_smul,LF_neg _ hn,smul_zero]

omit h l in
theorem avoid {n : ℤ} (hn : n ≠ 0) :
    ∀ᶠ q : Nat.Primes in cofinite, ¬ (q.val:ℤ) ∣ n := by
  have t : Tendsto (fun q : Nat.Primes => q.val) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact Subtype.val_injective.tendsto_cofinite
  filter_upwards [t.eventually (eventually_gt_atTop n.natAbs)] with q hq e
  refine not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) ?_) hq
  obtain ⟨k,rfl⟩ := e
  rw [Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right ..


private theorem determinant (q) (hq : q ∉ S) (hu : q ∉ U)
    {n : ℤ} (hn : ¬ (q.val:ℤ) ∣ n) :
    let b := (z.L (LF a)).coeff
    b n ^ 2 / q.val = b (q.val*n) ^ 2 - b n * b (q.val*(q.val*n)) := by
  have t := lowered h l z q hq hu n
  have v := lowered h l z q hq hu (q.val*n)
  dsimp only at t v ⊢
  rw [stretch_coeff,_root_.ite_eq_right hn,add_zero] at t
  rw [stretch_hit] at v
  rw [div_eq_iff (by exact_mod_cast q.prop.ne_zero)]
  linear_combination
    (z.L (LF a)).coeff (q.val*n) * t - (z.L (LF a)).coeff n * v

theorem Wheel.unlowered : z.L (LF a) = 0 := by
  obtain ⟨R,f,t⟩ := z.clean h l
  ext n
  rw [coeff_zero]
  rcases eq_or_ne n 0 with rfl|hn
  · simpa using (del h l z _ h.two 0).2
  apply sq_eq_zero_iff.mp
  apply denom f
  filter_upwards [avoid hn,outside (S:=S) (U:=U)] with q hd hu
  rw [determinant h l z q hu.1 hu.2 hd]
  exact R.sub_mem (R.pow_mem (t _) _) (R.mul_mem (t _) (t _))


/-- The A-powers in a minimal-support relation all coincide. -/
theorem flat (i j) : uA (l.q i) = uA (l.q j) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Wheel)
  exact (l.lower_iff _ (regular h) z.La z.Lx z.Ly).mp (z.unlowered h l) i j

/-- Homogeneity of a minimal-support relation. -/
theorem weight :
    ∃ k : ℚ, ∀ i j, Link.weight k (l.q i) = Link.weight k (l.q j) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty Wheel)
  obtain ⟨k,t⟩ := z.eigen h l
  have w := (l.weight_iff _ (regular h) z.Wa z.Wx z.Wy _).mp t
  obtain ⟨r,rfl⟩ := l.rational (regular h) w
  exact ⟨r,w⟩

omit l in
theorem levelled (dep : ¬ LinearIndependent ℂ (C4 a)) :
    ∃ l : Tie (LF a), ∀ i, uA (l.q i) = 0 := by
  obtain ⟨l⟩ := tie dep
  let q (i) : Quad := ((0,(l.q i).1.2),(l.q i).2)
  apply link_of_family (q:=q) (Q:=fun t => uA t = 0)
  · intro i j e
    simp only [q,Prod.mk.injEq] at e
    exact l.injective (Prod.ext (Prod.ext (flat h l i j) e.1.2) e.2)
  · intro; rfl
  obtain ⟨i⟩ := l.nonempty
  rw [Fintype.linearIndependent_iff]
  refine fun t => l.active i (t l.c ?_ i)
  apply mul_left_cancel₀ (pow_ne_zero (uA (l.q i)) (regular h).ane)
  rw [Finset.mul_sum,mul_zero]
  refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) l.zero
  rw [flat h l i j, ls_smul,ls_smul]
  simp only [q,uA,m4,m3,pow_zero]
  ring

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope
