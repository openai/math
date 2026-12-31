module

public import OAI.NumberTheory.Langlands.ReadingGroup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Depth
import OAI.NumberTheory.Langlands.Digit.Shift
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Identity rows
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel

open Digit Reading Classical
open scoped ENNReal

variable {p : ℕ} [Fact p.Prime]
variable {D : Type} [AddCommGroup D] [Finite D]
local notation "R" => AinfC p

structure Axes (p : ℕ) (D : Type) [AddCommGroup D] where
  I : Type
  [finite : Fintype I]
  k : I → ℕ
  eqv : D ≃+ (∀ i, ZMod (p^(k i)))

attribute [instance] Axes.finite

variable (p D) in
lemma axes [PPower p D] : Nonempty (Axes p D) := by
  obtain ⟨I,_,n,-,⟨e⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite' D
  let f := e.trans (DirectSum.addEquivProd _)
  obtain ⟨l,hl⟩ := PPower.exists_kill (p:=p) (D:=D)
  have hd (i) : n i ∣ p^l := by
    have h := congrArg f (hl (f.symm (fun _ => 1)))
    rw [map_nsmul,f.apply_symm_apply,map_zero] at h
    rw [← ZMod.natCast_eq_zero_iff]
    simpa [nsmul_eq_mul] using congrFun h i
  have pk (i) : ∃ k ≤ l, n i = p^k := (Nat.dvd_prime_pow (Fact.out : p.Prime)).mp (hd i)
  choose k _ hk using pk
  have nk := funext hk
  subst n
  exact ⟨⟨I,k,f⟩⟩

namespace Axes

variable (A : Axes p D)

def project (i) : D →+ ZMod (p^(A.k i)) where
  toFun x := A.eqv x i
  map_zero' := by simp
  map_add' := by simp

def row (i : A.I) : Row p D := ⟨A.k i,DA.map p (A.project i),0⟩

def val (i : A.I) (x : D) : ℤ := (A.eqv x i).val

lemma row_digit (i) : (A.row i).reading = digit (A.k i) (fun x => (A.val i x : R)) := by
  apply Row.reading_digit
  intro x
  change DA.ofCoeff p (A.k i) (A.val i x : R) = DA.map p (A.project i) (DA.ι p x)
  rw [DA.ofCoeff_apply]
  rw [DA.map_ι]
  rw [val,Int.cast_natCast,Nat.cast_smul_eq_nsmul,← map_nsmul, nsmul_one, ZMod.natCast_zmod_val]
  rfl

def mass : ℕ := ∑ i, A.k i

omit [Finite D] in
lemma log_card :
    Real.log (Nat.card D) = A.mass * Real.log p := by
  rw [Nat.card_congr A.eqv.toEquiv,Nat.card_eq_fintype_card,Fintype.card_pi]
  simp_rw [ZMod.card]
  rw [Finset.prod_pow_eq_pow_sum,Nat.cast_pow,Real.log_pow]
  rfl

def inject (i) : ZMod (p^(A.k i)) →+ D where
  toFun z := A.eqv.symm (Pi.single i z)
  map_zero' := by simp
  map_add' := by intros; rw [Pi.single_add,map_add]

omit [Finite D] [Fact p.Prime] in
lemma sum_proj (x : D) : ∑ i, A.inject i (A.project i x) = x := by
  apply A.eqv.injective
  rw [map_sum]
  change ∑ i, A.eqv (A.eqv.symm (Pi.single i (A.eqv x i))) = _
  simp_rw [A.eqv.apply_symm_apply]
  exact Finset.univ_sum_single _

omit [Finite D] in
lemma sum_map (x : DA p D) :
    ∑ i, DA.map p (A.inject i) (DA.map p (A.project i) x) = x := by
  induction x using DA.induction_on with
  | smul a d => simp [← Finset.smul_sum,← map_sum,A.sum_proj]
  | add x y hx hy => simp only [map_add,Finset.sum_add_distrib,hx,hy]

end Axes

lemma shift_closed {M N : Type} [AddCommGroup M] [Module (AinfC p) M]
    [AddCommGroup N] [Module (AinfC p) N]
    (f : M →ₗ[R] N) {x : Loc p M} {d : ℝ}
    (hx : x ∈ shift d (std p _)) :
    locMap f x ∈ shift d (std p _) := by
  have h := shift_mono (s:=d) (map_std_le f)
  rw [← map_shift] at h
  exact h ⟨x,hx,rfl⟩

def wire (p : ℕ) [Fact p.Prime] (D : Type) [AddCommGroup D] [Finite D] :
    (D → AinfC p) →ₗ[AinfC p] Loc p (DA p D) :=
  (inc p _).comp (combine p (DA.ι p))

lemma mem_row (r : Row p D) (d) (z : D → R) :
    z ∈ r.reading.ball d ↔ locMap r.f (wire p D z) ∈ shift d (std p _) :=
  r.mem_reading ..

namespace Axes

open ArithmeticGeometry.Langlands

variable (A : Axes p D)

def wheel (d : ℝ) := balls (fun i => (A.row i).reading) (fun _ => d)

lemma mem_wheel (d : ℝ) (z : D → R) :
    z ∈ A.wheel d ↔ wire p D z ∈ shift d (std p _) := by
  simp only [wheel,balls,Submodule.mem_iInf,mem_row]
  refine ⟨fun h => ?_,fun h i => shift_closed _ h⟩
  rw [wire,LinearMap.comp_apply, ← A.sum_map (combine p (DA.ι p) z), map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [← locMap_inc, ← locMap_inc]
  exact shift_closed _ (h i)

lemma wheel_implies {d e} (h : e ≤ d) (r : Row p D) :
    A.wheel d ≤ r.reading.ball e :=
  fun z hz => (mem_row ..).mpr (shift_closed _ (shift_anti h ((A.mem_wheel d z).mp hz)))

lemma wheel_cost (d) :
    boxOut p ⊤ (A.wheel d) ≤ A.mass * ENNReal.ofReal d := by
  have e : A.wheel 0 = ⊤ := by
    simp [wheel,balls,(A.row _).valid_reading.ball_top le_rfl]
  rw [← e]
  unfold wheel balls
  refine (boxOut_iInf_le ..).trans ?_
  rw [finsum_eq_sum_of_fintype,mass,Nat.cast_sum,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := (A.row i).valid_reading.bound 0 d
  rw [Row.reading_weight] at h
  simpa [row] using h

end Axes

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Reel
