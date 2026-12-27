module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope.Wheel

/-!
A denominators lemma for the lowering derivative.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi

open UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace Slope

open HahnSeries Filter

variable {R : Subalgebra ℤ ℂ}

private theorem jacobian : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P h
  rcases eq_or_ne P ⊥ with rfl|ne
  · apply le_bot_iff.mp
    intro x hx
    have := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx 3)
    exact show x = 0 by omega
  · have := h.isMaximal ne
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem primes (h : R.FG) (t : ∀ q : Nat.Primes, (q.val:ℂ)⁻¹ ∈ R) : False := by
  have inv (n : ℕ) : (n:ℂ)⁻¹ ∈ R := by
    induction n using Nat.recOnMul with
    | zero => simp
    | one => simp
    | prime p hp => exact t ⟨p,hp⟩
    | mul a b ha hb => rw [Nat.cast_mul,mul_inv]; exact R.mul_mem ha hb
  let f := (Rat.castHom ℂ).toIntAlgHom.codRestrict R (by
    intro x
    change (x:ℂ) ∈ R
    rw [Rat.cast_def,div_eq_mul_inv]
    exact R.mul_mem (R.intCast_mem _) (inv _))
  have := jacobian
  have := R.fg_iff_finiteType.mp h
  have := finite_of_algHom_finiteType_of_isJacobsonRing f
  obtain ⟨i,e⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.IsIntegral.isIntegral (R:=ℤ) (1/2:ℚ))
  rw [eq_div_iff (by norm_num),algebraMap_int_eq] at e
  change (i:ℚ) * 2 = 1 at e
  have : i * 2 = 1 := by exact_mod_cast e
  omega


private theorem enlarge (h : R.FG) (s : Finset ℂ) :
    ∃ S, S.FG ∧ R ≤ S ∧ ∀ x ∈ s, x ∈ S :=
  ⟨_, h.sup (Subalgebra.fg_adjoin_finset s), le_sup_left,
   fun _ t => (le_sup_right (a:=R)) (Algebra.subset_adjoin t)⟩

theorem denom (h : R.FG) {x : ℂ}
    (t : ∀ᶠ q : Nat.Primes in cofinite, x / q.val ∈ R) : x = 0 := by
  classical
  by_contra ne
  have tf : {q : Nat.Primes | x / q.val ∉ R}.Finite := t
  obtain ⟨S,hS,le,mem⟩ := enlarge h (insert x⁻¹ (tf.toFinset.image fun q => (q.val:ℂ)⁻¹))
  apply primes hS
  intro q
  by_cases hx : x / q.val ∈ R
  · have k := S.mul_mem (mem x⁻¹ (Finset.mem_insert_self ..)) (le hx)
    rwa [div_eq_mul_inv,inv_mul_cancel_left₀ ne] at k
  · exact mem _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ (tf.mem_toFinset.mpr hx)))

def Tidy (x : LS) : Prop := ∃ R : Subalgebra ℤ ℂ, R.FG ∧ ∀ n, x.coeff n ∈ R

namespace Tidy

variable {x y : LS}

theorem pair (h : Tidy x) (k : Tidy y) :
    ∃ R : Subalgebra ℤ ℂ, R.FG ∧ (∀ n, x.coeff n ∈ R) ∧ (∀ n, y.coeff n ∈ R) := by
  obtain ⟨R,h,t⟩ := h
  obtain ⟨S,k,u⟩ := k
  exact ⟨_,h.sup k, fun _ => (le_sup_left (a:=R)) (t _), fun _ => (le_sup_right (a:=R)) (u _)⟩


theorem zero : Tidy 0 := ⟨_,Subalgebra.fg_bot,by simp⟩

theorem add (h : Tidy x) (k : Tidy y) : Tidy (x+y) := by
  obtain ⟨R,s,t,u⟩ := pair h k
  exact ⟨R,s,fun n => by rw [coeff_add]; exact R.add_mem (t _) (u _)⟩

theorem neg (h : Tidy x) : Tidy (-x) := by
  obtain ⟨R,s,t⟩ := h
  exact ⟨R,s,fun n => by rw [coeff_neg]; exact R.neg_mem (t _)⟩

theorem sum {ι : Type*} (s : Finset ι) {g : ι → LS} (h : ∀ i, Tidy (g i)) :
    Tidy (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i _ hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

theorem smul (h : Tidy x) (c : ℂ) : Tidy (c • x) := by
  obtain ⟨R,s,t⟩ := h
  obtain ⟨S,hS,le,mem⟩ := enlarge s {c}
  refine ⟨S,hS,fun n => ?_⟩
  rw [coeff_smul,smul_eq_mul]
  exact S.mul_mem (mem _ (Finset.mem_singleton_self c)) (le (t _))

theorem mul (h : Tidy x) (k : Tidy y) : Tidy (x*y) := by
  obtain ⟨R,s,t,u⟩ := pair h k
  refine ⟨_,s,fun n => ?_⟩
  rw [coeff_mul]
  exact R.sum_mem (fun _ _ => R.mul_mem (t _) (u _))


theorem cancel (h : Tidy (y*x)) (k : Tidy y) (ne : y ≠ 0) : Tidy x := by
  obtain ⟨R,s,t,u⟩ := pair h k
  have nz := coeff_order_eq_zero.not.mpr ne
  obtain ⟨S,hS,le,mem⟩ := enlarge s {(y.coeff y.order)⁻¹}
  refine ⟨S,hS,fun n => ?_⟩
  induction hn : (n-x.order).toNat using Nat.strong_induction_on generalizing n with
  | h _ ih =>
    rcases eq_or_ne (x.coeff n) 0 with e|e
    · rw [e]; exact S.zero_mem
    have c := le (t (y.order+n))
    rw [coeff_mul, ← Finset.add_sum_erase _ _ (a:=(y.order,n))
      (Finset.mem_antidiagonal.mpr ⟨nz,e,rfl⟩)] at c
    rw [← inv_mul_cancel_left₀ nz (x.coeff n)]
    refine S.mul_mem (mem _ (Finset.mem_singleton_self _)) ?_
    have sub {a b : ℂ} (h : a+b ∈ S) (h' : b ∈ S) : a ∈ S := by simpa using S.sub_mem h h'
    apply sub c
    apply S.sum_mem
    rintro ⟨i,j⟩ h
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp h
    obtain ⟨hy,hx,h⟩ := Finset.mem_antidiagonal.mp h
    refine S.mul_mem (le (u _)) (ih _ ?_ _ rfl)
    have := order_le_of_coeff_ne_zero hy
    have := order_le_of_coeff_ne_zero hx
    simp only [Ne,Prod.mk.injEq] at ne
    omega


theorem div (h : Tidy x) (k : Tidy y) : Tidy (x/y) := by
  rcases eq_or_ne y 0 with rfl|ne
  · rw [div_zero]; exact zero
  · exact cancel (by rwa [mul_div_cancel₀ _ ne]) k ne

theorem integral (v : ZS) : Tidy (inc (changeTo ℂ v)) := by
  refine ⟨_,Subalgebra.fg_bot,fun n => ?_⟩
  rcases lt_or_ge n 0 with h|h
  · rw [inc_neg _ h]; exact zero_mem _
  · lift n to ℕ using h
    rw [inc_coeff,coeff_change]
    exact Subalgebra.intCast_mem _ _

theorem mono (a) (q : Quad) : Tidy (m4 LA LX LY (LF a) q) := by
  have := integral (Z4 a q)
  rw [Z4,map_m4,map_m4] at this
  exact this

theorem moment {a} (l : Tie (LF a)) (u) : Tidy (l.moment u) := by
  refine sum _ (fun i => ((mono _ _).smul _).mul ?_)
  simpa using integral (u (l.q i))

end Tidy

theorem Wheel.clean {S U a} (h : Eigen S U a) (l : Tie (LF a)) (z : Wheel) :
    Tidy (z.L (LF a)) := by
  rw [l.lower _ (regular h) z.La z.Lx z.Ly]
  exact ((Tidy.moment l _).mul (.integral _)).neg.div
    ((Tidy.moment l _).mul (.integral _))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Quasi.Slope
