module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose.Algebra
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FactorPrice
import Mathlib.Data.Nat.Choose.Sum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose

open MvPolynomial hiding vars rename
open scoped Classical

variable {P Q K R S Λ Γ I J : Type} [Field K]


open Flat
variable [Finite Λ] (p : TF P K) (t : ℝ) (ρ : R → Pair P) (A : Factor P K Λ)

/-- Kernel bound with sums on finite sets. -/
lemma kernel
    {L : Layout P I} {M : Layout P J} {a : Λ → I → K} {b : Λ → J → K}
    {δ : ℝ} (k : I → J → K)
    (hs : (L.fmt.prod M.fmt).Sep (fun x => k x.1 x.2))
    (hc : ∀ i j, p.logVal (k i j) ≤ ↑(δ + L.score i - M.score j))
    (hb : ∀ l j, ∃ s : Finset I,
      (∀ i, a l i ≠ 0 → k i j ≠ 0 → i ∈ s) ∧
      b l j = ∑ i ∈ s, a l i * k i j) :
    (A * Factor.of M b).price p ≤ (A * Factor.of L a).price p + δ := by
  choose s ha hb using hb
  have hf l j : Function.support (fun i => a l i * k i j) ⊆ s l j :=
    fun i h => (mul_ne_zero_iff.mp h).elim (ha l j i)
  exact Factor.price_kernel p A k hs hc
    (fun l j => (s l j).finite_toSet.subset (hf l j))
    (fun l j => (hb l j).trans (finsum_eq_sum_of_support_subset _ (hf l j)).symm)

lemma select
    {L : Layout P I} {M : Layout P J} {a : Λ → I → K} {b : Λ → J → K}
    (f : J → I) (w : J → K)
    (hf : M.fmt.Morph L.fmt f) (hw : M.fmt.Sep w)
    (hc : ∀ j, p.logVal (w j) ≤ ↑(L.score (f j) - M.score j))
    (hb : ∀ l j, b l j = a l (f j) * w j) :
    (A * Factor.of M b).price p ≤ (A * Factor.of L a).price p := by
  rw [← add_zero ((A * Factor.of L a).price p : EReal),← EReal.coe_zero]
  refine kernel p A (fun i j => (if i=f j then 1 else 0) * w j)
    ((Format.Sep.delta _ _ Format.morph_fst (fun _ _ _ h => hf h.2)).mul hw.snd) ?_ ?_
  · intro i j
    by_cases h : i = f j
    · simpa [h] using hc j
    · simp [h]
  · intro l j
    exact ⟨{f j},by simp; exact fun _ _ h _ => h,by simp [hb]⟩

/-- To derive a local family after packing, enough to write it as finite
linear combinations of existing family there, with suitable cost. -/
lemma price_local
    {L : Layout P I} {M : Layout P J}
    {a : Λ → I → MvPolynomial R K} {b : Λ → J → MvPolynomial R K}
    (D : Factor P (MvPolynomial R K) Λ) {δ : ℝ} (x : P)
    (hL : ∀ i j, L.fmt.agrees x i j → i=j)
    (hM : ∀ i j, M.fmt.agrees x i j → i=j)
    (hb : ∀ j, ∃ (d : Finset I) (w : I → K),
      (∀ i ∈ d, p.logVal (w i) ≤ ↑(δ + L.score i - M.score j)) ∧
      ∀ l, b l j = ∑ i ∈ d, a l i * C (w i)) :
    (A * pack t ρ (Factor.of M b * D)).price p ≤
      (A * pack t ρ (Factor.of L a * D)).price p + δ := by
  cases D with | of T N c =>
  rw [Factor.of_mul, Factor.of_mul, pack_of, pack_of]
  choose d w hw e using hb
  refine kernel p A (fun i j =>
    (if (i.1.2,i.2) = (j.1.2,j.2) then 1 else 0) *
    (if i.1.1 ∈ d j.1.1 then w j.1.1 i.1.1 else 0)) ?_ ?_ ?_
  · refine Format.Sep.mul (Format.Sep.delta (G := (N.prod (rows t ρ)).fmt) _ _
      (fun _ _ _ h => ⟨h.1.1.2,h.1.2⟩) (fun _ _ _ h => ⟨h.2.1.2,h.2.2⟩))
      (Format.Local.sep (p := x) ?_)
    intro _ _ h
    beta_reduce
    rw [hL _ _ h.1.1.1,hM _ _ h.2.1.1]
  · intro i j
    split
    · rename_i e
      split
      · rename_i h
        rw [one_mul]
        refine (hw _ _ h).trans (WithBot.coe_le_coe.mpr ?_)
        obtain ⟨g,h⟩ := Prod.mk.inj e
        simp only [Layout.prod_score,g,h]
        exact le_of_eq (by ring)
      · simp
    · simp
  · rintro l ⟨⟨j,z⟩,m⟩
    refine ⟨(d j).image (fun i => ((i,z),m)),?_,?_⟩
    · rintro ⟨⟨i,y⟩,n⟩ _ h
      simp at h
      obtain ⟨hi,rfl,rfl,-⟩ := h
      exact Finset.mem_image_of_mem _ hi
    · simp only [e, Finset.sum_mul, coeff_sum]
      rw [Finset.sum_image (by intro i _ i' _ g; exact congrArg (fun z => z.1.1) g)]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_right_comm]
      simp [hi]
      rw [mul_comm,coeff_C_mul,mul_comm]

/-- Price with arbitrary factor in the background -/
def val (s : Bose P R K Λ) : EReal :=
  (A * fac t ρ s).price p

variable {s s' : Bose P R K Λ} {z w : Signal R K Λ}

lemma val_nil : val p t ρ A [] = A.price p := by rw [val,fac_nil_impl,mul_one]

lemma val_perm (h : s.Perm s') : val p t ρ A s = val p t ρ A s' := by
  rw [val,val,fac_perm_impl t ρ h]

lemma le_cons (a) : val p t ρ A s ≤ val p t ρ A (a::s) := by
  rw [val,val,fac_pf,fac_pf,pf_cons]
  cases pf t s
  rw [pack_of,tap,Factor.of_mul,pack_of]
  exact Factor.price_select p A (fun i => ((0,i.1),i.2))
    (fun _ _ _ h => ⟨⟨fun _ => rfl,h.1⟩,h.2⟩) (by simp) (by simp [leg])

lemma le_of_plus0 {a b : EReal} (h : a ≤ b + ↑(0:ℝ)) : a ≤ b := by simpa using h

lemma val_dup {a} (h : a ∈ s) : val p t ρ A (a::s) = val p t ρ A s := by
  refine le_antisymm ?_ (le_cons ..)
  have e := List.perm_cons_erase h
  rw [val_perm p t ρ A (e.cons a), val_perm p t ρ A e]
  rw [val,val,fac_pf,fac_pf,pf_cons,pf_cons,←mul_assoc,tap,Factor.of_mul]
  apply le_of_plus0
  refine price_local p t ρ A _ (δ := 0) a.2.1 (fun _ _ h => h rfl)
    (fun _ _ h => Prod.ext (h.1 rfl) (h.2 rfl)) ?_
  intro j
  exact ⟨{j.1+j.2},fun _ => 1,by simp [leg,mul_add],by simp [pow_add]⟩

lemma le_append (s s' : Bose P R K Λ) : val p t ρ A s ≤ val p t ρ A (s' ++ s) := by
  induction s' with
  | nil => exact le_rfl
  | cons a _ ih => exact ih.trans (le_cons ..)

theorem price_mono_impl (h : s ⊆ s') : val p t ρ A s ≤ val p t ρ A s' := by
  refine (le_append p t ρ A s s').trans ?_
  rw [val_perm p t ρ A List.perm_append_comm]
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.cons_subset.mp h
    rw [List.cons_append,val_dup p t ρ A (List.mem_append_right s ha)]
    exact ih hs

lemma val_two {x : P} {a b : ℝ} (h : (z,x,a) ∈ s) (g : (w,x,b) ∈ s)
    {v : Signal R K Λ} {c δ : ℝ}
    (hv : ∀ j : ℕ, ∃ (d : Finset (ℕ × ℕ)) (f : ℕ × ℕ → K),
      (∀ i ∈ d, p.logVal (f i) ≤ ↑(δ + (a/t*i.1 + b/t*i.2) - c/t*j)) ∧
      ∀ l, v l ^ j = ∑ i ∈ d, z l ^ i.1 * w l ^ i.2 * C (f i)) :
    val p t ρ A ((v,x,c)::s) ≤ val p t ρ A s + δ := by
  conv_rhs =>
    rw [←val_dup p t ρ A g,←val_dup p t ρ A (List.mem_cons_of_mem (w,x,b) h)]
  rw [val,val,fac_pf,fac_pf,pf_cons,pf_cons,pf_cons,←mul_assoc,tap,tap,tap,Factor.of_mul]
  exact price_local p t ρ A _ x (fun _ _ h => Prod.ext (h.1 rfl) (h.2 rfl))
    (fun _ _ h => h rfl) hv

theorem price_mul_impl {x : P} {a b : ℝ} (h : (z,x,a) ∈ s) (g : (w,x,b) ∈ s) :
    val p t ρ A ((z*w,x,a+b) :: s) = val p t ρ A s := by
  refine le_antisymm (le_of_plus0 (val_two p t ρ A h g ?_)) (le_cons ..)
  intro j
  exact ⟨{(j,j)},fun _ => 1,by simp [add_div,add_mul],by simp [mul_pow]⟩

lemma log_nat (v : LogVal K) (n : ℕ) : v n ≤ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]; exact (v.map_add_le_max ..).trans (max_le ih (by simp))

lemma log_neg_one (v : LogVal K) : v (-1) = 0 := by
  have h := v.map_mul (-1) (-1)
  simp at h
  generalize v.toFun (-1) = a at h ⊢
  cases a <;> simp [←WithBot.coe_zero,←WithBot.coe_add] at h ⊢
  linarith

lemma log_pow (v : LogVal K) (x : K) (n : ℕ) : v (x^n) = n • v x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,v.map_mul,ih,succ_nsmul]

theorem price_add_impl {a} (h : (z,a) ∈ s) (g : (w,a) ∈ s) :
    val p t ρ A ((z+w,a) :: s) = val p t ρ A s := by
  refine le_antisymm (le_of_plus0 (val_two p t ρ A h g ?_)) (le_cons ..)
  intro j
  refine ⟨(Finset.range (j+1)).image (fun m => (m,j-m)),fun i => j.choose i.1,?_,?_⟩
  · intro i hi
    obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hi
    have := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
    simpa [Nat.cast_sub this,mul_sub] using log_nat p.logVal (j.choose m)
  · intro l
    rw [Pi.add_apply,add_pow,Finset.sum_image (by intro _ _ _ _ e; exact congrArg Prod.fst e)]
    simp

theorem price_neg_impl {a} (h : (z,a) ∈ s) :
    val p t ρ A ((-z,a) :: s) = val p t ρ A s := by
  refine le_antisymm (le_of_plus0 (val_two p t ρ A h h ?_)) (le_cons ..)
  intro j
  exact ⟨{(j,0)},fun _ => (-1)^j,by simp [log_pow,log_neg_one],
    by simp [←mul_pow]⟩

theorem price_lower_impl {x : P} {a b : ℝ} (ht : 0 < t) (h : (z,x,a) ∈ s) (hb : b ≤ a) :
    val p t ρ A ((z,x,b) :: s) = val p t ρ A s := by
  refine le_antisymm (le_of_plus0 (val_two p t ρ A h h ?_)) (le_cons ..)
  intro j
  refine ⟨{(j,0)},fun _ => 1,?_,by simp⟩
  simp [←WithBot.coe_zero]
  exact mul_le_mul_of_nonneg_right (by gcongr) (by positivity)

theorem price_root_impl {x : P} {a b : ℝ} {m : ℕ} (ht : 0 < t) (hm : 0 < m)
    (h : (z,x,a) ∈ s) (g : (z^m,x,m*b) ∈ s) (hab : a ≤ b) :
    val p t ρ A ((z,x,b) :: s) ≤ val p t ρ A s + ↑(((m:ℝ)-1)*(b-a)/t) := by
  refine val_two p t ρ A h g ?_
  intro j
  refine ⟨{(j%m,j/m)},fun _ => 1,?_,by simp [←pow_mul,←pow_add,Nat.mod_add_div]⟩
  simp [←WithBot.coe_zero]
  have e : (j:ℝ) = (j%m : ℕ) + (m:ℝ)*(j/m : ℕ) := by
    exact_mod_cast (Nat.mod_add_div j m).symm
  rw [e]
  have f : ((j%m : ℕ):ℝ) ≤ m - 1 := by
    rw [le_sub_iff_add_le]; exact_mod_cast Nat.mod_lt j hm
  have g := div_nonneg (mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr hab)) ht.le
  rw [← sub_nonneg]
  convert g using 1
  ring

omit [Finite Λ] in
lemma fac_const (v : Λ → K) (a : Pair P) :
    fac t ρ ((Signal.C v,a)::s) =
      Factor.of (leg t a) (fun l j => v l ^ j) * fac t ρ s := by
  rw [← List.singleton_append, fac_append_impl t ρ (by simp),fac_pf,pf_cons,pf_nil,mul_one,tap]
  congr 1
  convert pack_C t ρ _ using 2
  simp

theorem price_held_impl {a : Pair P} {v : Λ → K}
    (h : A.Holds a.1 v) (hz : ∀ l, p.logVal (v l) ≤ ↑(-a.2 / t)) :
    val p t ρ A ((Signal.C v,a) :: s) = val p t ρ A s := by
  refine le_antisymm ?_ (le_cons ..)
  rw [val,val,fac_const,mul_comm (Factor.of ..),←mul_assoc]
  let f : Λ → Set.range v := Set.rangeFactorization v
  have hv : (A * fac t ρ s).Holds a.1 f :=
    fun _ _ e => Subtype.ext ((h.mul _) e)
  conv_rhs => rw [←hv.mul_record,Factor.record_def]
  refine le_of_plus0 (kernel p _ (fun i j => i.1 ^ j) ?_ ?_ ?_)
  · refine Format.Local.sep (p := a.1) ?_
    exact fun _ _ g => congrArg₂ _ (congrArg Subtype.val (g.1 rfl)) (g.2 rfl)
  · rintro ⟨_,l,rfl⟩ j
    rw [log_pow]
    refine (nsmul_le_nsmul_right (hz l) j).trans ?_
    rw [←WithBot.coe_nsmul]
    simp [leg,nsmul_eq_mul,neg_div,mul_comm]
  · intro l j
    refine ⟨{f l},fun i hi _ => ?_,by simp [f]⟩
    contrapose! hi
    simp at hi
    simp [Ne.symm hi]

theorem le_of_const_impl {a : Pair P} {v : K}
    (hb : (A * fac t ρ s).Bdd p) (h : (Signal.C (fun _ => v),a) ∈ s) :
    p.logVal v ≤ ↑(-a.2 / t) := by
  have e := (val_dup p t ρ A h).le
  rw [val,val,fac_const,mul_comm (Factor.of ..),←mul_assoc,
      Factor.price_mul_fixed,hb.price_eq] at e
  have f := (p.entry_le_price (leg t a) (fun j => v^j) 1).trans
    (show _ ≤ 0 from EReal.addLECancellable_coe ((A * fac t ρ s).cost p)
      (by rwa [add_zero]))
  rw [neg_div,←wbIncl.le_iff_le]
  apply EReal.addLECancellable_coe (a.2/t)
  simpa [leg,←EReal.coe_neg,←EReal.coe_add,add_comm] using f

theorem price_row_impl (r) :
    val p t ρ A ((Signal.X r,ρ r) :: s) = val p t ρ A s := by
  refine le_antisymm ?_ (le_cons ..)
  rw [val,val,fac_pf,fac_pf,pf_cons,tap]
  cases pf t s with | of I L c =>
  rw [Factor.of_mul,pack_of,pack_of]
  refine select p A (fun j => (j.1.2,j.2 - Finsupp.single r j.1.1))
    (fun j => if j.1.1 ≤ j.2 r then 1 else 0) ?_ ?_ ?_ ?_
  · intro x i j h
    refine ⟨h.1.2, fun s hs => ?_⟩
    dsimp
    rw [h.2 s hs]
    by_cases e : r = s
    · subst s; rw [h.1.1 hs]
    · simp [e]
  · refine Format.Local.sep (p := (ρ r).1) ?_
    intro i j h
    beta_reduce
    rw [h.1.1 rfl,h.2 r rfl]
  · rintro ⟨⟨m,i⟩,n⟩
    split
    · rename_i h
      have e := rows_add t ρ (n - Finsupp.single r m) (Finsupp.single r m)
      rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h)] at e
      simp only [Layout.prod_score]
      rw [e]
      simp [leg,neg_div,←WithBot.coe_zero]
      linarith
    · simp
  · rintro l ⟨⟨m,i⟩,n⟩
    simp [X_pow_eq_monomial,coeff_monomial_mul',Finsupp.single_le_iff]
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bose
