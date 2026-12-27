module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.SpecialAPI
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil.Inversion

/-!
# Good places and the local comparison estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil

open Filter
open scoped Classical

variable {P : Pencil}

open Real

namespace Sound

variable {v : AbsPlace} (h : P.Sound v)
include h

lemma log_value {s : P.USec} {n} (hs : P.Primitive v n s)
    {y} (hne : P.uVal y s ≠ 0) :
    P.nLog y n s (.inl v) = -s.zeros.sum (fun x j ↦ j * P.contact v x y) := by
  have neq : ∀ x ∈ s.zeros.support, x ≠ y := by
    rintro x hx rfl
    exact hne ((At.mem_zeros_iff hs.pure hs.ne _).mp hx)
  rw [P.nLog_inl v _ n hne,h.endpoint hs y,rootProd,Finsupp.prod,log_prod,Finsupp.sum,
    ← Finset.sum_neg_distrib]

  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [log_pow,chord,_root_.ite_eq_right (neq _ hx),log_exp,mul_neg]
  · intro x hx
    exact pow_ne_zero _ (P.chord_pos v (neq _ hx)).ne'

/-! ### Comparison -/

open PowerSeries

variable {x : P.Point} {s : P.USec} {n : ℕ}

lemma unit {T : Finset P.Point} {D : P.Point →₀ ℕ}
    (hx : x ∈ T) (p : P.Prescribed v n T D s)
    (sep : ∀ y ∈ T, y ≠ x → P.contact v x y = 0) (d : P.Disk v x) :
    v.abs (coeff (D x) (d.expansion n s)) = 1 := by
  have count : nearCount v s x = D x := by
    rw [nearCount,Finsupp.sum_eq_single x,p.eq x hx,chord_self,_root_.ite_eq_left zero_lt_one]
    · intro y hy ne
      have c : P.contact v x y = 0 := by
        by_cases b : y ∈ T
        · exact sep y b ne
        exact p.avoid x hx y (Finsupp.mem_support_iff.mpr hy) b
      simp [chord,c,Ne.symm ne]
    · simp
  exact count ▸ (h.near d p.toPrimitive).1

variable (d : P.Disk v x)

lemma isolated (j : ℕ) (hj : j + P.interpCost ≤ n * P.deg) :
    ∃ s, P.At n s ∧ P.WholeAt v s ∧
      (d.expansion n s).order = ↑j ∧ v.abs (coeff j (d.expansion n s)) = 1 := by
  obtain ⟨s,p⟩ := h.interp n {x} (Finsupp.single x j)
    Finsupp.support_single_subset (by simpa)
  refine ⟨s,p.pure,p.toPrimitive.wholeAt,?_,?_⟩
  · rw [d.order,← p.pure.zeros_eq p.ne,p.eq x (by simp),Finsupp.single_eq_same]
  · simpa using h.unit (by simp) p (by simp) d

open Finset

/-- Integral Taylor jet surjection through order j−1. -/
lemma interpolant (j : ℕ) (hj : j + P.interpCost ≤ n * P.deg + 1)
    (b : ℕ → Qbar) (hb : ∀ i, v.abs (b i) ≤ 1) :
    ∃ s, P.At n s ∧ P.WholeAt v s ∧ ∀ i < j, coeff i (d.expansion n s) = b i := by
  induction j with
  | zero => exact ⟨0,Sec.pure_zero _ _,by simp [WholeAt],by simp⟩
  | succ j ih =>
    obtain ⟨s,hs,ws,cs⟩ := ih (by omega)
    obtain ⟨t,ht,wt,ord,unit⟩ := h.isolated (n:=n) d j (by omega)
    let a := coeff j (d.expansion n t)
    change v.abs a = 1 at unit
    have ne : a ≠ 0 := by intro e; simp [e] at unit
    let c := (b j - coeff j (d.expansion n s)) / a
    have hc : v.abs c ≤ 1 := by
      rw [show c = _ from rfl, map_div₀, unit, div_one]
      exact (NA.sub h.nonarch ..).trans (max_le (hb _) (d.integral hs ws j))
    refine ⟨s + c • t,hs.add (ht.smul _),ws.add h.nonarch (wt.smul hc),fun i hi ↦ ?_⟩
    rw [map_add,map_add,map_smul,map_smul,smul_eq_mul]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
    · rw [coeff_of_lt_order _ (show (i : ℕ∞) < (d.expansion n t).order by
          rw [ord]; exact_mod_cast l),mul_zero,add_zero,cs i l]
    · rw [show c = _ from rfl, div_mul_cancel₀ _ ne, add_sub_cancel]

/-- An integral row killing the tail is in the integral jet span. -/
lemma span (j : ℕ) (hj : j + P.interpCost ≤ n * P.deg + 1)
    (f : P.USec →ₗ[Qbar] Qbar)
    (bound : ∀ m : P.HMon n, v.abs (f (P.uMon m.1)) ≤ 1)
    (kill : ∀ t, P.At n t → (j : ℕ∞) ≤ t.order () x → f t = 0) :
    ∃ c : ℕ → Qbar, (∀ i, v.abs (c i) ≤ 1) ∧ ∀ s, P.At n s →
      f s = ∑ i ∈ range j, coeff i (d.expansion n s) * c i := by
  choose t ht wt eq using fun i ↦ h.interpolant d j hj
    (fun r ↦ if i = r then 1 else 0) (by intro r; split <;> simp)
  refine ⟨fun i ↦ f (t i),fun i ↦ (At.linear_le (ht i) f v zero_le_one bound).trans
    (_root_.le_trans (_root_.mul_le_of_le_one_left ((t i).l1_nonneg _) le_rfl) ((wt i).l1_le h.nonarch)),fun s hs ↦ ?_⟩
  let u := ∑ i ∈ range j, coeff i (d.expansion n s) • t i
  have hu : P.At n u := Sec.pure_sum (fun i _ ↦ (ht i).smul _)
  have hi : (j : ℕ∞) ≤ (s-u).order () x := by
    rw [← d.order n]
    refine nat_le_order _ _ fun i hi ↦ ?_
    rw [map_sub,map_sub,sub_eq_zero]
    simp [u,map_sum,fun r ↦ eq r i hi,hi]
  have := kill _ (hs.sub hu) hi
  simpa only [map_sub,sub_eq_zero,u,map_sum,map_smul,smul_eq_mul] using this

/-- Row functional at x evaluated on integral section vanishing to depth
k at y. -/
lemma comparison (x y : P.Point) (k j : ℕ)
    (hs : P.At n s) (hw : P.WholeAt v s) (ord : ↑k ≤ s.order () y)
    (hj : j + P.interpCost ≤ n * P.deg)
    (f : P.USec →ₗ[Qbar] Qbar)
    (bound : ∀ m : P.HMon n, v.abs (f (P.uMon m.1)) ≤ 1)
    (kill : ∀ t, P.At n t → ↑(j + 1 : ℕ) ≤ t.order () x → f t = 0) :
    v.abs (f s) ≤ exp (- P.contact v x y * ((k : ℝ) - j)) := by
  let l := P.contact v x y
  have hl : 0 ≤ l := P.contact_nonneg ..
  have g : GaussLB v s x l (k*l) := by
    intro ne
    rw [← hs.zeros_eq ne, _root_.ENat.natCast_le_natCast] at ord
    have he : P.cap v x y l = l := by simp [cap,l]
    have lo := P.le_gauss v s x y hl
    rw [he] at lo
    exact le_trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ord) hl).trans
      (le_add_of_nonneg_left ((P.root_nonneg_iff v ne).mpr hw))) lo
  obtain ⟨c,hc,eq⟩ := h.span (h.disk x) (j+1) (by omega) f bound kill
  rw [eq s hs]
  refine sum_induction _ (v.abs · ≤ _)
    (fun _ _ a b ↦ (NA.add h.nonarch ..).trans (max_le a b))
    (by rw [map_zero]; positivity) (fun i hi ↦ ?_)
  rw [map_mul]
  refine ((mul_le_of_le_one_right (v.abs.nonneg _) (hc i)).trans
    ((h.value (h.disk x) hs hl).mp g i)).trans ?_
  rw [exp_le_exp]
  have : (i : ℝ) ≤ j := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hi)
  linarith [mul_le_mul_of_nonneg_right this hl]

end Sound
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pencil
