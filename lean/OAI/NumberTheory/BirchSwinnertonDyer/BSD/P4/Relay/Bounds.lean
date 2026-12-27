module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Layout
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay.Fan.Good
import Mathlib.Tactic.Linarith

/-!
# Bounds on pairing formulas

In particular, every perturbation path passes through W, initiating
a switch at a mandatory last vertex before its final removal. Therefore
its delay in any compatible timing is ≥ the minimum removal offset.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
open SharedCat

namespace Fan
variable {I J K : Face} {f : Fan I J}

def Keeps (f : Fan I J) (i : ℕ) : Prop :=
  f.All fun p => p.On fun x => i ∈ x.I

lemma Keeps.comp {i : ℕ} {g : Fan J K} (hf : f.Keeps i) (hg : g.Keeps i) :
    (f.comp g).Keeps i :=
  All.comp hf hg fun _ _ h h' => (Word.on_comp ..).mpr ⟨h,h'⟩

end Fan

namespace Recipe
variable (s : Scale) {I J : Face}

lemma keeps_prefix (k i : ℕ) (hi : i ∈ I) (hk : k ≤ i) :
    (prefixProj I k).Keeps i := by
  induction k with
  | zero =>
    rw [prefixProj, Fan.Keeps, Fan.all_unit]
    exact fun _ => hi
  | succ k ih =>
    rw [prefixProj]
    split
    · refine (ih (by omega)).comp ?_
      have hi' := Finset.mem_erase.mpr ⟨(by omega : i ≠ k), hi⟩
      rw [Fan.Keeps, Fan.all_sub, Fan.all_unit]
      refine ⟨fun _ => hi, Fan.Keeps.comp ?_ ?_⟩
      · exact (Fan.all_rm _).mpr fun _ _ _ => ⟨hi, hi'⟩
      · exact (Fan.all_leaf _).mpr fun _ _ _ => ⟨hi', hi⟩
    · exact Fan.all_zero

lemma keeps_pre (n : ℤ) : (pre n).Keeps (n.toNat-1) := by
  by_cases hn : 0 < n
  · exact keeps_prefix _ _ (mem_initial.mpr (by omega)) le_rfl
  intro i
  have := mem_initial.mp i.property
  omega

lemma keeps_error (n : ℤ) : (error n).Keeps (n.toNat-1) := by
  rw [error, Fan.Keeps, Fan.all_neg, Fan.all_sum]
  intro k hk
  rw [Finset.mem_range] at hk
  have hi : n.toNat-1 ∈ initial n := mem_initial.mpr (by omega)
  split
  · have hi' := Finset.mem_erase.mpr ⟨Ne.symm hk.ne, hi⟩
    refine (keeps_prefix k _ hi hk.le).comp (Fan.Keeps.comp ?_ ?_)
    · exact (Fan.all_rm _).mpr fun _ _ _ => ⟨hi, hi'⟩
    · exact (Fan.all_swap _).mpr fun _ _ _ => ⟨hi', hi⟩
  · exact Fan.all_zero

lemma keeps_approx (n : ℤ) (k : ℕ) : (approx n k).Keeps (n.toNat-1) := by
  induction k with
  | zero => rw [approx]; exact Fan.all_zero
  | succ k ih =>
    rw [approx, Fan.Keeps, Fan.all_add]
    exact ⟨keeps_pre n, (keeps_error n).comp ih⟩

lemma wRaw_lower (n : ℤ) :
    (wRaw s n).All fun {a c} p => ∀ {t u}, Fits s p t u → s.lo ≤ t a.r - u c.r := by
  rw [wRaw, Fan.all_neg]
  have h₁ : (swap n).All (fun {a c} _ => n.toNat = c.r) := by
    unfold swap
    split
    · exact (Fan.all_swap _).mpr fun _ _ h => h
    · exact Fan.all_zero
  let P := fun {a c} (p : Path a c) => ∀ {t u}, Fits s p t u → s.lo ≤ t n.toNat - u c.r
  have h₂ : (projOld s n).All P := by
    have hp : (latch s (n+1)).Keeps n.toNat := by
      simpa only [latch, show (n+1).toNat-1 = n.toNat from by omega]
        using keeps_approx (n+1) (fuel s (n+1))
    have hq : (rm n).All P := by
      unfold rm
      split
      · refine (Fan.all_rm _).mpr fun _ _ he t u ht => ?_
        rw [fits_single] at ht
        rw [← he, ← ht.root_eq]
        exact ht.allow.1
      · exact Fan.all_zero
    refine Fan.All.comp hp hq fun p q kp kq _ _ ht => ?_
    obtain ⟨_, fp, fq⟩ := (fits_comp p q).mp ht
    rw [fp.persist n.toNat kp]
    exact kq fq
  refine h₁.comp h₂ fun p q kp kq _ _ ht => ?_
  obtain ⟨_, fp, fq⟩ := (fits_comp p q).mp ht
  exact (kq fq).trans (sub_le_sub_right (by rw [kp]; exact fp.le) _)

variable {N : ℕ} {n : ℤ}

private lemma sub (h : n.toNat ≤ N) : initial n ⊆ Finset.range N := Finset.range_mono h

private lemma good_prefix (k : ℕ) (h : I ⊆ Finset.range N) :
    (prefixProj I k).Good s N (k * (3+2*N)) 0 0 := by
  induction k with
  | zero => rw [prefixProj, Nat.zero_mul]; exact .unit h
  | succ k ih =>
    rw [prefixProj]
    split
    · rename_i hm
      have a := (Fan.Good.rm (s := s) (.of_mem hm) h).comp (.leaf (.of_mem hm) h)
      rw [add_zero] at a
      have b := ih.comp ((Fan.Good.unit h).sub' a)
      rw [add_zero] at b
      exact b.cost (by rw [Nat.succ_mul k]; omega)
    · exact .zero

private lemma good_pre (h : n.toNat ≤ N) :
    (pre n).Good s N (N * (3+2*N)) 0 0 :=
  (good_prefix s (n.toNat-1) (sub h)).cost (Nat.mul_le_mul_right _ (by omega))

private lemma good_error (h : n.toNat ≤ N) :
    (error n).Good s N ((N+1) * (3+2*N)+N) 0 s.horizon := by
  unfold error
  apply Fan.Good.neg
  refine (Fan.Good.sum (l := (N+1) * (3+2*N)) ?_).cost (by rw [Finset.card_range]; omega)
  intro j hj
  rw [Finset.mem_range] at hj
  split
  · rename_i hm
    have a := (good_prefix s j (sub h)).comp
      ((Fan.Good.rm (.of_mem hm) (sub h)).comp (.swap (.of_mem hm) (sub h)))
    simp only [zero_add] at a
    apply a.cost
    have := Nat.mul_le_mul_right (3+2*N) (show j ≤ N by omega)
    rw [Nat.succ_mul N]
    omega
  · exact .zero

private lemma good_approx (h : n.toNat ≤ N) (k : ℕ) :
    (approx n k).Good s N (k * (20 * (N+1)^2)) 0 s.horizon := by
  induction k with
  | zero => rw [approx]; exact .zero
  | succ k ih =>
    have a := ((good_error s h).comp ih).persist _ ((keeps_error n).comp (keeps_approx n k))
    rw [zero_add] at a
    rw [approx]
    apply (((good_pre s h).mono le_rfl le_rfl le_rfl s.horizon_pos.le).add' a).cost
    rw [Nat.succ_mul k]
    nlinarith only [Nat.zero_le N]

private def U (s : Scale) (N : ℕ) : ℕ := (⌊s.horizon / s.lo⌋₊+1) * (N+1)^4

private lemma pow_le_U (N : ℕ) : (N+1)^4 ≤ U s N := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

private lemma le_U (N : ℕ) : N < U s N := calc
  _ < (N+1)^1 := by simp
  _ ≤ (N+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  _ ≤ _ := pow_le_U s N

private lemma good_latch (h : n.toNat ≤ N) :
    (latch s n).Good s N (20 * U s N) 0 s.horizon := by
  apply (good_approx s h (fuel s n)).cost
  set d := ⌊s.horizon / s.lo⌋₊+1
  calc
    _ ≤ d * (N+1) * (20 * (N+1)^2) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right h 1))
    _ = 20 * (d * (N+1)^3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))

private lemma good_res (h : n.toNat ≤ N) :
    (residual n).Good s N (20 * U s N) 0 0 := by
  apply (good_prefix s _ (sub h)).cost
  calc
    _ ≤ N * (3+2*N) := Nat.mul_le_mul_right _ h
    _ ≤ 20 * (N+1)^2 := by nlinarith
    _ ≤ 20 * (N+1)^4 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
    _ ≤ _ := Nat.mul_le_mul_left _ (pow_le_U s N)

private lemma good_leaf (h : (n+1).toNat ≤ N) :
    (leaf n).Good s N 1 0 0 := by
  unfold leaf; split
  · exact .leaf _ (sub h)
  · exact .zero

private lemma good_rm (h : (n+1).toNat ≤ N) :
    (rm n).Good s N 1 0 0 := by
  unfold rm; split
  · exact .rm _ (sub h)
  · exact .zero

private lemma good_swap (h : (n+1).toNat ≤ N) :
    (swap n).Good s N 1 0 s.horizon := by
  unfold swap; split
  · exact .swap _ (sub h)
  · exact .zero

private lemma good_ins (h : (n+1).toNat ≤ N) :
    (ins n).Good s N 2 0 s.horizon :=
  ((good_leaf s h).mono le_rfl le_rfl le_rfl s.horizon_pos.le).add (good_swap s h)

private lemma prev (h : (n+1).toNat ≤ N) : n.toNat ≤ N := by omega

private lemma finishGood {s N} {f : Fan I J} {l l' : ℕ} {a a' b b' : ℝ}
    (hf : f.Good s N l a b) (hl : N < U s N → l ≤ l' := by omega)
    (ha : a' ≤ a := by simp) (hb : 0 < s.horizon → b ≤ b' := by intro; linarith only [s.horizon_pos]) :
    f.Good s N l' a' b' :=
  hf.mono le_rfl (hl (le_U s N)) ha (hb s.horizon_pos)

private lemma good_po (h : (n+1).toNat ≤ N) :
    (projOld s n).Good s N (50 * U s N) 0 s.horizon :=
  finishGood ((good_latch s h).comp (good_rm s h))

private lemma good_pn (h : n.toNat ≤ N) :
    (projRawNew s n).Good s N (50 * U s N) 0 s.horizon :=
  finishGood ((good_latch s h).comp (good_res s h))

private lemma good_so (h : (n+1).toNat ≤ N) :
    (secRawOld n).Good s N (50 * U s N) 0 0 :=
  finishGood ((good_res s (prev h)).comp (good_leaf s h))

private lemma good_wRaw (h : (n+1).toNat ≤ N) :
    (wRaw s n).Good s N (60 * U s N) s.lo (2*s.horizon) := by
  refine (Fan.Good.lower (lo := 0) ?_ (wRaw_lower s n))
  exact finishGood ((good_swap s h).comp (good_po s h)).neg

private lemma good_w (h : (n+1).toNat ≤ N) :
    (w s n).Good s N (100 * U s N) s.lo (2*s.horizon) :=
  finishGood ((good_res s (prev h)).comp (good_wRaw s h))

private lemma good_p (h : (n+1).toNat ≤ N) :
    (p s n).Good s N (110 * U s N) 0 (2*s.horizon) :=
  finishGood (((good_res s (prev h)).comp (good_ins s h)).comp (good_pn s h))

private lemma good_u (h : (n+1+1).toNat ≤ N) :
    (u s n).Good s N (110 * U s N) 0 (2*s.horizon) :=
  finishGood (((good_so s (prev h)).comp (good_ins s h)).comp (good_po s h))

private lemma good_j (h : (n+1+1).toNat ≤ N) :
    (j s n).Good s N (110 * U s N) 0 (4*s.horizon) :=
  finishGood (((good_so s (prev h)).comp (good_ins s h)).comp (good_pn s h))

private lemma cost_eq (N : ℕ) : cost s N = 10000 * U s N := Nat.mul_assoc ..

private lemma good_qOld' (i n : ℤ) (e : i+1 = n) (h : n.toNat ≤ N) :
    (qOld' s i n e).Good s N (cost s N) 0 (3*s.horizon) := by
  subst n; rw [cost_eq]; exact finishGood (good_po s h)

private lemma good_qNew' (i n : ℤ) (e : i+1 = n) (h : n.toNat ≤ N) :
    (qNew' s i n e).Good s N (cost s N) 0 (3*s.horizon) := by
  subst n
  have h₁ := finishGood (l' := 50 * U s N) (a' := 0) (b' := 3*s.horizon) (good_pn s h)
  have h₂ := finishGood (l' := 200 * U s N) (a' := 0) (b' := 3*s.horizon)
    ((good_po s h).comp (good_p s h))
  rw [cost_eq]; exact finishGood (h₁.sub' h₂)

private lemma good_iOld' (i n : ℤ) (e : i+1 = n) (h : n.toNat ≤ N) :
    (iOld' s i n e).Good s N (cost s N) 0 (2*s.horizon) := by
  subst n; rw [cost_eq]
  have h₁ := finishGood (l' := 50 * U s N) (a' := 0) (b' := 2*s.horizon) (good_so s h)
  exact finishGood (h₁.add' (good_p s h))

private lemma good_delta (t : P3.Paired.Tag) (h : (n+1+1).toNat ≤ N) :
    (delta s t n).Good s N (cost s N) s.lo (6*s.horizon) := by
  have w' := good_w s (prev h)
  rw [cost_eq]
  cases t with
  | a => exact finishGood (w'.comp (good_u s h))
  | b =>
    have h' := finishGood (l' := 300 * U s N) (a' := 0) (b' := 4*s.horizon)
      ((good_u s h).comp (good_p s h))
    exact finishGood (w'.comp ((good_j s h).sub' h'))
  | c => exact finishGood (w'.comp (good_p s (prev h)))
  | p => exact finishGood w'.neg

theorem bounds_impl : Bounds s where
  residual_good n := by rw [cost_eq]; exact finishGood (good_res s le_rfl)
  latch_good n := by rw [cost_eq]; exact finishGood (good_latch s le_rfl)
  qOld_good n := good_qOld' s _ _ _ le_rfl
  qNew_good n := good_qNew' s _ _ _ le_rfl
  iOld_good n := good_iOld' s _ _ _ le_rfl
  delta_good t n := good_delta s _ (by omega)
  wRaw_good n := by rw [cost_eq]; exact finishGood (good_wRaw s le_rfl)

end Recipe
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relay
