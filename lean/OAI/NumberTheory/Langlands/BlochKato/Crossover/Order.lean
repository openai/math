module

public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Reading
public import OAI.NumberTheory.Langlands.BlochKato.Crossover.Portrait
import Mathlib.Data.Finset.Sort
import OAI.NumberTheory.Langlands.FlagScore

/-!
# Arrange additive prices to visit a prescribed step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Crossover

variable {n m : ℕ}

private lemma sort {s : Fin n → ℝ} {t : Fin m → ℝ} (hs : StrictAnti s) (ht : StrictAnti t)
    (inj : Function.Injective (fun y : Fin n × Fin m => s y.1 + t y.2)) :
    ∃ p, ∃ r : Reading n m p, StrictAnti (r.cost s t) := by
  let f (y : Fin n × Fin m) := -(s y.1 + t y.2)
  let q := Equiv.ofInjective f (fun _ _ e => inj (neg_injective e))
  classical
  let z := Fintype.orderIsoFinOfCardEq (Set.range f) rfl
  let e := z.toEquiv.trans q.symm
  have one i : f (e i) = (z i).val := congrArg Subtype.val (q.apply_symm_apply (z i))
  have mono : Monotone e.symm := by
    intro a b h
    have hh : f a ≤ f b := neg_le_neg (add_le_add (hs.antitone h.1) (ht.antitone h.2))
    apply z.le_iff_le.mp
    change (z _).val ≤ (z _).val
    rw [← one, ← one, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hh
  refine ⟨_, ⟨e, mono⟩, fun i j h => ?_⟩
  have h' : (z i).val < (z j).val := z.strictMono h
  rw [← one, ← one] at h'
  exact neg_lt_neg_iff.mp h'

/-- A reading can be induced by additive prices strictly decreasing on it. -/
def Reading.Separated {p} (r : Reading n m p) : Prop :=
  ∃ u v, StrictAnti u ∧ StrictAnti v ∧ u ≤ 0 ∧ v ≤ 0 ∧ StrictAnti (r.cost u v)

open Filter

/-- Perturb row and column prices so all sums split; fix the reading these induce. -/
lemma order {s : Fin n → ℝ} {t : Fin m → ℝ} (hs : Antitone s) (ht : Antitone t) :
    ∃ p, ∃ r : Reading n m p, Antitone (r.cost s t) ∧ r.Separated := by
  obtain ⟨S,hS⟩ := (Set.finite_range s).bddAbove
  obtain ⟨T,hT⟩ := (Set.finite_range t).bddAbove
  let u (L : ℝ) i := L*(s i - S) - (m+1)*i.val
  let v (L : ℝ) j := L*(t j - T) - j.val
  let cost (x : Fin n × Fin m) := s x.1 + t x.2
  let price L (x : Fin n × Fin m) := u L x.1 + v L x.2
  let tie (x : Fin n × Fin m) : ℝ := x.2.val + (m+1)*x.1.val
  have tie_inj : Function.Injective tie := by
    intro x y h
    have k : (x.1,x.2.castSucc) = (y.1,y.2.castSucc) := by
      apply finProdFinEquiv.injective
      apply Fin.ext
      change x.2.val + (m+1)*x.1.val = y.2.val + _
      unfold tie at h
      exact_mod_cast h
    rw [Prod.ext_iff]
    simpa using k
  have e : ∀ᶠ L in atTop, ∀ x y, cost x < cost y → price L x < price L y := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    filter_upwards [eventually_gt_atTop ((tie y - tie x)/(cost y-cost x))] with L h hxy
    have k := (div_lt_iff₀ (sub_pos.mpr hxy)).mp h
    dsimp only [price,u,v,cost,tie] at k ⊢
    linarith only [k]
  obtain ⟨L,hL,h⟩ := ((eventually_ge_atTop 0).and e).exists
  have hu : StrictAnti (u L) := fun _ _ a =>
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_right (hs a.le) _) hL)
      (neg_lt_neg (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr a) (by positivity)))
  have hv : StrictAnti (v L) := fun _ _ a =>
    add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (sub_le_sub_right (ht a.le) _) hL)
      (neg_lt_neg (Nat.cast_lt.mpr a))
  have weak x y (le : price L x ≤ price L y) : cost x ≤ cost y :=
    le_of_not_gt fun gt => le.not_gt (h y x gt)
  have inj : Function.Injective (price L) := by
    intro x y eq
    have c := le_antisymm (weak x y eq.le) (weak y x eq.ge)
    apply tie_inj
    dsimp [price,u,v,cost,tie] at c eq ⊢
    linarith only [eq, congrArg (L * ·) c]
  obtain ⟨p,r,a⟩ := sort hu hv inj
  refine ⟨p,r,fun _ _ l => weak _ _ (a.antitone l),_,_,hu,hv,?_,?_,a⟩
  · intro i
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hL
      (sub_nonpos.mpr (hS (Set.mem_range_self i)))).trans (by positivity))
  · intro j
    exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hL
      (sub_nonpos.mpr (hT (Set.mem_range_self j)))).trans (by positivity))

namespace Ready

variable {d : Shape n m} {x : Fin n × Fin m}

private lemma breaks (h : Ready d x) :
    ∃ b : Fin n → ℕ, Antitone b ∧
      (∀ i j, (i,j) ∈ d ↔ (j:ℕ) < b i) ∧ b x.1 = x.2 ∧
      ∀ i, i < x.1 → (x.2:ℕ) < b i := by
  let p (i j) := (i,j) ∈ d
  let b (i) := FlagChain.index (p i)
  have ok (i j) : j.succ ≤ b i ↔ p i j :=
    FlagChain.succ_le_index_iff (p:=p i) (fun _ k h' hy => h.down (y := (i,k)) ⟨le_rfl,h'⟩ hy) _
  refine ⟨fun i => (b i).val, fun _ k h' => FlagChain.index_mono (fun j hy =>
    h.down (y := (k,j)) ⟨h',le_rfl⟩ hy), fun i j => (ok i j).symm, ?_, fun i h' => (ok i x.2).mpr ?_⟩
  · apply congrArg Fin.val (show b x.1 = x.2.castSucc from ?_)
    refine FlagChain.index_eq fun j => ?_
    constructor
    · intro mem
      change j < x.2
      by_contra! ng
      exact h.out (h.down (show x ≤ (x.1,j) from ⟨le_rfl,ng⟩) mem)
    · exact fun hj => h.lower (Prod.mk_lt_mk_of_le_of_lt le_rfl hj)
  · exact h.lower (Prod.mk_lt_mk_of_lt_of_le h' le_rfl)

theorem visit (h : Ready d x) :
    ∃ p, ∃ r : Reading n m p, r.Separated ∧ ∀ y, y ∈ d ↔ r.e.symm y < r.e.symm x := by
  obtain ⟨b,mono,ok,e,hi⟩ := breaks h
  let s i : ℝ := b i - if i = x.1 then 0 else 1/2
  let t (j : Fin m) : ℝ := -(j.val : ℝ)
  have hs : Antitone s := by
    intro i j le
    rcases le.eq_or_lt with rfl|lt
    · exact le_rfl
    unfold s
    split
    · subst j
      rw [e, ite_eq_right lt.ne]
      have : (x.2.val : ℝ)+1 ≤ b i := by exact_mod_cast hi i lt
      linarith
    · exact sub_le_sub (Nat.cast_le.mpr (mono le)) (by split <;> norm_num)
  obtain ⟨p,r,a,rdy⟩ := order hs (show Antitone t from fun _ _ h =>
    neg_le_neg (Nat.cast_le.mpr h))
  have at' y : r.cost s t (r.e.symm y) = s y.1 + t y.2 := by
    simp [Reading.cost, Reading.i, Reading.j]
  have zero : r.cost s t (r.e.symm x) = 0 := by rw [at']; simp [s, t, e]
  refine ⟨p,r,rdy,?_⟩
  rintro ⟨i,j⟩
  rw [ok]
  constructor
  · intro lt
    refine lt_of_not_ge fun bad => ?_
    have le := a bad
    rw [zero, at'] at le
    have : (j.val : ℝ)+1 ≤ b i := by exact_mod_cast lt
    dsimp [s,t] at le
    split at le <;> linarith
  · intro lt
    have le := a lt.le
    rw [zero, at'] at le
    dsimp [s,t] at le
    split at le
    · subst i
      rw [e] at le ⊢
      have : (j.val : ℝ) ≤ x.2.val := by linarith
      refine lt_of_le_of_ne (Nat.cast_le.mp this) ?_
      rintro eq
      exact lt.ne (by rw [show j = x.2 from Fin.ext eq])
    · exact (Nat.cast_lt (α:=ℝ)).mp (by linarith)

end Ready

end OAI.NumberTheory.Langlands.BlochKato.Crossover
