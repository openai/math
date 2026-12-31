module
public import OAI.Geometry.Langlands.EF.TCGrid.Ops

import OAI.Geometry.Langlands.EF.TCGrid.Prefix
import OAI.Geometry.Langlands.EF.BatchVolume
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! Column window sums; finishes TCGrid toolkit. -/

noncomputable section
namespace OAI.Geometry.Langlands.EF.TCGrid

variable {ι κ : Type} [Finite ι] [Finite κ]

namespace Prefix

variable {n m w : ℕ}

private lemma trace_tc :
    TC (n * (14*w)) (fun v : Fin n → BitVec w => states n (fun a j => a + v j) 0) := by
  rw [← zero_add (n*_)]
  apply TC.states (.rewire (.const _))
  intro i
  tvolume
  omega

private lemma prior_tc : TC (n * (14*w)) (prior (n := n) (w := w)) := by
  let t (u : Fin (n+1) → BitVec w) (i : Fin n) := u i.castSucc
  have ht : Rewire t := .pi fun i => .eval _
  exact ((TC.rewire ht).comp trace_tc).mono (by omega)

private lemma pool_tc (hn : n ≤ 2^(w+1)) (hw : 1000 ≤ w) (hm : m ≤ 2*w+1) :
    TC (n*w^6) (fun p : (Fin n → BitVec m) × (Fin n → BitVec w) => pool p.1 p.2) := by
  refine TC.congr (f := fun p =>
    reorder (reorder p.1 (fun i => BitVec.ofNat (w+1) i.val)) (prior (reorder p.1 p.2))) ?_ ?_
  · tvolume [@prior_tc]
    simp [width_bitVec]
    have clog : Nat.clog 2 n ≤ w+1 := (Nat.clog_le_iff_le_pow (by decide)).mpr hn
    let u := 36 * n * (5*w) * (2*w)^2
    calc
      _ ≤ u + (u + (n * (14*w) + u)) := by unfold u; gcongr <;> omega
      _ ≤ _ := by
        unfold u
        obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hw
        ring_nf
        omega
  · intro p
    unfold pool
    rw [← perm_inv hn]
    rfl

private lemma both_tc {α : Type} [Bits α] (e : ι ⊕ κ ≃ Fin n) :
    TC 0 (fun p : (ι → α) × (κ → α) => both e p.1 p.2) := by
  apply TC.rewire
  apply Rewire.pi
  intro i
  unfold both
  simp only [Function.comp_apply]
  cases e.symm i
  · simp only [Sum.elim_inl]; exact (Rewire.eval _).comp .fst
  · simp only [Sum.elim_inr]; exact (Rewire.eval _).comp .snd

private lemma lower_tc (e : ι ⊕ κ ≃ Fin n)
    (hn : n ≤ 2^(w+1)) (hw : 1000 ≤ w) (hm : m ≤ 2*w) :
    TC (n*w^6) (fun p : (ι → BitVec m) × (κ → BitVec m) × (κ → BitVec w) =>
      lower p.1 p.2.1 p.2.2) := by
  refine TC.congr (f := fun p =>
    let u := pool (both e (fun i => p.1 i ++ 0#1) (fun j => p.2.1 j ++ 1#1))
      (both e (fun _ => 0) p.2.2)
    fun i => u (e (.inl i))) ?_ (fun _ => funext fun _ => (lower_eq ..).symm)
  tvolume [@both_tc, pool_tc hn hw (Nat.succ_le_succ hm)]
  simp

private lemma read_tc' (e : ι ⊕ κ ≃ Fin n)
    (ci : Nat.card ι ≤ n) (hn : n ≤ 2^(w+1)) (hw : 1000 ≤ w) :
    TC (n * (3*w^6)) (read (ι := ι) (κ := κ) (w := w)) := by
  refine TC.congr (f := fun x : Arg ι κ w =>
    let k := x.2.2.1
    let v := x.2.2.2.2
    let a := lower (fun i => x.1 i ++ x.2.1 i) (fun j => k j ++ x.2.2.2.1 j) v
    let b := lower x.1 k v
    fun i => a i - b i) ?_ (by
      intro x
      dsimp only [read]
      funext i
      exact (window_eq ..).symm)
  tvolume [lower_tc e hn hw (by omega : w+w ≤ 2*w), lower_tc e hn hw (by omega : w ≤ 2*w)]
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card] at ci
  have h : Fintype.card ι * (30*w) ≤ n * w^6 := by
    refine Nat.mul_le_mul ci ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by decide) w))
  simp [finsum_eq_sum_of_fintype]
  rw [mul_left_comm n 3]
  omega

private lemma read_tc (g : TCGrid) (p : ℕ) (ci : Nat.card ι ≤ g.N) (ck : Nat.card κ ≤ g.N)
    {w} (eq : w = g.w*(p+1)) :
    TC (g.N * w^9) (read (ι := ι) (κ := κ) (w := w)) := by
  let n := Nat.card (ι ⊕ κ)
  let e : ι ⊕ κ ≃ Fin n := by
    letI := Fintype.ofFinite (ι ⊕ κ)
    exact Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card).symm
  have hw : g.w ≤ w := eq ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos p)
  have hn : n ≤ g.N * 2 := by dsimp [n]; rw [Nat.card_sum]; omega
  have hw' := g.large.trans hw
  have b : n ≤ 2^(w+1) := by
    rw [pow_succ]
    exact hn.trans (Nat.mul_le_mul_right _ (g.fits.le.trans (Nat.pow_le_pow_right (by decide) hw)))
  refine (read_tc' e (by dsimp [n]; rw [Nat.card_sum]; omega) b hw').mono ?_
  refine le_trans (Nat.mul_le_mul_right _ hn) ?_
  rw [mul_assoc, ← mul_assoc 2, pow_add w 3 6]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (le_trans (by omega) (Nat.le_self_pow (by decide) w)))

end Prefix

variable {g : TCGrid} {γ X : Type} [Bits X] {enc : γ → X} {a b c d z : ℕ}
  {q q' : γ → ι → ℕ} {k k' v : γ → κ → ℕ}

namespace Col

public lemma sumEqLT (hq : g.Col enc a q) (hq' : g.Col enc b q') (hk : g.Col enc c k)
    (hk' : g.Col enc d k') (hv : g.Col enc z v) :
    g.Col enc (a+b+c+d+z+1) (fun t i =>
      ∑ᶠ j, if k t j = q t i ∧ k' t j < q' t i then v t j else 0) := by
  apply Prefix.col_of_tc rfl (Prefix.read_tc g _ hq.card hk.card rfl) _ hq.card hk.card
    (hq.mono (by omega)).bound (hq'.mono (by omega)).bound
    (hk.mono (by omega)).bound (hk'.mono (by omega)).bound (hv.mono (by omega)).bound
  let w := g.w*(a+b+c+d+z+1)
  exact ((hq.toBitVec w).pair ((hq'.toBitVec w).pair
    ((hk.toBitVec w).pair ((hk'.toBitVec w).pair (hv.toBitVec w))))).mono (by omega)

public lemma zero (g : TCGrid) (enc : γ → X) (card : Nat.card ι ≤ g.N) :
    g.Col enc 0 (fun _ (_ : ι) => 0) :=
  g.col_const' enc _ card (fun _ => Nat.two_pow_pos _)

public lemma sumLT (hq : g.Col enc a q) (hk : g.Col enc c k) (hv : g.Col enc z v) :
    g.Col enc (a+c+z+1) (fun t i =>
      ∑ᶠ j, if k t j < q t i then v t j else 0) := by
  simpa using sumEqLT (zero _ _ hq.card) hq (zero _ _ hk.card) hk hv

public lemma sumEq (hq : g.Col enc a q) (hk : g.Col enc c k) (hv : g.Col enc z v) :
    g.Col enc (a+c+z+1) (fun t i =>
      ∑ᶠ j, if k t j = q t i then v t j else 0) := by
  suffices g.Col enc (a+c+z+1) (fun t i =>
      ∑ᶠ j, if k t j = q t i ∧ 0 < 1 then v t j else 0) by simpa
  apply Prefix.col_of_tc (q' := fun _ _ => 1) (k' := fun _ _ => 0) rfl
    (Prefix.read_tc g _ hq.card hk.card rfl) _ hq.card hk.card
    (hq.mono (by omega)).bound _ (hk.mono (by omega)).bound
    (fun _ _ => Nat.two_pow_pos _) (hv.mono (by omega)).bound
  · let w := g.w*(a+c+z+1)
    have one := g.has_const enc (fun _ : ι => BitVec.ofNat w 1)
    have zero := g.has_const enc (fun _ : κ => BitVec.ofNat w 0)
    exact ((hq.toBitVec w).pair (one.pair
      ((hk.toBitVec w).pair (zero.pair (hv.toBitVec w))))).mono (by omega)
  · intro _ _
    exact Nat.one_lt_two_pow (by have := g.large' (a+c+z); omega)

end Col
end OAI.Geometry.Langlands.EF.TCGrid
