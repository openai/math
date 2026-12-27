module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Factor

/-!
# Integral diagonal coordinates by row elimination

A finite system of linear valuation inequalities on the unit cube
can be diagonalized. Each step takes a most expensive coefficient and
uses its row to eliminate one variable. If rows are defined over a
subfield, the coordinate changes are too.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
open BSD.Common.Hodge

variable {p : Nat.Primes}

variable {J K α : Type} [Fintype J] [DecidableEq J] [Field K] [Fintype α]
    (e : K →+* Cp p)

/-- Dot product, via the embedding. -/
@[expose] def dot (b : J → K) (x : J → Cp p) := ∑ j, e (b j) * x j

omit [DecidableEq J] in
lemma dot_map (b : J → K) (y : J → K) :
    dot e b (e ∘ y) = e (b ⬝ᵥ y) := by
  simp [dot,dotProduct]

omit [DecidableEq J] in
private lemma pivot (w : α → ℝ) (b : α → J → K) :
    (∀ a j, V (w a) (e (b a j))) ∨
    ∃ a i r, valp p (e (b a i)) = ↑(w a - r) ∧ 0 < r ∧
      ∀ a j, V (w a-r) (e (b a j)) := by
  let price (t : α × J) := ↑(-w t.1) + valp p (e (b t.1 t.2))
  have eq (a i r) : V (w a-r) (e (b a i)) ↔ ↑(-r) ≤ price (a,i) := by
    rw [V, ← WithTop.add_le_add_iff_left (WithTop.coe_ne_top (a := -w a)),
      ← WithTop.coe_add, show -w a + (w a-r) = -r by ring]
  by_cases h : ∀ a i, ↑(-(0:ℝ)) ≤ price (a,i)
  · left
    intro a i; simpa using (eq a i 0).mpr (h a i)
  right
  push Not at h
  obtain ⟨a₀,i₀,h⟩ := h
  obtain ⟨⟨a,i⟩,_,hm⟩ := Finset.univ.exists_min_image price ⟨(a₀,i₀),Finset.mem_univ _⟩
  have hlt := (hm _ (Finset.mem_univ _)).trans_lt h
  obtain ⟨r,hr⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans (WithTop.coe_lt_top _)).ne
  have : r < -(0:ℝ) := WithTop.coe_lt_coe.mp (hr.trans_lt hlt)
  refine ⟨a,i,-r,?_,by linarith,?_⟩
  · rw [sub_neg_eq_add, WithTop.coe_add, hr]
    unfold price
    rw [← add_assoc, ← WithTop.coe_add]
    simp
  · intro a j
    rw [eq, neg_neg,hr]
    exact hm _ (Finset.mem_univ _)

private def Lift (S : Finset J) (A : J → J → K) : Prop :=
  ∀ y : J → K, (∀ i, V 0 (e (y i))) →
    ∃ x : J → K, (∀ i, V 0 (e (x i))) ∧
      ∀ i ∈ S, ∀ z, (∀ j ∈ S, z j = x j) → A i ⬝ᵥ z = y i

private lemma lift_insert {i : J} {S : Finset J} (hi : i ∈ S)
    {A : J → J → K} (hA : Lift e (S.erase i) A)
    {d : J → K} (hd : ∀ j, V 0 (e (d j))) (hne : ∀ j ∉ S, d j = 0)
    (h1 : d i = 1) :
    Lift e S (Function.update A i d) := by
  intro y hy
  obtain ⟨x,hx,h⟩ := hA y hy
  let s := ∑ j ∈ Finset.univ.erase i, d j*x j
  refine ⟨Function.update x i (y i - s), ?_, ?_⟩
  · intro j
    by_cases hj : j = i
    · rw [hj,Function.update_self,map_sub,map_sum]
      refine (hy i).sub (V.sum fun j _ => ?_)
      rw [map_mul]
      simpa using (hd j).mul (hx j)
    rw [Function.update_of_ne hj]
    exact hx j
  intro k hk z hz
  have he : ∀ j ∈ S.erase i, z j = x j := by
    intro j hj
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    rw [hz j hj, Function.update_of_ne hne]
  by_cases hki : k = i
  · rw [hki,Function.update_self,dotProduct,← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      h1,one_mul,hz i hi,Function.update_self]
    have : ∑ j ∈ Finset.univ.erase i, d j*z j = s := by
      refine Finset.sum_congr rfl fun j hj => ?_
      by_cases hmem : j ∈ S
      · rw [he j (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1,hmem⟩)]
      rw [hne j hmem,zero_mul,zero_mul]
    rw [this,sub_add_cancel]
  rw [Function.update_of_ne hki]
  exact h k (Finset.mem_erase.mpr ⟨hki,hk⟩) z he

private lemma eliminate (w : α → ℝ) (S : Finset J) (b : α → J → K)
    (hs : ∀ a, ∀ j ∉ S, b a j = 0) :
    ∃ (A : J → J → K) (s : J → ℝ),
      (∀ i j, V 0 (e (A i j))) ∧ (∀ i, 0 ≤ s i) ∧ Lift e S A ∧
      ∀ x, (∀ j, V 0 (x j)) →
        ((∀ a, V (w a) (dot e (b a) x)) ↔ ∀ i ∈ S, V (s i) (dot e (A i) x)) := by
  induction S using Finset.strongInductionOn generalizing b with
  | _ S ih =>
    rcases pivot e w b with h|⟨a,i,r,hv,hr,h⟩
    · refine ⟨fun i j => if i=j then 1 else 0,fun _ => 0,?_,fun _ => le_rfl,?_,?_⟩
      · intro i j; dsimp only; split
        · rw [map_one]; exact V.one
        · simp
      · exact fun y hy => ⟨y,hy,fun i hi z hz => by simpa [dotProduct] using hz i hi⟩
      · intro x hx
        exact iff_of_true (fun a => V.sum fun j _ => by simpa using (h a j).mul (hx j))
          fun i _ => by simpa [dot, apply_ite] using hx i
    have hne : b a i ≠ 0 := by
      intro he
      rw [he,map_zero] at hv
      exact (valp_lt_top p).mp (hv.trans_lt (WithTop.coe_lt_top _)) rfl
    have hi : i ∈ S := by
      by_contra hi
      exact hne (hs a i hi)
    let d j := b a j / b a i
    have h1 : d i = 1 := div_self hne
    have hd0 (j) (hj : j ∉ S) : d j = 0 := by simp [d,hs a j hj]
    have de (j) : b a i * d j = b a j := mul_div_cancel₀ _ hne
    have hd (j) : V 0 (e (d j)) := by
      have hj := h a j
      rw [← de, map_mul] at hj
      simpa using hj.cancel hv.le
    let g k j := b k j - b k i * d j
    have ha (j) : g a j = 0 := by simp [g,de]
    obtain ⟨A,s,hA,hs,hL,H⟩ := ih (S.erase i) (Finset.erase_ssubset hi) g (by
      intro k j hj
      by_cases e : j = i
      · simp [g,e,h1]
      · have : j ∉ S := fun h => hj (Finset.mem_erase.mpr ⟨e,h⟩)
        simp [g, hs k j this, hd0 j this])
    refine ⟨Function.update A i d, Function.update s i r, ?_, ?_,
      lift_insert e hi hL hd hd0 h1, ?_⟩
    · intro k j
      by_cases h : k = i
      · simpa [h] using hd j
      · rw [Function.update_of_ne h]; exact hA k j
    · intro k
      by_cases h : k = i
      · simpa [h] using hr.le
      · rw [Function.update_of_ne h]; exact hs k
    intro x hx
    have eq (k) : dot e (g k) x = dot e (b k) x - e (b k i) * dot e d x := by
      simp [dot,g,Finset.mul_sum,sub_mul,mul_assoc,Finset.sum_sub_distrib]
    constructor
    · intro hb
      have hd : V r (dot e d x) := by
        have hg : dot e (g a) x = 0 := by simp [dot,ha]
        rw [eq,sub_eq_zero] at hg
        have hv' := hb a
        rw [hg] at hv'
        simpa using hv'.cancel hv.le
      have hg := (H x hx).mp (fun k => by
        rw [eq]
        exact (hb k).sub (by simpa using (h k i).mul hd))
      intro k hk
      by_cases he : k = i
      · simpa [he] using hd
      rw [Function.update_of_ne he, Function.update_of_ne he]
      exact hg k (Finset.mem_erase.mpr ⟨he,hk⟩)
    · intro hnew k
      have hd : V r (dot e d x) := by simpa using hnew i hi
      have hg := (H x hx).mpr (fun j hj => by
        obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
        simpa only [Function.update_of_ne hne] using hnew j hj) k
      rw [sub_eq_iff_eq_add.mp (eq k).symm]
      exact hg.add (by simpa using (h k i).mul hd)

theorem diagonal (w : α → ℝ) (b : α → J → K) :
    ∃ (A B : Matrix J J K) (s : J → ℝ), A*B=1 ∧
      (∀ i j, V 0 (e (A i j))) ∧ (∀ i j, V 0 (e (B i j))) ∧ (∀ i, 0 ≤ s i) ∧
      ∀ x, (∀ j, V 0 (x j)) →
        ((∀ a, V (w a) (dot e (b a) x)) ↔ ∀ i, V (s i) (dot e (A i) x)) := by
  obtain ⟨A,s,hA,hs,hL,H⟩ := eliminate e w Finset.univ b (by simp)
  choose x hx h using fun j => hL (fun i => if i = j then 1 else 0) (by
    intro i
    by_cases he : i = j
    · simpa [he] using V.one (p := p)
    · simp [he])
  refine ⟨Matrix.of A, Matrix.of fun i j => x j i, s, ?_, hA, fun i j => hx j i, hs, ?_⟩
  · ext i j
    rw [Matrix.one_apply]
    exact h j i (Finset.mem_univ _) (x j) (by simp)
  · simpa using! H

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
