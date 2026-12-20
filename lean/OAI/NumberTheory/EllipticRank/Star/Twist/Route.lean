module

public import OAI.NumberTheory.RankCircuits.Modular.Approx

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

namespace Twist
open OAI.NumberTheory.RankCircuits.Modular
open OAI.NumberTheory.Transcendence.Tensor

local notation "PureK" => OAI.NumberTheory.RankCircuits.Modular.Pure
local notation "Sm" => OAI.NumberTheory.RankCircuits.Modular.Small

variable {S X Y Z I J : Type}

theorem pure_at [Fintype S] {L : Layout S X} {s : S} {t : X → ℚ}
    (ht : L.At s t) {k : ℕ} (hk : ∀ x, Sm k (t x)) :
    PureK k L t := by
  classical
  refine OAI.NumberTheory.RankCircuits.Modular.Pure.iff.mpr
    ⟨fun j x => if j = s then t x else 1, ?_, ?_, by simp⟩
  · intro j x y h
    by_cases e : j = s
    · subst j; simpa using ht _ _ h
    · simp [e]
  · intro j x
    dsimp only
    split
    · exact hk _
    · exact OAI.NumberTheory.RankCircuits.Modular.Small.one

def tag (v : Z → ℚ) (t : Z → X → ℚ) (p : X × Z) : ℚ := t p.2 p.1 * v p.2

theorem route [Fintype S] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
    {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
    {v : Z → ℚ} (hv : ∀ z, Sm 0 (v z)) {t : Z → X → ℚ} {u : Z → Y → ℚ}
    {k r prec : ℕ}
    (p : S) (pick : I → Z → J) (hp : ∀ i, N.At p (pick i))
    (f : I → J → (X × Y) × Z → ℚ)
    (hf : ∀ i j, PureK k ((L.prod M).prod N) (f i j))
    (hc : Fintype.card I * Fintype.card J ≤ 2 ^ r)
    (he : ∀ z, v z ≠ 0 → ∀ x, Error prec
      (t z x - ∑ i, ∑ y, f i (pick i z) ((x, y), z) * u z y)) :
    Approx prec k r (L.prod N) (tag v t) (M.prod N) (tag v u) := by
  classical
  let sel (i : I) (j : J) (w : (X × Y) × Z) := if pick i w.2 = j then (1:ℚ) else 0
  have hs (i j) : PureK 0 ((L.prod M).prod N) (sel i j) := by
    apply pure_at (s := p)
    · intro _ _ h
      unfold sel
      rw [hp i _ _ h.2]
    · intro w
      unfold sel
      split
      · exact OAI.NumberTheory.RankCircuits.Modular.Small.one
      · exact OAI.NumberTheory.RankCircuits.Modular.Small.zero
  let A := (L.prod N).prod (M.prod N)
  let g (ij : I × J) (w : (X × Z) × (Y × Z)) :=
    f ij.1 ij.2 ((w.1.1,w.2.1),w.1.2) * sel ij.1 ij.2 ((w.1.1,w.2.1),w.1.2) *
      if w.1.2 = w.2.2 then (1:ℚ) else 0
  have l : A.Local ((L.prod M).prod N) (fun w => ((w.1.1,w.2.1),w.1.2)) :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩
  have l₁ : A.Local N (fun w => w.1.2) := fun _ _ _ h => h.1.2
  have l₂ : A.Local N (fun w => w.2.2) := fun _ _ _ h => h.2.2
  have hg (ij) : PureK k A (g ij) :=
    (((hf _ _).mul (hs _ _)).pull l).mul (OAI.NumberTheory.RankCircuits.Modular.Pure.eq l₁ l₂)
  refine ⟨fun w => (∑ i, f i (pick i w.1.2) ((w.1.1,w.2.1),w.1.2)) *
      if w.1.2 = w.2.2 then 1 else 0,
    ⟨_, inferInstance, g, by simpa, hg, ?_⟩, ?_⟩
  · intro w
    rw [Fintype.sum_prod_type]
    simp [g, sel, mul_ite]
  · rintro ⟨x,z⟩
    rw [applyK_eq, Fintype.sum_prod_type]
    simp only [tag, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq,
      ← mul_assoc, ← Finset.sum_mul]
    rw [← sub_mul, mul_comm]
    by_cases h : v z = 0
    · rw [h, zero_mul]; exact Error.zero
    apply Error.mul_left (hv z)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact he z h x

end Twist
end OAI.NumberTheory.EllipticRank.Star
