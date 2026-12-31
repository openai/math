module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Peak.Book
public import OAI.NumberTheory.Langlands.Bose.ScalarAPI

/-! Exact premium via finite caps. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Peak

open Tensor Spec.SE Tap Classical

variable {ι Ω A R I J K : Type} [Ring A]

namespace Market

open Bose Scalar

variable [Algebra ℚ A] (w : Market ι A Ω)
  (B : Book ι) {E : Type} (φ : E → Ω) (b : ℝ)
  (r : AffineEnd E) (a : B.J → AffineEnd E)

def cap (n) : Table Ω (Index B.J n 0) :=
  ((Table.single (φ r.1) (fun i => -(r.2 / b * i.val))).prod
    (.pi fun j => .single (φ (a j).1) (fun i => (a j).2 / b * i.val))).prod
    (.single (φ r.1) (fun i => r.2 / b * i.val - 0))

def spot (n) (i : Index B.J n 0) : B.Index × ℕ := (fun j => (i.1.2 j).val, i.1.1.val)

theorem ample [Finite I] (f : I → B.Index × ℕ) :
    ∃ n, ∃ e : I → Index B.J n 0, ∀ i, spot B n (e i) = f i := by
  let u (z : I × Option B.J) := z.2.elim (f z.1).2 (f z.1).1
  obtain ⟨n,hn⟩ := (Set.finite_range u).bddAbove
  have h i j : u (i,j) < n+1 := Nat.lt_succ_of_le (hn (Set.mem_range_self _))
  exact ⟨n, fun i => ((⟨_,h i none⟩,fun j => ⟨_,h i (some j)⟩),0),fun i => rfl⟩

theorem tail_zero (i : Fin (0+1)) : i.val = 0 := by omega

set_option backward.isDefEq.respectTransparency.types false in
public theorem model_sup
    (hx : φ r.1 = w.x) (hl : ∀ j, φ (a j).1 = w.loc (B.offer j).1)
    (hr : r.2 / b = w.rent) (hw : ∀ j, (a j).2 / b = w.weight (B.offer j)) :
    w.premium B = ⨆ n, model w.p φ b r a r 0 n 0 := by
  let F := cap B φ b r a
  let v := scalar A B.model
  have sub (n) : (F n).Sub (w.paper B) (spot B n) := by
    constructor
    · intro z i k
      simp only [paper,page,leg,F,cap,Table.prod,Table.pi,Table.single,Format.prod_eqAt,
        Format.pi_eqAt,Format.single_eqAt,spot,hx,hl,Fin.val_inj,
        show i.2 = k.2 by omega, implies_true,and_true]
      exact and_comm
    · intro i
      simp only [paper,page,leg,F,cap,Table.prod,Table.pi,Table.single,spot,tail_zero,hw,hr,
        Nat.cast_zero,mul_zero,sub_zero,add_zero,neg_mul]
      rw [add_comm]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_comm ..)
  have eq n : model w.p φ b r a r 0 n 0 = w.rates.cost (F n) (v ∘ spot B n) := by
    have e : v ∘ spot B n = scalar A entry := by
      funext i
      simp only [Function.comp_apply,v,scalar,spot,Book.model,Book.deg,entry,tail_zero,add_zero]
    rw [e,w.rates.scalar_eq]; rfl
  apply le_antisymm
  · apply w.rates.finite
    intro I _ G f hf
    obtain ⟨n,e,he⟩ := ample B f
    apply le_iSup_of_le n
    rw [eq]
    apply w.rates.copy e
    · intro z i j h
      rw [← (sub n).letter,he,he,hf.letter]; exact h
    · intro i; rw [← (sub n).score,he,hf.score]
    · intro i; rw [Function.comp_apply,Function.comp_apply,he]
  · apply iSup_le
    intro n
    rw [eq]
    exact w.rates.sample v (sub n)

end Market
end OAI.NumberTheory.Langlands.BlochKato.TP.Peak
