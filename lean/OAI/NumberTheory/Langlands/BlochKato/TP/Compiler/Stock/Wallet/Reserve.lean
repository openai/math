module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Trade

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Extracting residual terms using a reserve

To extract factors u,v paid in an ordinary wallet, open a reserve:
earn a bonus (negative debt) for explicitly exhibiting those factors. As
long as the ordinary wallet does not admit negative debt, that bonus
guarantees factors in each term of an expansion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Wallet

variable {ι R : Type} [CommSemiring R]
variable (W : Purse ι R) (u v : R) (c : Cost ι)

def retained (x : R) (b : Cost ι) : Prop :=
  ∃ y a, W.has y a ∧ ∃ i j : ℕ,
    x = u^i * v^j * y ∧ b = (i+j) • c + a

/-- Usually set c = fee − debt(price). -/
def reserve : Purse ι R :=
  span (retained W u v c)
    (.single ⟨1, 0, W.one, 0, 0, by simp, by simp⟩ le_rfl)
    (by
      rintro _ _ _ _ ⟨_,_,hx,i,j,rfl,rfl⟩ ⟨_,_,hy,k,l,rfl,rfl⟩
      refine .single ⟨_,_,W.mul hx hy,i+k,j+l,?_,?_⟩ le_rfl
      · rw [mul_mul_mul_comm, pow_add, pow_add, mul_mul_mul_comm (u^i)]
      · rw [add_add_add_comm, ← add_nsmul, add_add_add_comm i])

variable {W u v c}

lemma le_reserve : W ≤ reserve W u v c := by
  intro x b hx
  exact Cone.single ⟨x,b,hx,0,0,by simp,by simp⟩ le_rfl

lemma reserve_left : (reserve W u v c).has u c :=
  Cone.single ⟨1,0,W.one,1,0,by simp,by simp [one_nsmul]⟩ le_rfl

lemma reserve_right : (reserve W u v c).has v c :=
  Cone.single ⟨1,0,W.one,0,1,by simp,by simp [one_nsmul]⟩ le_rfl

private lemma take_split {i j d k : ℕ} (hk : 0 < k) (h : (d+1)*k ≤ i+j) :
    ∃ l : Fin (d+1), l.val*k ≤ i ∧ (d-l.val)*k ≤ j := by
  by_cases hd : d ≤ i/k
  · exact ⟨⟨d,Nat.lt_succ_self _⟩,(Nat.le_div_iff_mul_le hk).mp hd,by simp⟩
  refine ⟨⟨i/k,by omega⟩,(Nat.le_div_iff_mul_le hk).mp le_rfl,?_⟩
  change (d-i/k)*k ≤ j
  have hi : i < (i/k + 1)*k := (Nat.div_lt_iff_lt_mul hk).mp (by omega)
  have he : (d+1)*k = (d-i/k)*k + (i/k+1)*k := by
    rw [← add_mul]
    congr 1
    omega
  omega

lemma reserve_extract {x : R} {fee b : Cost ι} {p : ℝ} (hp : 0 < p)
    (ok : ∀ y a, W.has y a → y ≠ 0 → 0 ≤ a.2.2)
    (hu : W.has u fee) (hv : W.has v fee) (hf : fee.2.2 = 0)
    (hx : (reserve W u v (fee - debt p)).has x b)
    (d k : ℕ) (hk : 0 < k) (hb : b.2.2 ≤ -(((d+1)*k : ℕ) : ℝ) * p) :
    ∃ r : Fin (d+1) → R,
      x = ∑ l : Fin (d+1), u^(l.val*k) * v^((d-l.val)*k) * r l ∧
      ∀ l, ∃ a : ℝ, W.has (r l) (b - (d*k) • fee + debt a) := by
  change Cone (retained W u v (fee - debt p)) x b at hx
  induction hx with
  | zero =>
    exact ⟨fun _ => 0, by simp, fun _ => ⟨0,W.zero _⟩⟩
  | add _ _ ia ib =>
    obtain ⟨r,er,hr⟩ := ia hb
    obtain ⟨s,es,hs⟩ := ib hb
    refine ⟨fun l => r l + s l, by simp [er, es, mul_add, Finset.sum_add_distrib], ?_⟩
    intro l
    obtain ⟨a,ha⟩ := hr l
    obtain ⟨a',ha'⟩ := hs l
    exact ⟨max a a', W.add (W.mono ha (add_le_add le_rfl (debt_mono (le_max_left ..))))
      (W.mono ha' (add_le_add le_rfl (debt_mono (le_max_right ..))))⟩
  | @single _ _ b h hle =>
    obtain ⟨y,a,hy,i,j,rfl,rfl⟩ := h
    by_cases hy0 : y = 0
    · exact ⟨fun _ => 0, by simp [hy0], fun _ => ⟨0,W.zero _⟩⟩
    have hi : (d+1)*k ≤ i+j := by
      have h₁ := hle.2.2.trans hb
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, hf, debt, nsmul_eq_mul] at h₁
      rw [← Nat.cast_le (α := ℝ), ← mul_le_mul_iff_left₀ hp]
      linarith only [ok _ _ hy hy0, h₁]
    obtain ⟨l,h₁,h₂⟩ := take_split hk hi
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le h₁
    obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le h₂
    have he : i+j = d*k+(r+s) := by
      rw [hr,hs,add_add_add_comm,← add_mul,Nat.add_sub_of_le (Nat.lt_succ_iff.mp l.isLt)]
    refine ⟨fun t => if t = l then u^r * v^s * y else 0, ?_, ?_⟩
    · dsimp only
      rw [Finset.sum_eq_single l]
      · rw [hr,hs,ite_eq_left rfl,pow_add,pow_add,mul_mul_mul_comm,mul_assoc]
      · intro t _ ht; rw [ite_eq_right ht,mul_zero]
      · simp
    · intro t
      refine ⟨((i+j : ℕ) : ℝ)*p,?_⟩
      dsimp only
      split
      · apply W.mono (W.mul (W.mul (W.pow hu r) (W.pow hv s)) hy)
        rw [debt_nsmul, ← sub_le_iff_le_add, le_sub_iff_add_le, ← add_nsmul]
        convert hle using 1
        rw [nsmul_sub, add_comm _ ((d*k) • fee), ← add_sub_assoc, ← add_assoc,
          ← add_nsmul, ← he, add_sub_right_comm]
      · exact W.zero _

end OAI.NumberTheory.Langlands.BlochKato.TP.Compiler.Stock.Wallet
