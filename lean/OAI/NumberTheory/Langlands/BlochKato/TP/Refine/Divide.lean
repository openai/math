module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Wall
public import OAI.NumberTheory.Langlands.ED.Code.Unary
import OAI.NumberTheory.Langlands.BlochKato.TP.Edges.Bills
import OAI.NumberTheory.Langlands.ED.Code.Grid

/-!
# Refinement of a vanishing bill
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Refine

open ED ED.Torsion ED.Code

open Edges Wall

variable [Division] [TorsionData] [Phases]

private lemma singles {ι : Type} (s : Finset ι) (x : ι → DeckMod) :
    let b : Bill := ∑ i ∈ s, Finsupp.single (x i) 1
    b.total = s.card ∧ theta b = ∏ i ∈ s, thetaBar (-representative (x i)) := by
  classical
  dsimp
  induction s using Finset.induction_on with
  | empty => simp [theta_zero,total_zero]
  | @insert i s hi ih =>
    simp [hi,total_add,total_single,theta_add,theta_single,ih,Nat.add_comm]

variable [UnaryLaws]

private lemma phase_only {u : P} {g} (hg : g ∈ code 0 u) : ∃ c : K0, c • phase u = g := by
  by_cases h : Period u
  · rwa [code_zero h, Submodule.mem_span_singleton] at hg
  · rw [code_zero_of_not h, Submodule.mem_bot] at hg
    exact ⟨0, by simp [hg]⟩

variable [PhaseLaws] [TorsionLaws]

private lemma theta_split {n : ℤ} [NeZero n] (x : P)
    (t : Grid n → P) (ht : Function.Injective (red ∘ t))
    (he : ∀ i, n • red (t i) = red x) :
    ∃ c : K0, c ≠ 0 ∧ ∀ p, thetaBar (-x) (n*p) = c * ∏ i, thetaBar (-t i) p := by
  obtain ⟨g,⟨hg,e⟩,_⟩ := code_div (code_scale (theta_shift (-x)) n) ht (by
    intro i
    apply (TorsionLaws.zero_iff _).mpr
    apply red_eq_zero.mp
    rw [map_add, map_neg, ← zsmul_eq_mul, map_zsmul, he, add_neg_cancel])
  rw [grid_card, mul_one, sub_self] at hg
  obtain ⟨c,rfl⟩ := phase_only hg
  refine ⟨c, ?_, ?_⟩
  · rintro rfl
    have hn : (n : P) ≠ 0 := by exact_mod_cast NeZero.ne n
    have := e ((n:P)⁻¹ * (x + 1/2))
    rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul, add_comm x,
      add_assoc, add_neg_cancel, add_zero] at this
    exact not_period_half ((TorsionLaws.zero_iff _).mp (by simpa using this))
  intro p
  simp only [thetaBar,e,Finset.prod_div_distrib, ← phase_sum_left, Finset.sum_neg_distrib,
    Pi.smul_apply,smul_eq_mul,PhaseLaws.phase_add_left,sub_eq_add_neg]
  have hphase : phase ((n:P) * -x) p = phase (-x) (n*p) := by
    simpa using PhaseLaws.phase_balanced n (-x) p
  rw [hphase,phase_neg_left (∑ i, t i),div_inv_eq_mul]
  rw [div_eq_iff (PhaseLaws.phase_ne _ _)]
  ring

private lemma split_one {n : ℤ} [NeZero n] (u : DeckMod) :
    ∃ b : Bill, Finsupp.single u 1 ≤ b ∧ b.total = n^2 ∧
      ∃ c : K0, c ≠ 0 ∧ ∀ p, theta (Finsupp.single (n • u) 1) (n*p) = c * theta b p := by
  let x := representative (n • u)
  let v := red ∘ grid n x
  let t := representative ∘ v
  have ht : red ∘ t = v := funext (fun _ => red_representative _)
  have ht' : Function.Injective (red ∘ t) := ht.symm ▸ grid_injective x
  obtain ⟨c,hc,e⟩ := theta_split x t ht' (fun i => by
    rw [show red (t i) = v i from congrFun ht i]
    exact grid_red_zsmul x i)
  obtain ⟨bt,thet⟩ := singles Finset.univ v
  refine ⟨∑ i, Finsupp.single (v i) 1, ?_, ?_, c,hc, ?_⟩
  rotate_left 2
  · intro p
    rw [theta_single,thet,Finset.prod_apply]
    exact e p
  · obtain ⟨i, hi⟩ := grid_cover (show n • u = red x from (red_representative _).symm)
    calc
      Finsupp.single u 1 = Finsupp.single (v i) 1 := by rw [show v i = u from hi]
      _ ≤ _ := Finset.single_le_sum
        (fun j _ => show (0 : Bill) ≤ Finsupp.single (v j) 1 from zero_le) (Finset.mem_univ i)
  · simpa [bt] using grid_card (n := n)

theorem split_bill (n : ℕ) (hn : 0 < n) (u : DeckMod) (k : ℕ) :
    ∃ b : Bill, Finsupp.single u k ≤ b ∧ b.total = n^2 * k ∧
      ∃ c : K0, c ≠ 0 ∧ ∀ p, theta (Finsupp.single (n • u) k) (n*p) = c * theta b p := by
  have : NeZero (n : ℤ) := ⟨by omega⟩
  obtain ⟨b,hb,bt,c,hc,e⟩ := split_one (n := n) u
  replace bt : b.total = n^2 := by exact_mod_cast bt
  simp at e
  induction k with
  | zero =>
    exact ⟨0,by simp,by simp [total_zero],1,one_ne_zero,by simp [theta_zero]⟩
  | succ k ih =>
    obtain ⟨d,hd,dt,j,hj,f⟩ := ih
    rw [Finsupp.single_add,Finsupp.single_add]
    refine ⟨d+b,add_le_add hd hb,
      by rw [total_add,dt,bt,Nat.mul_succ],
      j*c,mul_ne_zero hj hc, fun p => ?_⟩
    rw [theta_add,theta_add,Pi.mul_apply,Pi.mul_apply,e,f]
    ring

end OAI.NumberTheory.Langlands.BlochKato.TP.Refine
