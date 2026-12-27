module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.One
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya.Shear

/-!
Imposing several horizontal tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya

open Set MeasureTheory
open scoped ENNReal

open Real Function

variable {ι : Type}

def mask (Q : Box ι) (s : Finset ι) : Output ι := bit {x | ∀ j ∈ s, x j ∈ (Q j).set}

def areaOf (Q : Box ι) (s : Finset ι) := ∏ j ∈ s, (Q j).len

variable [DecidableEq ι] {v : ι}

private lemma pull_mask (Q : Box ι) (S : Strip v) (hS : 0 < S.H) (s : Finset ι) (j : ι) :
    S.pull j (mask Q s) (panel (Q j)) = bit S.set * mask Q (insert j s) := by
  ext x
  simp only [Strip.pull,panel,gap_apply,constant_apply,S.y_le hS,mul_one,mul_zero,add_zero,
    Pi.mul_apply,mask,bit,indicator,_root_.Set.mem_ofPred_eq,Finset.forall_mem_insert,S.mem]
  split_ifs <;> grind

variable [Fintype ι]

private lemma several {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ)
    (one : ∀ I : Window, 0 < I.len → Patch (panel I) c (1/I.len^2) δ)
    (Q : Box ι) (pos : ∀ i, 0 < (Q i).len)
    {s : Finset ι} (hv : v ∉ s)
    {B : Box ι} (bv : B v = whole) (hb : ∀ i ∈ s, B i = whole)
    (S : Strip v) :
    Cover B S.set (bit S.set * mask Q s) (2*c^s.card)
      (size B * S.H * (δ * s.card / areaOf Q s ^ 2)) := by
  induction s using Finset.induction_on generalizing B S with
  | empty =>
    rw [show mask Q ∅ = 1 by ext; simp [mask,bit],mul_one]
    exact Cover.exact_ S.ridge (by simp) (fun x hx => by simp [bit,hx]) (by simp)
  | @insert j s hj ih =>
    rcases S.nn.eq_or_lt with e|hS
    · rw [show S.set = ∅ by ext; simp [S.mem,← e],
        show bit (∅ : Set (ι → ℝ)) = 0 by ext; simp [bit],zero_mul]
      exact Cover.zero (by positivity) (by simp [← e])
    have hjv : j ≠ v := by grind
    have bj := hb j (Finset.mem_insert_self ..)
    have hp : 0 < areaOf Q s := Finset.prod_pos fun _ _ => pos _
    rw [← pull_mask Q S hS,Finset.card_insert_of_notMem hj]
    refine (S.impose hS hjv bv bj (c := 2*c^s.card)
      (e := δ * s.card / areaOf Q s ^ 2) (by positivity) (by positivity)
      (fun I K => ih (by grind) (by rwa [update_of_ne hjv.symm])
        (fun i hi => by rw [update_of_ne (by grind)]; exact hb i (by grind)) K)
      (one _ (pos j))).mono (le_of_eq (by ring)) ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (size_nn _) S.nn)
    have hp' : 0 < areaOf Q (insert j s) := Finset.prod_pos fun _ _ => pos _
    have hl : areaOf Q (insert j s) ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => Window.len_nn _) (fun _ _ => Window.len_le _)
    have ht : δ ≤ δ / areaOf Q (insert j s)^2 :=
      (le_div_iff₀ (by positivity)).mpr
        (mul_le_of_le_one_right hd.le (by nlinarith))
    apply le_trans (add_le_add_left ht _)
    rw [show areaOf Q (insert j s) = (Q j).len * areaOf Q s from Finset.prod_insert hj]
    push_cast
    apply le_of_eq
    rw [mul_pow]
    ring

private lemma size_pos {Q : Box ι} (hp : 0 < size Q) (i : ι) : 0 < (Q i).len := by
  rcases (Q i).len_nn.eq_or_lt with e|e
  · rw [size,← Finset.prod_erase_mul _ _ (Finset.mem_univ i),← e] at hp
    simp at hp
  exact e

private lemma precision {k ε P : ℝ} (hk : 1 ≤ k) (he : 0 < ε) (hp : 2 ≤ P)
    (hk' : P * ε = k) :
    12*tiny P * k / (ε/2)^2 ≤ ε/2 := by
  have h : 96*k ≤ P^12 * ε^3 := calc
    _ ≤ P^9*k^3 := by
      gcongr
      · exact (by norm_num : (96:ℝ) ≤ 2^9).trans (by gcongr)
      · exact le_self_pow₀ hk (by decide)
    _ = _ := by rw [← hk']; ring
  rw [tiny]
  field_simp
  linarith

theorem boxes_real :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [Nonempty ι]
      (Q : Box ι) (ε : ℝ), 0 < ε → ε < 1/2 →
      ∃ (n : ℕ) (f : Output ι), Ridge n f ∧
        1 + (n:ℝ) ≤ exp (((Fintype.card ι:ℝ) / ε)^C) ∧
        wrong (bit (region Q)) f ≤ ε/2 := by
  classical
  obtain ⟨C,one⟩ := one_test
  refine ⟨C+3, by omega, ?_⟩
  intro ι _ _ Q ε he he'
  let k : ℝ := Fintype.card ι
  have hk : 1 ≤ k := by unfold k; exact_mod_cast Fintype.card_pos (α := ι)
  let P := k / ε
  have kp : P * ε = k := div_mul_cancel₀ _ he.ne'
  have hp : 2 ≤ P := (le_div_iff₀ he).mpr (by linarith)
  have hd : 0 < 12*tiny P := by unfold tiny; positivity
  by_cases hs : size Q ≤ ε/2
  · refine ⟨0,0,Ridge.zero,by simpa using one_le_exp_iff.mpr (show 0 ≤ P^(C+3) by positivity),?_⟩
    have E : {x | bit (region Q) x ≠ 0} = region Q := by ext; simp [bit,indicator]
    unfold wrong
    simp only [Pi.zero_apply,E,measureReal_def,measure_region,ENNReal.toReal_ofReal (size_nn Q)]
    exact hs
  have hp' : 0 < size Q := by linarith
  let v : ι := Classical.ofNonempty
  let s := Finset.univ.erase v
  have cs : (s.card:ℝ) ≤ k := by unfold k; exact_mod_cast s.card_le_univ
  have a : 0 < areaOf Q s := Finset.prod_pos fun _ _ => size_pos hp' _
  have a' : ε/2 ≤ areaOf Q s := le_trans (not_le.mp hs).le (by
    rw [size,← Finset.prod_erase_mul _ _ (Finset.mem_univ v)]
    exact mul_le_of_le_one_right a.le (Q v).len_le)
  let S : Strip v := ⟨AffineMap.const ℝ _ (Q v).a, fun _ _ => rfl, (Q v).len, (Q v).len_nn⟩
  obtain ⟨n,hn,f,hf,_,u⟩ := several (exp_pos _) hd (one P hp) Q (size_pos hp')
    (s := s) (B := full ι) (Finset.notMem_erase _ _) rfl (fun _ _ => rfl) S
  refine ⟨n,f,hf,?_,?_⟩
  · have t : 1 ≤ exp (P^C)^s.card := one_le_pow₀ (one_le_exp_iff.mpr (by positivity))
    apply le_trans (add_le_add t hn)
    rw [← one_add_mul]
    apply le_trans (mul_le_mul_of_nonneg_right (show (1:ℝ)+2 ≤ exp 2 by
      linarith [add_one_le_exp 2]) (by positivity))
    rw [← exp_nat_mul,← exp_add]
    apply exp_le_exp.mpr
    change _ ≤ P^(C+3)
    have cp : (s.card:ℝ) ≤ P := cs.trans ((le_div_iff₀ he).mpr (by nlinarith))
    have u : P+2 ≤ P^3 := by nlinarith [show 2 ≤ P^2 by nlinarith]
    rw [pow_add]
    nlinarith [one_le_pow₀ (by linarith : 1 ≤ P) (n := C)]
  · have E : bit S.set * mask Q s = bit (region Q) := by
      funext x
      have U : x ∈ S.set ↔ x v ∈ (Q v).set := by
        change _ ∈ Ioc (Q v).a ((Q v).a + (Q v).len) ↔ _
        simp [Window.len,Window.set]
      have T : x ∈ region Q ↔ x ∈ S.set ∧ ∀ j ∈ s, x j ∈ (Q j).set := by
        rw [region_iff,U]
        simp only [s,Finset.mem_erase,Finset.mem_univ,and_true]
        grind
      by_cases h : x ∈ S.set <;> simp [mask,bit,indicator,T,h]
    rw [E,size_full,one_mul] at u
    have e : wrong (bit (region Q)) f = error (full ι) (bit (region Q)) f := by
      refine measureReal_congr ?_
      filter_upwards [full_ae] with x hx
      exact propext (ne_comm.trans (and_iff_right hx).symm)
    rw [e]
    apply le_trans u
    apply le_trans (mul_le_of_le_one_left (by positivity) (Q v).len_le)
    apply le_trans _ (precision hk he hp kp)
    gcongr

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Cube.Kakeya
