module

public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.RefineCharge
public import OAI.NumberTheory.BSD.RADCOM.C05.Frames.Tactic

@[expose] public section
noncomputable section

open Filter
open scoped RealInnerProductSpace Topology

namespace OAI.NumberTheory.BSD.RADCOM.Frames

open OAI.NumberTheory.BSD.RADCOM.Gauss OAI.NumberTheory.RankCircuits.Growth



open Room Arena

variable {κ : Bool → ℝ} (u : Line)
  {A : ℕ → Arena κ} [∀ n, (A n).Valid]
  (h : ∀ n, (A n).Grade) (X : ∀ n, (A n).T) (hX : ∀ n, (A n).good (X n))
  {ι : Type*}

theorem Line.small {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (h : u.g f ≤ᵢ 0) :
    u.g f ≺ 1 := by gtrop u [hf,h]

theorem Line.bdd {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    {b : u.K} (hb : b ≼ 1) (le : u.g f ≤ᵢ b) : u.g f ≼ 1 := by
  gtrop u [hf,hb,le]

theorem Line.bdd_of_le {f g : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (le : ∀ n, f n ≤ g n) (hg : u.g g ≼ 1) : u.g f ≼ 1 :=
  u.bdd hf hg (.of_le (u.le le))

include hX

private theorem simul_aux
    (a b : ∀ n, ((A n).room (h n)).F)
    (y : ι → ∀ n, ((A n).room (h n)).F)
    (yn : ∀ i, u.g (fun n => ‖y i n‖) ≼ 1)
    (ys : ∀ i, 0 ≤ᵢ u.g (fun n =>
      (A n).score (h n) (X n) (a n) (b n) 0 (y i n)))
    (sl : u.g (fun n => ‖(A n).opt (h n) (X n) (a n) (b n) 0‖) ≺ 1)
    (s : Finset ι) :
    ∃ h' : ∀ n, (A n).Grade, ∃ m : ∀ n, (A n).Move (h n) (h' n),
      u.g (fun n =>
        ‖(A n).opt (h' n) (X n) ((m n).tr (a n)) ((m n).tr (b n)) 0‖) ≺ 1 ∧
      ∀ i ∈ s, u.g (fun n => ((A n).room (h' n)).off ((m n).tr (y i n))) ≺ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨h, fun n => .refl _, sl, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨h',m,sl',done'⟩ := ih
    let a' n := (m n).tr (a n)
    let b' n := (m n).tr (b n)
    let z n := (m n).tr (y i n)
    have small : u.g (fun n =>
        dist ((A n).opt (h' n) (X n) (a' n) (b' n) (z n)) (z n)) ≺ 1 := by
      gtrop +zetaDelta u [
        fun n => (A n).dist_charge (h' n) (hX n) (a' n) (b' n) (z n),
        fun n => (m n).score_tr_zero (hX n) (a n) (b n) (y i n), yn i, ys i, sl'
      ] with [Move.norm_tr]
    choose h'' q hs hd using fun n =>
      (A n).one_more (h' n) (hX n) (a' n) (b' n) (z n) (Line.tiny_pos n)
    refine ⟨h'',fun n => (m n).trans (q n), u.small (fun _ => nn _) ?_, fun j hj =>
      u.small (fun _ => off_nn _) ?_⟩
    · apply (AlmostLE.of_le (u.le hs)).trans
      gtrop u [small]
    · rcases Finset.mem_insert.mp hj with rfl | hj'
      · apply (AlmostLE.of_le (u.le hd)).trans
        gtrop u [small]
      · refine (AlmostLE.of_le (u.le fun n => (q n).off_tr ((m n).tr (y j n)))).trans ?_
        trop only [done' j hj']

variable [Fintype ι]

/-- Simultaneous refinement for a finite list, uncharged. -/
theorem simul
    (y : ι → ∀ n, ((A n).room (h n)).F)
    (yn : ∀ i, u.g (fun n => ‖y i n‖) ≼ 1)
    (ys : ∀ i, 0 ≤ᵢ u.g (fun n => (A n).d (h n) (y i n) (X n)))
    (sl : u.g (fun n => ‖(A n).G (h n) (X n)‖) ≺ 1) :
    ∃ h' : ∀ n, (A n).Grade, ∃ m : ∀ n, (A n).Move (h n) (h' n),
      u.g (fun n => ‖(A n).G (h' n) (X n)‖) ≺ 1 ∧
      ∀ i, u.g (fun n => ((A n).room (h' n)).off ((m n).tr (y i n))) ≺ 1 := by
  simpa only [G, Move.tr_zero, Finset.mem_univ, true_implies] using
    simul_aux u h X hX (fun _ => 0) (fun _ => 0) y yn
      (fun i => by simpa only [score_zeros] using ys i) sl Finset.univ

theorem simul_charge
    (a : ∀ n, ((A n).room (h n)).F)
    (b q : ι → ∀ n, ((A n).room (h n)).F)
    (t : ℕ → ℝ) (ht : ∀ n, 0 < t n) (ht' : u.g t ≺ 1)
    (hq : ∀ i, u.g (fun n => ‖q i n‖) ≼ 1)
    (hd : ∀ i n, dist (b i n) (a n) ≤ t n * ‖q i n‖) :
    ∃ h' : ∀ n, (A n).Grade, ∃ m : ∀ n, (A n).Move (h n) (h' n),
      u.g (fun n => ‖(A n).G (h' n) (X n)‖) ≤ᵢ
        u.g (fun n => dist ((A n).Y (h n) (X n) (a n)) (a n)) ∧
      ∀ i, u.g (fun n => ((A n).room (h' n)).off ((m n).tr (q i n)) ^ 2) ≤ᵢ
        2 * u.g (fun n => (A n).drop (h n) (X n) (a n) (b i n) (q i n) (t n)) := by
  let p n := ((A n).anchor (h n) (hX n) (a n) (ht n)).some
  have nv i : u.g (fun n => ‖(p n).V (b i n)‖) ≼ 1 := by
    refine u.bdd_of_le (fun _ => nn _) (fun n => (p n).norm_V (hX n) (ht n) (hd i n)) ?_
    gtrop u [hq i,ht']
  obtain ⟨h',m,sl,hv⟩ := simul_aux u (fun n => (p n).h') X hX
    (fun n => (p n).fst) (fun n => (p n).snd)
    (fun i n => (p n).V (b i n)) nv
    (fun i => by gtrop u [fun n => (p n).score_V (hX n) (ht n) (hd i n), hq i, ht'])
    (u.small (fun _ => nn _) (by gtrop u [fun n => (p n).slope (hX n), ht']))
    Finset.univ
  refine ⟨h',fun n => (p n).m.trans (m n),?_,fun i => ?_⟩
  · gtrop u [fun n => (p n).undo (hX n) (m n), sl,ht']
  · let d n := dist ((p n).V (b i n)) ((p n).m.tr (q i n))
    have db : u.g d ≼ 1 := by
      refine u.bdd_of_le (fun _ => dist_nonneg) (fun n => dist_le ..) ?_
      gtrop u [nv i,hq i] with [Move.norm_tr]
    let e n := ((A n).room (h' n)).off ((m n).tr ((p n).V (b i n)))
    have he : u.g e ≺ 1 := hv i (Finset.mem_univ _)
    calc
      _ ≤ u.g (fun n => (d n + e n)^2) := by
        refine u.le fun n => pow_le_pow_left₀ (off_nn _) ?_ 2
        apply (off_tri _ ((m n).tr ((p n).V (b i n)))).trans
        rw [dist_comm]
        exact add_le_add ((m n).dist_tr ..) le_rfl
      _ ≈ᵢ u.g d ^ 2 := by gtrop u [db,he] with [add_sq]
      _ ≤ᵢ _ := by
        unfold d
        gtrop u [fun n => (p n).dist_V (hX n) (ht n) (hd i n), hq i, ht']

end OAI.NumberTheory.BSD.RADCOM.Frames
