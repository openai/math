module

public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab.TuneWalk
public import OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Board.Sash

/-!
# Additional geometric radii for the lab
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


open Real Filter Local

abbrev dotHeight (b : Board) := (8/b.τ)*exp b.maxLag

structure Rider (p : ℕ) [Fact p.Prime] (b : Board) : Prop extends b.Fine where
  placed : (panel p b).Placed b
  reach : Loaded b
  coversFull : p * b.maxRoot ≤ b.C
  coversDot : p * dotHeight b ≤ b.a
  half : 8*b.τ ≤ 1/2

variable (p : ℕ) [Fact p.Prime] {b : Board}

lemma rider : ∀ᶠ b in boards, Rider p b := by
  filter_upwards [Board.fine, panel_placed p, loaded,
    boards_C (fun t m _ H => p * (exp (3*(m*t)+1) * (3*H))),
    boards_a (fun t m => p * ((8/t)*exp (3*(m*t)+1)))]
      with b f pl ld bf bd
  refine ⟨f,pl,ld,bf.le,bd.le,?_⟩
  linarith [f.narrow, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

namespace Rider

variable {p} (r : Rider p b)

abbrev walk := boardWalk r.placed r.toReady

include r

lemma dotPos : 0 < dotHeight b := mul_pos (div_pos (by norm_num) r.pos) (exp_pos _)

variable {J : Finset ℕ} (e : Edge J)

lemma lo : -b.center e - 1/2 ≤ b.start e := by
  unfold Board.start
  linarith [r.half]

lemma hi : b.stop e ≤ -b.center e + 1/2 := by
  unfold Board.stop
  linarith [r.half]

omit r in
lemma log_two : Real.log 2 ≤ Real.log p :=
  Real.log_le_log (by norm_num) (by exact_mod_cast (Fact.out : p.Prime).two_le)

lemma short : b.stop e - b.start e < Real.log p :=
  (r.len_lt e).trans_le log_two

lemma ratio : exp b.τ < p :=
  (Real.exp_lt_exp.mpr ((by linarith [r.narrow,r.pos] : b.τ < Real.log 2).trans_le
    log_two)).trans_eq (Real.exp_log (by exact_mod_cast (Fact.out : p.Prime).pos))

end Rider

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
