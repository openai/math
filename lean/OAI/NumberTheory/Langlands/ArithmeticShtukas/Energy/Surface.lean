module

public import OAI.NumberTheory.Langlands.AbelLength
import OAI.NumberTheory.Langlands.MorMetric

/-! Panel presentations and length bookkeeping on a grade overlap. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy

open scoped Ac

variable {A : Ac.{0}} [Abel A]

structure Board (X : A) : Prop where
  factor {Y Z} (f : Mor X Z) (g : Mor Y Z) (h : f.range ≤ g.range) : ∃ e, e ≫ₐ g = f
  cover (U : Sb X) : ∃ e : Mor X X, e.range = U

variable [Measured A] {X Y Z : A}

local notation "ℓ" => len A

theorem Board.trim (p : Board X) (f : Mor X Z) (T : Sb Z) :
    ∃ e : Mor X X, (e ≫ₐ f).range = f.range ⊓ T ∧
      ℓ X - (ℓ).rk e = (ℓ).rk f - (ℓ).sb (f.range ⊓ T) := by
  obtain ⟨e, he⟩ := p.cover (f.pull T)
  refine ⟨e, ?_, ?_⟩
  · rw [Mor.range_seq, he, Mor.push_pull, inf_comm]
  · rw [Length.rk, he, Length.sb_pull, inf_comm]
    linarith [(ℓ).ker_add_rk f]

private theorem pair_fee (f g : Mor X Z) :
    dist f.range g.range ≤ 2 * (ℓ).rk (f - g) := by
  have a := f.gap_push_le_dist g ⊤
  have b := g.gap_push_le_dist f ⊤
  rw [dist_comm g] at b
  rw [Mor.push_top, Mor.push_top, Mor.dist_eq] at a b
  rw [two_mul]
  exact add_le_add a b

theorem grade (u v : Mor X X) (a : Mor X Y) (d : Mor X Z)
    (c : Mor Y Y) (f : Mor Y Z)
    (mono : v.range ⊓ a.ker = u.range)
    (clean : u.range ≤ (d - (a ≫ₐ f)).ker) :
    let R := a.push v.range
    let excess := (ℓ).sb R - (ℓ).sb (R ⊓ c.range)
    let flaw := (ℓ).sb ((d - (a ≫ₐ f)).push v.range)
    let grade := (ℓ).rk v - (ℓ).rk u
    u.range ≤ v.range ∧
    u ≫ₐ d = 0 ∧
    (ℓ).rk (v ≫ₐ d) ≤ grade ∧
    (ℓ).sbDist (v ≫ₐ d).range (c ≫ₐ f).range ≤
      (ℓ).rk c - grade + 2 * (excess + flaw) := by
  have hu : u.range ≤ v.range := mono.ge.trans inf_le_left
  have kill := Mor.range_le_ker_iff.mp (mono.ge.trans inf_le_right)
  rw [Mor.range_le_ker_iff, Mor.seq_sub, ← Mor.seq_assoc,
    kill, Mor.zero_seq, sub_zero] at clean
  refine ⟨hu, clean, ?_, ?_⟩
  · have i := (ℓ).sb_mono (le_inf hu (Mor.range_le_ker_iff.mpr clean))
    unfold Length.rk
    rw [Mor.range_seq]
    linarith [(ℓ).sb_push_add d v.range]
  · rw [← Sb.dist_eq]
    refine ((dist_triangle _ _ _).trans
      (add_le_add (pair_fee _ ((v ≫ₐ a) ≫ₐ f)) le_rfl)).trans ?_
    rw [Mor.seq_assoc]

    rw [← Mor.seq_sub, ← Mor.seq_assoc, Mor.range_seq, Mor.range_seq, Mor.range_seq]
    refine (add_le_add le_rfl (f.dist_push_le _ _)).trans ?_
    rw [Sb.dist_eq]
    unfold Length.sbDist Length.rk
    rw [Mor.range_seq, ← mono]
    linarith [(ℓ).sb_push_add a v.range, (ℓ).modular (a.push v.range) c.range]

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Energy
