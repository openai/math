module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty.Query.CBasic
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Contract replica error upon grading the spectator -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty

open CategoryTheory.Langlands

open scoped Ac
open Bundle

section ses

variable {C : Ac} [Abel C] [Measured C] {X Y Z : C}
  {i : Mor X Y} {p : Mor Y Z} (h : ShortExactA i p)
include h

private theorem pair_rank (T : Sb Y) :
    rk (i.pull T) + rk (p.push T) = rk T := by
  show (len C).sb _ + (len C).sb _ = _
  rw [(len C).sb_pull, h.1.ker, Length.sb_bot, add_zero, add_comm,
    h.exact.range, Length.sb_push_add]
  rfl

private theorem pair_dist (T U : Sb Y) :
    dist (i.pull T) (i.pull U) + dist (p.push T) (p.push U) ≤ dist T U := by
  have k : p.push (T ⊓ U) ≤ p.push T ⊓ p.push U :=
    le_inf (p.push_mono inf_le_left) (p.push_mono inf_le_right)
  have := pair_rank h (T ⊓ U)
  rw [Mor.pull_inf] at this
  have d {A : C} (s t : Sb A) : dist s t = rk s - rk (s ⊓ t) + (rk t - rk (s ⊓ t)) := by
    change rdist s t = _
    rw [rdist, gap, gap, inf_comm t]
  rw [d, d, d]
  linarith [pair_rank h T, pair_rank h U, rk_mono k]

end ses

section cyl

variable {C : Ac} [Abel C] [Tensor C] [TensorExact C] {X Y Z : C}

private theorem pull_cyl {i : Mor Y Z} (h : i.Monic) (T : Sb X) :
    (X ◁ₐ i).pull ((tRight Z).sub T) = (tRight Y).sub T := by
  have hm := (tLeft_exact T.quot).map_monic h
  rw [(tRight_exact _).sub_eq_ker_proj, (tRight_exact _).sub_eq_ker_proj, ← Mor.ker_seq]
  change (_ ≫ₐ T.proj ▷ₐ Z).ker = _
  rw [wl_seq_wr, ← wr_seq_wl]
  exact hm.ker_seq _

private theorem push_cyl {p : Mor Y Z} (h : p.Epic) (T : Sb X) :
    (X ◁ₐ p).push ((tRight Y).sub T) = (tRight Z).sub T := by
  rw [← Sb.tensor_top, Sb.push_tensor, Mor.aid_push, Mor.push_top, h.range, Sb.tensor_top]

private def other (W : C) (T : Sb (X ⊗ₒ Y)) : Sb ((X ⊗ₒ W) ⊗ₒ Y) :=
  (tSwapRight X Y W).hom.push ((tRight W).sub T)

omit [Abel C] [TensorExact C] in
private theorem square (f : Mor Y Z) (W : C) :
    (X ◁ₐ f) ▷ₐ W ≫ₐ (tSwapRight X Z W).hom =
      (tSwapRight X Y W).hom ≫ₐ (X ⊗ₒ W) ◁ₐ f := by
  rw [tSwapRight_nat, tMap_aid]

private theorem pull_other (f : Mor Y Z) (W : C) (T : Sb (X ⊗ₒ Z)) :
    ((X ⊗ₒ W) ◁ₐ f).pull (other W T) = other W ((X ◁ₐ f).pull T) := by
  have sq := (square (X := X) f W).symm
  rw [IsoA.hom_seq_eq_iff, ← Mor.seq_assoc, eq_comm, IsoA.seq_hom_eq_iff] at sq
  rw [other, other, IsoA.push_eq_pull, IsoA.push_eq_pull,
    ← Mor.seq_pull, ← sq, Mor.seq_pull, (tRight_exact _).sub_pull]
  rfl

private theorem push_other (f : Mor Y Z) (W : C) (T : Sb (X ⊗ₒ Y)) :
    ((X ⊗ₒ W) ◁ₐ f).push (other W T) = other W ((X ◁ₐ f).push T) := by
  rw [other, other, ← Mor.seq_push, ← square, Mor.seq_push, (tRight_exact _).sub_push]
  rfl

end cyl

variable {R : Arith} (q : Query R) {Z : R.G}

private theorem err_left (T : Sb (q.P.gen ⊗ₒ Z)) :
    q.err T = dist ((tRight Z).sub q.X) (other q.W.gen T) / q.W.rank := by
  let e := tAssoc q.P.gen q.W.gen Z
  have g := (WireSys.ofCategory R.G).dist_map_hom e ((tRight Z).sub q.X) (other q.W.gen T)
  change dist (e.hom.push _) (e.hom.push _) = dist (_ : Sb _) _ at g
  rw [← g, other, ← Mor.seq_push, tSwapRight_assoc, Mor.seq_push]
  rfl

theorem Query.err_ses {Y Z' : R.G} {i : Mor Y Z} {p : Mor Z Z'}
    (h : ShortExactA i p) (T : Sb (q.P.gen ⊗ₒ Z)) :
    q.err ((q.P.gen ◁ₐ i).pull T) + q.err ((q.P.gen ◁ₐ p).push T) ≤ q.err T := by
  have g : ShortExactA ((q.P.gen ⊗ₒ q.W.gen) ◁ₐ i) ((q.P.gen ⊗ₒ q.W.gen) ◁ₐ p) :=
    tLeft_exact _ h
  have d := pair_dist g ((tRight Z).sub q.X) (other q.W.gen T)
  rw [pull_cyl h.monic, push_cyl h.epic, pull_other, push_other] at d
  rw [err_left, err_left, err_left, ← add_div]
  exact div_le_div_of_nonneg_right d q.hw.le

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Penalty
