module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.SharpWindow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowMonic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EdgeLocal

/-!
# Tail of a reduced isogeny

If a sharp isogeny has depth bounded by `d`, its preimage on a large
window reflects specialized cuts after removing the initial duration `d`.
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {v : R.Place} (s : Specialization v) [s.Good]
variable {a b c d : ℝ} {A B : R.Bundle}

private lemma raise_pull (hd : 0 ≤ d) (hb : a + d ≤ b) (U : A.Cut) :
    ((v.reduce a b).map (v.raise d A.obj)).pull (s.sp a b (A.shift v d) U) =
      (v.slide a b (a+d) b A.obj).pull (s.sp (a+d) b A U) := by
  let B := A.shift v d
  let f : Mor _ (v.reduce a b B.obj) := (v.reduce a b).map (v.raise d A.obj)
  have h₁ : a ≤ a + d := by linarith
  have h₂ : a ≤ b - d := by linarith
  have h₃ : b - d ≤ b := by linarith
  have ker : f.ker = (v.slide a b (a+d) b A.obj).ker := by
    rw [← (v.slide_exact h₁ hb _).range, ← (v.proj_epic _ _ _).range_seq (v.slide a _ a _ _),
      v.proj_slide le_rfl hb]
    exact v.ker_reduce_raise hd hb _
  have ran : f.range = (v.slide a (b-d) a b B.obj).range := by
    rw [← (v.proj_epic _ _ _).range_seq (v.slide ..), v.proj_slide le_rfl h₃]
    exact v.range_reduce_raise hd ..
  have eq : f.push (s.sp a b A U) = f.push (f.pull (s.sp a b B U)) := by
    rw [Mor.push_pull]
    apply eq_of_le_of_rk_ge
    · exact le_inf (s.push_sp_le a b A B _ (by
        rw [v.map_raise hd, Mor.aid_push])) (Mor.push_le_range ..)
    rw [ran, ← s.slide_prefix_push_sp h₂ h₃, rk_sb, rk_sb,
      R.deg_push_of_monic (v.slide_prefix_monic h₂ h₃ _), R.deg_push f,
      ker, ← R.deg_push, s.slide_suffix_push_sp h₁ hb, s.deg_sp, s.deg_sp]
    rw [show width a (b-d) = width (a+d) b by unfold width; ring_nf]
  change f.pull (s.sp a b B U) = _
  rw [← s.slide_suffix_push_sp h₁ hb, Mor.pull_push, ← ker, ← Mor.pull_push,
    eq, Mor.push_pull, Mor.pull_inf, Mor.pull_range, inf_top_eq]

public theorem Specialization.pull_sp_sharp (hd : 0 ≤ d)
    (hc : a+d = c) (hb : c ≤ b) (U : A.Cut)
    (f : Mor A.obj B.obj) (iso : (R.η.map f).IsIso) (cap : v.CapturesLoss f d) :
    ((v.reduce a b).map f).pull (s.sp a b B ((A.map B f).push U)) ≤
      (v.slide a b c b A.obj).pull (s.sp c b A U) := by
  subst c
  obtain ⟨g,hg,-⟩ := cap.exists_tail iso hd
  rw [← raise_pull s hd hb, ← hg, AF.map_seq, Mor.seq_pull]
  apply Mor.pull_mono
  rw [← Mor.push_le_iff]
  refine s.push_sp_le a b B (A.shift v d) g ?_
  rw [← Mor.seq_push, ← Bundle.map_seq, hg, v.map_raise hd, Mor.aid_push]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
