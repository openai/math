module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedLen
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
public import OAI.NumberTheory.Langlands.ObsDefs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Window specialization as an observation
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} (v : Place R)

namespace Place

theorem redLen_strict (a b : ℝ) : (v.redLen a b).Strict := by
  intro A p q h
  have : IsTorsion (v.red a b A) := (v.isLocal_reduce a b (R.obj A)).isTorsion
  exact div_lt_div_of_pos_right (R.deg_strictMono (X := v.red a b A) h) v.weight_pos

theorem redLen_mono (a b : ℝ) : (v.redLen a b).Mono := by
  intro A p q h
  exact h.eq_or_lt.elim (by rintro rfl; exact le_rfl) (fun e => (v.redLen_strict a b e).le)

theorem redLen_top (a b : ℝ) (A : R.B) :
    v.redLen a b (⊤ : (v.redPP a b).pred A) = width a b * R.rank (R.gen A) := by
  change R.Bundle at A
  change R.deg (⊤ : Sb (v.reduce a b A.obj)).obj / v.weight = _
  rw [R.deg_top, v.deg_reduce, mul_assoc, mul_div_cancel_left₀ _ v.weight_pos.ne']
  exact congrArg (width a b * ·) (R.rank_iso A.iso)

end Place

namespace Specialization

variable {v} (s : Specialization v) [s.Good]

theorem redLen_ppSp (a b : ℝ) {A : R.B} (p : R.gen.pp.pred A) :
    v.redLen a b (s.ppSp a b p) = width a b * R.rank (Sb.obj p) :=
  Good.len_sp' (s := s) a b A p

@[simp] theorem ppSp_bot (a b : ℝ) {A : R.B} :
    s.ppSp a b (⊥ : R.gen.pp.pred A) = ⊥ := by
  by_contra h
  have lt := v.redLen_strict a b (lt_of_le_of_ne bot_le (Ne.symm h))
  have hb : R.rank (Sb.obj (⊥ : R.gen.pp.pred A)) = 0 := (len R.G).sb_bot (R.gen A)
  rw [RawPP.Length.bot, redLen_ppSp, hb, mul_zero] at lt
  exact lt.false

@[simp] theorem ppSp_top (a b : ℝ) {A : R.B} :
    s.ppSp a b (⊤ : R.gen.pp.pred A) = ⊤ := by
  by_contra h
  have lt := v.redLen_strict a b (lt_of_le_of_ne le_top h)
  have ht : R.rank (Sb.obj (⊤ : R.gen.pp.pred A)) = R.rank (R.gen A) :=
    (len R.G).sb_top (R.gen A)
  rw [redLen_ppSp, ht, v.redLen_top] at lt
  exact lt.false

noncomputable def spMap (a b : ℝ) :
    SpMap R.gen.pp.toRawPP (v.redPP a b).toRawPP where
  sp := s.ppSp a b
  sp_bot := s.ppSp_bot a b
  sp_top := s.ppSp_top a b
  inc {A B} f := Good.push_sp_le' (s := s) a b A B f

theorem spMap_sp (a b : ℝ) {A : R.B} (p : R.gen.pp.pred A) :
    (s.spMap a b).sp p = s.ppSp a b p := rfl

end Specialization
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
