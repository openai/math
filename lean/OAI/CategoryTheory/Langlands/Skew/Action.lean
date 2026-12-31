module

public import OAI.CategoryTheory.Langlands.Skew.Tensor
public import OAI.NumberTheory.Langlands.DepthOverlap
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.EquivExact
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Passive tensor on a window

Action by a bundle on a module of depth bounded by the width, measured
by profile multiplicativity. Transport of profile statements about
images of cylinders (e.g., by projections) to shifted windows.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

variable {M : Model} {d b : ℝ≥0} {X Y : M.C}

theorem Model.same {X Y : M.C} (h : ∀ e, M.w.ev e X = M.w.ev e Y) :
    len M.C X = len M.C Y := by simp only [← M.w.mean, h]

theorem Model.separating (M : Model) : Separating M.w.ev where
  nonempty := M.w.μ.nonempty_of_neZero
  sep h k := (len_faithful M.C).sb_eq h (Model.same k)
  law e := {
    tensor := M.w.product e
    kill := fun hx => (killed_tensor _ hx).iso (tBraid _ _)
  }

private theorem replace_profile (B : Bundle M) (e : M.w.Ω) (hy : Killed d Y) :
    M.w.ev e Y * (M.w.ev e).profile (win d B) 0 = M.w.ev e Y * size e B := by
  rcases d.coe_nonneg.eq_or_lt with h | h
  · rw [← (M.w.ev e).h_killed hy, Length.h_nonpos _ h.ge, zero_mul, zero_mul]
  · rw [inside B e le_rfl h]

theorem eval_passive (B : Bundle M) (e : M.w.Ω) (hy : Killed d Y) :
    M.w.ev e (Y ⊗ₒ win d B) = M.w.ev e Y * size e B :=
  ((M.separating.law e).len_flat hy (eval_flat B d e)).trans
    (replace_profile B e hy)

theorem rank_passive (B : Bundle M) (e : M.w.Ω) (hy : Killed d Y) (f : Mor X Y) :
    (M.w.ev e).rk (f ▷ₐ win d B) = (M.w.ev e).rk f * size e B := by
  change (M.w.ev e).sb ((tRight _).map _).range = _
  rw [← (tRight_rightExact _).sub_range, ← Sb.tensor_top,
    (M.separating.law e).cyl hy (eval_flat B d e) f.range]
  exact replace_profile B e (hy.sub f.range)

theorem monic_passive (B : Bundle M) (hy : Killed d Y) {f : Mor X Y} (hf : f.Monic) :
    (f ▷ₐ win d B).Monic := by
  refine (len_faithful M.C).monic_of_rk (Model.same (fun e => ?_))
  change (M.w.ev e).rk (f ▷ₐ win d B) = _
  rw [rank_passive B e hy, eval_passive B e (hy.monic hf), Length.rk_monic _ hf]

/-- Enlarging the passive window does not change the action. -/
theorem wider (B : Bundle M) (hy : Killed d Y) (h : d ≤ b) :
    (Y ◁ₐ down B h).IsIso := by
  have he : (Y ◁ₐ down B h).Epic := (tLeft_rightExact Y).map_epic (down_epic B h)
  refine ((len_faithful M.C).monic_of_rk ?_).isIso he
  rw [Length.rk_epic _ he]
  exact Model.same fun e => (eval_passive B e hy).trans
    (eval_passive B e (hy.mono (NNReal.coe_le_coe.mpr h))).symm

/-- Profile of a subobject. -/
def see (e : M.w.Ω) (S : Sb X) : ℝ → ℝ := (M.w.ev e).profile S.obj

theorem see_range (e : M.w.Ω) {f : Mor X Y} (hf : f.Monic) (t : ℝ) :
    see e f.range t = (M.w.ev e).profile X t :=
  (M.w.ev e).profile_iso (f.range.incl_monic.iso hf f.range.range_incl) t

variable {A B C : Bundle M}

/-- Image under `f`, in the width-`d` window, of a subobject tensored
with the passive bundle `B`. -/
def screen (f : Mor (A ⊗ₒ B) C) (S : Sb (win d A)) : Sb (win d C) :=
  ((win d).map f).push (S.tensor (⊤ : Sb (win d B)))

/-- Version of `screen` in a shifted window. -/
def Shift.screen (s : Shift M) (f : Mor (A ⊗ₒ B) C) (S : Sb (s.F (win d A))) :
    Sb (s.F (win d C)) :=
  ((s.swap (win d A) (win d B)).hom ≫ₐ s.F.map ((win d).map f)).push (S.tensor (⊤ : Sb (win d B)))

theorem Shift.see_sub (s : Shift M) (e : M.w.Ω) (S : Sb X) (t : ℝ) :
    see e (s.F.sub S) t = see e S t :=
  (see_range e (s.eqv.exact.map_monic S.incl_monic) t).trans (s.profile e S.obj t)

theorem Shift.swap_push (s : Shift M) (S : Sb X) (Y : M.C) :
    (s.swap X Y).hom.push ((s.F.sub S).tensor ⊤) = s.F.sub (S.tensor ⊤) := by
  let a : AI (s.F.seq (tRight Y)) ((tRight Y).seq s.F) :=
    ⟨fun X => s.swap X Y, fun f => s.natural f (aid Y)⟩
  rw [Sb.tensor_top, Sb.tensor_top, ← s.eqv.exact.seq_sub,
    ← s.eqv.exact.rightExact.seq_sub]
  exact a.push_sub S

theorem Shift.transport (s : Shift M) (e : M.w.Ω) (f : Mor (A ⊗ₒ B) C) (t : ℝ)
    (R : ℝ → ℝ → Prop)
    (h : ∀ S : Sb (win d A), R (see e S t) (see e (Skew.screen f S) t)) :
    ∀ S : Sb (s.F (win d A)), R (see e S t) (see e (s.screen f S) t) := by
  intro S
  obtain ⟨S, rfl⟩ := s.eqv.sub_surjective S
  rw [Shift.screen, Mor.seq_push, s.swap_push, ← s.eqv.exact.sub_push, s.see_sub, s.see_sub]
  exact h S

end OAI.CategoryTheory.Langlands.Skew
