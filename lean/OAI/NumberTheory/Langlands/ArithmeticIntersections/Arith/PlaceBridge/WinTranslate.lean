module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Win
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.TranslateWindow

/-!
# Window translation on a passage
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open scoped Ac

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith} {p : Passage U R S}
  {A : ∀ i, (R i).Bundle} {B : S.Bundle}
  {v : ∀ i, (R i).Place} {w : S.Place}
  (br : PlaceBridge p v w) (q : Bridge p A B) {a b c d : ℝ}

include br q in
/-- Arbitrary window subobject families come from reducing integral
arrows with bridged source. -/
theorem exists_windows (V : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    ∃ C D, ∃ (_ : Bridge p C D) (f : ∀ i, Mor (C i).obj (A i).obj),
      V = fun i => (((v i).reduce a b).map (f i)).range := by
  let T i := ((v i).proj a b (A i).obj).pull (V i)
  let E i := Bridge.subBundle ((A i).tensor ((v i).lineBundle b)) (T i)
  let C i := (E i).tensor ((v i).lineBundle (-b))
  have ui : UI U E := br.win_ui q a b V
  have he (i) : ∃ f : Mor (C i).obj (A i).obj, V i = (((v i).reduce a b).map f).range := by
    let e : IsoA ((v i).shift b (C i).obj) (T i).obj :=
      ((v i).shiftMul (neg_add_cancel _) (T i).obj).trans ((v i).shiftUnit _)
    obtain ⟨f, hf⟩ := (v i).shift_full b (e.hom ≫ₐ (T i).incl)
    refine ⟨f, ?_⟩

    rw [← ((v i).proj_epic a b (C i).obj).range_seq, ← Place.proj_nat, hf,
      Mor.range_seq, e.hom_epic.range_seq, Sb.range_incl]
    exact ((v i).proj_epic a b _).push_pull _ |>.symm
  choose f hf using he
  exact ⟨C, _, (p.bridge ui).tensor (br.line (-b)), f, funext hf⟩

private theorem translate_range {X Y : S.C} (f : Mor X Y)
    (h : width a b = width c d) :
    w.translate h Y (((w.reduce a b).map f).range) =
      ((w.reduce c d).map f).range := by
  rw [← Mor.push_top, w.translate_push, map_top, Mor.push_top]

theorem win_translate [GoodModelAPI] (h : width a b = width c d)
    (V : ∀ i, Sb ((v i).reduce a b (A i).obj)) :
    br.win q c d (fun i => (v i).translate h _ (V i)) =
      w.translate h _ (br.win q a b V) := by
  obtain ⟨C, D, r, f, rfl⟩ := br.exists_windows q V
  simp only [translate_range]
  rw [br.win_range r, br.win_range r, br.mor_reduce, br.mor_reduce, translate_range]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge
