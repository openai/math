module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Film
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.CategoryTheory.Langlands.ReductionTensor
import OAI.NumberTheory.Langlands.FBTensorStrict
import OAI.NumberTheory.Langlands.BLTensorGap
import OAI.NumberTheory.Langlands.BL.BLIntervalTensor
import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Gaps of through rectangles, mixed in one spectator direction. -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open CategoryTheory.Langlands

open scoped Ac

private lemma mon_gap {C : Ac} [Abel C] [Measured C] {X Y : C} {f : Mor X Y}
    (h : f.Monic) (x y) : gap (f.push x) (f.push y) = gap x y :=
  le_antisymm (f.gap_push ..) (by
    simpa only [h.pull_push] using f.gap_pull (f.push x) (f.push y))

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [GenericKit.{0}]
  {t : ℝ}

lemma gap_right [Subsingleton (Eval C)] {A B : FB C} (ht : 0 ≤ t)
    (x y : Sb (win t A)) (z : Sb (gen C B)) :
    gap (x.tensor (genRed t z)) (y.tensor (genRed t z)) = gap x y * rk z := by
  obtain ⟨D,_,f,_,e,rfl⟩ := gen_lift_cut z
  have m : ((aid (win t A)) ⊗ₐ (win t).map f).Monic := e.mono.tensor_left A t
  have k : rk ((gen C).map f).range = len C (win 1 D) :=
    ((len (FG C)).rk_monic e.mono.gen).trans (len_gen D)
  rw [genRed_range e.mono,k]
  have h := mon_gap m (x.tensor ⊤) (y.tensor ⊤)
  rw [Sb.push_tensor,Sb.push_tensor,Mor.aid_push,Mor.aid_push,Mor.push_top] at h
  rw [h, ← BL.gap_ofSb (A := A ⊗ₒ D) ht, ← BL.gap_ofSb ht x y,
    BL.ofSb_tensor_top ht,BL.ofSb_tensor_top ht,
    BL.gap_eq_bGap,BL.gap_eq_bGap]
  exact gap_tensor_left _ _ _ _ fun r => evlen_scalar r _

variable [TensorMeasured (FG C)]
  {N : Ac.{0}} [Tensor N] {S : WireSys N}
  (F : TFun N (FB C)) {p : ℕ} [Fact p.Prime] {X Y : N}

@[expose] def mixRect (x : Sb (win t (F X))) (y : Sb (win t (F Y))) :
    Sb (win t (F (X ⊗ₒ Y))) :=
  ((win t).map (F.mul X Y).hom).push (x.tensor y)

omit [LengthComplete C] [GenericKit] [TensorMeasured (FG C)] in
lemma mixRect_mono {x x' : Sb (win t (F X))} {y y' : Sb (win t (F Y))}
    (h : x ≤ x') (k : y ≤ y') : mixRect F x y ≤ mixRect F x' y' :=
  Mor.push_mono _ (Sb.tensor_mono h k)

variable {F} (f : Film p S F) (z : Cyc.K p)

lemma Film.gap_rect [Subsingleton (Eval C)] (ht : 0 ≤ t)
    (x x' : Sb (win t (F X))) (y : S.pred Y) :
    gap (mixRect F x (f.cut z t y)) (mixRect F x' (f.cut z t y)) = gap x x' * rk y :=
  (mon_gap ((win t).iso (F.mul _ _)).hom_monic _ _).trans <|
    (gap_right ht x x' (f.genCut z y)).trans (congrArg _ ((f.view z).rk_app y))

lemma Film.cut_rect (x : S.pred X) (y : S.pred Y) (t) :
    f.cut z t (S.ten.rect x y) = mixRect F (f.cut z t x) (f.cut z t y) := by
  unfold Film.cut Still.cut Still.genCut
  rw [(f.view z).app_rect, TFun.wireSys_rect]
  have e : ((F.seq (genT C)).mul X Y).hom = (gen C).map (F.mul X Y).hom :=
    Mor.aid_seq ((gen C).map (F.mul X Y).hom)
  rw [e,genRed_push (F.mul _ _).hom_isIso.strictMono,genRed_tensor]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticShtukas
