module

public import OAI.NumberTheory.Langlands.AG.SpaceBase

public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.AG.OpDetectAPI.Detection
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.ChowFlat
public import OAI.NumberTheory.Langlands.AG.Op.Post
import OAI.NumberTheory.Langlands.AG.UnramDiag
import OAI.NumberTheory.Langlands.AG.Finite
import OAI.NumberTheory.Langlands.AG.Separated

/-! # Counting sheets by detection on rational points -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG
open Space

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
  {X Y T U : Space k} {f : Y ⟶ X}

@[expose] def sheets (f : Y ⟶ X) : A X :=
  (flatOp f).post f (Category.comp_id _)

variable [FlatBasic k]

lemma sheets_base (hf : BFlat f 0) (pf : BProper f) {u : T ⟶ X} {w : U ⟶ Y} {g : U ⟶ T}
    (s : IsPullback w g f u) :
    A.pull u (sheets f) = sheets g := by
  rw [sheets,sheets,A.pull_apply, Op.post_base _ pf (.id _) _ s (Category.comp_id _) s,
      flatOp_base hf]

lemma sheets_degree (hf : BFlat f 0) : (sheets f).HasDegree 0 :=
  hf.degree.post _

lemma sheets_id (X : Space k) : sheets (𝟙 X) = 1 := by
  rw [sheets, Op.post_id _ (.id _), flatOp_id]; rfl

variable [IsAlgClosed k] [OpDetectAPI k]

omit [FlatBasic k] in
private lemma sheets_empty (rf : BRep f) (h : ∀ _ : pt k ⟶ Y, False) : sheets f = 0 := by
  have : Op.unit Y = 0 :=
    OpDetectAPI.zero (Op.unit_degree _) (fun x => (h x).elim)
  rw [sheets, ← Op.thenAs_unit (flatOp f) rf, this, ← Op.thenAsₗ_apply, map_zero,
    ← Op.postₗ_apply,map_zero]

omit [IsAlgClosed k] [OpDetectAPI k] in
private lemma sheets_axis {x : pt k ⟶ X} (hx : BFlat x 0) (px : BProper x) :
    A.pull x (sheets x) = 1 := by
  have : Mono x := ⟨fun _ _ _ => Subsingleton.elim ..⟩
  exact (sheets_base hx px (w := 𝟙 _) (u := x) (g := 𝟙 _) (.of_horiz_isIso_mono (by simp))).trans (sheets_id _)

private lemma sheets_off {x y : pt k ⟶ X} (hx : BFlat x 0) (px : BProper x) (h : x ≠ y) :
    A.pull y (sheets x) = 0 := by
  let s := pb.isPullback x y
  rw [sheets_base hx px s]
  refine sheets_empty (px.base s).rep fun t => h ?_
  simpa only [← Category.assoc, show t ≫ pb.fst .. = 𝟙 _ from Subsingleton.elim ..,
    show t ≫ pb.snd .. = 𝟙 _ from Subsingleton.elim .., Category.id_comp]
    using congrArg (t ≫ ·) s.w

private lemma sheets_weight [Fintype (pt k ⟶ X)]
    (hx : ∀ x : pt k ⟶ X, BFlat x 0 ∧ BProper x) :
    ∑ x : pt k ⟶ X, sheets x = 1 := by
  refine sub_eq_zero.mp (OpDetectAPI.zero ((Op.graded _ _).sub_mem
    ((Op.graded _ _).sum_mem (fun i _ => sheets_degree (hx i).1)) (Op.HasDegree.one X)) ?_)
  intro y
  rw [map_sub, map_sum, map_one, Finset.sum_eq_single y, sheets_axis (hx y).1 (hx y).2, sub_self]
  · intro x _ h
    exact sheets_off (hx x).1 (hx x).2 h
  · simp


private lemma sheets_pt [Finite (pt k ⟶ Y)] {f : Y ⟶ pt k}
    (hf : BFlat f 0) (pf : BProper f) (hx : ∀ y : pt k ⟶ Y, BFlat y 0 ∧ BProper y) :
    sheets f = (Nat.card (pt k ⟶ Y) : ℚ) • 1 := by
  have := Fintype.ofFinite (pt k ⟶ Y)
  rw [sheets, ← Op.thenAs_unit (flatOp f) pf.rep,
    ← show _ = Op.unit Y from sheets_weight hx, ← Op.thenAsₗ_apply, map_sum,
    ← Op.postₗ_apply, map_sum]
  refine (Finset.sum_congr rfl (g := fun _ => (1 : A (pt k))) (fun x _ => ?_)).trans (by
    rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul])
  rw [sheets, Op.thenAsₗ_apply, Op.thenAs_post _ _ pf.rep (hx x).2 (.id _) _ _ rfl rfl,
    Op.postₗ_apply, Op.post_post _ (hx x).2 pf (.id _) _ _ (Category.comp_id _),
    flatOp_thenAs hf (hx x).1]
  change sheets _ = _
  rw [show x ≫ f = 𝟙 _ from Subsingleton.elim .., sheets_id]

variable [AffineEtaleAPI k] [ChowModelAPI k]

omit [IsAlgClosed k] [OpDetectAPI k] in
lemma sheets_maps (hf : FiniteMap f) (ef : Etale f) : BFlat f 0 ∧ BProper f :=
  let b := (hf.affine.bsmooth_etale ef).flat
  ⟨b,hf.proper.universallyClosed.bproper b.rep⟩

private def equivHere (X : Space k) : (pt k ⟶ X) ≃ X (baseAlg k) where
  toFun x := x.app default
  invFun x := ⟨fun _ => X.map (fromBase _) x,fun _ _ => by rw [← X.map_comp, fromBase_comp]⟩
  left_inv x := hom_ext fun _ _ => (x.naturality ..).symm
  right_inv x := X.map_id x

lemma sheets_pull (hf : FiniteMap f) (ef : Etale f) (x : pt k ⟶ X) (m : ℕ)
    (h : Nat.card { y : Y (baseAlg k) // f.app y = x.app default } = m) (hm : m ≠ 0) :
    A.pull x (sheets f) = (m : ℚ) • 1 := by
  let P := pb f x
  let e : (pt k ⟶ P) ≃ { y : Y (baseAlg k) // f.app y = x.app default } :=
    (equivHere P).trans
     { toFun z := ⟨z.val.1,z.property⟩
       invFun y := ⟨(y.val,default),y.property⟩
       left_inv _ := rfl
       right_inv _ := rfl }
  rw [← Nat.card_congr e] at h
  have : Finite (pt k ⟶ P) := by
    by_contra! _
    rw [← h,Nat.card_eq_zero_of_infinite] at hm; exact hm rfl
  have s := pb.isPullback f x
  obtain ⟨b,p⟩ := sheets_maps hf ef
  rw [sheets_base b p s, ← h]
  refine sheets_pt (b.base s) (p.base s) fun y => ?_
  have eq : y ≫ pb.snd .. = 𝟙 _ := Subsingleton.elim ..
  refine sheets_maps
    (FiniteMap.of_comp ?_ (hf.base s).proper.separated)
    (Locally.etale_cancel ?_ (ef.base s))
  · rw [eq]; exact .of_isIso _
  · rw [eq]; exact (OpenImm.of_isIso _).etale

end OAI.NumberTheory.Langlands.AG
