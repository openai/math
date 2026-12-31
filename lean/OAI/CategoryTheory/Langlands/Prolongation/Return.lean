module

public import OAI.CategoryTheory.Langlands.Prolongation.Cove
public import OAI.NumberTheory.Langlands.UFrame.SeqDiagonal
public import OAI.NumberTheory.Langlands.EMeasuredRetract
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.SeqRank
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Countable cocones via measured germ return
-/

@[expose] public section

noncomputable section

namespace OAI.CategoryTheory.Langlands.Prolongation

open NumberTheory.Langlands

open scoped Ac ENNReal Topology
open Filter

variable {C B : Ac.{0}}
  [Abel C] [Measured C] [Tensor C] [Abel B] [Measured B] [Tensor B]
  {D : TFun C B}

private theorem rank_ret {I : Type} {l : Filter I}
    (r : EMeasuredRetract l D) {X Y : B} (f : Mor X Y) :
    ∀ᶠ i in l, (len C).rk (r.g.map f i) = (len B).rk f := by
  filter_upwards [r.g.map_seq f.factor f.range.incl, r.exact f.short_factor,
    r.exact f.range.short, r.length f.range.obj] with i a e m b
  rw [Mor.factor_incl] at a
  rw [a, (len C).rk_epic_seq e.epic, (len C).rk_monic m.monic, b]
  rfl

private theorem ret_cone (h : D.HasEMeasuredRetract)
    {X : ℕ → C} (s : ∀ n, Mor (X n) (X (n+1)))
    {Y : B} (f : ∀ n, Mor (D (X n)) Y)
    (hf : ∀ n, D.map (s n) ≫ₐ f (n+1) = f n) :
    ∃ Z, ∃ p : ∀ n, Mor (X n) Z,
      (∀ n, s n ≫ₐ p (n+1) = p n) ∧
      ∀ n, (len C).rk (p n) = (len B).rk (f n) := by
  obtain ⟨I,l,_,_,⟨r⟩⟩ := h
  obtain ⟨i,a,b,c,d⟩ :=
    ((eventually_countable_forall.mpr fun n => r.ret.iso (X n)).and <|
     (eventually_countable_forall.mpr fun n => r.ret.natural (s n)).and <|
     (eventually_countable_forall.mpr fun n => r.g.map_seq (D.map (s n)) (f (n+1))).and <|
     (eventually_countable_forall.mpr fun n => rank_ret r (f n))).exists
  let p n := (a n).iso.inv ≫ₐ r.g.map (f n) i
  have e n : r.ret.back (X n) i ≫ₐ p n = _ := show (a n).iso.hom ≫ₐ p n =
      r.g.map (f n) i by dsimp only [p]; simp
  refine ⟨_, p, fun n => (a n).cancel_left.mp ?_, fun n =>
    ((len C).rk_epic_seq (a n).iso.inv_epic _).trans (d n)⟩
  rw [← Mor.seq_assoc, ← b, Mor.seq_assoc, e, e, ← c, hf]

abbrev Shore (U : UFrame ℕ) (C : Ac.{0}) [Abel C] [Measured C] :=
  U.SeqCat (fun _ => C)

variable [TensorMeasured C]

theorem cove_of_return {U : UFrame ℕ} (u : U.f ≤ atTop)
    (F : TFun (Shore U C) B) (ex : F.Exact)
    (measure : ∀ X : Shore U C, Tendsto (fun i => len C (X.val i)) U.f (𝓝 (len B (F X))))
    (e : AI ((U.diagT C).toAF.seq F.toAF) D.toAF) (h : D.HasEMeasuredRetract) : Cove C := by
  let E i := U.seqEval (fun _ => C) i
  have rank {X Y : Shore U C} (f : Mor X Y) :
      Tendsto (fun i => (len C).rk ((E i).map f)) U.f (𝓝 ((len B).rk (F.map f))) := by
    rw [← (len B).precomp_rk ex]
    apply (measure f.range.obj).congr
    intro i
    exact (len C).precomp_rk (U.seqEval_exact i) f
  have cong {X Y : Shore U C} {f g : Mor X Y}
      (z : ∀ᶠ i in atTop, (E i).map f = (E i).map g) : F.map f = F.map g := by
    rw [← sub_eq_zero, ← F.toAF.map_sub, ← (len_faithful B).rk_eq_zero]
    apply tendsto_nhds_unique (rank _)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [z.filter_mono u] with i a
    simp [a]
  intro X s r M partials
  choose Y f m a b using partials
  let Z : Shore U C := ⟨Y, M, .of_forall m⟩
  let δ := U.diagT C
  let leg (n) : Mor (δ (X n)) Z := U.seqMor _ _ (fun i => f i n)
  have natural n : F.map (δ.map (s n)) ≫ₐ F.map (leg (n+1)) = F.map (leg n) := by
    rw [← AF.map_seq]
    apply cong
    filter_upwards [eventually_gt_atTop n] with i l
    exact a i n l
  let iso : AI D.toAF (δ.toAF.seq F.toAF) := e.symm
  have natural' n : D.map (s n) ≫ₐ ((iso.app _).hom ≫ₐ F.map (leg (n+1))) =
      (iso.app _).hom ≫ₐ F.map (leg n) := by
    rw [← Mor.seq_assoc, iso.natural, Mor.seq_assoc]
    rw [← natural n]
    rfl
  obtain ⟨W,p,m,l⟩ := ret_cone h s (fun n => (iso.app _).hom ≫ₐ F.map (leg n)) natural'
  refine ⟨W,p,m,fun n => ?_⟩
  rw [l, (len B).rk_epic_seq (iso.app _).hom_epic]
  apply ge_of_tendsto (ENNReal.tendsto_ofReal (rank _))
  filter_upwards [(eventually_ge_atTop n).filter_mono u] with i t
  exact b i n t

end OAI.CategoryTheory.Langlands.Prolongation
