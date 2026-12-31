module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LossMove
public import OAI.NumberTheory.Langlands.Sb.SbPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowArrow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.WindowSpTensor

/-!
# Partial pushforward invariance for addition loss
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization

open scoped Ac

variable {R : Arith} {v : R.Place}

/-- No window kernel on x (at positive depths). -/
def FreeOn (s : Specialization v) (A B : R.Bundle) (f : Mor A.obj B.obj) (x : A.Cut) : Prop :=
  ∀ w : PosReal,
    s.sp 0 w A x ⊓ ((v.reduce 0 w).map f).ker = ⊥

private def pushIso {C : Ac} [Abel C] {X Y : C} {f : Mor X Y} {U : Sb X}
    (h : U ⊓ f.ker = ⊥) : IsoA (f.push U).obj U.obj := by
  have hm : (U.incl ≫ₐ f).Monic := by
    rw [Mor.monic_iff_ker, Mor.ker_seq]
    apply U.incl_monic.push_injective
    rw [Mor.push_bot, Mor.push_pull, Sb.range_incl]
    exact (inf_comm ..).trans h
  exact (f.push U).incl_monic.iso hm (by rw [Mor.range_seq]; simp)

variable {s : Specialization v} {A B : R.Bundle} {f : Mor A.obj B.obj} {x : A.Cut} [s.Good]

lemma FreeOn.mono (h : s.FreeOn A B f x) {y} (hy : y ≤ x) :
    s.FreeOn A B f y :=
  fun w => bot_unique ((inf_le_inf_right _ (s.sp_mono _ _ _ hy)).trans (h w).le)

lemma FreeOn.sp (h : s.FreeOn A B f x) (w : PosReal) :
    s.sp 0 w B ((A.map B f).push x) = ((v.reduce 0 w).map f).push (s.sp 0 w A x) := by
  symm
  apply eq_of_le_of_rk_ge (s.push_sp_le _ _ _ _ _ le_rfl)
  change R.deg _ ≤ R.deg _
  rw [R.deg_iso (pushIso (h w)), s.deg_sp, s.deg_sp]
  exact mul_le_mul_of_nonneg_left ((len R.G).sb_push_le (A.map B f) x)
    (mul_nonneg v.weight_pos.le (le_max_right ..))

lemma FreeOn.rank (h : s.FreeOn A B f x) :
    R.rank ((A.map B f).push x).obj = R.rank x.obj := by
  have hh := congrArg (fun z => v.len z.obj) (h.sp 1)
  rw [Place.Focus.eq_of_iso .total (pushIso (h 1)), len_sp, len_sp] at hh
  simpa [width] using hh

lemma FreeOn.lft (h : s.FreeOn A B f x) (Y : R.Bundle) :
    s.FreeOn (A.tensor Y) (B.tensor Y) (f ▷ₐ Y.obj) ((Sb.pair A.gen Y.gen).left x) := by
  intro w
  change s.sp _ _ (A.tensor Y) ((tRight Y.gen).sub x) ⊓ _ = _
  rw [← Sb.tensor_top, sp_lft, ← v.lftMap_reduce _ _ A Y B, v.lftMap_ker,
    ← v.lft_inf, h w, v.lft_bot]

variable {ι : Type*} [Fintype ι] {len}

private lemma push_univ {C : Ac} [Abel C] {X Y : C} (f : Mor X Y)
    (x : ι → Sb X) :
    f.push (Finset.univ.sup x) = Finset.univ.sup fun i => f.push (x i) :=
  eq_of_forall_ge_iff fun y => by simp only [f.gc _ y, Finset.sup_le_iff]

lemma FreeOn.deficit (h : s.FreeOn A B f x) (hl : v.Focus len) (w)
    {y : ι → A.Cut} (hy : ∀ i, y i ≤ x) :
    s.deficitAt len w B (fun i => (A.map B f).push (y i)) = s.deficitAt len w A y := by
  have hy' : s.added w A y ≤ s.sp 0 w A x :=
    Finset.sup_le fun i _ => s.sp_mono _ _ _ (hy i)
  have ht : s.added w B (fun i => (A.map B f).push (y i)) =
      ((v.reduce 0 w).map f).push (s.added w A y) := by
    simp only [added,push_univ]
    exact Finset.sup_congr rfl fun i _ => (h.mono (hy i)).sp w
  rw [deficitAt,deficitAt,← push_univ,
    (h.mono (Finset.sup_le fun i _ => hy i)).rank,
    ht,hl.eq_of_iso (pushIso (bot_unique ((inf_le_inf_right _ hy').trans (h w).le)))]

lemma FreeOn.loss (h : s.FreeOn A B f x) (hl : v.Focus len)
    {y : ι → A.Cut} (hy : ∀ i, y i ≤ x) :
    s.lossAt len B (fun i => (A.map B f).push (y i)) = s.lossAt len A y :=
  iSup_congr fun w => h.deficit hl w hy

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization
