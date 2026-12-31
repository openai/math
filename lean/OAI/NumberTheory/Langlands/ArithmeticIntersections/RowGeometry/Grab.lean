module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TranslateCompat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Slide

/-!
# Dropping time and extending

All cuts here are in primal coordinates. `grab r z`, from duration d
to duration r with d ≤ r+z, is the dual operation "drop z units of the
prefix and place what's left". It is defined on primal cuts by first
translating the length d window to end z units after the length r window,
then pulling back.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry

open Arith
open scoped Ac

variable {R : Arith} (v : R.Place) {X Y : R.C}

abbrev Cuts (d : ℝ) (X : R.C) := Sb (v.reduce (-d) 0 X)
abbrev slide (r d : ℝ) (X : R.C) := v.slide (-r) 0 (-d) 0 X
abbrev mp (d : ℝ) (f : Mor X Y) := (v.reduce (-d) 0).map f

lemma timing (d z : ℝ) : width (-d) 0 = width (z-d) z := by
  unfold width
  rw [zero_sub,neg_neg,sub_sub_cancel]

def grab (r z : ℝ) {d : ℝ} (x : Cuts v d X) : Cuts v r X :=
  (v.slide (-r) 0 (z-d) z X).pull (v.translate (timing d z) X x)

variable {v} {r d z : ℝ}

lemma grab_as {a} (e : a = z-d) (w : width (-d) 0 = width a z)
    (x : Cuts v d X) :
    grab v r z x = (v.slide (-r) 0 a z X).pull (v.translate w X x) := by
  subst a; rfl

lemma grab_zero (x : Cuts v d X) :
    grab v r 0 x = (slide v r d X).pull x := by
  rw [grab_as ((zero_sub d).symm) rfl x,v.translate_self]

lemma grab_top : grab v r z (⊤ : Cuts v d X) = ⊤ := by simp [grab]

lemma grab_inf (x y : Cuts v d X) :
    grab v r z (x ⊓ y) = grab v r z x ⊓ grab v r z y := by
  simp only [grab,map_inf,Mor.pull_inf]

lemma grab_pull (f : Mor X Y) (x : Cuts v d Y) :
    grab v r z ((mp v d f).pull x) = (mp v r f).pull (grab v r z x) := by
  unfold grab mp
  rw [v.translate_pull, ← Mor.seq_pull, ← v.slide_nat, Mor.seq_pull]

lemma grab_comp {s t} (z0 : 0 ≤ z) (t0 : 0 ≤ t)
    (sr : s ≤ r+t) (ds : d ≤ s+z)
    (x : Cuts v d X) :
    grab v r t (grab v s z x) = grab v r (z+t) x := by
  have h : width (z-d) z = width (z+t-d) (z+t) :=
    (timing d z).symm.trans (timing d _)
  have a : -s ≤ z-d := by linarith
  have b : t-s ≤ z+t-d := by linarith
  unfold grab
  rw [v.translate_slide_pull _ (zero_add t) h rfl a z0 b,
      v.translate_translate,
      ← Mor.seq_pull,
      v.slide_seq_slide (by linarith : -r ≤ t-s) t0 b (le_add_of_nonneg_left z0)]

variable (e : v.Eval)

lemma gap_grab (x y : Cuts v d X) :
    e.gap (grab v r z x) (grab v r z y) ≤ e.gap x y := by
  unfold grab
  exact (e.gap_pull (v.isLocal_reduce ..) (v.isLocal_reduce ..) ..).trans_eq
    (e.gap_translate ..)

lemma gap_epi (hx : v.IsLocal X) (hy : v.IsLocal Y) {f : Mor X Y} (hf : f.Epic)
    (x y : Sb Y) : e.gap (f.pull x) (f.pull y) = e.gap x y := by
  rw [← e.gap_gc hx hy,hf.push_pull]

/-- The rank-nullity witness for dual pull. -/
lemma pull_killed (hx : v.IsLocal X) (hy : v.IsLocal Y)
    (f : Mor X Y) (y : Sb Y) :
    ∃ z, y ≤ z ∧ f.pull z = ⊤ ∧
      e.gap ⊤ z = e.gap ⊤ y - e.gap ⊤ (f.pull y) := by
  refine ⟨y ⊔ f.push ⊤, le_sup_left, top_unique ((f.gc ..).mp le_sup_right), ?_⟩
  rw [← e.gap_gc hx hy,e.gap_eq hy (f.push ⊤),sup_comm (f.push ⊤)]
  simp only [Place.Eval.gap,top_inf_eq]
  ring

lemma grab_killed (x : Cuts v d X) :
    ∃ y, x ≤ y ∧ grab v r z y = ⊤ ∧
      e.gap ⊤ y = e.gap ⊤ x - e.gap ⊤ (grab v r z x) := by
  let τ := v.translate (timing d z) X
  have h (y) : e.gap ⊤ (τ y) = e.gap ⊤ y := by
    rw [← τ.map_top]; exact e.gap_translate ..
  obtain ⟨w,le,k,a⟩ := pull_killed e (v.isLocal_reduce ..) (v.isLocal_reduce ..)
    (v.slide (-r) 0 (z-d) z X) (τ x)
  obtain ⟨y,rfl⟩ := τ.surjective w
  rw [h,h] at a
  exact ⟨y,τ.le_iff_le.mp le,k,a⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.RowGeometry
