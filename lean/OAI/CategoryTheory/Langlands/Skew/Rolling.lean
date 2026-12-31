module

public import OAI.CategoryTheory.Langlands.Skew.Bundle
import OAI.NumberTheory.Langlands.Length.Defect
import OAI.NumberTheory.Langlands.Length.Sec
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Rolling cuts

Towards the generic fiber. For a bundle map, use convexity of the
length r(d) of its image on the width d window. For each a,d we have
two cuts on width d windows: a kernel candidate in the source and an
image candidate in the target. Both measure the same increment
r(a+d)-r(a) (for the first, by codimension). We'll take a→∞ to obtain
saturated cuts.
-/

@[expose] public noncomputable section

namespace OAI.CategoryTheory.Langlands.Skew

open NumberTheory.Langlands

open MeasureTheory Depths
open scoped Ac NNReal

set_option autoImplicit false

open Filter Topology

variable {M : Model} {A B : Bundle M} {a b d : ℝ≥0}

lemma down_self (A : Bundle M) (d : ℝ≥0) : down A (le_refl d) = aid _ :=
  (form A).self d

lemma push_range (f : Mor A B) (h : d ≤ b) :
    (down B h).push ((win b).map f).range = ((win d).map f).range := by
  rw [← Mor.range_seq, natural, (down_epic A h).range_seq]

section
variable (ℓ : Length M.C ℝ)

/-- Width ranks. -/
def spanAt (f : Mor A B) (d : ℝ≥0) := ℓ.rk ((win d).map f)

/-- Rank divided by width (zero for width zero). -/
def slope (f : Mor A B) (d : ℝ≥0) := spanAt ℓ f d / (d : ℝ)

def eventualRank (f : Mor A B) := ⨆ d, slope ℓ f d

@[instance_reducible] def coker (f : Mor A B) (d : ℝ≥0) := ((win d).map f).range.quot

lemma length_push_ker {X : M.C} {q : Mor (win b A) X} (hq : q.Epic) (h : d ≤ b) :
    ℓ.sb ((down A h).push q.ker) = ℓ (win d A) - ℓ.h X d := by
  let p := down A h
  have hp : p.Epic := down_epic A h
  have L := ℓ.sb_push_add p q.ker
  have R := ℓ.sb_push_add q p.ker
  rw [show q.push p.ker = D d X from by rw [down_ker, push_D _ hq],
    Length.sb_D, inf_comm] at R
  have ep := ℓ.ker_add_rk p
  have eq := ℓ.ker_add_rk q
  rw [ℓ.rk_epic hp] at ep
  rw [ℓ.rk_epic hq] at eq
  linarith

variable [ℓ.Balanced]

lemma scale (B : Bundle M) (d : ℝ≥0) :
    ℓ (win d B) = d * ℓ (win 1 B) :=
  (form B).scale ℓ (fun d => by
    change ℓ.Flat _ (win d B)
    rw [ℓ.flat_iff_crooked (killed B d), Length.crooked_eq,
      (flat B d).D_eq (len_faithful _), sub_self]) d

lemma spanAt_eq (f : Mor A B) (h : d ≤ b) :
    spanAt ℓ f d = d * ℓ (win 1 B) - ℓ.h (coker f b) d := by
  have e := length_push_ker ℓ ((win b).map f).range.proj_epic h
  rw [Sb.ker_proj, push_range, scale ℓ B d] at e
  exact e

lemma spanAt_zero (f : Mor A B) : spanAt ℓ f 0 = 0 := by
  rw [spanAt_eq ℓ f le_rfl, NNReal.coe_zero, zero_mul, Length.h_zero, sub_self]

private lemma sec_eq (f : Mor A B) {w : ℝ≥0} (h : a < b) (hw : b ≤ w) :
    (spanAt ℓ f b - spanAt ℓ f a) / (↑b - ↑a : ℝ)
      = ℓ (win 1 B) - ℓ.sec (coker f w) a b := by
  rw [spanAt_eq ℓ f hw, spanAt_eq ℓ f (h.le.trans hw),
    div_eq_iff (sub_ne_zero.mpr (NNReal.coe_lt_coe.mpr h).ne'),
    sub_mul, Length.sec_mul]
  ring

lemma sec_mono (f : Mor A B) {c : ℝ≥0}
    (h : a < b) (k : c < d) (hac : a ≤ c) (hbd : b ≤ d) :
    (spanAt ℓ f b - spanAt ℓ f a) / (↑b - ↑a : ℝ) ≤
      (spanAt ℓ f d - spanAt ℓ f c) / (↑d - ↑c : ℝ) := by
  rw [sec_eq ℓ f h hbd, sec_eq ℓ f k le_rfl]
  exact sub_le_sub_left (ℓ.sec_anti _ a.coe_nonneg h k hac hbd) _

lemma slope_mono (f : Mor A B) : Monotone (slope ℓ f) := by
  intro a b h
  unfold slope
  rcases (zero_le (a := a)).eq_or_lt with rfl|p
  · rw [NNReal.coe_zero, div_zero]
    exact div_nonneg (ℓ.rk_nonneg _) b.coe_nonneg
  · simpa only [spanAt_zero, NNReal.coe_zero, sub_zero] using
      sec_mono ℓ f p (p.trans_le h) le_rfl h

lemma slope_tends (f : Mor A B) :
    Tendsto (slope ℓ f) atTop (𝓝 (eventualRank ℓ f)) := by
  refine tendsto_atTop_ciSup (slope_mono ℓ f) ⟨ℓ (win 1 B), ?_⟩
  rintro _ ⟨d, rfl⟩
  rcases d.coe_nonneg.eq_or_lt with h | h
  · rw [slope, ← h, div_zero]
    exact ℓ.nonneg _
  · rw [slope, spanAt_eq ℓ f le_rfl, div_le_iff₀ h, mul_comm]
    exact sub_le_self _ (ℓ.h_nonneg ..)

lemma diff_tends (f : Mor A B) (d : ℝ≥0) :
    Tendsto (fun a => spanAt ℓ f (a+d) - spanAt ℓ f a) atTop
      (𝓝 (d * eventualRank ℓ f)) := by
  rcases (zero_le (a := d)).eq_or_lt with rfl | h
  · simp
  have pd := NNReal.coe_pos.mpr h
  have dup : Tendsto (fun a : ℝ≥0 => a+a) atTop atTop :=
    tendsto_atTop_mono (fun a => le_self_add) tendsto_id
  have L := slope_tends ℓ f
  have U := (((L.comp dup).const_mul 2).sub L)
  rw [two_mul, add_sub_cancel_right] at U
  suffices hv : Tendsto (fun a => (spanAt ℓ f (a+d) - spanAt ℓ f a) / d) atTop
      (𝓝 (eventualRank ℓ f)) from
    (hv.const_mul (d : ℝ)).congr (fun _ => mul_div_cancel₀ _ pd.ne')
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' L U

  · filter_upwards [eventually_gt_atTop (0 : ℝ≥0)] with a ha
    simpa only [slope, spanAt_zero, NNReal.coe_zero, sub_zero, NNReal.coe_add, add_sub_cancel_left]
      using sec_mono ℓ f ha (lt_add_of_pos_right a h) ha.le le_self_add
  · filter_upwards [eventually_ge_atTop d] with a ha
    have pa := h.trans_le ha
    have H := sec_mono ℓ f (lt_add_of_pos_right a h)
      (lt_add_of_pos_right a pa) le_rfl (by gcongr)
    rw [NNReal.coe_add, add_sub_cancel_left, NNReal.coe_add, add_sub_cancel_left] at H
    refine H.trans_eq ?_
    change _ = 2 * slope ℓ f (a+a) - slope ℓ f a
    rw [slope, slope, NNReal.coe_add, ← two_mul (a:ℝ)]
    ring
end

section
variable (f : Mor A B)

lemma push_ker_le (h : d ≤ b) :
    (down A h).push ((win b).map f).ker ≤ ((win d).map f).ker := by
  rw [Mor.push_le_iff, ← Mor.ker_seq, ← natural]
  exact Mor.ker_le_seq ..

/-- Inner approximation to the generic kernel. (Decreases with a,
so "inner" means inside the width-d kernel, not inside the generic one.) -/
def inner (a d : ℝ≥0) : Sb (win d A) :=
  (down A (show d ≤ a+d from le_add_self)).push ((win (a+d)).map f).ker

lemma inner_anti (h : a ≤ b) (d : ℝ≥0) :
    inner f b d ≤ inner f a d := by
  rw [inner, ← down_seq _ (show d ≤ a+d from le_add_self)
    (show a+d ≤ b+d by gcongr), Mor.seq_push]
  exact (down A _).push_mono (push_ker_le f _)

lemma inner_le (a d : ℝ≥0) : inner f a d ≤ ((win d).map f).ker :=
  push_ker_le ..

lemma push_inner (a : ℝ≥0) (h : d ≤ b) :
    (down A h).push (inner f a b) = inner f (a+(b-d)) d := by
  rw [inner, ← Mor.seq_push, down_seq]
  have aux (w : ℝ≥0) (k : d ≤ w) (hw : w = a+(b-d)+d) :
      (down A k).push ((win w).map f).ker = inner f (a+(b-d)) d := by
    subst w; rfl
  exact aux _ _ (by rw [add_assoc a (b-d), tsub_add_cancel_of_le h])

lemma inner_length (a d : ℝ≥0) :
    (len M.C).sb (inner f a d) =
      len M.C (win d A) - (spanAt (len M.C) f (a+d) - spanAt (len M.C) f a) := by
  let w := a+d
  let g := (win w).map f
  have ha : a ≤ w := le_self_add
  have hk : (down B ha).ker = K d (win w B) := by
    rw [down_ker, (flat B _).D_eq (len_faithful _), show (↑w : ℝ) = a+d from rfl,
      add_sub_cancel_left]
  rw [inner, ← Mor.ker_factor, length_push_ker _ g.factor_epic, ← Length.sb_K]
  congr 1
  have e := (len M.C).sb_push_add (down B ha) g.range
  have hf : g.range.incl.push (K d g.range.obj) = g.range ⊓ (down B ha).ker := by
    rw [← pull_K _ g.range.incl_monic, Mor.push_pull, Sb.range_incl, hk, inf_comm]
  rw [push_range, ← hf, Length.sb_push_monic _ g.range.incl_monic] at e
  exact eq_sub_of_add_eq' e

def outerStart (a b : ℝ≥0) : Sb (win b B) :=
  ((win b).map f).range.proj.pull (K a (coker f b))

/-- Outer approximation (over the width-d image). -/
def outer (a d : ℝ≥0) : Sb (win d B) :=
  (down B (show d ≤ a+d from le_add_self)).push (outerStart f a (a+d))

private lemma push_start (a : ℝ≥0) (h : d ≤ b) :
    (down B h).push (outerStart f a b) ≤ outerStart f a d := by
  have H := Mor.sends_iff_push.mpr (push_range f h).le
  rw [Mor.push_le_iff, outerStart, outerStart, ← Mor.seq_pull, ← H.proj_onQuot,
    Mor.seq_pull]
  exact Mor.pull_mono _ (le_pull_K ..)

private lemma start_length (h : a+d ≤ b) (k : d ≤ b) :
    (len M.C).sb ((down B k).push (outerStart f a b)) =
      spanAt (len M.C) f (a+d) - spanAt (len M.C) f a := by
  let S := K a (coker f b)
  have lenH := length_push_ker (len M.C)
    (((win b).map f).range.proj_epic.seq S.proj_epic) k
  rw [Mor.ker_seq, Sb.ker_proj] at lenH
  change (len M.C).sb ((down B k).push (outerStart f a b)) =
    len M.C (win d B) - (len M.C).h (DK a (coker f b)) d at lenH
  rw [lenH, Length.h_DK _ _ a.coe_nonneg d.coe_nonneg, length_win B d,
    spanAt_eq _ f h, spanAt_eq _ f (le_self_add.trans h), NNReal.coe_add]
  ring

lemma outer_length (a d : ℝ≥0) :
    (len M.C).sb (outer f a d) =
      spanAt (len M.C) f (a+d) - spanAt (len M.C) f a :=
  start_length f le_rfl _

private lemma outer_eq (h : a+d ≤ b) (k : d ≤ b) :
    (down B k).push (outerStart f a b) = outer f a d := by
  refine (len_faithful _).sb_eq ?_ ?_
  · rw [← down_seq _ le_add_self h, Mor.seq_push]
    exact Mor.push_mono _ (push_start f a h)
  · rw [outer_length, start_length f h k]

lemma outer_mono (h : a ≤ b) (d : ℝ≥0) :
    outer f a d ≤ outer f b d := by
  rw [← outer_eq f (show a+d ≤ b+d by gcongr) le_add_self]
  exact Mor.push_mono _ (Mor.pull_mono _ (K_mono (NNReal.coe_le_coe.mpr h) _))

lemma push_outer (a : ℝ≥0) (h : d ≤ b) :
    (down B h).push (outer f a b) = outer f a d := by
  rw [outer, ← Mor.seq_push, down_seq]
  exact outer_eq f (by gcongr) _

lemma le_outer (a d : ℝ≥0) :
    ((win d).map f).range ≤ outer f a d := by
  rw [← push_range f (show d ≤ a+d from le_add_self)]
  refine Mor.push_mono _ ?_
  unfold outerStart
  exact le_trans ((Mor.pull_bot _).trans (Sb.ker_proj _)).ge (Mor.pull_mono _ bot_le)
end

end OAI.CategoryTheory.Langlands.Skew
