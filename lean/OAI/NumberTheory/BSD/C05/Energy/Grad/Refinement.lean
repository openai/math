module

public import OAI.NumberTheory.BSD.C05.Flags.Basic

/-!
# Refinements

Bundled witness that one grading refines another. Refinements have a parent
map on the finite index sets; they compose. They induce projections (`grade`,
`gradeF`) on the associated graded systems. We also define positivity
(all steps have positive length) and trimming (removing trivial steps).
No positivity hypothesis is needed for projections.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness

namespace OAI.NumberTheory.BSD.Grading

variable {L : Type*} [RankLat L] (g : Grading L)

/-! ## Positivity -/

def Positive : Prop := ∀ i, g.lo i < g.hi i

lemma Positive.total_pos {g : Grading L} (hg : g.Positive) (i : g.I) :
    0 < total (g.Cell i) :=
  sub_pos.mpr (strictMono_len (hg i))

open Classical in
/-- Remove trivial steps. -/
def trim : Grading L where
  I := {i : g.I // g.lo i < g.hi i}
  lo i := g.lo i
  hi i := g.hi i
  le i := g.le i
  before h := g.before h
  tele f := by
    rw [← g.tele f]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ (fun _ => rfl)
    intro i hi
    have : g.lo i = g.hi i := (g.le i).eq_or_lt.resolve_right fun h => hi ⟨⟨i, h⟩, rfl⟩
    rw [this, sub_self]

lemma positive_trim : g.trim.Positive := fun i => i.2

lemma sum_trim {A : Type*} [AddCommMonoid A] (f : g.I → A)
    (hf : ∀ i, g.lo i = g.hi i → f i = 0) :
    ∑ i : g.trim.I, f i.1 = ∑ i, f i := by
  refine Fintype.sum_of_injective (fun i : g.trim.I => i.1) Subtype.val_injective _ _ ?_
    (fun _ => rfl)
  exact fun i hi => hf i ((g.le i).eq_or_lt.resolve_right fun h => hi ⟨⟨i, h⟩, rfl⟩)

lemma exists_trim_vertex {i : g.I} (hi : g.hi i ≠ ⊥) :
    ∃ j : g.trim.I, j.1 ≤ i ∧ g.hi j.1 = g.hi i := by
  classical
  let f (x : L) : ℝ := if g.hi i ≤ x then 1 else 0
  have : ∃ j : g.trim.I, g.hi i ≤ g.hi j.1 ∧ ¬ g.hi i ≤ g.lo j.1 := by
    by_contra! h
    have hzero : f ⊤ - f ⊥ = 0 := by
      rw [← g.trim.tele]
      refine Finset.sum_eq_zero fun j _ => ?_
      change f (g.hi j.1) - f (g.lo j.1) = 0
      have e : g.hi i ≤ g.hi j.1 ↔ g.hi i ≤ g.lo j.1 := ⟨h j, fun l => l.trans (g.le _)⟩
      simp [f, e]
    simp [f, hi] at hzero
  obtain ⟨j, h1, h2⟩ := this
  rcases lt_trichotomy j.1 i with h|h|h
  · exact ⟨j, h.le, ((g.before h).trans (g.le i)).antisymm h1⟩
  · exact ⟨j, h.le, congrArg _ h⟩
  · exact (h2 (g.before h)).elim

lemma flag_trim {s : g.I → ℝ} (hs : Antitone s) :
    g.trim.flag (fun i => s i.1) = g.flag s := by
  unfold flag
  congr 1
  funext t
  apply le_antisymm
  · exact iSup_le fun i => iSup_le fun h => le_iSup₂_of_le i.1 h le_rfl
  · refine iSup_le fun i => iSup_le fun h => ?_
    by_cases hi : g.hi i = ⊥
    · exact hi.trans_le bot_le
    obtain ⟨j, hji, hj⟩ := g.exists_trim_vertex hi
    exact le_iSup₂_of_le j (h.trans (hs hji)) hj.ge

/-! ## Refinements -/

/-- A subdivision of steps. The telescoping condition expresses telescoping
separately in each fiber of `parent`. -/
structure Refinement (g h : Grading L) where
  parent : h.I → g.I
  mono : Monotone parent
  lo_le (j) : g.lo (parent j) ≤ h.lo j
  hi_le (j) : h.hi j ≤ g.hi (parent j)
  tele (f : g.I → L → ℝ) :
    ∑ j, (f (parent j) (h.hi j) - f (parent j) (h.lo j)) =
      ∑ i, (f i (g.hi i) - f i (g.lo i))

namespace Refinement

def refl : Refinement g g where
  parent := id
  mono := monotone_id
  lo_le _ := le_rfl
  hi_le _ := le_rfl
  tele _ := rfl

variable {g} {h k : Grading L}
variable (r : Refinement g h)

def trans (s : Refinement h k) : Refinement g k where
  parent i := r.parent (s.parent i)
  mono := r.mono.comp s.mono
  lo_le i := (r.lo_le _).trans (s.lo_le i)
  hi_le i := (s.hi_le i).trans (r.hi_le _)
  tele f := (s.tele (fun j => f (r.parent j))).trans (r.tele f)

/-- Pull central scores to child steps. -/
def up (a : g.I → ℝ) (j : h.I) : ℝ :=
  a (r.parent j)

lemma sum_up (a : g.I → ℝ) :
    ∑ j, total (h.Cell j) * r.up a j = ∑ i, total (g.Cell i) * a i := by
  simpa only [← sub_mul] using! r.tele (fun i x => len x * a i)

/-- The underlying inclusion on a child step. -/
def incl (j : h.I) (x : h.Cell j) : g.Cell (r.parent j) :=
  ⟨x, (r.lo_le _).trans x.prop.1, x.prop.2.trans (r.hi_le _)⟩

/-- Grading projection across the refinement. -/
def grade (x : g.Gr) : h.Gr :=
  WProd.mk fun j => h.grade (x (r.parent j)) j

/-- Grading of flags across the refinement. -/
def gradeF : F g.Gr → F h.Gr :=
  pushF r.grade

/-- Comparable with child lower endpoints, separately in the parent factors. -/
def Aligned (x : g.Gr) : Prop :=
  ∀ j, (x (r.parent j) : L) ≤ h.lo j ∨ h.lo j ≤ (x (r.parent j) : L)

def AlignedF (x : F g.Gr) : Prop :=
  ∀ t, r.Aligned (cut x t)

lemma grade_apply (x : g.Gr) (j : h.I) :
    (r.grade x j : L) = h.lo j ⊔ (h.hi j ⊓ (x (r.parent j) : L)) := rfl

lemma grade_mono : Monotone r.grade := by
  intro x y hxy j
  exact show (r.grade x j : L) ≤ (r.grade y j : L) from
    sup_le_sup le_rfl (inf_le_inf le_rfl (hxy (r.parent j)))

lemma grade_apply_of_bot (x : g.Gr) (j : h.I) (hx : x (r.parent j) = ⊥) :
    r.grade x j = ⊥ := by
  apply Subtype.ext
  rw [grade_apply, hx]
  exact sup_eq_left.mpr (inf_le_right.trans (r.lo_le j))

lemma grade_apply_of_top (x : g.Gr) (j : h.I) (hx : x (r.parent j) = ⊤) :
    r.grade x j = ⊤ := by
  apply Subtype.ext
  rw [grade_apply, hx]
  change h.lo j ⊔ (h.hi j ⊓ g.hi (r.parent j)) = h.hi j
  rw [inf_eq_left.mpr (r.hi_le j), sup_eq_right.mpr (h.le j)]

@[simp] lemma grade_bot : r.grade ⊥ = ⊥ :=
  WProd.ext fun _ => r.grade_apply_of_bot _ _ rfl

@[simp] lemma grade_top : r.grade ⊤ = ⊤ :=
  WProd.ext fun _ => r.grade_apply_of_top _ _ rfl

lemma len_grade (x : g.Gr) : len (r.grade x) = len x := by
  simp only [WProd.len_eq, one_mul, len_Icc, grade_apply]
  have key := r.tele (fun i y => len (y ⊓ (x i : L)))
  refine Eq.trans ?_ (key.trans ?_)
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hv := len_val (h.lo j) (h.hi j ⊓ (x (r.parent j) : L))
    rw [← inf_assoc, inf_eq_left.mpr (h.le j)] at hv
    linarith only [hv]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [inf_eq_right.mpr (x i).prop.2, inf_eq_left.mpr (x i).prop.1]

lemma push_grade : Push 1 r.grade where
  nonneg := zero_le_one
  bot := r.grade_bot
  top := r.grade_top
  gap_le x y := by
    rw [one_mul, gap_eq, gap_eq, len_grade, ← len_grade r (x ⊓ y)]
    exact sub_le_sub le_rfl (len_mono (le_inf (r.grade_mono inf_le_left)
      (r.grade_mono inf_le_right)))

lemma cut_gradeF (x : F g.Gr) (t : ℝ) :
    cut (r.gradeF x) t = r.grade (cut x t) :=
  r.push_grade.cut_push x t

private lemma clamp_nested {a b c d : L} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (x : L) :
    b ⊔ (c ⊓ (a ⊔ (d ⊓ x))) = b ⊔ (c ⊓ x) := by
  rw [inf_comm, sup_inf_assoc_of_le _ (hab.trans hbc), ← sup_assoc,
    sup_eq_left.mpr hab, inf_comm (d ⊓ x), ← inf_assoc, inf_eq_left.mpr hcd]

@[simp] lemma grade_grade (x : L) :
    r.grade (g.grade x) = h.grade x :=
  WProd.ext fun j => Subtype.ext (clamp_nested (r.lo_le j) (h.le _) (r.hi_le j) x)

@[simp] lemma grade_refl (x : g.Gr) : (refl g).grade x = x :=
  WProd.ext fun i => Subtype.ext (by
    change g.lo i ⊔ (g.hi i ⊓ (x i : L)) = _
    rw [inf_eq_right.mpr (x i).prop.2, sup_eq_right.mpr (x i).prop.1])

lemma grade_trans (s : Refinement h k) (x : g.Gr) :
    (r.trans s).grade x = s.grade (r.grade x) :=
  (WProd.ext fun j => Subtype.ext (clamp_nested (s.lo_le j) (k.le _) (s.hi_le j) _)).symm

@[simp] lemma gradeF_refl (x : F g.Gr) : (refl g).gradeF x = x :=
  cut_ext fun t => by rw [cut_gradeF, grade_refl]

lemma gradeF_trans (s : Refinement h k) (x : F g.Gr) :
    (r.trans s).gradeF x = s.gradeF (r.gradeF x) :=
  cut_ext fun t => by rw [cut_gradeF, cut_gradeF, cut_gradeF, grade_trans]

private lemma clamp_inf {a b x y : L} (hab : a ≤ b) (hx : x ≤ a ∨ a ≤ x) :
    a ⊔ (b ⊓ (x ⊓ y)) = (a ⊔ (b ⊓ x)) ⊓ (a ⊔ (b ⊓ y)) := by
  rcases hx with hl|hu
  · have hbx : b ⊓ x ≤ a := inf_le_right.trans hl
    rw [← inf_assoc, sup_eq_left.mpr (inf_le_left.trans hbx), sup_eq_left.mpr hbx,
      inf_eq_left.mpr le_sup_left]
  · have hbx : a ≤ b ⊓ x := le_inf hab hu
    rw [sup_eq_right.mpr hbx, inf_comm (b ⊓ x), sup_inf_assoc_of_le _ hbx]
    congr 1
    ac_rfl

lemma Aligned.grade_inf {r : Refinement g h} {x : g.Gr} (hx : r.Aligned x) (y : g.Gr) :
    r.grade (x ⊓ y) = r.grade x ⊓ r.grade y :=
  WProd.ext fun j => Subtype.ext (clamp_inf (h.le j) (hx j))

end Refinement

end OAI.NumberTheory.BSD.Grading
