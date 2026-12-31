module

public import OAI.NumberTheory.Langlands.BlochKato.Section.GradeGlint
public import OAI.NumberTheory.Langlands.GradeCosts
public import OAI.NumberTheory.Langlands.BlochKato.Section.Scope.Threshold
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Sweeping frame cuts in an ordinary room

Binary cut firings preserve positive-end Busemann
and fix every point on the corresponding parallel set.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

namespace Section

open Fam Scope _root_.Filter Topology

variable {D : DivSys} {F : Fam D} [F.Sound] [AxisAPI] [BasicAPI] [OrdinaryAPI] [RoomAPI] [SunAPI]

namespace Framer

variable {ι : Type} [Finite ι] (A : Framer F ι) (g : F.Glint)

def sweep : List (Set ι) → g.R.Room → g.R.Room
  | [] => id
  | s::l => A.filterCut g s ∘ sweep l
variable {m : F.Model}

omit [AxisAPI] [OrdinaryAPI] [RoomAPI] [SunAPI] in
lemma near_batch (l) (h : Near g.d F.free m) : Near g.d F.free (A.batch l m) := by
  induction l with
  | nil => exact h
  | cons s l ih => exact A.near_grade g s ih

omit [SunAPI] in
lemma sweep_lip (l) : LipschitzWith 1 (A.sweep g l) := by
  induction l with
  | nil => exact LipschitzWith.id
  | cons s l ih => simpa [sweep] using (A.filterCut_spec g s).1.comp ih

omit [SunAPI] in
lemma sweep_pt (l) (h : Near g.d F.free m) :
    A.sweep g l (g.R.pt m) = g.R.pt (A.batch l m) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [sweep, Function.comp_apply,ih,(A.filterCut_spec g s).2 _ (A.near_batch g l h),
      batch_cons]

omit [SunAPI] in
lemma grade_rk (s) (h : Near g.d F.free m) :
    rk (g.R.pt (A.grade s m)) = rk (g.R.pt m) := by
  rw [g.rk_pt h,g.rk_pt (A.near_grade g s h), A.grade_charges]
end Framer

omit [BasicAPI] [AxisAPI] [SunAPI] in
lemma Fam.Glint.induct (g : F.Glint) {P : g.R.Room → Prop}
    (c : IsClosed {x | P x}) (p : ∀ m, Near g.d F.free m → P (g.R.pt m)) (x) : P x :=
  closure_minimal (by rintro _ ⟨m,h,rfl⟩; exact p m h) c (g.valid.fm.dense_pt x)

namespace Framer

variable {ι : Type} [Finite ι] (A : Framer F ι) (g : F.Glint)

omit [SunAPI] in
lemma filter_rk (s) (z) : rk (A.filterCut g s z) = rk z := by
  revert z
  refine g.induct ?_ ?_
  · exact isClosed_eq (BTMetric.continuous_rk.comp (A.filterCut_spec g s).1.continuous)
      BTMetric.continuous_rk
  · intro m h; rw [(A.filterCut_spec g s).2 _ h]; exact A.grade_rk g s h

lemma defect_all (s) (z) :
    A.defect g s z = gap z (A.filterCut g s z) := by
  have c t : Continuous (A.j g t) :=
    continuous_iff_continuousAt.mpr fun _ => g.valid.orbit_J tendsto_const_nhds tendsto_id
  revert z
  refine g.induct ?_ ?_
  · exact isClosed_eq ((BTMetric.continuous_rk.sub (c _)).sub (c _))
      (BTMetric.continuous_gap.comp
        (continuous_id.prodMk (A.filterCut_spec g s).1.continuous))
  · intro m h; rw [(A.filterCut_spec g s).2 _ h]; exact A.defect_eq g s h

lemma defect_nonneg (s) (z) : 0 ≤ A.defect g s z :=
  A.defect_all g s z ▸ gap_nonneg ..

lemma filter_fixed {s z} (h : A.defect g s z = 0) : A.filterCut g s z = z := by
  rw [A.defect_all, gap_eq_zero] at h
  exact (h.eq_or_lt.resolve_right fun u =>
    (rk_strictMono u).ne (A.filter_rk g s z).symm).symm

lemma sweep_fixed {l z} (h : ∀ s ∈ l, A.defect g s z = 0) : A.sweep g l z = z := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.forall_mem_cons] at h
    rw [sweep, Function.comp_apply, ih h.2]
    exact A.filter_fixed g h.1

lemma filter_J (x : Score2 F.Generic) (s)
    (nest : ∀ r, ∃ t, x.ge r = A.generic t ∧ (s ⊆ t ∨ t ⊆ s)) (z) :
    g.R.J x (A.filterCut g s z) = g.R.J x z := by
  have c : Continuous (g.R.J x) :=
    continuous_iff_continuousAt.mpr fun _ => g.valid.orbit_J tendsto_const_nhds tendsto_id
  revert z
  refine g.induct (isClosed_eq (c.comp (A.filterCut_spec g s).1.continuous) c) ?_
  intro m h
  rw [(A.filterCut_spec g s).2 _ h,(g.valid.depth_integral x h).2,
    (g.valid.depth_integral x (A.near_grade g s h)).2]
  refine MeasureTheory.integral_congr_ae (.of_forall fun r => ?_)
  obtain ⟨t,e,k⟩ := nest r
  unfold slice
  rw [e,A.grade_rk g s h]
  exact congrArg (· - _) ((A.j_growth g s t h).2 k)
lemma sweep_J (x : Score2 F.Generic) (l)
    (nest : ∀ s ∈ l, ∀ r, ∃ t, x.ge r = A.generic t ∧ (s ⊆ t ∨ t ⊆ s)) (z) :
    g.R.J x (A.sweep g l z) = g.R.J x z := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    rw [List.forall_mem_cons] at nest
    rw [sweep, Function.comp_apply,A.filter_J g x s nest.1,ih nest.2]

lemma split_zero (s) {m} (h : Near g.d F.free m) (p : A.Splits m) :
    A.defect g s (g.R.pt m) = 0 := by
  rw [A.defect_eq g s h,A.grade_fixed s p,gap_eq_zero]

lemma split_shadow (x y : Score2 F.Generic)
    (parts : ∀ r, ∃ s, x.ge r = A.generic s ∧ y.gt (-r) = A.generic sᶜ)
    {m} (h : Near g.d F.free m) (p : A.Splits m) :
    g.R.J x (g.R.pt m) + g.R.J y (g.R.pt m) = 0 := by
  have e : g.R.shadow x y (g.R.pt m) = fun _ => 0 := by
    funext r
    obtain ⟨s,sx,sy⟩ := parts r
    rw [shadow,sx,sy]
    exact A.split_zero g s h p
  rw [← neg_eq_zero,(g.valid.shadow_integral x y h).2,e,MeasureTheory.integral_zero]

lemma sweep_split (x y : Score2 F.Generic)
    (parts : ∀ r, ∃ s, x.ge r = A.generic s ∧ y.gt (-r) = A.generic sᶜ)
    {l} (sep : Distinguishes l) (z) :
    g.R.J x (A.sweep g l z) + g.R.J y (A.sweep g l z) = 0 := by
  have c t : Continuous (fun z => g.R.J t (A.sweep g l z)) :=
    continuous_iff_continuousAt.mpr fun z => g.valid.orbit_J tendsto_const_nhds
      ((A.sweep_lip g l).continuous.tendsto z)
  revert z
  refine g.induct (isClosed_eq ((c x).add (c y)) continuous_const) ?_
  intro m h
  rw [A.sweep_pt g l h]
  exact A.split_shadow g x y parts (A.near_batch g l h) (A.splits_batch sep m)

end Framer
end Section
end OAI.NumberTheory.Langlands.BlochKato
