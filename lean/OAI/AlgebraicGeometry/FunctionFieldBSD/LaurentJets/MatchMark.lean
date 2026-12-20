module

public import OAI.AlgebraicGeometry.FunctionFieldBSD.LaurentJets.RectMark

/-!
# The expansion predicate in terms of rectangular matching
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.FunctionFieldBSD.Panel

open _root_.AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence Surf BFlag

variable {k : Type} [Field k] [IsAlgClosed k] {d : ℕ} (P : Panel k d) {n : ℕ}


open Jet Scheme

omit [IsAlgClosed k] in
lemma _root_.OAI.AlgebraicGeometry.FunctionFieldBSD.Surf.Jet.eq_of_zero_width {S : Type} {w : Option ℕ}
    (z z' : Jet k S 0 w) : z = z' := by
  refine ext_box fun i j h ↦ ?_
  unfold Box at h
  omega

attribute [local instance] strictAlg

abbrev MarkMatch (s : Mark d) (p : (P.D n).GeomPt)
    (r : (P.D n).R0) (z : Jet k (Mark d) n) (m : ℕ) : Prop :=
  Matches (p.r0 (P.xR0 n)) (p.r0 (P.axisR0 s.1 n)) m (spot s z) (p.r0 r)

lemma hasExpansion_iff_markMatch {r : (P.D n).R0} {z} :
    P.HasExpansion r z ↔ ∀ (hn : 0 < n) (s) (m), P.MarkMatch s (P.ptD hn s) r z m := by
  constructor
  · intro h hn s m
    refine ⟨h.vert.spot s, ?_⟩
    simpa [rectEval_apply, rect_eq, spot, Algebra.smul_def] using! h.agree hn s m
  · intro h
    constructor
    · rcases n.eq_zero_or_pos with rfl|hn
      · rw [z.eq_of_zero_width 0]
        exact Bound.zero
      · exact bound_iff_spot.mpr fun s ↦ (h hn s 0).vert
    · intro hn s m
      simpa [rectEval_apply, rect_eq, spot, Algebra.smul_def] using! (h hn s m).dvd

omit [IsAlgClosed k] in
lemma axisD_sum_pointD (hn : 0 < n) (s : Mark d) :
    P.F.axisD .Y n (P.pointD hn s) + P.F.axisD .W n (P.pointD hn s) = 1 := by
  have := P.nonunit_pointD hn s
  simp only [axisD, Hom.rawMap_apply, isUnit_map_iff] at this
  rw [axisD, axisD, Hom.rawMap_apply, Hom.rawMap_apply, ← map_add]
  change (P.ι n).mapOs _ (P.F.z _) = 1
  rw [P.F.z_one (P.F.nonunit_D _) this, map_one]

omit [IsAlgClosed k] in
lemma axisD_pointD_other (hn : 0 < n) (s : Mark d) (b : Side) (h : s.1 ≠ b) :
    P.F.axisD b n (P.pointD hn s) = 1 - P.F.axisD s.1 n (P.pointD hn s) := by
  rw [eq_sub_iff_add_eq]
  have := P.axisD_sum_pointD hn s
  obtain ⟨a,i⟩ := s
  cases a <;> cases b
  · exact (h rfl).elim
  · exact (add_comm ..).trans this
  · exact this
  · exact (h rfl).elim

lemma ptD_axisR0_other (hn : 0 < n) (s : Mark d) (b : Side) (h : s.1 ≠ b) :
    (P.ptD hn s).r0 (P.axisR0 b n) = 1 - (P.ptD hn s).r0 (P.axisR0 s.1 n) := by
  have := P.axisD_pointD_other hn s b h
  rw [← P.ptD_center] at this
  rw [axisR0, axisR0, eval_rawR0, eval_rawR0, this, map_sub, map_one]

end OAI.AlgebraicGeometry.FunctionFieldBSD.Panel
