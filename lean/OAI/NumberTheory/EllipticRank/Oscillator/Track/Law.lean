module
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Repeat
public import OAI.NumberTheory.EllipticRank.Oscillator.Track.Pairing
public import OAI.NumberTheory.RankCircuits.Ramp.March

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp.Track

open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

variable {E : EC.Env} {A : Arena topS} {V : A.Obj}

private theorem linear {X : ℕˢ → topS.R} (l : Legal X)
    {n} (hn : n ≤ num) (a r : ℝˢ)
    (z : (X 0).val =ₐ[snipS.v] a)
    (h : ∀ i < n, (X (i+1)).val - (X i).val =ₐ[snipS.v] r) :
    (X n).val =ₐ[snipS.v] a + n * r := by
  let f : ℕˢ ⟶ᵢ ℝˢ := ★(fun i => a + i*r)
  rw [← show f n = a+n*r by standardize; rfl]
  refine march_approx f (by trop [show (0:ℝˢ) ≤ n ∧ (n:ℝˢ) ≤ num by constructor <;> cash])
    (by trop) l (by rwa [show f 0 = a by standardize; simp]) fun i hi => ?_
  rw [show f (i+1)-f i=r by standardize; push_cast; ring]
  exact h i hi

private theorem steady {X : ℕˢ → topS.R} (l : Legal X)
    {n} (hn : n ≤ num)
    (h : ∀ i < n, (X (i+1)).val =ₐ[snipS.v] (X i).val) :
    (X n).val =ₐ[snipS.v] (X 0).val := by
  simpa only [mul_zero,add_zero] using linear l hn (X 0).val 0 (by trop) (fun i e => by trop [h i e])

private theorem constant_diff {X : ℕˢ → topS.R} (l : Legal X)
    (h : ∀ i, i+1 < num →
      (X (i+1+1)).val - 2*(X (i+1)).val + (X i).val =ₐ[snipS.v] 0) :
    (X num).val =ₐ[snipS.v] (X 0).val + num * ((X (0+1)).val-(X 0).val) :=
  linear l le_rfl _ _ (by trop) fun i e => by
    have t := steady (X:=fun k => X (k+1) - X k) (by legal) e.le
      (fun k a => by rtrop [h k (by standardize with a e; omega)])
    rtrop

/-- A vertical key, avoiding wire j and all its copies. -/
structure Bed (j : Marker) (u : Keys E) : Prop where
  cost : Cheap u
  zone : Uses (range j 0) u

namespace Book

variable (c : Console E V) (j : Marker) (p q : Pass)

/-- Cost for two backgrounds with replicated voices. -/
def span (u v : Keys E) (n) := sqd c (copies j p u n) (copies j q v n)

theorem span_zero (u v) : span c j p q u v 0 = sqd c u v := by
  rw [span,copies_zero,copies_zero]

theorem span_one (u v) : span c j p q u v (0+1) =
    sqd c (voice (lead j) p ⋈ u) (voice (lead j) q ⋈ v) := by
  rw [span,copies_succ,copies_succ,lane_zero,copies_zero,copies_zero]

variable {c j} {u v : Keys E} [Oven V]

/-- Removing all `num` voices in case of identical signals. -/
theorem span_rest (b : Book c) (a : Bed j u) (d : Bed j v) :
    (span c j p p u v num).val =ₐ[snipS.v] (sqd c u v).val := by
  rw [← span_zero c j p p u v]
  refine steady (by unfold span; legal) le_rfl (fun k e => ?_)
  rw [span,span,copies_succ,copies_succ]
  exact sqd_echo c (b.right (left_voice _ _)
    (((copies_zone j p a.zone k).extend (range_one _ e)).right (copies_ok _ _ a.cost e.le))
    (((copies_zone j p d.zone k).extend (range_one _ e)).right (copies_ok _ _ d.cost e.le)))

private def curvature (c : Console E V) (p q : Pass) (i k : Pin) :=
  2 * (sqd c (voice i p) (voice i q)).val -
    (sqd c (voice i q ⋈ voice k p) (voice i p ⋈ voice k q)).val

private theorem span_diff (b : Book c) (a : Bed j u) (d : Bed j v) {n} (h : n+1 < num) :
    (span c j p q u v (n+1+1)).val - 2 * (span c j p q u v (n+1)).val +
      (span c j p q u v n).val =ₐ[snipS.v] curvature c p q (lane j (n+1)) (lane j n) := by
  simp only [span,copies_succ]
  have hn : n ≤ num := by standardize with h; omega
  exact b.diff p q (lane_diff _ h)
    (copies_ok _ _ a.cost hn) (copies_ok _ _ d.cost hn)
    ((copies_zone j p a.zone n).extend (range_two _ h))
    ((copies_zone j q d.zone n).extend (range_two _ h))

/-- Difference of two experiments identical except for the vertical background. -/
theorem contrast (b : Book c) (a : Bed j u) (d : Bed j v) :
    (span c j p q u v num).val - (span c j p q u u num).val =ₐ[snipS.v]
      (sqd c u v).val + num * (
        (sqd c (voice (lead j) p ⋈ u) (voice (lead j) q ⋈ v)).val -
        (sqd c (voice (lead j) p ⋈ u) (voice (lead j) q ⋈ u)).val -
        (sqd c u v).val) := by
  have e := constant_diff (X:=fun n => span c j p q u v n - span c j p q u u n)
    (by unfold span; legal)
    (fun _ h => by rtrop [b.span_diff p q a d h,b.span_diff p q a a h])
  rw [span_zero,span_zero, sqd_self, sub_zero, span_one,span_one] at e
  rtrop
