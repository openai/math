import OAI.Geometry.ExoticSphere.TorusFactors

/-!
On a convex normal disk, two pairs of framed parallel tori are ambiently isotopic if their normal
frames have matching determinant signs up to exchanging the tori.
-/

namespace OAI.Geometry.Skein.ChartIsotopy

noncomputable section
open scoped ContDiff _root_.Topology _root_.Manifold Function RealInnerProductSpace Classical
open Skein SeparatingCut
open Set Function Filter Manifold.PartialDiffeomorph
open Isotopy Isotopy.ParallelTori

namespace TorusPair
variable {S : Ambient} {c : ParallelTori.TubeChart S.X}

abbrev IsotopicIn (A : Set S.X) (x y : FramedSubmanifold AmbientSpace S.X 2) :=
  ∃ m : PositiveDiffeomorph S, m.IsotopicIn A ∧ x.pushforward m.chart = y

lemma IsotopicIn.trans {A : Set S.X} {x y z : FramedSubmanifold AmbientSpace S.X 2}
    (u : IsotopicIn A x y) (v : IsotopicIn A y z) :
    IsotopicIn A x z := by
  obtain ⟨m, p, rfl⟩ := u; obtain ⟨n, t, rfl⟩ := v
  refine ⟨m.trans n, p.trans t, ?_⟩
  rw [FramedSubmanifold.pushforward_pushforward]

  apply FramedSubmanifold.ext_frame; funext x'
  rw [FramedSubmanifold.pushforward_frame _ _ (by trivial), FramedSubmanifold.pushforward_frame _ _
      (by exact And.intro trivial trivial)]
  rfl

lemma IsotopicIn.symm {A : Set S.X} {x y : FramedSubmanifold AmbientSpace S.X 2}
    (u : IsotopicIn A x y) :
    IsotopicIn A y x := by
  obtain ⟨m, p, rfl⟩ := u; exact ⟨m.symm, p.symm, x.pushforward_diff_symm m.f⟩

variable {V : Set NormalPlane} (d : Convex ℝ V) (openAt : IsOpen V) (land : univ ×ˢ V ⊆ c.source)
    {A : Set S.X} (l : c '' (univ ×ˢ V) ⊆ A) (oA : IsOpen A)
    (p q : FramedPair c) (e : CentersIn V p) (g : CentersIn V q)

include d land l oA e g
lemma isotopicIn_of_mixable (u : 0 ≤ ⟪ParallelTori.separation p, ParallelTori.separation q⟫)
    (h : ∀ i, SegmentInvertible (p.slice i).frame (q.slice i).frame) :
    IsotopicIn A p.sheet q.sheet := by
  let t := Real.smoothTransition
  have T (w : ℝ) : t w ∈ Icc (0 : ℝ) 1 := transition_mem w
  have k : ContDiff ℝ ∞ t := Real.smoothTransition.contDiff
  let P (r : ℝ) (i : Bool) := mix (t r) (p.slice i).center (q.slice i).center
  let Q (r : ℝ) (i : Bool) :=
    mix (t r) (p.slice i).frame.toContinuousLinearMap (q.slice i).frame.toContinuousLinearMap
  have hit (r : ℝ) (i : Bool) : P r i ∈ V :=
    d (e i) (g i) (sub_nonneg.mpr (T r).2) (T r).1 (by ring)
  let F (r : ℝ) : FramedPair c :=
    ⟨fun i => ⟨P r i, frameOfDetNeZero (Q r i) (h i _ (T r)), fun _ => land ⟨trivial, hit r i⟩⟩,
        mix_centers_ne (T r) u⟩
  have a (r i) : ((F r).slice i).frame.toContinuousLinearMap = Q r i :=
    coe_frameOfDetNeZero _ (h i _ (T r))
  have j (r i) : ((F r).slice i).center = P r i := rfl
  have w (r) (v : r ≤ 0) : F r = p :=
    pair_ext (by simp [j, P, t, Real.smoothTransition.zero_of_nonpos v])
      (by simp [a, Q, t, Real.smoothTransition.zero_of_nonpos v])
  have y (r) (l : 1 ≤ r) : F r = q :=
    pair_ext (by simp [j, P, t, Real.smoothTransition.one_of_one_le l])
      (by simp [a, Q, t, Real.smoothTransition.one_of_one_le l])
  have f i : SmoothMotion (fun r => (F r).slice i) := by
    refine ⟨?_, ?_, fun z p => (by rw [w z p, w 0 le_rfl]), fun z p => (by rw [y z p, y 1 le_rfl])⟩
    · simp_rw[j]; exact ((contDiff_const.sub k).smul contDiff_const).add (k.smul contDiff_const)
    simp_rw[a]; exact ((contDiff_const.sub k).smul contDiff_const).add (k.smul contDiff_const)
  have v (i r) : ((F r).slice i).sheet.support⊆ A:= by rw [((F r).slice i).support_eq_range]; rintro _ ⟨x,g⟩; exact g ▸ l (mem_image_of_mem _ (show (x,((F r).slice i).center)∈univ ×ˢ V from ⟨trivial,hit r i⟩))
  obtain ⟨m, a, d⟩ :=
    exists_isotopy_tori (c := fun (_ : Bool) => c) oA f v (fun x => (F x).pairwise_disjoint) 0 1

  rw [← w 0 le_rfl, ← y 1 le_rfl]; refine ⟨m, a, ExoticSphere.SeamTori.TorusFactor.move_union m (p := fun i => ((F 0).slice i).sheet) (q := fun i => ((F 1).slice i).sheet) (FramedPair.support_eq_iUnion ..) ?_ (FramedPair.support_eq_iUnion ..) ?_ d⟩
  · exact fun i x h => FramedSubmanifold.union_frame (fun i => ((F 0).slice i).sheet) _ _ h
  exact fun i x h => FramedSubmanifold.union_frame (fun i => ((F 1).slice i).sheet) _ _ h

include openAt

lemma isotopicIn_of_det_sign (h : ∀ i, 0 < (p.slice i).frame.toContinuousLinearMap.det*(q.slice
        i).frame.toContinuousLinearMap.det) :
    IsotopicIn A p.sheet q.sheet := by
  choose b s t using (fun i => exists_common_frame _ _ (h i)); let x := (p.slice true).center
  obtain ⟨r, U, l'⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (openAt.mem_nhds (show x ∈ V from e true))
  obtain ⟨z, p₁, q₁, a, m⟩ :=
    exists_small_common_direction (x := ParallelTori.separation p) (y := ParallelTori.separation q)
      U
  let u (i : Bool) := if i then x else z+x
  have k i : u i ∈ V := l' (by cases i <;> simp [u, Metric.mem_closedBall, q₁, U.le])
  let w : FramedPair c :=
    ⟨fun i => ⟨u i, b i, fun _ => land ⟨trivial, k i⟩⟩, fun f => p₁
        (add_eq_right.mp (show z+x = x from f))⟩
  have v : ParallelTori.separation w = z := add_sub_cancel_right _ _
  exact IsotopicIn.trans (isotopicIn_of_mixable d land l oA p w e k (by rwa [v]) s)
    (IsotopicIn.symm (isotopicIn_of_mixable d land l oA q w g k (by rwa[v]) t))

omit d land l oA e g openAt
-- Relabel, use pairwise sign product even.
def OppositeSigns (p : FramedPair c) :=
  (p.slice false).frame.toContinuousLinearMap.det * (p.slice true).frame.toContinuousLinearMap.det <
    0

def swap (p : FramedPair c) : FramedPair c := ⟨fun i => p.slice (!i), Ne.symm p.centers_ne⟩

lemma combined_swap : (swap p).sheet = p.sheet := by
 apply FramedSubmanifold.ext
 · rw [FramedPair.support_eq_iUnion, FramedPair.support_eq_iUnion]; ext; simp [swap, or_comm]
 intro x u; rw [FramedPair.support_eq_iUnion] at u
 obtain ⟨i, d⟩ := mem_iUnion.mp u
 exact (FramedSubmanifold.union_frame (fun i => ((swap p).slice i).sheet) _ _ d).trans
   (FramedSubmanifold.union_frame (fun i => (p.slice i).sheet) _ _ (i := !i) d).symm

include d land l oA e g openAt
theorem isotopicIn_of_oppositeSigns (h : OppositeSigns p) (v : OppositeSigns q) :
    IsotopicIn A p.sheet q.sheet := by
  obtain ⟨a,b⟩|⟨a,b⟩:= mul_neg_iff.mp h <;> obtain ⟨y,z⟩|⟨y,z⟩ := mul_neg_iff.mp v
  · exact isotopicIn_of_det_sign d openAt land l oA p q e g (by rintro (_|_); exact mul_pos a y; exact mul_pos_of_neg_of_neg b z)
  · rw [← combined_swap q]; exact isotopicIn_of_det_sign d openAt land l oA p (swap q) e (fun i=> g _) (by rintro (_|_); exact mul_pos a z; exact mul_pos_of_neg_of_neg b y)
  · rw [← combined_swap q]; exact isotopicIn_of_det_sign d openAt land l oA p (swap q) e (fun i=> g _) (by rintro (_|_); exact mul_pos_of_neg_of_neg a z; exact mul_pos b y)
  exact isotopicIn_of_det_sign d openAt land l oA p q e g (by rintro (_|_); exact mul_pos_of_neg_of_neg a y; exact mul_pos b z)

end TorusPair

end

end OAI.Geometry.Skein.ChartIsotopy
