import OAI.Geometry.Skein.BallContraction

/-!
Agreement of binary contractions permits induction on the number of input balls. The extension
satisfies linearity, substitution and invariance under isotopy.
-/

/-! ## A single-valued evaluation at arity n+1 -/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Contraction Evaluation
namespace Confluence
variable {H : BallOperations} {F G T : FramedLink} {s : DiskReading.Filling H F}
  {a b c d : DiskReading.Slot H} {l w r r' : List (DiskReading.Slot H)} {B C : AmbientBall}
variable {n : ℕ} {e : Evaluation H} (p : EulerShift.HasEulerShift H) (u : ReparamIdentity H)
  (t : BallContraction.EvaluationLaws e n) (x : 3 ≤ n) (y : s.holes.length = n+1)
include p u t x y
lemma same_pair (i : Within B G l r s) (k : Within C T l r' s) (h : l.length = 2) :
    e.signedValue i = e.signedValue k := by
 have j := i.holes.length_eq; rw [y, List.length_append, h] at j; have d := List.perm_append_left_iff l|>.mp (i.holes.symm.trans k.holes)
 have m := Contraction.permute_inputs k (.refl _) d.symm
 suffices u : e.signedValue i=e.signedValue m by exact u.trans (Contraction.permute_outer k d.symm m t (by rw [← d.length_eq]; omega)).symm
 rcases r with _|⟨a,r⟩; simp at j; omega
 cases r with
 | nil => simp at j; omega
 | cons b l'=>
   obtain ⟨X, Y, D, L, R, S, h', w, o, i₀, i₁, s₀, s₁⟩ := EnclosingBall.exists_disjoint_enclosure (s := a) (p := b) (r := l') i m (by intro v; simp [v] at h)
   have P : s.holes.length ≤ n+1 := y.le

   have v₀ :=
     Nested.signedValue_nested_succ (l := l) (w := []) (r := a::b::l') h'
       (List.append_nil l|>.symm ▸ i) i₀ t p u h (by simp) x P
   have v₁ :=
     Nested.signedValue_nested_succ (l := l) (w := []) (r := a::b::l') w
       (List.append_nil l|>.symm ▸ m) i₁ t p u h (by simp) x P
   simp only [List.append_nil] at v₀ v₁; exact v₀.symm.trans (((Disjoint.signedValue_disjoint h' o s₀ t h rfl P).trans (Disjoint.signedValue_disjoint w o s₁ t h rfl P).symm).trans v₁)

lemma shared_input (i : Within B G [a, b] r s) (k : Within C T [a, c] r' s) :
    e.signedValue i = e.signedValue k := by
 by_cases v : b = c; subst c; exact same_pair p u t x y i k rfl
 have d : (b::r).Perm (c::r') := List.perm_cons a |>.mp (i.holes.symm.trans k.holes)
 have m : c ∈ r := (List.mem_cons.mp (d.mem_iff.mpr List.mem_cons_self)).resolve_left (Ne.symm v); obtain ⟨w, S, d⟩ := List.mem_iff_append.mp m; subst r
 have h :=
   Contraction.permute_inputs i (.refl _) (show _ from (show (w++ c :: S).Perm
         (c::(w++ S)) from List.perm_middle))
 have w' : e.signedValue i = e.signedValue h := same_pair p u t x y i h rfl
 obtain ⟨D, L, q, v⟩ := EnclosingBall.enlarge_by_one h
 have g : Within D L ([a, c]++[b]) (w++S) s := Contraction.permute_inputs q (l' := [a, c]++[b]) (by apply List.Perm.cons; exact .swap _ _ _) (.refl _)
 obtain ⟨X, M, A, Z⟩ := EnclosingBall.exclude_one g (by simp)
 have P : s.holes.length ≤ n+1 := y.le
 refine w'.trans ((Nested.signedValue_nested_succ h q v t p u (show [a, b].length = 2 from rfl)
       (by simp) x P).trans
   ((Contraction.permute_inner q ?_ g t p ?_ ?_).trans ((Nested.signedValue_nested_succ A g Z t p u rfl (by simp) x P).symm.trans (same_pair p u t x y A k rfl))))
 · apply List.Perm.cons; exact .swap ..
 · have o := q.holes.length_eq; rw [y, List.length_append] at o; have p : ([a, b]++[c]).length = 3 := rfl; omega
 simpa

lemma exists_pair_with_same_value (i : Within B G [a, b] r s) (c : DiskReading.Slot H)
    (z : c ∈ s.holes) :
    ∃ B : AmbientBall, ∃ (G : FramedLink) (d : DiskReading.Slot H) (r' : List (DiskReading.Slot H)),
      ∃ k : Within B G [c, d] r' s, e.signedValue k = e.signedValue i := by
 have f {x : DiskReading.Slot H} {L : FramedLink} {B : AmbientBall} {r}
     (u' : Within B L [a, x] r s) :
     ∃ j : Within B L [x, a] r s, e.signedValue j = e.signedValue i := by
    have k : List.Perm [x, a] [a, x] := .swap ..
    refine ⟨Contraction.permute_inputs u' k.symm (.refl _),
        (Contraction.permute_inner _ k u' t p ?_ ?_).trans (shared_input p u t ‹3 ≤ n› y u' i)⟩
    · have v := u'.holes.length_eq; rw [y, List.length_append] at v; have h : [a, x].length = 2 := rfl; omega
    simp; omega
 rcases (List.mem_append.mp (i.holes.mem_iff.mp z)) with h|h
 · rcases (by simpa using h : c=a∨c=b) with t|u
   · subst c; exact ⟨_, _, _, _, i, rfl⟩
   subst c; obtain ⟨k, v⟩ := f i; exact ⟨_, _, _, _, k, v⟩
 let j := i.holes; obtain ⟨l, r, y⟩ := List.mem_iff_append.mp h; rw [y] at j
 let w := l++r; have u : s.holes.Perm ([a, c]++ (b::w)) := j.trans (((show List.Perm _ _ from (show List.Perm (l++c::r) (c::w) from List.perm_middle)).append_left [a, b]).trans (.cons _ (.swap ..)))
 obtain ⟨D, V, t⟩ := EnclosingBall.exists_enclosure s u (by simp); obtain ⟨k, v⟩ := f t; exact ⟨_, _, _, _, k, v⟩

omit p u t x y in
lemma two_or_more {α:Type*} {l:List α} (i:2≤l.length) : ∃ a b r,l=a::b::r := by rcases l with _ | ⟨a,r⟩; simp at i; cases r; norm_num at i; simp

lemma independent_of_pair (i : Within B G l r s) (k : Within C T w r' s) (h : l.length = 2)
    (j : w.length = 2) :
    e.signedValue i = e.signedValue k := by
 obtain ⟨a, b, l', rfl⟩ := two_or_more h.ge; obtain ⟨c, d, w, rfl⟩ := two_or_more j.ge
 obtain rfl : l'= []:= by simpa using h
 obtain rfl : w=[]:=by simpa using j
 obtain ⟨D, L, q, m, Y, v⟩ := exists_pair_with_same_value p u t x y i c (k.holes.mem_iff.mpr (by simp)); exact v.symm.trans (shared_input p u t x y Y k)

omit u t x y in
lemma exists_homogeneous_value {l r : List (DiskReading.Slot H)} (i : Within B G l r s) :
    ∃ h : H.Label F s.degree, e.signedValue i = includeLabel H _ _ h := by
 let h := e.value (e.contract i); have z : s.degree = (e.contract i).degree := Decomposition.degree_insertParent i p (e.value i.restrictedDiagram); refine ⟨GradedPermutation.permSign i.holes • GradedPermutation.castLabel z.symm h, ?_⟩; rw [map_smul, GradedPermutation.include_cast]; rfl

theorem exists_common_value :
    ∃ h : H.Label F s.degree, ∀ (V : AmbientBall) (L : FramedLink) (l r : List (DiskReading.Slot H))
      (i : Within V L l r s), l.length = 2→ includeLabel H _ _ h = e.signedValue i := by
 obtain ⟨a, b, r, v⟩ := two_or_more (l := s.holes) (by omega); obtain ⟨V, L, i⟩ := EnclosingBall.exists_enclosure (l := [a, b]) (r := r) s (by rw [v]; exact .refl _) (by simp)
 obtain ⟨h, H⟩ := exists_homogeneous_value (e := e) p i; exact ⟨h, fun V L l r z j => H.symm.trans (independent_of_pair p u t x y i z rfl j)⟩

end Confluence

end

end OAI.Geometry.Skein.BallContraction

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Contraction Evaluation
namespace InductionStep
variable {H : BallOperations}
namespace Agreement
variable {n : ℕ} {e f : Evaluation H}

def AgreesThrough (e f : Evaluation H) (n : ℕ) :=
  ∀ (K : FramedLink) (F : DiskReading.Filling H K), HasAtMost F n→ e.value F = f.value F

abbrev ReducesPairs (e f : Evaluation H) (n : ℕ) :=
  ∀ {K : FramedLink} {F : DiskReading.Filling H K}, F.holes.length = n+1→ ∀ {T : FramedLink}
    {B l r}, ∀ i : Within B T l r F, l.length = 2→ f.gradedValue F = e.signedValue i

variable (p : AgreesThrough e f n) {F : FramedLink} {s t : DiskReading.Filling H F}
  {B : AmbientBall} {l r : List (DiskReading.Slot H)} {T : FramedLink}
include p
lemma gradedValue_eq (t : HasAtMost s n) : f.gradedValue s = e.gradedValue s := by
  rw [gradedValue, gradedValue, p F s t]

lemma contract_eq (i : Within B T l r s) (u : l.length ≤ n) : f.contract i = e.contract i := by
  rw [contract, contract, p T i.restrictedDiagram (by rw [HasAtMost, Decomposition.restricted_length]; exact u)]

lemma signedValue_eq (i : Within B T l r s) (u : l.length ≤ n) (b : r.length+1 ≤ n) :
    f.signedValue i = e.signedValue i := by
 rw [signedValue, signedValue, contract_eq p i u, gradedValue_eq p (show HasAtMost _ n from (by rw [HasAtMost, contract_length]; exact b))]

variable (A : BallContraction.EvaluationLaws e n) (R : 2 ≤ n)
include A R
lemma contraction_of_bounded (i : Within B T l r s) (u : l.length ≤ 2) (b : r.length+1 ≤ n)
    (v : s.holes.length ≤ n) :
    f.gradedValue s = f.signedValue i := by
  rw [Agreement.signedValue_eq p i (by omega) b, gradedValue_eq p (show HasAtMost _ n from v),
      A.binaryContraction i u v b]

variable (k : ReducesPairs e f n)
include k
lemma pair_contraction (i : Within B T l r s) (u : l.length = 2) (v : s.holes.length ≤ n+1) :
    f.gradedValue s = f.signedValue i := by
 have j := i.holes.length_eq; rw [List.length_append, u] at j
 have h:r.length +1≤n:= by omega
 rcases v.lt_or_eq with p'|p'; exacts [contraction_of_bounded p A R i u.le h (by omega),(k p' i u).trans (Agreement.signedValue_eq p i (by omega) h).symm]

lemma graded_permutation {c} (v : SignedPerm DiskReading.Slot.h s.holes t.holes c)
    (u : HasAtMost s (n+1)) (q : s.sheet = t.sheet) :
    f.gradedValue s = c • f.gradedValue t := by
 unfold HasAtMost at u; by_cases a : s.holes.length ≤ n
 · rw [gradedValue_eq p (show HasAtMost _ n from a), gradedValue_eq p (show HasAtMost t n from v.perm.length_eq.ge.trans a)]; exact A.gradedPerm v a q
 obtain ⟨x, y, r, g⟩ := Confluence.two_or_more (l := s.holes) (by omega)
 obtain ⟨V, M, i⟩ := EnclosingBall.exists_enclosure s (l := [x, y]) (r := r) (by rw [g]; exact .refl _) (by simp)
 have j := Contraction.enclosure_of_perm i _ v.perm q; exact (pair_contraction p A R k i rfl u).trans ((Contraction.signed_perm i j v q).trans (congrArg (c • ·) (pair_contraction p A R k j rfl (v.perm.length_eq ▸ u)).symm))

end Agreement
open Agreement
variable {n : ℕ} {e f : Evaluation H} {F : FramedLink} {s : DiskReading.Filling H F}
  {B : AmbientBall} {l w r : List (DiskReading.Slot H)} {T : FramedLink}
open EnclosingBall

lemma exists_disjoint_pair (i : Within B T l (w++r) s) (q : w≠[]) :
    ∃ C : AmbientBall, ∃ U : FramedLink, Within C U w (l++r) s ∧ Disjoint B.body C.body := by
 let Q := disk 4 \ holeBodies r; let U := Q \ B.body
 have h : s.holes.Perm (w++(l++r)) :=
   i.holes.trans
     (by simpa only [← List.append_assoc] using (List.perm_append_comm (l₁ := l) (l₂ := w)).append_right r)
 have p := i.apart; rw [Puncture.holeBodies_append] at p
 have v := (s.valid.perm i.holes).apart; replace v := (List.pairwise_append.mp v).2.1
 have d := Substitution.bodies_subset_disk s; rw [bodies_perm_append s i.holes, Puncture.holeBodies_append] at d
 have k : holeBodies w ⊆ U := by
    intro x j; exact ⟨⟨d (.inr (.inl j)), Set.disjoint_left.mp (disjoint_bodies v) j⟩, Set.disjoint_right.mp p (.inl j)⟩
 have g := Configuration.isPreconnected_punctured isOpen_disk isPreconnected_disk _ (pairwiseDisjoint_balls (List.pairwise_append.mp v).2.1) ((bodies_eq_union r) ▸ ((subset_union_right.trans subset_union_right).trans d)); rw [←bodies_eq_union] at g
 have o : IsOpen Q := isOpen_disk.sdiff (Puncture.isClosed_holeBodies _); have u : IsOpen U := o.sdiff B.body_closed
 obtain ⟨C, T, j, b⟩ := exists_enclosure_in (V := U) s (sdiff_subset.trans sdiff_subset) u ⟨(bodies_nonempty q).mono k, B.isPreconnected_diff_ball (W := Q) (fun x j => ⟨i.in_disk j, mt Or.inr (Set.disjoint_left.mp p j)⟩) o g⟩ h k (by rw [Puncture.holeBodies_append]; exact Set.disjoint_left.mpr fun x u p => p.elim (fun p => u.2 (B.inside_sub (i.holes_subset_inside p))) (fun p => u.1.2 p))
 exact ⟨_, _, j, Set.disjoint_right.mpr fun x p => (b p).2⟩

variable (p : AgreesThrough e f n) (A : BallContraction.EvaluationLaws e n) (R : 2 ≤ n)
  (z : ReducesPairs e f n)
include p A R z

lemma contraction_at_succ (i : Within B T l r s) (u : l.length ≤ 2) (d : s.holes.length ≤ n+1)
    (k : r.length+1 ≤ n+1) :
    f.gradedValue s = f.signedValue i := by
 have v := i.holes.length_eq; rw [List.length_append] at v
 rcases u.lt_or_eq with j|j; swap; exact pair_contraction p A R z i j d
 by_cases m : r.length < 2; exact contraction_of_bounded p A R i u (by omega) (by omega)
 obtain ⟨x, y, r, rfl⟩ := Confluence.two_or_more (Nat.le_of_not_lt m); simp only [List.length_cons] at m v k
 obtain ⟨C, T, w, g⟩ := exists_disjoint_pair (w := [x, y]) (r := r) i (by simp)
 rw [pair_contraction p A R z w rfl d]; symm
 refine Disjoint.signedValue_commutes (w := [x, y]) i w g
   (fun j k l => Agreement.graded_permutation p A R z j k l)
   (pair_contraction p A R z (Disjoint.encloseAfterContraction i w g f) rfl ?_)
   (contraction_of_bounded p A R (Disjoint.encloseAfterContraction w i g.symm f) u ?_ ?_) ?_
 · rw [Evaluation.contract_length]; exact k
 · rw [List.length_cons]; omega
 · rw [Evaluation.contract_length, List.length_append]; omega
 omega

end InductionStep

end

end OAI.Geometry.Skein.BallContraction

namespace OAI.Geometry.Skein.BallContraction.InductionStep

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Evaluation Agreement
variable {H : BallOperations}
namespace Reframe
variable {F G : FramedLink} {s t : DiskReading.Filling H F} {l l' r r' : List (DiskReading.Slot H)}
  {B : AmbientBall}
variable (i : Within B G l r s) (k : List.Forall₂ DiskReading.Slot.Reparam l l')
variable (v : s.Reparam t)
include i k v
lemma enclosure (p : t.holes.Perm (l'++r')) (a : List.Forall₂ DiskReading.Slot.Reparam r r') :
    Within B G l' r' t := by
 refine ⟨i.in_disk, p, (GradedPermutation.regions_eq_of_reparam k).2.1 ▸ i.holes_subset_inside,
     (GradedPermutation.regions_eq_of_reparam a).2.1 ▸ i.apart, fun x j => ?_⟩
 refine EventuallyEq.trans ?_ (i.on_rim x j); have u : x ∉ holeBodies s.holes := by
   rw [EnclosingBall.bodies_perm_append s i.holes]; exact fun p => p.elim (fun p => disjoint_right.mp B.inside_disj_boundary j (i.holes_subset_inside p)) (Set.disjoint_left.mp i.apart (B.boundary_sub j))
 filter_upwards [(Puncture.isClosed_holeBodies _).isOpen_compl.mem_nhds u] with x i; exact (v.2 (mt (fun p => Puncture.interiors_subset_bodies _ p) i)).symm

omit i k v
private lemma pullbackInput (B : AmbientBall) (a b : DiskReading.Slot H) (h : a.Reparam b) :
    (Decomposition.pullbackInput B a).Reparam (Decomposition.pullbackInput B b) := by
 classical
 obtain ⟨u⟩ := h; by_cases i : a.port.body ⊆ B.chart.target; swap
 · have k : ¬ b.port.body ⊆ B.chart.target := u.reparam.body ▸ i
   unfold Decomposition.pullbackInput; rw [dite_eq_right i, dite_eq_right k]; exact ⟨u⟩
 rw [Decomposition.pullbackInput_eq B a i, Decomposition.pullbackInput_eq B b (u.reparam.body ▸ i)]
 exact ⟨u.f, u.reparam.place B.chart.symm (ℬ.preservesOrientation_symm B.preserves_orientation) i
     (u.reparam.body ▸ i), by
   -- Transport label on rechart.
   let C :=
     (b.port.place B.chart.symm (ℬ.preservesOrientation_symm B.preserves_orientation)
         (u.reparam.body ▸ (show a.port.body ⊆ B.chart.symm.source from i)))
   exact congrArg (fun b : DiskReading.Slot H => b.rechart C) u.label⟩
include i k v
variable (j : Within B G l' r' t)

lemma restriction : i.restrictedDiagram.Reparam j.restrictedDiagram := by
 refine ⟨?_, fun x p => ?_⟩
 · rw [Decomposition.restricted_inputs, Decomposition.restricted_inputs]; apply List.forall₂_map_left_iff.mpr ∘ List.forall₂_map_right_iff.mpr
   exact k.imp (fun {_ _} h => pullbackInput B _ _ h)
 by_cases h : x ∈ disk 4; swap
 · exact ((i.restrictedDiagram.valid.outerCollar _ h).trans
       (j.restrictedDiagram.valid.outerCollar _ h).symm).self_of_nhds
 let g := Metric.ball_subset_closedBall h; let c := B.chart; have z : x ∈ c.source := B.disk_subset_source g
 have m : c x ∉ slotInteriors l := mt (i.mem_holes_iff g).mp p
 have t' : c x ∉ slotInteriors s.holes :=
   (Decomposition.interiors_union i).symm ▸ (not_or.mpr ⟨m,
         mt (fun i => Puncture.interiors_subset_bodies _ i) (Set.disjoint_left.mp i.apart
           (mem_image_of_mem _ g))⟩)
 rw [(Decomposition.rim_frame i g).self_of_nhds, (Decomposition.rim_frame j g).self_of_nhds,
     s.sheet.pushforward_frame _ z, t.sheet.pushforward_frame _ z]
 exact congrArg (fun w => ContinuousLinearMap.comp w _) (v.2 t')

variable (p : EulerShift.HasEulerShift H) (A : ReparamIdentity H) {e : Evaluation H} {n : ℕ}
  (R : BallContraction.EvaluationLaws e n)
include p A R
lemma contract (u : List.Forall₂ DiskReading.Slot.Reparam r r') (h : l.length ≤ n) :
    (e.contract i).Reparam (e.contract j) := by
 let s' := restriction i k v j; have m := GradedPermutation.degree_reparam p s'; have b := (GradedPermutation.include_eq_iff m ..).mp (R.reparam s' (by rw [HasAtMost, Decomposition.restricted_length]; exact h)); have a : e.parentBall i.restrictedDiagram B = e.parentBall j.restrictedDiagram B :=
   (GradedPermutation.ball_cast m (e.value i.restrictedDiagram)).trans (congrArg (Slot.mk B G j.restrictedDiagram.degree) b)
 refine ⟨?_, fun x p => ?_⟩
 · rw [contract_inputs, contract_inputs, a]; exact List.Forall₂.cons (DiskReading.Slot.reparam_of_same A (Slot.Same.refl _)) u
 rw [contract_inputs, Decomposition.interiors_cons] at p; have g : x ∉ B.inside∪ slotInteriors r := p
 have h :=
   v.2 (show x ∉ slotInteriors s.holes from (Decomposition.interiors_union i).symm ▸
       (fun u => g (u.imp_left (fun u => Decomposition.interiors_subset i u))))
 exact ((Decomposition.outerSheet_exterior i x (mt Or.inl g)).self_of_nhds.trans h).trans
   ((Decomposition.outerSheet_exterior j x (mt Or.inl g)).self_of_nhds.symm)

end Reframe
namespace Mix
variable {e f : Evaluation H} {F G : FramedLink} {s t k : DiskReading.Filling H F}
  {l r : List (DiskReading.Slot H)} {c d : ℂ} {n : ℕ}

lemma linear_of_bounded (p : AgreesThrough e f n) (A : BallContraction.EvaluationLaws e n)
    (j : LinearAt c d s t k) (h : HasAtMost s n) :
    f.gradedValue s = c • f.gradedValue t+d • f.gradedValue k := by
 have v : t.holes.length=s.holes.length ∧ k.holes.length=s.holes.length := by rw [j.first,j.second,j.third]; simp
 exact (gradedValue_eq p h).trans ((A.linear j h).trans (by
   rw [gradedValue_eq p (show HasAtMost t n from v.1.le.trans h), gradedValue_eq p (show HasAtMost k n from v.2.le.trans h)]))

variable (p : AgreesThrough e f n) (A : BallContraction.EvaluationLaws e n) (R : 2 ≤ n)
  (D : ReducesPairs e f n)
include p A R D
omit p in
private lemma linear_at_succ {B : AmbientBall} {K} {j : Bidegree} (x y : H.Label K j)
   (i : s.holes = l++[Slot.mk B K j (c • x+d • y)]) (v : t.holes = l++[Slot.mk B K j x])
     (u : k.holes = l++[Slot.mk B K j y])
   (h : s.sheet = t.sheet) (d' : s.sheet = k.sheet) (L : s.holes.length = n+1) : f.gradedValue s =
     c • f.gradedValue t+d • f.gradedValue k := by
 let a := Slot.mk (H := H) B K j
 have b:=L; rw [i,List.length_append,List.length_singleton] at b; replace b : l.length=n:= by omega
 obtain ⟨p', q', l, rfl⟩ := Confluence.two_or_more (l := l) (by omega)
 let W := [p', q']; let r := c • x+d • y; have I : s.holes = W++ (l++[a r]) := i
 obtain ⟨C, M, w⟩ := EnclosingBall.exists_enclosure (l := W) s (List.Perm.of_eq I) (by simp [W])
 have k₁ (z : H.Label K j) (s' : DiskReading.Filling H F) (k : s'.holes = W++ (l++[a z]))
     (p' : s.sheet = s'.sheet) :
     Within C M W (l++[a z]) s' := by
    refine ⟨w.in_disk, List.Perm.of_eq k, w.holes_subset_inside, ?_, p' ▸ w.on_rim⟩
    have h := w.apart; rw [Puncture.holeBodies_append, Puncture.holeBodies_singleton] at h ⊢; exact h
 let u' := k₁ x t v h; let v' := k₁ y k u d'
 have P (z : H.Label K j) (s' : DiskReading.Filling H F) (V : s'.holes = W++ (l++[a z]))
     (q' : n+1 = s'.holes.length) (X : Within C M W (l++[a z]) s') :
     f.gradedValue s' = e.gradedValue (e.contract X) :=
   (D q'.symm X rfl).trans ((e.signedValue_eq X (show SignedPerm DiskReading.Slot.h s'.holes _
           1 from V.symm ▸ SignedPerm.refl _)).trans (one_smul ..))
 have q₀: t.holes.length=n+1:= by rw [←L,i,v]; simp
 have q₁: k.holes.length=n+1:= by rw [←L,i,u]; simp
 rw [P r s I L.symm w, P x t v q₀.symm u', P y k u q₁.symm v']
 have m (s' : DiskReading.Filling H F) (l') (i' : Within C M W l' s') (i : s'.sheet = s.sheet) : i'.restrictedDiagram = w.restrictedDiagram := Filling.ext (by rw [Decomposition.restricted_inputs, Decomposition.restricted_inputs]) (Contraction.restricted_sheet_eq i' w (by rw [i]; exact (fun _ _ => rfl)))
 refine A.linear ⟨e.parentBall w.restrictedDiagram C::l,[], B, K, j, x, y, rfl, ?_, ?_, Contraction.outer_sheet_eq w u' (by rw [h]; exact (fun _ _ => rfl)), Contraction.outer_sheet_eq w v' (by rw [d']; exact (fun _ _ => rfl))⟩ ?_
 · rw [contract_inputs, m _ _ u' h.symm]; rfl
 · rw [contract_inputs, m _ _ v' d'.symm]; rfl
 rw [HasAtMost, contract_length, List.length_append, List.length_singleton]; simpa using b.le

lemma linear (j : LinearAt c d s t k) (h : HasAtMost s (n+1)) :
    f.gradedValue s = c • f.gradedValue t+d • f.gradedValue k := by
 by_cases q : HasAtMost s n; exact linear_of_bounded p A j q
 unfold HasAtMost at h q; replace h:s.holes.length=n+1:= by omega
 obtain ⟨l, r, B, K, J, x, y, d', V, U, H₁, U₁⟩ := j; let a := Slot.mk (H := H) B K J
 let b := koszulSign J.1 (weight DiskReading.Slot.h r)
 have m (x) (s':DiskReading.Filling _ F) (v:s'.holes=l++ a x ::r) : SignedPerm DiskReading.Slot.h s'.holes ((l++r)++[a x]) b := by rw [v]; simpa [b,List.append_assoc,a,DiskReading.Slot.h] using (SignedPerm.block DiskReading.Slot.h [a x] r).prefixWith l
 have g := m _ _ d'; have j := m _ _ V; have y' := m _ _ U
 have v:t.holes.length=n+1:= by rw [←h,d',V]; simp
 have w:k.holes.length=n+1:= by rw [←h,d',U]; simp
 let K₀ := s.perm _ g.perm; let K₁ := t.perm _ j.perm; let K₂ := k.perm _ y'.perm
 rw [show f.gradedValue s = b • f.gradedValue K₀ from Agreement.graded_permutation p A R D g h.le
     rfl,
   show f.gradedValue t = b • f.gradedValue K₁ from Agreement.graded_permutation p A R D j v.le rfl,
   show f.gradedValue k = b • f.gradedValue K₂ from Agreement.graded_permutation p A R D y' w.le
     rfl,
   linear_at_succ A R D x y (c := c) (d := d) (t := K₁) (s := K₀) (k := K₂) rfl rfl rfl H₁ U₁ (g.perm.length_eq.symm.trans h), smul_add, smul_comm b c, smul_comm b d]

end Mix
namespace Laws
variable {F} {s t : DiskReading.Filling H F} {n : ℕ} {e f : Evaluation H}
variable (p : EulerShift.HasEulerShift H) (h0 : ReparamIdentity H) (a : AgreesThrough e f n)
  (A : BallContraction.EvaluationLaws e n) (R : 2 ≤ n) (D : ReducesPairs e f n)
include p h0 a A R D
lemma reparam (v : s.Reparam t) (w : HasAtMost s (n+1)) : f.gradedValue s = f.gradedValue t := by
 unfold HasAtMost at w
 have M : s.holes.length = t.holes.length := v.1.length_eq
 by_cases d : s.holes.length ≤ n; exact (gradedValue_eq a (show HasAtMost s n from d)).trans ((A.reparam v d).trans (gradedValue_eq a (show HasAtMost t n from M.ge.trans d)).symm)
 replace d:s.holes.length=n+1:= by omega
 obtain ⟨x₀, y₀, l, r⟩ := Confluence.two_or_more (l := s.holes) (by omega); obtain ⟨x₁, y₁, l', r'⟩ := Confluence.two_or_more (l := t.holes) (by omega)
 have m := v.1; rw [r, r', List.forall₂_cons, List.forall₂_cons] at m
 have h : List.Forall₂ DiskReading.Slot.Reparam [x₀, y₀] [x₁, y₁] := .cons m.1 (.cons m.2.1 .nil)
 obtain ⟨B, L, w⟩ :=
   EnclosingBall.exists_enclosure s (l := [x₀, y₀]) (r := l) (List.Perm.of_eq r) (by simp)
 have t' := Reframe.enclosure w h v (List.Perm.of_eq (show t.holes=[x₁, y₁]++ l' from r')) m.2.2
 rw [D d w rfl, D (M.symm.trans d) t' rfl, Evaluation.signedValue_eq e w (c := 1) (by rw [r]; exact .refl _), Evaluation.signedValue_eq e t' (c := 1) (by rw [r']; exact .refl _)]
 apply congrArg (1 • ·); apply A.reparam (Reframe.contract w h v t' p h0 A m.2.2 (by simp; omega)); rw [HasAtMost, contract_length]; rw [r] at d; simp at d; omega

lemma laws : BallContraction.EvaluationLaws f (n+1) :=
  ⟨graded_permutation a A R D, Mix.linear a A R D, reparam p h0 a A R D,
      fun _ d m k => contraction_at_succ a A R D _ d m k⟩

end Laws

end

end OAI.Geometry.Skein.BallContraction.InductionStep

/-! ## Construct the evaluation and completely prove the capping rule -/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Evaluation InductionStep InductionStep.Agreement
variable {H : BallOperations} {e : Evaluation H}
namespace EvaluationLaws
variable {n m : ℕ} (p : BallContraction.EvaluationLaws e n)
include p
lemma mono (d : m ≤ n) : BallContraction.EvaluationLaws e m := {
 gradedPerm := fun v r => p.gradedPerm v (r.trans d)
 linear := fun j h => p.linear j (le_trans h d)
 reparam := fun j h => p.reparam j (le_trans h d)
 binaryContraction := fun i j q u => p.binaryContraction i j (le_trans q d) (le_trans u d) }

end EvaluationLaws
namespace Induction
variable (p : EulerShift.HasEulerShift H) (t : ReparamIdentity H)
include p t
variable {n : ℕ} (A : BallContraction.EvaluationLaws e n) (d : 3 ≤ n)
include d A
open Classical in
lemma exists_successor :
    ∃ f : Evaluation H, AgreesThrough e f n ∧ BallContraction.EvaluationLaws f (n+1) := by
 let f : Evaluation H :=
   ⟨fun s => if q : s.holes.length = n+1 then (Confluence.exists_common_value p t A d q).choose else
       e.value s⟩
 have a : AgreesThrough e f n:= by intro K F m; unfold f; dsimp only; rw [dite_eq_right (Nat.ne_of_lt (show F.holes.length<n+1 from Nat.lt_succ_of_le m))]
 have q : ReducesPairs e f n := by
    intro K F u V B l r i j; unfold gradedValue f; dsimp only; rw [dite_eq_left u]; exact (Confluence.exists_common_value p t A d u).choose_spec _ _ _ _ i j
 exact ⟨f, a, Laws.laws p t a A (by omega) q⟩

omit d A p t
lemma agree_successor {f : Evaluation H} (A : BallContraction.EvaluationLaws e (n+1))
    (b : BallContraction.EvaluationLaws f (n+1)) (d : 2 ≤ n) (m : AgreesThrough e f n) :
    AgreesThrough e f (n+1) := by
 intro K F u; rcases lt_or_eq_of_le u with k|k; exact m _ _ (Nat.le_of_lt_succ k)
 obtain ⟨x, y, r, i⟩ := Confluence.two_or_more (l := F.holes) (by omega); obtain ⟨B, V, p⟩ := EnclosingBall.exists_enclosure F (l := [x, y]) (r := r) (List.Perm.of_eq i) (by simp)
 have a : r.length+1≤n:= by rw [i,List.length_cons,List.length_cons] at k; omega
 have h : e.gradedValue F = f.gradedValue F :=
   ((A.binaryContraction p le_rfl u (Nat.le_succ_of_le a)).trans
       ((Agreement.signedValue_eq m p d a).symm.trans (b.binaryContraction p le_rfl u
           (Nat.le_succ_of_le a)).symm))
 exact (show Injective (includeLabel ..) from DFinsupp.single_injective) h
include p t

abbrev AllLaws (e : Evaluation H) := ∀ n, BallContraction.EvaluationLaws e n

lemma exists_finite_extension (d0 : BallContraction.EvaluationLaws e 3) :
    ∀ n, ∃ f : Evaluation H, AgreesThrough e f 3 ∧ BallContraction.EvaluationLaws f (3+n) := by
 intro n; induction n with
 | zero=> exact ⟨e,fun _ _ _=> rfl,d0⟩
 | succ n ih=> obtain ⟨f,a,b⟩:=ih; obtain ⟨g,c,d⟩:= exists_successor p t b (by omega); exact ⟨g,fun K s i=> (a K s i).trans (c K s (le_trans i (by omega : 3 ≤ 3+n))),d⟩
omit p t
lemma unique_through {f f' : Evaluation H} (v : AgreesThrough f f' 2) :
    ∀ n, BallContraction.EvaluationLaws f n → BallContraction.EvaluationLaws f' n →
      AgreesThrough f f' n := by
 intro n; induction n with
 | zero=> exact fun _ _ _ _ g=> v _ _ (le_trans g (by omega : 0 ≤ 2))
 | succ n ih=> intro u i; by_cases h:n < 2; exact fun _ _ g=> v _ _ (le_trans g (by omega : n+1 ≤ 2)); exact agree_successor u i (by omega) (ih (u.mono (by omega)) (i.mono (by omega)))

lemma laws_of_agreement {f : Evaluation H} (i : BallContraction.EvaluationLaws f n)
    (z : AgreesThrough f e n) :
    BallContraction.EvaluationLaws e n := {
 gradedPerm := fun {K c u v} h j k=> by rw [gradedValue_eq z j,gradedValue_eq z (show HasAtMost v n from (le_trans h.perm.length_eq.ge j))]; exact i.gradedPerm h j k
 reparam := fun {K u v} h k=> by rw [gradedValue_eq z k, gradedValue_eq z (show HasAtMost v n from le_trans h.1.length_eq.ge k)]; exact i.reparam h k
 linear := InductionStep.Mix.linear_of_bounded z i
 binaryContraction := fun {K L F l r B} h q u d => by
   have j:= (Contraction.hasAtMost_iff F n h.holes).mp u; rw [gradedValue_eq z u,Agreement.signedValue_eq z h (by omega) d]; exact i.binaryContraction h q u d }
include p t
theorem exists_extension (q : BallContraction.EvaluationLaws e 3) :
    ∃ f : Evaluation H, AgreesThrough e f 3 ∧ AllLaws f := by
 choose g x t using exists_finite_extension p t q
 have m (i j : ℕ) : AgreesThrough (g i) (g j) (min (3+i) (3+j)) := unique_through (fun _ u b => (x i _ u (show HasAtMost u 3 from (by unfold HasAtMost at *; omega))).symm.trans (x j _ u (show HasAtMost u 3 from (by unfold HasAtMost at *; omega)))) _ ((t i).mono (min_le_left ..)) ((t j).mono (min_le_right ..))
 let f : Evaluation H := ⟨fun s => (g s.holes.length).value s⟩
 have k n : AgreesThrough (g n) f (3+n):= by intro K F b; exact m n F.holes.length K F (show HasAtMost _ _ from le_min b (Nat.le_add_left ..))
 exact ⟨f, fun _ F p => (x 0 _ F p).trans (k 0 _ F p), fun n => (laws_of_agreement (t n) (k n)).mono
     (Nat.le_add_left ..)⟩

variable {K : FramedLink} {s u : DiskReading.Filling H K} (c : AllLaws e)
include c
omit p t
lemma linear {t v} {a : DiskReading.Filling H K} (i : LinearAt t v a s u) :
    e.gradedValue a = t • e.gradedValue s+v • e.gradedValue u :=
  (c a.holes.length).linear i (le_refl _)

lemma graded_permutation {b} (h : SignedPerm DiskReading.Slot.h s.holes u.holes b)
    (j : s.sheet = u.sheet) :
    e.gradedValue s = b • e.gradedValue u :=
  (c _).gradedPerm h (show HasAtMost s s.holes.length from le_rfl) j

lemma reparam (d : s.Reparam u) : e.gradedValue s = e.gradedValue u :=
  (c _).reparam d (show HasAtMost s s.holes.length from le_rfl)

lemma binary_contraction {V T l r} (i : Within V T l r s) (h : l.length ≤ 2) :
    e.gradedValue s = e.signedValue i :=
  (c (max s.holes.length (r.length+1))).binaryContraction i h (le_max_left ..) (le_max_right ..)

include p t
theorem contraction {V T l r} (i : Within V T l r s) : e.gradedValue s = e.signedValue i := by
 suffices h :
     ∀ m (l : List (DiskReading.Slot H)), l.length ≤ m → ∀ (s : DiskReading.Filling H K) V T r,
       ∀ i : Within V T l r s, e.gradedValue s = e.signedValue i from h _ _ (le_refl _) s _ _ _ i
 intro m; induction m with
 | zero=> exact fun _ q _ _ _ _ i=> binary_contraction c i (by omega)
 | succ m ih=>
   intro l h s V T r i; by_cases a : l.length ≤ 2; exact binary_contraction c i a
   obtain ⟨v, w, l, rfl⟩ := Confluence.two_or_more (l := l) (by omega)
   obtain ⟨B, T, k, z⟩ := EnclosingBall.exclude_one (l := [v, w]) (w := l) i (by simp)
   refine (binary_contraction c k le_rfl).trans (Nested.signedValue_nested k i z p t
       (reparam c (Nested.restrictions_equivalent k i z t)) (binary_contraction c
         (Nested.innerRestriction k i z) ?_) (ih _ ?_ _ _ _ _
         (Nested.outerAfterContraction e k i z)))
   · simp
   simp only [List.length_cons] at h ⊢; omega

end Induction

end

end OAI.Geometry.Skein.BallContraction

/-! ## Comparing general `DiskReading.Filling` composition to the capping rule -/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

variable {H : BallOperations}
namespace Substitution
open Induction Contraction Evaluation
variable {K L : FramedLink} {s t : DiskReading.Filling H K} {r : List (DiskReading.Slot H)}
  {P : AmbientBall} {l : List (DiskReading.Slot H)} {w : DiskReading.Filling H L} {e : Evaluation H}

lemma matches_of_same (f g : DiskReading.Slot H) (k : f.Same g) (m : f.Matches t.sheet) :
    g.Matches t.sheet := by
 rw [k.1]; refine ⟨?_ , ?_⟩
 · rw [Slot.rechart_port, show (g.port).center ℬ = (f.port).center ℬ from (k.2.eq (x := 0) (by simp)).symm]; exact m.omitted
 intro x u a; filter_upwards [m.collar x u a, (k.2 x u).eventually_nhds] with y m p
 change (t.sheet.frame (g.port.chart y)).comp (g.port.chart.tangent y) = _; rw [← tangent_congr _ _ p, ← p.self_of_nhds]; exact m

private lemma exists_matching_input {S T : List (DiskReading.Slot H)}
    (i : List.Forall₂ Slot.Same S T) {x : DiskReading.Slot H} (u : x ∈ T) :
    ∃ y ∈ S, y.Same x := by
 induction i with
 | nil=> simp at u
 | cons a b c=> rcases List.mem_cons.mp u with i|i; exact ⟨_, List.mem_cons_self, i.symm ▸ a⟩; obtain ⟨y,i,j⟩:= c i; exact ⟨_,List.mem_cons_of_mem _ i,j⟩

lemma admissible_of_same (i : List.Forall₂ Slot.Same s.holes l) : IsFilling K l s.sheet := by
 have b {L M : List (DiskReading.Slot H)} (i : List.Forall₂ Slot.Same L M) :
     slotInteriors L = slotInteriors M := by
    induction i with
    | nil=> rfl
    | cons h k ih=> rw [Decomposition.interiors_cons,Decomposition.interiors_cons,ih,h.2.inside]
 have h {L M : List (DiskReading.Slot H)} (i : List.Forall₂ Slot.Same L M)
     (v : List.Pairwise DiskReading.Slot.Apart L) :
     List.Pairwise DiskReading.Slot.Apart M := by
    induction i with
    | nil=> exact .nil
    | cons c k ih=>
      apply List.pairwise_cons.mpr; obtain ⟨w, t⟩ := List.pairwise_cons.mp v; refine ⟨?_, ih t⟩
      intro x p; obtain ⟨y, i, r⟩ := exists_matching_input k p; unfold DiskReading.Slot.Apart; rw [← c.2.body, ← r.2.body]; exact w _ i
 refine {apart := h i s.valid.apart, fits := ?_, matching := ?_, outerCollar := s.valid.outerCollar, compact := (b i) ▸ s.valid.compact }
 · intro x p; obtain ⟨y, i, r⟩ := exists_matching_input i p; exact r.2.body ▸ (s.valid.fits _ i)
 intro x p; obtain ⟨y, i, r⟩ := exists_matching_input i p; exact matches_of_same y x r (s.valid.matching _ i)

structure Data (e : Evaluation H) (s t : DiskReading.Filling H K) (w : DiskReading.Filling H L)
    (P : AmbientBall) (l r : List (DiskReading.Slot H)) :
    Prop where
  parent_inputs : s.holes = l++e.parentBall w P ::r
  expanded_inputs : List.Forall₂ Slot.Same (l++ w.toIndexed.children P ++r) t.holes
  exterior_eq : EqOn s.sheet.frame t.sheet.frame P.insideᶜ
  interior_eq : EqOn (w.sheet.pushforward P.chart).frame t.sheet.frame P.inside

variable (i : s.holes = l++e.parentBall w P ::r) (j : t.holes = l++ w.toIndexed.children P ++r)
    (b : EqOn s.sheet.frame t.sheet.frame P.insideᶜ)
    (u : EqOn (w.sheet.pushforward P.chart).frame t.sheet.frame P.inside)
include i j b u

local notation "A" => (e.parentBall w P)
omit j b u
lemma parent_mem : e.parentBall w P ∈ s.holes := by simp [i]

private lemma frame_parent (x : AmbientSpace) (v : x ∈ P.boundary) :
    s.sheet.frame=ᶠ[𝓝 x] (L.cone.pushforward P.chart).frame := by
 obtain ⟨x, h, rfl⟩ := v; let v := Metric.sphere_subset_closedBall h; have m := P.disk_subset_source v; apply (P.chart.eventually_iff_comp m).mpr; filter_upwards [P.chart.open_source.mem_nhds m, (s.valid.matching A (parent_mem i)).collar x v (by intro a; simp [a, unitSphere] at h)] with y p j
 apply ContinuousLinearMap.ext; intro t; obtain ⟨v, rfl⟩ := (P.chart.tangentIso p).surjective t; exact (DFunLike.congr_fun j v).trans (L.cone.pushforward_frame_apply _ p v).symm
include b u
lemma frame_expanded (x : AmbientSpace) (p : x ∈ P.boundary) :
    t.sheet.frame=ᶠ[𝓝 x] (L.cone.pushforward P.chart).frame := by
 obtain ⟨x, d, rfl⟩ := p; have h := P.disk_subset_source (Metric.sphere_subset_closedBall d); apply (P.chart.eventually_iff_comp h).mpr
 have u₀ := (P.chart.continuousAt h).eventually (frame_parent i (P.chart x) (mem_image_of_mem _ d))
 filter_upwards [u₀, w.valid.outerCollar x (fun p => ne_of_lt p d),
     P.chart.open_source.mem_nhds h] with y t' v h
 by_cases p : P.chart y ∈ P.inside; swap
 · exact (b p).symm.trans t'
 rw [←u p]; apply ContinuousLinearMap.ext; intro y'; obtain ⟨z, rfl⟩ := (P.chart.tangentIso h).surjective y'; exact (w.sheet.pushforward_frame_apply _ h _).trans ((DFunLike.congr_fun v z).trans (L.cone.pushforward_frame_apply _ h _).symm)

include j
lemma encloses_children : Within P L (w.toIndexed.children P) (l++r) t := {
 in_disk := s.valid.fits _ (parent_mem i)
 holes := by rw [j,←List.append_assoc]; exact List.Perm.append_right r List.perm_append_comm
 holes_subset_inside := Substitution.bodies_children_subset ..
 apart := (apart_of_insert s _ i).2
 on_rim := frame_expanded i b u }
omit j i b u
lemma restricted_inputs (h : Within P L (w.toIndexed.children P) (l++r) t) :
    List.Forall₂ Slot.Same w.holes h.restrictedDiagram.holes := by
 rw [Decomposition.restricted_inputs, Substitution.children_eq_map, List.map_map]; apply List.forall₂_map_right_iff.mpr; refine List.forall₂_same.mpr ?_; intro x p
 have a : x.port.body ⊆ disk 4 := w.valid.fits _ p
 have v := h.body_subset_target (p := (?_ : Substitution.includeHole P x ∈ w.toIndexed.children P)); swap; rw [Substitution.children_eq_map]; exact List.mem_map_of_mem p
 rw [Substitution.includeHole_eq_rechart _ _ a] at v; change Slot.Same x (Decomposition.pullbackInput P (Substitution.includeHole P x)); rw [Substitution.includeHole_eq_rechart _ _ a, Decomposition.pullbackInput_eq _ _ v]; refine ⟨rfl, ?_⟩
 intro y j; have m := a (mem_image_of_mem x.port.chart j); filter_upwards [(x.port.chart.trans P.chart).open_source.mem_nhds (x := y) (show y ∈ _ from (show y ∈ (x.port.chart.trans P.chart).source from ⟨x.port.disk_subset_source j, P.disk_subset_source (Metric.ball_subset_closedBall m)⟩))] with z v
 exact (P.chart.symm_apply_apply (show x.port.chart z ∈ P.chart.source from v.2)).symm

omit i b j
include u
lemma restricted_sheet (h : Within P L (w.toIndexed.children P) (l++r) t) :
    h.restrictedDiagram.sheet = w.sheet := by
 apply FramedSubmanifold.ext_frame; funext x; by_cases a : x ∈ disk 4; swap
 · exact (h.restrictedDiagram.valid.outerCollar _ a).self_of_nhds.trans
     (w.valid.outerCollar _ a).self_of_nhds.symm
 have g := Metric.ball_subset_closedBall a; have h' := P.disk_subset_source g
 rw [(Decomposition.rim_frame h g).self_of_nhds, t.sheet.pushforward_frame P.chart.symm h']; apply ContinuousLinearMap.ext; intro z; exact (DFunLike.congr_fun (u (mem_image_of_mem _ a)).symm (P.chart.tangent x z)).trans (w.sheet.pushforward_frame_apply _ h' z)
include i b j
omit j u in
lemma outer_sheet (h : Within P L (w.toIndexed.children P) (l++r) t) :
    Decomposition.outerSheet h = s.sheet := by
 apply FramedSubmanifold.ext_frame; funext x; by_cases v : x ∈ P.inside; swap; exact (Decomposition.outerSheet_exterior h x v).self_of_nhds.trans (b v).symm
 rw [(Decomposition.outerSheet_interior h x (P.inside_sub v)).self_of_nhds]; obtain ⟨x, v, rfl⟩ := v; have m := Metric.ball_subset_closedBall v; have t' := P.disk_subset_source m
 apply ContinuousLinearMap.ext; intro z; obtain ⟨z, rfl⟩ := (P.chart.tangentIso t').surjective z
 have R := s.valid.matching A (parent_mem i)
 by_cases g : x = 0; subst x; exact (L.cone.pushforward_frame_apply _ t' _).trans (by rw [L.cone.frame_zero_off_support _ L.zero_not_mem_cone, s.sheet.frame_zero_off_support (P.chart 0) R.omitted]; rfl)
 exact (L.cone.pushforward_frame_apply _ t' z).trans (DFunLike.congr_fun
     (R.collar x m g).self_of_nhds.symm z)

lemma preservesValue (R : AllLaws e) (g : EulerShift.HasEulerShift H) (h : ReparamIdentity H) :
    e.gradedValue s = e.gradedValue t := by
 have k := encloses_children i j b u; have m : w.Reparam k.restrictedDiagram := ⟨(restricted_inputs k).imp (fun {_ _} r => DiskReading.Slot.reparam_of_same h r), fun x i => (congrArg (fun z : FramedSubmanifold AmbientSpace AmbientSpace 2 => z.frame x) (restricted_sheet u k)).symm⟩
 have y := Induction.reparam R m; have d := GradedPermutation.degree_reparam g m
 let c := koszulSign (weight DiskReading.Slot.h l) w.degree.1
 have t' : weight DiskReading.Slot.h (w.toIndexed.children P) = w.degree.1 :=
   (Decomposition.restricted_weight k).trans (congrArg Prod.fst d).symm
 have v : SignedPerm DiskReading.Slot.h t.holes (w.toIndexed.children P++(l++r)) c := by
    rw [j]; simpa only [List.append_assoc, t'] using (SignedPerm.block DiskReading.Slot.h l (w.toIndexed.children P)).suffixWith r
 rw [contraction g h R k, signedValue_eq _ k v]
 refine Induction.graded_permutation R ?_ (outer_sheet i b k).symm
 rw [contract_inputs, show e.parentBall k.restrictedDiagram P = e.parentBall w P from ((GradedPermutation.ball_cast d _).trans (congrArg (Slot.mk P L k.restrictedDiagram.degree) ((GradedPermutation.include_eq_iff d _ _).mp y))).symm, i]; simpa [c, DiskReading.Slot.h] using (SignedPerm.block DiskReading.Slot.h l [e.parentBall w P]).suffixWith r

omit i j b u
lemma preservesValue_of_graft (v : Data e s t w P l r) (R : AllLaws e)
    (g : EulerShift.HasEulerShift H) (h : ReparamIdentity H) :
    e.gradedValue s = e.gradedValue t := by
 let t' : DiskReading.Filling H K :=
   ⟨_, t.sheet, admissible_of_same (s := t) (v.expanded_inputs.flip.imp
         (fun {_ _} i => Slot.Same.symm i))⟩
 refine (preservesValue (t := t') v.parent_inputs rfl v.exterior_eq v.interior_eq R g h).trans ?_
 exact Induction.reparam R (s := t') ⟨v.expanded_inputs.imp
     (fun {_ _} p => DiskReading.Slot.reparam_of_same h p), fun _ _ => rfl⟩

end Substitution

end

end OAI.Geometry.Skein.BallContraction

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

variable {H : BallOperations} {e : Evaluation H}
namespace Invariance
open Induction Evaluation
variable {f : AmbientSpace≃ₘ[ℝ] AmbientSpace} {U V : Set AmbientSpace}

abbrev SupportedIn (f : AmbientSpace≃ₘ[ℝ] AmbientSpace) (U : Set AmbientSpace) :=
  ∀ x ∉ U, (f : AmbientSpace→AmbientSpace)=ᶠ[𝓝 x] id

namespace SupportedIn
variable (h : SupportedIn f U)
include h
protected lemma symm : SupportedIn f.symm U :=
  fun x v => (h x v).mono fun y v => (congrArg f.symm v.symm).trans (f.symm_apply_apply y)

protected lemma mono (j : U ⊆ V) : SupportedIn f V := fun x p => h x (mt (fun p => j p) p)

protected lemma image (j : U ⊆ V) : f '' V = V := by
 have t := h.mono j; ext x; rw [f.image_eq_preimage_symm]; change f.symm x ∈ V ↔ x ∈ V
 constructor
 · by_contra! a; have j : f.symm x = x := (t.symm x a.2).self_of_nhds; exact a.2 (j ▸ a.1)
 by_contra! a; exact a.2 ((show x = f.symm x from (f.apply_symm_apply x).symm.trans (t _ a.2).self_of_nhds) ▸ a.1)

lemma frame_eq (p : FramedSubmanifold AmbientSpace AmbientSpace 2) (x : AmbientSpace) (i : x ∉ U) :
    (p.pushforward f.toPartialDiffeomorph).frame x = p.frame x := by
 let F := f.toPartialDiffeomorph; have b : (F.symm : AmbientSpace→AmbientSpace) =ᶠ[𝓝 x] (refl AmbientSpace AmbientSpace : AmbientSpace→AmbientSpace) := h.symm x i
 change (p.pushforward F).frame x = _; rw [p.pushforward_frame F (y := x) (by trivial), b.self_of_nhds, tangent_congr _ _ b, tangent_refl]; rfl

end SupportedIn

variable (f) (p : ℬ.PreservesOrientation ℬ f.toPartialDiffeomorph)

def pushInput (s : DiskReading.Slot H) := Filling.shift s f p

private def pushBall (B : AmbientBall) := B.place f.toPartialDiffeomorph p (fun _ _ => trivial)

variable {K : FramedLink} {s t : DiskReading.Filling H K}
  (d : List.Forall₂ Slot.Same (s.holes.map (pushInput f p)) t.holes)
-- Carries charts globally.
private lemma same_trans {x y z : DiskReading.Slot H} (a : x.Same y) (b : y.Same z) : x.Same z :=
  ⟨b.1.trans (by rw [a.1]; rfl), a.2.trans b.2⟩

private lemma push_same {x y : DiskReading.Slot H} (a : x.Same y) :
    (pushInput f p x).Same (pushInput f p y) := by
 refine ⟨?_, a.2.place f.toPartialDiffeomorph p (fun _ _ => trivial) (fun _ _ => trivial)⟩; rw [a.1]; rfl

private lemma image_bodies (l : List (DiskReading.Slot H)) : holeBodies (l.map (pushInput f p))= f '' holeBodies l := by induction l with
 | nil=> simp [holeBodies]
 | cons a l ih=> rw [List.map_cons,Decomposition.bodies_cons,Decomposition.bodies_cons,image_union,ih]; exact congrArg (·∪ _) (EmbeddedBall.place_body a.port _ p (fun _ _=>trivial))

private lemma list_same_trans {l r s : List (DiskReading.Slot H)} (p : List.Forall₂ Slot.Same l r)
    (q : List.Forall₂ Slot.Same r s) :
    List.Forall₂ Slot.Same l s := by
 induction p generalizing s with
 | nil=>exact q
 | cons h p ih=> cases q with | cons t u=> exact .cons (same_trans h t) (ih u)
include d
private lemma pushed_children {B : AmbientBall} {T : FramedLink} (u : Within B T s.holes [] s) :
    List.Forall₂ Slot.Same (u.restrictedDiagram.toIndexed.children (pushBall f p B)) t.holes := by
 apply list_same_trans ?_ d
 apply list_same_trans (r := (u.restrictedDiagram.toIndexed.children B).map (pushInput f p))
 · rw [Substitution.children_eq_map, Substitution.children_eq_map, List.map_map]; apply List.forall₂_map_left_iff.mpr; apply List.forall₂_map_right_iff.mpr; refine List.forall₂_same.mpr (fun x k => ?_)
   have t := u.restrictedDiagram.valid.fits _ k; change Slot.Same _ (pushInput f p (Substitution.includeHole B x)); rw [Substitution.includeHole_eq_rechart _ _ t, Substitution.includeHole_eq_rechart _ _ t]; exact ⟨rfl, fun _ _ => EventuallyEq.rfl⟩
 exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
     (u.children_match.imp (fun {_ _} h => push_same f p h)))
omit d

private lemma exists_radial_enclosure (h : SupportedIn f (disk 4)) (s : DiskReading.Filling H K) :
    ∃ x, ∃ _ : Within (roundPort x) K s.holes [] s, SupportedIn f (roundPort x).inside := by
 let y := holeBodies s.holes ∪ (_root_.interior {x | f x=x ∧ s.sheet.frame x=K.cone.frame x})ᶜ
 have d : y ⊆ disk 4 := union_subset (Substitution.bodies_subset_disk s) fun x t => by
   by_contra i; exact t (mem_interior_iff_mem_nhds.mpr ((h x i).and (s.valid.outerCollar x i)))
 have o : IsClosed y := (Puncture.isClosed_holeBodies _).union isOpen_interior.isClosed_compl
 have g : IsCompact y :=
   (isCompact_closedBall ..).of_isClosed_subset o (d.trans Metric.ball_subset_closedBall)
 have a : ∃ t < 0, y ⊆ (roundPort t).inside := by
   rcases y.eq_empty_or_nonempty with z|z; exact ⟨-1,by norm_num,z.symm ▸ empty_subset _⟩
   obtain ⟨x, m, t⟩ := g.exists_isMaxOn z continuous_norm.continuousOn
   obtain ⟨a, b, i⟩ := exists_between (mem_ball_zero_iff.mp (d m)); let v := (norm_nonneg x).trans_lt b; refine ⟨Real.log a, Real.log_neg v i, ?_⟩; rw [inside_roundPort, Real.exp_log v]; exact fun x i => mem_ball_zero_iff.mpr ((t i).trans_lt b)
 obtain ⟨a, v, b⟩ := a; let P := roundPort a
 have m (x : AmbientSpace) (i : x ∉ P.inside) :
     ∀ᶠ t in 𝓝 x, f t = t ∧ s.sheet.frame t = K.cone.frame t := by
   apply mem_interior_iff_mem_nhds.mp; by_contra q; exact i (b (.inr q))
 refine ⟨a, ⟨?_, by simp, subset_union_left.trans b, by simp [holeBodies], ?_⟩,
     fun x i => (m x i).mono (fun _ h => h.1)⟩
 · rw [body_roundPort]; exact Metric.closedBall_subset_ball (Real.exp_lt_one_iff.mpr v)
 intro z t; rw [show (roundPort a).chart = ofLinearEquiv (radialDilation a) from rfl, BallSplitting.cone_invariant_under_scaling]; exact (m _ (disjoint_right.mp P.inside_disj_boundary t)).mono (fun x i => i.2)

variable (j : s.sheet.pushforward f.toPartialDiffeomorph = t.sheet)
include d j
private lemma push_enclosure {B : AmbientBall} {T : FramedLink} (v : Within B T s.holes [] s)
    (u : SupportedIn f B.inside) (E : ReparamIdentity H) :
    Within (pushBall f p B) T t.holes [] t := by
 have h : (pushBall f p B).body = B.body :=
   (EmbeddedBall.place_body ..|>.trans (u.image B.inside_sub))
 refine ⟨h.symm ▸ v.in_disk, by simp, ?_, by simp [holeBodies], ?_⟩
 · rw [←(GradedPermutation.regions_eq_of_reparam (d.imp (fun {_ _} p => DiskReading.Slot.reparam_of_same E p))).2.1, image_bodies f p, show _ = _ from (show (pushBall f p B).inside = f '' B.inside from EmbeddedBall.place_inside B _ p (fun _ _ => trivial))]; exact image_mono v.holes_subset_inside
 exact Configuration.RadialSlicing.frame_pushforward T f p _ _ j.symm v.on_rim

lemma invariant_of_support (U : Induction.AllLaws e) (g : EulerShift.HasEulerShift H)
    (h0 : ReparamIdentity H) (m : SupportedIn f (disk 4)) :
    e.gradedValue s = e.gradedValue t := by
 obtain ⟨x, k, i⟩ := exists_radial_enclosure f m s; let B := roundPort x; let C := pushBall f p B
 have u : C.inside = B.inside :=
   (show C.inside = f '' B.inside from EmbeddedBall.place_inside B _ p (fun _ _ => trivial)).trans
     (i.image Subset.rfl)
 have q := push_enclosure f p d j k i h0; let t' := Decomposition.insertParent q (e.value k.restrictedDiagram)
 have v : Substitution.Data e t' t k.restrictedDiagram C [] [] := {
   parent_inputs := rfl
   expanded_inputs:=by rw [List.nil_append,List.append_nil]; exact pushed_children f p d k
   exterior_eq := fun x h => (Decomposition.outerSheet_exterior q _ h).self_of_nhds
   interior_eq := fun x p' => by
      rw [←j]; let s' := f.toPartialDiffeomorph
      change (k.restrictedDiagram.sheet.pushforward (B.chart.trans s')).frame x =
        (s.sheet.pushforward s').frame x
      rw [← FramedSubmanifold.pushforward_pushforward, FramedSubmanifold.pushforward_frame _ s' (by trivial), FramedSubmanifold.pushforward_frame _ s' (by trivial)]; apply congrArg (fun z => ContinuousLinearMap.comp z _)
      obtain ⟨z, k', g⟩ := (show x ∈ f '' B.inside from (i.image (V := B.inside) Subset.rfl).symm ▸ u ▸ p'); exact (k.frame_eq_near (f.symm x) (B.inside_sub (((congrArg f.symm g).symm.trans (f.symm_apply_apply z)).symm ▸ k'))).self_of_nhds }
 rw [← Substitution.preservesValue_of_graft v U g h0, contraction g h0 U k, signedValue_eq _ k (c := 1) (by rw [List.append_nil]; exact .refl _), one_smul]
 apply Induction.reparam U
 have a : (pushBall f p B).body = B.body :=
   (EmbeddedBall.place_body B _ p (fun _ _ => trivial)|>.trans (i.image B.inside_sub))
 have q0 : EmbeddedBall.Reparametrization B C (LinkEquiv.refl K).map :=
   ⟨a.symm, u.symm, fun x => (i _ (disjoint_right.mp B.inside_disj_boundary (show B.chart x.val ∈
           B.boundary from mem_image_of_mem B.chart x.prop))).self_of_nhds.symm⟩
 refine ⟨.cons (show _ from (show Nonempty ( (e.parentBall k.restrictedDiagram B).ReparamData
         (e.parentBall k.restrictedDiagram C)) from ⟨LinkEquiv.refl _, q0, ?_⟩)) .nil, ?_⟩
 · unfold Evaluation.parentBall; rw (transparency := .default) [show _ = _ from h0 K _]; rfl
 intro x h; have i₀ : x ∉ B.inside := (show slotInteriors (e.contract k).holes = B.inside from slotInteriors_one _) ▸ h
 exact (Decomposition.outerSheet_exterior k _ i₀).self_of_nhds.trans ((Eq.trans (b := t.sheet.frame x) (by rw [←j]; exact (SupportedIn.frame_eq i s.sheet _ i₀).symm) (Decomposition.outerSheet_exterior q _ (u.symm ▸ i₀)).self_of_nhds.symm))
omit p f j d
lemma invariant_of_isotopy (U : Induction.AllLaws e) (g : EulerShift.HasEulerShift H)
    (h0 : ReparamIdentity H) (p : s.Isotopy t) :
    e.gradedValue s = e.gradedValue t :=
  invariant_of_support p.e p.positive p.slots p.transportsSheet U g h0
    (fun x h => (p.fixed_off_disk x h).mono fun x h => (show p.e x = x from p.move.ends ▸ h 1))

end Invariance

end

end OAI.Geometry.Skein.BallContraction

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Evaluation Induction InductionStep.Agreement
variable {H : BallOperations}

structure BoundedLaws (H : BallOperations) (n : ℕ) : Prop where
 gradedPerm {c K} {f g : DiskReading.Filling H K} : f.holes.length ≤ n → SignedPerm DiskReading.Slot.h f.holes g.holes c → f.sheet = g.sheet → f.evaluation = c • g.evaluation
 reparam {K : FramedLink} {f g : DiskReading.Filling H K} : f.holes.length ≤ n → f.Reparam g → f.evaluation = g.evaluation
 substitution {K : FramedLink} {f g : DiskReading.Filling H K} (i : f.Substitution g) : f.holes.length ≤ n → g.holes.length ≤ n → i.u.n ≤ 2 → f.evaluation = g.evaluation
 identity {K : FramedLink} (t : ℝ) (f : DiskReading.Filling H K) (j : Bidegree) (x : H.Label K j) : t < 0 →
    f.holes=[⟨roundPort t, K, j, x⟩] → f.sheet = K.cone → f.evaluation = includeLabel H K j x

def labelEvaluation (H : BallOperations) : Evaluation H := ⟨fun s => s.label⟩

def UnitLaw (e : Evaluation H) :=
  ∀ {K : FramedLink} (t : ℝ) (f : DiskReading.Filling H K) (j : Bidegree) (x : H.Label K j),
    t < 0 → f.holes=[⟨roundPort t, K, j, x⟩]→ f.sheet = K.cone → e.gradedValue f =
    includeLabel H K j x

namespace BoundedLaws
variable {n : ℕ} (σ : BoundedLaws H n) {K : FramedLink} {f g t : DiskReading.Filling H K} {c d : ℂ}
include σ

lemma linear {K} {c d : ℂ} {f g t : DiskReading.Filling H K} (e : LinearAt c d f g t)
    (h : f.holes.length ≤ n) :
    f.evaluation = c • g.evaluation+d • t.evaluation := by
  obtain ⟨l, r, p, L, j, x, y, F, G, T, G', T'⟩ := e
  let v : H.Label L j → DiskReading.Slot H := fun z => ⟨p, L, j, z⟩
  let u : Fin ((l ++ r).length + 1) → DiskReading.Slot H := Fin.cons (v (c • x + d • y)) (l++r).get
  let w := IndexedFilling.ofList u f.sheet (L := K) (e := by
    simp only [u, List.ofFn_succ, Fin.cons_succ, Fin.cons_zero, List.ofFn_get]; exact f.valid.perm (F.symm ▸ List.perm_middle))
  let a (z : H.Label L j) := IndexedFilling.updateLabel w (0 : Fin ((l ++ r).length + 1)) z
  have e := w.linear (0 : Fin ((l ++ r).length + 1)) x y c d
  change (a _).list.evaluation = c • (a x).list.evaluation+d • (a y).list.evaluation at e
  have eq :
      (a (c • x + d • y)).list.evaluation = c • (a x).list.evaluation+d • (a y).list.evaluation := e
  have rot (z : H.Label L j) (r' : DiskReading.Filling H K) (P : r'.holes = l++ v z::r)
      (S : r'.sheet = f.sheet) :
      r'.evaluation = koszulSign (weight DiskReading.Slot.h l) j.1 • (a z).list.evaluation := by
    have f' : (a z).list.holes = [v z] ++ (l++r) := by
      change List.ofFn (a z).slot = v z :: (l++r)
      erw [List.ofFn_succ]; congr 1; exact List.ofFn_get (l++r)
    refine σ.gradedPerm (by rw [P]; rw [F] at h; simpa using h) ?_ S
    rw [P, f']; simpa [v, DiskReading.Slot.h] using (SignedPerm.block DiskReading.Slot.h l [v z]).suffixWith r
  rw [rot _ f F rfl, rot _ g G G'.symm, rot _ t T T'.symm, eq, smul_add, smul_comm _ c,
      smul_comm _ d]

lemma evaluationLaws : BallContraction.EvaluationLaws (labelEvaluation H) n := by
 refine ⟨fun u v => σ.gradedPerm v u, fun x => σ.linear x, fun x y => σ.reparam y x,
     fun {K L F l r B} i x y z => ?_⟩
 let A := Decomposition.insertParent i (i.restrictedDiagram.label)
 let f := F.perm _ i.holes
 let b : Filling.Substitution A f := {
    L := K
    u := i.restrictedDiagram.toIndexed
    t := B
    l := []
    r := r
    first:=rfl
    second := List.rel_append i.children_match (List.forall₂_refl _)
    unchange := fun x p => (Decomposition.outerSheet_exterior i _ p).self_of_nhds
    within := fun x p => (i.frame_eq_near _ (B.inside_sub p)).self_of_nhds }
 exact (σ.gradedPerm (f := F) (g := f) y (GradedPermutation.permSign_spec i.holes) rfl).trans (congrArg (GradedPermutation.permSign i.holes • ·) (σ.substitution b z (by change (l++r).length ≤ n; rw [←i.holes.length_eq]; exact y) (by change i.restrictedDiagram.holes.length ≤ 2; rw [Decomposition.restricted_length]; exact x)).symm)

end BoundedLaws

lemma restrictLaws (σ : DiskReading.EvaluationLaws H) (n) : BoundedLaws H n := {
 gradedPerm := fun _ => σ.exchange
 reparam := fun _ => σ.reparam
 substitution := fun i _ _ _ => σ.substitute i
 identity := σ.id }

end

end OAI.Geometry.Skein.BallContraction
