import OAI.Geometry.Skein.BallOperations.SplitPairs
import OAI.Geometry.Skein.BallOperations.VacuumUnit
import OAI.Geometry.Skein.CoherentExtension

/-!
Construct a full system of ball operations from low-arity data via the coherence of ternary
evaluations.
-/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open SeparatingCut ArityExtension

namespace BinaryExtension

variable {S : Ambient} {N : ℕ} (E : TruncatedEvaluation S N) (f : AmbientBall S) {L : FramedLink}

def evaluate (s : DiskReading.Filling S.ballData L) := E.eval (pushFilling f s)

lemma evaluate_realization {s : DiskReading.Filling S.ballData L} {g : AmbientBall S}
    {F : BallFilling g L} (h : CorrespondingFilling F s) :
    evaluate E f s = E.eval F :=
  E.eval_transport (CorrespondingFilling.exists_transport (corresponds_pushFilling _ _) h).some

variable {c d : ℂ} {p g h : DiskReading.Filling S.ballData L}

lemma reparam (t : p.Reparam g) : evaluate E f p = evaluate E f g :=
  E.eval_reparam ((CorrespondingFilling.reparam_iff (corresponds_pushFilling f p)
        (corresponds_pushFilling f g)).mp t)

lemma graded_perm (v : SignedPerm DiskReading.Slot.h p.holes g.holes c) (e : p.sheet = g.sheet) :
    evaluate E f p = c • evaluate E f g := by
  generalize u : p.holes = l, t : g.holes = k at v
  induction v generalizing p g with
  | refl =>
    rw [one_smul, Filling.ext (u.trans t.symm) e]
  | swap m s q r =>
    apply E.eval_swap (m.map (pushSlot f)) (r.map (pushSlot f)) (pushSlot f s) (pushSlot f q)
    · change p.holes.map _ = _; rw [u, List.map_append, List.map_cons, List.map_cons]
    · change g.holes.map _ = _; rw [t, List.map_append, List.map_cons, List.map_cons]
    · change p.sheet.pushforward _ = g.sheet.pushforward _; rw[e]

  | @trans l r _ _ _ v _ i j =>
    let a := p.perm r (u.symm ▸ v.perm)
    rw [i (p := p) (g := a) rfl u rfl, j (p := a) (g := g) e rfl t, smul_smul]

lemma linear (v : Filling.LinearAt c d p g h) :
    evaluate E f p = c • evaluate E f g + d • evaluate E f h := by
  obtain ⟨l, r, q, k, j, x, y, h₁, h₂, h₃, g', h'⟩ := v
  let z := koszulSign (weight DiskReading.Slot.h l) j.1
  let ror (t : DiskReading.Filling S.ballData L) (a : S.ballData.Label k j)
      (i : t.holes = l++⟨q, k, j, a⟩::r) :=
    t.perm (Slot.mk q k j a::(l++r)) (by rw [i];exact List.perm_middle)
  have e (t : DiskReading.Filling S.ballData L) (a : S.ballData.Label k j)
      (i : t.holes = l++⟨q, k, j, a⟩::r) :
      evaluate E f t = z • evaluate E f (ror t a i) := by
    refine graded_perm E f (p := t) (g := ror t a i) ?_ rfl
    change SignedPerm _ t.holes (Slot.mk _ _ _ _::(l++r)) z
    simpa [i, DiskReading.Slot.h, z] using (SignedPerm.block DiskReading.Slot.h l
        [Slot.mk q k j a]).suffixWith r

  rw [e p _ h₁, e g _ h₂, e h _ h₃, smul_comm c z, smul_comm d z, ←smul_add]
  congr 1
  exact E.linear_first (pushBall f q) k j x y c d
    (m := (l++r).map (pushSlot f)) rfl rfl rfl (congrArg (fun s => FramedSubmanifold.pushforward s f.chart) g') (congrArg (fun s => FramedSubmanifold.pushforward s f.chart) h')

variable {A : FramedLink} {u : DiskReading.IndexedFilling S.ballData A} {a : EmbeddedBall ℬ} {l r}
  {x}
    (e : evaluate E f u.list = includeLabel _ _ u.degree x)

include e in
lemma graft_head (v : BallInsertion p g u a [] r x) (n : p.holes.length ≤ N)
    (d : g.holes.length ≤ N) :
    evaluate E f p = evaluate E f g := by
  let h := corresponds_pushFilling f g
  obtain ⟨b, l, w, i, j⟩ := v.exists_slot_partition h
  let c := v.subballCut h w i j
  rw [evaluate_realization E f (v.corresponds_collapse h j c), evaluate_realization E f h,
      E.eval_cut c
    (by simpa [h.slots_match.length_eq, w] using d)
    (by simpa [v.collapsed_slots,j.length_eq] using n),←evaluate_realization E f (v.corresponds_inner h i c),e,LinearEvaluation.cutMap_inclusion]

private lemma weight_eq {a b : List (DiskReading.Slot S.ballData)}
    (i : List.Forall₂ Slot.Same a b) :
    weight DiskReading.Slot.h a = weight DiskReading.Slot.h b := by
  induction i with
  | nil => rfl
  | cons k _ ih => rw [weight_cons,weight_cons,ih,k.1];rfl

include e in
lemma graft (v : BallInsertion p g u a l r x) (n : p.holes.length ≤ N) (d : g.holes.length ≤ N) :
    evaluate E f p = evaluate E f g := by
  obtain ⟨j, r', h, k, m⟩ := forall₂_split_append v.expanded_slots
  obtain ⟨l', m', y, b, c⟩ := forall₂_split_append k
  have h':g.holes=l'++m'++r':=by rw[h,y]
  let i := (SignedPerm.block DiskReading.Slot.h l [Slot.mk a A u.degree x]).suffixWith r
  let u' := (SignedPerm.block DiskReading.Slot.h l' m').suffixWith r'
  have t:p.holes=(l++[⟨a,A,u.degree,x⟩])++r := by rw[List.append_assoc,v.collapsed_slots];rfl
  let F := p.perm _ (t.symm ▸ i.perm)
  let G := g.perm _ (h'.symm ▸ u'.perm)
  have h : BallInsertion F G u a [] (l++r) x :=
    ⟨by change ([DiskReading.Slot.mk _ _ _ _]++_)++_=_; rw[List.append_assoc];rfl,
      by rw[←List.append_assoc];exact List.rel_append (List.rel_append c b) m,
      v.frame_outside, v.frame_inside⟩
  rw [graded_perm E f (p := p) (g := F) (t.symm ▸ i) rfl, graded_perm E f (p := g) (g := G)
      (h'.symm ▸ u') rfl, graft_head E f e h
      (by simpa only [F, Filling.perm, i.perm.length_eq.symm, t] using n)
      (by simpa only [G, Filling.perm, u'.perm.length_eq.symm, h'] using d),
    ←weight_eq b, ←weight_eq c]
  simp [IndexedFilling.children, IndexedFilling.child, weight, DiskReading.Slot.h,
      IndexedFilling.slot, List.map_ofFn, List.sum_ofFn, IndexedFilling.degree, outputDegree,
      Prod.fst_sum, Slot.rechart]

end BinaryExtension

end

end OAI.Geometry.Skein.BallOperations

/-! Tail arities read as zero. -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open SeparatingCut ArityExtension
open OAI.Geometry.Skein.BallContraction (BoundedLaws)
namespace BinaryExtension
variable {S : Ambient} {N : ℕ} {f : ArityExtension.AmbientBall S} {L : FramedLink}
  (P : TruncatedEvaluation S N)
open ArityExtension.BallPullback

def AgreesThrough (P : TruncatedEvaluation S N) (n : ℕ) : Prop :=
  ∀ (f : ArityExtension.AmbientBall S) {L} (p : DiskReading.Filling S.ballData L), p.holes.length ≤
    n → evaluate P f p = p.evaluation

def PreservesDegree := ∀ {f L} (F : BallFilling f L), F.slots.length ≤ 2 →
      P.eval F ∈ LinearMap.range (includeLabel _ _ (degree F))

variable [TopologicalSpace.MetrizableSpace S.X]

lemma mem_degree (h : PreservesDegree P) (F : BallFilling f L) :
    P.eval F ∈ LinearMap.range (includeLabel _ _ (degree F)) := by
  suffices ∀ n, ∀ {f L} (F : BallFilling f L), F.slots.length ≤ n →
    P.eval F ∈ LinearMap.range (includeLabel _ _ (degree F)) from this _ F le_rfl
  intro n; induction n with
  | zero => exact fun _ i=> h _ (by omega)
  | succ n j =>
    intro f L F k
    by_cases i : F.slots.length ≤ 2
    · exact h _ i
    rcases e:F.slots with _|⟨s,_|⟨t,l⟩⟩ <;> simp [e] at i k
    obtain ⟨_, _, v⟩ := exists_cut_prefix (r := [s, t]) (l := l) e
    obtain ⟨x, z⟩ := h v.inner le_rfl
    by_cases u : F.slots.length ≤ N; swap
    · rw [P.zero_of_gt (by omega)]; exact Submodule.zero_mem _
    rw [e] at u; simp at u
    rw [P.eval_cut v (by simp; omega) (by omega), ←z, LinearEvaluation.cutMap_inclusion, ←v.degree_collapse _ x rfl]
    exact j _ (by simp [v.slots_collapse];omega)

variable (q : HasEulerShift S.ballData)

include q in
lemma value_mem_degree (h : PreservesDegree P) {u : DiskReading.IndexedFilling S.ballData L} :
    evaluate P f u.list ∈ LinearMap.range (includeLabel _ _ u.degree) := by
  rw [←CorrespondingFilling.degree_eq q (corresponds_pushFilling f u.list)]
  exact mem_degree P h _

variable (f : ArityExtension.AmbientBall S)

omit [TopologicalSpace.MetrizableSpace S.X] in
def revision : EvaluationChange S.ballData where
  eval {n l L} D j := {
    toFun v := DirectSum.component ℂ _ _ (outputDegree j (S.ballData.qShift D)) (evaluate P f (labeledFilling S.ballData D j v))
    map_update_add' v i x y := by
      have h := linear P f (linearAt_update_label S.ballData D j v i x y 1 1)
      simp only[one_smul] at h;rw [h, map_add]
    map_update_smul' v i c x := by
      have h := linear P f (linearAt_update_label S.ballData D j v i x x c 0)
      simp only[zero_smul, add_zero] at h;rw [h, map_smul] }

variable {n : ℕ}

omit [TopologicalSpace.MetrizableSpace S.X] in
lemma retains (h : AgreesThrough P n) : (revision P f).AgreesUpTo n := by
  intro m l L D j v
  ext x
  change DirectSum.component ℂ _ _ (outputDegree j (S.ballData.qShift D))
    (evaluate P _ (labeledFilling S.ballData D j x)) = _
  rw [h _ _ (by simpa [labeledFilling, IndexedFilling.list]), Filling.evaluation_list]
  exact DirectSum.component.lof_self ..

variable (h : PreservesDegree P)
include q h

lemma include_eq (u : DiskReading.IndexedFilling S.ballData L) :
    evaluate P f u.list = includeLabel _ _ u.degree ((revision P f).eval u.ball u.deg
        u.labels) := by
  obtain ⟨x, i⟩ := value_mem_degree P (f := f) q h (u := u)
  change _ = includeLabel _ _ u.degree (DirectSum.component ℂ _ _ u.degree (evaluate P f u.list))
  rw [←i, includeLabel, DirectSum.component.lof_self]

lemma evaluation_revision (p : DiskReading.Filling (revision P f).ballOperations L) :
    p.evaluation = evaluate P f ((revision P f).originalFilling p) :=
  (include_eq P q f h ((revision P f).originalOperation p.toIndexed)).symm

variable (b : BallLawsUpTo S.ballData 1) (d : AgreesThrough P 1)
include b d
theorem boundedLaws : BoundedLaws (revision P f).ballOperations N where
  gradedPerm {c K p g} _ i j := by
    refine (evaluation_revision P q f h p).trans (Eq.trans ?_ (congrArg (c • ·)
          (evaluation_revision P q f h g).symm))
    exact graded_perm P f (by rw[EvaluationChange.holes_originalFilling, EvaluationChange.holes_originalFilling]; exact SignedPerm.map _ _ i) j
  reparam _ i :=
    (evaluation_revision P q f h _).trans ((reparam P f ((revision P f).reparam_originalFilling i)).trans (evaluation_revision P q f h _).symm)
  substitution i m u _ := (evaluation_revision P q f h _).trans
    ((graft P f (include_eq P q f h ((revision P f).originalOperation _)) ((revision P f).insertion_originalFilling i)
      (by simpa) (by simpa)).trans (evaluation_revision P q f h _).symm)
  identity i p j x a e g := by
    refine (evaluation_revision P q f h p).trans ((d f _ (by simp [e])).trans ?_)
    exact b.eval_identity i _ j x a (by rw[EvaluationChange.holes_originalFilling, e];rfl) g

end BinaryExtension

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open SeparatingCut ArityExtension
open OAI.Geometry.Skein.BallContraction (BoundedLaws)

namespace BinaryExtension
open ArityExtension.SeparatedPairLaws
variable {S : Ambient}
    {R : LinearEvaluation S} {b : BallLawsUpTo S.ballData 1}
      (Z : SeparatedPairLaws b.truncatedEvaluation R)
    (f : ArityExtension.AmbientBall S) (e : HasEulerShift S.ballData)
      [TopologicalSpace.MetrizableSpace S.X]
    (k : PreservesDegreeOnPairs R)

def ternaryRule := ternaryExtension Z.binaryExtension Z.ternaryCompatibility

omit [TopologicalSpace.MetrizableSpace S.X] in
lemma ternaryRule_low {g : ArityExtension.AmbientBall S} {L : FramedLink} (F : BallFilling g L)
    (h : F.slots.length ≤ 2) :
    (ternaryRule Z).eval F = pairEval b.truncatedEvaluation R F :=
  Successor.eval_of_le Z.binaryExtension h

include Z
omit [TopologicalSpace.MetrizableSpace S.X] in
lemma unary_agreement : BinaryExtension.AgreesThrough (ternaryRule Z) 1 := by
  intro g L p i
  have j:(pushFilling g p).slots.length≤1:=by simpa[pushFilling]
  rw [evaluate, ternaryRule_low Z _ (by omega), pairEval_of_ne_two _ _ (by omega)]
  exact b.eval_eq p (corresponds_pushFilling ..) i

omit [TopologicalSpace.MetrizableSpace S.X] in
lemma retains_unary : (revision (ternaryRule Z) f).AgreesUpTo 1 :=
  retains (ternaryRule Z) f (unary_agreement Z)

include k e
lemma graded_ternaryRule : PreservesDegree (ternaryRule Z) := by
  intro g L F i
  rw [ternaryRule_low Z _ i]
  have h {G : BallFilling g L} (p : G.slots.length ≤ 1) :
      b.truncatedEvaluation.eval G ∈ LinearMap.range (includeLabel _ _ (degree G)) := by
    rw[b.eval_eq _ (BallPullback.corresponds_filling G) (by rw [(BallPullback.corresponds_filling G).slots_match.length_eq];exact p), degree_eq_pullback e]
    exact LinearMap.mem_range_self _ _
  rcases Nat.eq_or_lt_of_le i with j|j; swap
  · rw[pairEval_of_ne_two _ _ j.ne]; exact h (by omega)
  obtain ⟨s, t, m⟩ := List.length_eq_two.mp j
  obtain ⟨_, _, v, p⟩ := exists_separating_cut m
  rw [Z.pairEval_eq_cut p v, pairCutEval]
  obtain ⟨x, z⟩ := k (separated_inner v p)
  rw[←z, LinearEvaluation.cutMap_inclusion, ← v.degree_collapse _ x rfl]
  exact h (by rw[v.slots_collapse];rfl)

theorem ternary_laws : BoundedLaws (revision (ternaryRule Z) f).ballOperations 3 :=
  boundedLaws (ternaryRule Z) e f (graded_ternaryRule Z e k) b (unary_agreement Z)

theorem evaluation_split
    {g : ArityExtension.AmbientBall S} {L} {F : BallFilling g L}
    {p : DiskReading.Filling (revision (ternaryRule Z) f).ballOperations L} {q s u}
    (i : CorrespondingFilling F ((revision (ternaryRule Z) f).originalFilling p))
    (h : SeparatedPair F s u q) : p.evaluation = R.eval F := by
  rw [evaluation_revision (ternaryRule Z) e f (graded_ternaryRule Z e k),
      evaluate_realization (ternaryRule Z) f i,
      ternaryRule_low Z _ (by simp [h.slots_eq])]
  exact Z.pairEval_separated h

end BinaryExtension

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open OAI.Geometry.Skein.BallContraction (BoundedLaws)
open ArityExtension
variable {V : GradedSpaces} {q : Axioms.Normal} {K : FramedLink}

namespace Axioms.LowArityOperations
attribute [local instance] metrizableSpace
variable (m : LowArityOperations V)

abbrev testCut := m.onCut (testManifold m).cut

private abbrev testOperations := (m.splitCompatible (testManifold m).cut)

def ternaryExtension : EvaluationChange m.unaryData :=
  BinaryExtension.revision (BinaryExtension.ternaryRule
      (m.testOperations.separatedPairLaws m.unary_hasEulerShift)) (testManifold m).embedding

lemma ternary_retains : m.ternaryExtension.AgreesUpTo 1 :=
  BinaryExtension.retains_unary _ _

theorem ternary_laws : BoundedLaws m.ternaryExtension.ballOperations 3 :=
  BinaryExtension.ternary_laws _ (S := m.testCut) _ m.unary_hasEulerShift
    (m.testOperations.preservesDegreeOnPairs m.unary_hasEulerShift)

theorem ternary_split {d : DiskReading.Filling m.ternaryExtension.ballOperations K}
    {a : DiskReading.Filling m.ternaryExtension.ballOperations (negativeLink q K)}
      {b : DiskReading.Filling m.ternaryExtension.ballOperations (negativeLink (-q) K)}
    {s u}
    (i : SplitPair d q a b s u) :
    d.evaluation = m.product q K a.evaluation b.evaluation := by
  let e := m.testOperations.separatedPairLaws m.unary_hasEulerShift
  let f : ArityExtension.AmbientBall m.testCut := (testManifold m).embedding
  let p := corresponds_pushFilling f (m.ternaryExtension.originalFilling d)
  let c := SplitPair.cleanSplit f i.originalFilling
  erw [BinaryExtension.evaluation_split e f m.unary_hasEulerShift
      (m.testOperations.preservesDegreeOnPairs m.unary_hasEulerShift) p c,
      m.testOperations.eval_eq_product m.unary_hasEulerShift c, productEval]
  erw [(m.bounded_onCut _).eval_eq _ (i.originalFilling.realizes_left f) (by simp[i.left_input];rfl),
      (m.bounded_onCut _).eval_eq _ (i.originalFilling.realizes_right f) (by simp[i.right_input];rfl),
      EvaluationChange.eval_originalFilling _ m.ternary_retains a (by simp[i.left_input]),
      EvaluationChange.eval_originalFilling _ m.ternary_retains b (by simp[i.right_input])]
  rfl

structure AgreesOnGenerators (r : EvaluationChange m.unaryData) : Prop where
  retains_unary : r.AgreesUpTo 1
  split {q : Axioms.Normal} {K} {d : DiskReading.Filling r.ballOperations K}
    {a : DiskReading.Filling r.ballOperations (negativeLink q K)} {b : DiskReading.Filling r.ballOperations (negativeLink (-q) K)} {s u} :
    SplitPair d q a b s u → d.evaluation = m.product q K a.evaluation b.evaluation

end Axioms.LowArityOperations

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Axioms
open ArityExtension

variable {V : GradedSpaces} {m : LowArityOperations V} {r : EvaluationChange m.unaryData}

namespace Axioms.LowArityOperations.AgreesOnGenerators
variable (g : m.AgreesOnGenerators r)
variable {L R A B K : FramedLink}

include g
theorem nullary_eq (p : NullaryDrawing K) j x :
    V.includeComponent _ _ (r.ballOperations.enclose p j x) = m.nullaryValue p := by
  change V.includeComponent _ _ (r.eval p j x) = _
  rw[g.retains_unary _ _ (by decide)]
  exact m.nullary_apply ..

theorem unary_eq (d : UnaryDrawing L K) j x :
    V.includeComponent _ _ (r.ballOperations.enclose d j x) = m.unaryMap d
      (V.includeComponent _ _ (x 0)) := by
  change V.includeComponent _ _ (r.eval d j x) = _
  rw[g.retains_unary _ _ le_rfl]
  exact m.unary_apply ..

theorem unary_evaluation (d : UnaryDrawing L K) j x :
    (LowArityDrawing.labeledUnary d r.ballOperations j x).list.evaluation =
      m.unaryMap d (V.includeComponent _ _ x) :=
  (Filling.evaluation_list _).trans (g.unary_eq d _ _)

theorem evaluation_split {q : Axioms.Normal} {a : DiskReading.Filling r.ballOperations A}
    {b : DiskReading.Filling r.ballOperations B} {d : DiskReading.Filling r.ballOperations K} {s u}
    (e : RimSplit q K A B)
    (h : SplitPair d q a b s u) :
    d.evaluation = e.product m.toSplitProduct a.evaluation b.evaluation := by
  obtain rfl := e.left; obtain rfl := e.right
  exact g.split h

theorem evaluation_binary (p : BinaryDrawing L R K) i j x y :
    (p.labeledDrawing r.ballOperations i j x y).list.evaluation =
      p.product m (V.includeComponent _ _ x) (V.includeComponent _ _ y) := by
  rw [g.evaluation_split p.split (p.splitPair ..), g.unary_evaluation, g.unary_evaluation]
  rfl

end Axioms.LowArityOperations.AgreesOnGenerators

end

end OAI.Geometry.Skein.BallOperations

/-! ## Exact two-input generation -/

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open OAI.Geometry.Skein.BallContraction (labelEvaluation)
open BallContraction.Splitting
open Axioms
open _root_.OAI.Geometry.Skein.ArityExtension (AvoidsEquator negativeLink Normal EvaluationChange)
open BallSplitting

variable {V : GradedSpaces} {m : LowArityOperations V} {r : EvaluationChange m.unaryData}

namespace Axioms.LowArityOperations.AgreesOnGenerators
variable (g : m.AgreesOnGenerators r)
variable {q : ArityExtension.Normal} {K : FramedLink}

include g

lemma binary_mem_splitPairValues (p : LinkAvoidsHyperplane q (L := K)) (i j : Bidegree)
    (x : V.Component (negativeLink (-q) K) i)
    (y : V.Component (negativeLink (- -q) K) j) :
    m.product (-q) K (V.includeComponent _ _ x) (V.includeComponent _ _ y) ∈
      splitPairValues (labelEvaluation r.ballOperations) q K := by
  let e : RimSplit (-q) K (negativeLink (-q) K) (negativeLink (- -q) K) :=
    ⟨neg_ne_zero.mpr p.1,
      ArityExtension.avoidsEquator_neg (fun _ a h => disjoint_left.mp p.2 a h), rfl, rfl⟩
  let w := Classical.choice (exists_halfBallMotion e.normal_ne_zero)
  let u := Classical.choice (exists_halfBallMotion (neg_ne_zero.mpr e.normal_ne_zero))
  let d := e.binaryDrawing w u
  let s := d.labeledDrawing r.ballOperations i j x y

  refine ⟨s.list, s.slot (show Fin 2 from 0), s.slot (show Fin 2 from 1), rfl,
    fun _ h => ⟨d.left.interior 0 h, pos_of_neg_neg (d.left_supported.inputs 0 _ h)⟩,
    fun _ h => ⟨d.right.interior 0 h, pos_of_neg_neg (d.right_supported.inputs 0 _ h)⟩, (splits_iff q s).mp ?_, ?_⟩

  · apply disjoint_left.mpr
    intro a h k
    have hz : d.normal a = 0 := neg_eq_zero.mpr h.2
    rcases k with z|z
    · exact (d.splitPair r.ballOperations i j x y).avoidsPlane a h.1 z hz
    change a ∈ ⋃ b : Fin 2, (d.drawing.ball b).body at z
    obtain ⟨b, v⟩ := mem_iUnion.mp z
    fin_cases b
    · exact (d.left_supported.inputs 0 _ v).ne hz
    exact (d.right_supported.inputs 0 _ v).ne (neg_eq_zero.mpr hz)
  exact (g.evaluation_binary d i j x y).trans (by rw [show d.product m = _ from e.product_binaryDrawing w u m]; rfl)
    |>.symm

theorem splitPairsSpan : SplitPairsSpan (labelEvaluation r.ballOperations) := by
  intro q K p x
  let W : Set (V.Total K) := splitPairValues (labelEvaluation r.ballOperations) q K
  suffices {z | ∃ i j a b,
      z = m.product (-q) K (V.includeComponent _ i a) (V.includeComponent _ j b)} ⊆ W from
    Submodule.span_mono this (m.spans x
      (ArityExtension.avoidsEquator_neg (fun _ a h => disjoint_left.mp p.2 a h))
      (neg_ne_zero.mpr p.1))
  rintro _ ⟨i, j, a, b, rfl⟩
  exact g.binary_mem_splitPairValues p i j a b

end Axioms.LowArityOperations.AgreesOnGenerators

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open BallContraction BallContraction.ChangeEvaluation BallContraction.BinaryData
  BallContraction.Induction BallContraction.InductionStep.Agreement BallContraction.Splitting
open _root_.OAI.Geometry.Skein.ArityExtension (EvaluationChange)
open BallSplitting

variable {V : GradedSpaces} {K : FramedLink}

namespace Axioms.LowArityOperations
variable (m : LowArityOperations V)

def AgreesThroughTwo (r : EvaluationChange m.unaryData) :=
  PreservesThrough (H := m.ternaryExtension.ballOperations) ⟨r.eval⟩ 2

lemma agrees_ternary : m.AgreesThroughTwo m.ternaryExtension := fun _ _ _ => rfl

variable {m} {r : EvaluationChange m.unaryData}

lemma agreesOnGenerators (g : m.AgreesThroughTwo r) : m.AgreesOnGenerators r :=
  let h : EvaluationChange m.ternaryExtension.ballOperations := ⟨r.eval⟩
  { retains_unary := fun d j i => (g _ _ (le_trans i (by decide))).trans (m.ternary_retains d j i)
    split := fun {q K d a b s u} e => by
      have i : h.AgreesUpTo 2 := g
      erw [EvaluationChange.eval_originalFilling h i d (by simp [e.inputs];rfl),
          EvaluationChange.eval_originalFilling h i a (by simp [e.left_input]; exact one_le_two),
          EvaluationChange.eval_originalFilling h i b (by simp [e.right_input]; exact one_le_two)]
      exact m.ternary_split (SplitPair.originalFilling (r := h) e) }

/-- `BallContraction.EvaluationLaws`, `UnitLaw`, `BinaryCoherence` (comparisons, including casts/signs), `SplitPairsSpan`. -/
theorem extension_criterion (g : m.AgreesThroughTwo r) :
    BallContraction.EvaluationLaws (labelEvaluation r.ballOperations) 2 ∧
      UnitLaw (labelEvaluation r.ballOperations) ∧
    BinaryCoherence (labelEvaluation r.ballOperations) ∧ SplitPairsSpan
      (labelEvaluation r.ballOperations) := by
  let u : ChangeEvaluation.Operations r.ballOperations := ⟨m.ternaryExtension.eval⟩
  have s := evaluationLaws (H := r.ballOperations) u 3 m.ternary_laws
  have p : AgreesThrough (labelEvaluation r.ballOperations) (evaluation u) 2 :=
    (preservesThrough_iff u 2).mp (fun _ _ i => (g _ _ i).symm)
  have k : UnitLaw (evaluation u) :=
    fun t b i x a e h =>
      (ChangeEvaluation.gradedValue_eq u b).trans (m.ternary_laws.identity t (transportScript u b) i x a
        (by rw [ChangeEvaluation.transportScript_inputs,e];rfl) h)
  exact
    ⟨laws_of_agreement (s.mono (by decide)) (fun _ _ h => (p _ _ h).symm),
    unit_of_agreement (fun _ _ h => (p _ _ h).symm) k, BinaryCoherence.of_threeInputLaws s p,
    (agreesOnGenerators g).splitPairsSpan⟩

/-- Finished (no normalization included). -/
structure ValidExtension (m : LowArityOperations V) (r : EvaluationChange m.unaryData) :
    Prop extends m.AgreesOnGenerators r where
  evaluationLaws : DiskReading.EvaluationLaws r.ballOperations
  spansBySplits : SplitFillingsSpan r.ballOperations

theorem exists_extension (m : LowArityOperations V) : ∃ r, m.ValidExtension r := by
  obtain ⟨u, e, a, b⟩ := (BinaryData.extension_criterion (H := m.ternaryExtension.ballOperations)
    (fun _ => rfl) m.unary_reparam_id).mpr (LowArityOperations.extension_criterion m.agrees_ternary)
  exact ⟨⟨u.enclose⟩, agreesOnGenerators (r := ⟨u.enclose⟩) e, a, b⟩

end Axioms.LowArityOperations

end

end OAI.Geometry.Skein.BallOperations

namespace OAI.Geometry.Skein.BallOperations

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading
open EulerShift

noncomputable section

open Khovanov BallContraction.BinaryData
open _root_.OAI.Geometry.Skein.ArityExtension (EvaluationChange)

namespace Axioms.LowArityOperations
variable {F : DiagramChoice} (m : LowArityOperations (gradedSpaces F))

def binaryData : Operations F where
  enclose d j _ := m.ternaryExtension.eval d j
  reparam c j := m.toRimMaps.gradedReparam c j
  reparam_id := m.unary_reparam_id

theorem admissible : m.binaryData.Admissible :=
  let r : EvaluationChange m.unaryData := ⟨m.binaryData.extendByZero.enclose⟩
  LowArityOperations.extension_criterion (m := m) (r := r)
    (fun _ _ n => dite_eq_left n : m.AgreesThroughTwo r)

private def chosenExtension := (m.binaryData.exists_extension_iff.mpr m.admissible).choose

private theorem chosenExtension_spec :
    m.binaryData.Extends m.chosenExtension ∧ EvaluationLaws (F.labels m.chosenExtension) ∧
      BallSplitting.SplitFillingsSpan (F.labels m.chosenExtension) :=
  (m.binaryData.exists_extension_iff.mpr m.admissible).choose_spec

def operations : DiagramChoice.BallOperations F := {m.binaryData.extendByZero with enclose := m.chosenExtension.enclose}

private theorem operations_eq_chosen : m.operations = m.chosenExtension := by
  let a := m.binaryData.extendByZero
  let g := m.chosenExtension
  have h : @g.reparam = @a.reparam := funext fun _ => funext fun _ =>
    funext fun _ => funext fun _ => m.chosenExtension_spec.1.1 ..

  have aux (a g : DiagramChoice.BallOperations F)
      (h : @g.reparam=@a.reparam) :
      {a with enclose := g.enclose} = g := by
    cases a; cases g; cases h; rfl

  exact aux a g h

/-- Use with generative uniqueness or for cross-gauge checks. -/
lemma extends_binary : m.binaryData.Extends m.operations :=
  m.operations_eq_chosen.symm ▸ m.chosenExtension_spec.1

abbrev ballData := F.labels m.operations

def extension : EvaluationChange m.unaryData where
  eval := m.operations.enclose

theorem validExtension : m.ValidExtension m.extension :=
 { toAgreesOnGenerators := agreesOnGenerators (m := m) (r := m.extension) (fun _ _ n => m.extends_binary.2 _ _ n)
   evaluationLaws := show EvaluationLaws (F.labels m.operations) from m.operations_eq_chosen.symm ▸
     m.chosenExtension_spec.2.1
   spansBySplits := show BallSplitting.SplitFillingsSpan (F.labels m.operations) from m.operations_eq_chosen.symm ▸ m.chosenExtension_spec.2.2 }

theorem evaluationLaws : EvaluationLaws m.ballData := m.validExtension.evaluationLaws

theorem hasEulerShift : HasEulerShift m.ballData := F.euler m.operations

theorem spansBySplits : BallSplitting.SplitFillingsSpan m.ballData := m.validExtension.spansBySplits

end Axioms.LowArityOperations

end

end OAI.Geometry.Skein.BallOperations
