import Mathlib.RingTheory.Ideal.Int
import Mathlib.Topology.Homotopy.LocallyContractible
import OAI.Geometry.Skein.BinaryContraction

/-!
Binary data extend to operations of arbitrary arity when their contractions agree on triples and
their split pairs span the link spaces.
-/

namespace OAI.Geometry.Skein.BallContraction.Extension

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Evaluation Induction
variable {H : BallOperations} {e : Evaluation H} {m : ℕ} {l : Fin m→ FramedLink} {K : FramedLink}
namespace Operations

private lemma exists_split_at_index {n} {α β : Type} [Nonempty β] (v : β → Fin n → α) (i : Fin n)
    (h : ∀ b c k, k ≠ i → v b k = v c k) :
    ∃ l r, ∀ b, List.ofFn (v b) = l ++ v b i :: r := by
  obtain ⟨c⟩ := ‹Nonempty β›
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      exact ⟨[], List.ofFn (fun k => v c k.succ), fun b => by
        rw [List.ofFn_succ]
        simp [h b c]⟩
    | succ i =>
      obtain ⟨l, r, g⟩ := ih (fun a k => v a k.succ) i (by
        intro a b k e
        exact h a b k.succ (fun hh => e (Fin.succ_injective n hh)))
      exact ⟨v c 0 :: l, r, fun b => by
        rw [List.ofFn_succ, g b, h b c 0 (Fin.succ_ne_zero i).symm]; rfl⟩

variable (v : AllLaws e)

def indexedValue (w : DiskReading.IndexedFilling H K) : H.Label K w.degree :=
  GradedPermutation.castLabel (show w.list.degree = w.degree from congrArg IndexedFilling.degree
      (list_toIndexed ..)) (e.value w.list)

variable (D : BallDiagram l K) (j : Fin m→Bidegree) (x : H.Labels l j)

def operationValue (x : H.Labels l j) : H.Label K (outputDegree j (H.qShift D)) :=
  indexedValue (e := e) ⟨m, l, j, D, x⟩

lemma include_indexedValue (w : DiskReading.IndexedFilling H K) :
    includeLabel H _ _ (indexedValue (e := e) w) = e.gradedValue w.list :=
  GradedPermutation.include_cast ..
include v
lemma linear_in_argument [DecidableEq (Fin m)] (i : Fin m) (a b : H.Label (l i) (j i)) (c d : ℂ) :
    operationValue (e := e) D j (update x i (c • a+d • b)) =
      c • (operationValue (e := e) D j (update x i a))+d • (operationValue (e := e) D j
        (update x i b)) := by
 let Y (z : H.Label (l i) (j i)) : DiskReading.IndexedFilling H K := ⟨m, l, j, D, update x i z⟩
 have node_ (u : Fin m) (h:u≠i) (b) : (Y b).slot u = ⟨D.ball u,l u,j u,x u⟩:= by simp [Y,IndexedFilling.slot, update_of_ne h]
 obtain ⟨p, r, h⟩ :=
   exists_split_at_index (fun a => (Y a).slot) i (fun b c k h => (node_ _ h _).trans
       (node_ _ h _).symm)
 have b' (b) : (Y b).list.holes = p++ Slot.mk (D.ball i) (l i) (j i) b ::r := by
    change List.ofFn _ = _; rw [h b]; simp [Y, IndexedFilling.slot]
 let w := Y (c•a + d•b)
 have z :=
   linear v (s := (Y a).list) (u := (Y b).list) (a := w.list) (t := c) (v := d) ⟨p, r, D.ball i,
       l i, j i, a, b, b' _, b' _, b' _, rfl, rfl⟩
 apply (show Injective (includeLabel H K (outputDegree j
         (H.qShift D))) from DFinsupp.single_injective)
 rw [map_add, map_smul, map_smul]; exact (include_indexedValue (e := e) w).trans (z.trans (by rw [← include_indexedValue (e := e) (Y a), ←include_indexedValue (e := e) (Y b)]; rfl))

def enclose (v : AllLaws e) (D : BallDiagram l K) (j : Fin m→ Bidegree) :
    MultilinearMap ℂ (fun i => H.Label (l i) (j i)) (H.Label K (outputDegree j (H.qShift D))) where
 toFun x := operationValue (e := e) D j x
 map_update_add' x i a b:= by simpa only [one_smul] using! linear_in_argument v D j x i a b 1 1
 map_update_smul' x i c a:= by simpa only [zero_smul,add_zero] using! linear_in_argument v D j x i a a c 0

lemma enclose_agrees {n} (p : InductionStep.Agreement.AgreesThrough (labelEvaluation H) e n)
    (h : m ≤ n) :
    enclose v D j = H.enclose D j := by
 apply MultilinearMap.ext; intro x
 let g : DiskReading.IndexedFilling H K := ⟨m, l, j, D, x⟩
 apply (show Injective (includeLabel H K (outputDegree j
         (H.qShift D))) from DFinsupp.single_injective)
 have a := InductionStep.Agreement.gradedValue_eq p (s := g.list) (show HasAtMost _ n from (by rw [HasAtMost, IndexedFilling.list]; dsimp only; rw [List.length_ofFn]; exact h))
 exact (include_indexedValue (e := e) g).trans (a.trans (evaluation_list g))

abbrev ballData (v : AllLaws e) : BallOperations where
 group := H.group
 qShift := H.qShift
 reparam := H.reparam
 enclose := enclose v

variable {F G : DiskReading.Filling (ballData v) K}

def forgetInput (v : AllLaws e) (x : DiskReading.Slot (ballData v)) : DiskReading.Slot H :=
  ⟨x.port, x.link, x.deg, x.label⟩

def forgetDrawing (v : AllLaws e) (g : DiskReading.IndexedFilling (ballData v) K) :
    DiskReading.IndexedFilling H K :=
  ⟨g.n, g.link, g.deg, g.ball, g.labels⟩

def forgetScript (s : DiskReading.Filling (ballData v) K) := (forgetDrawing v s.toIndexed).list

lemma forgetScript_inputs (u : DiskReading.Filling (ballData v) K) :
    (forgetScript v u).sheet = u.sheet ∧ (forgetScript v u).holes = u.holes.map
      (forgetInput v) := by
 rw [← (toIndexed_list u)]
 rw [forgetScript, list_toIndexed u.toIndexed]; refine ⟨rfl, ?_⟩; change List.ofFn _ = (List.ofFn _).map (forgetInput v); rw [List.map_ofFn]; rfl

lemma evaluation_eq (u : DiskReading.Filling (ballData v) K) :
    u.evaluation = e.gradedValue (forgetScript v u) :=
  include_indexedValue (e := e) (forgetDrawing v u.toIndexed)

lemma forget_reparam {a b : DiskReading.Slot (ballData v)} (h : a.Reparam b) :
    (forgetInput v a).Reparam (forgetInput v b) := by
  obtain ⟨h⟩ := h; exact ⟨h.f, h.reparam, congrArg (forgetInput v) h.label⟩

lemma forget_interiors (l:List (DiskReading.Slot (ballData v))) : slotInteriors (l.map (forgetInput v))=slotInteriors l := by induction l with
 | nil=> simp [slotInteriors]
 | cons a l ih=> rw [List.map_cons,Decomposition.interiors_cons,Decomposition.interiors_cons,ih]; rfl

lemma graded_permutation {c : ℂ} (h : SignedPerm DiskReading.Slot.h F.holes G.holes c)
    (D : F.sheet = G.sheet) :
    F.evaluation = c • G.evaluation := by

 change F.evaluation = c • (show Fiber H K from G.evaluation)
 rw [evaluation_eq v _, evaluation_eq v _]; refine Induction.graded_permutation v ?_ ((forgetScript_inputs ..).1.trans (D.trans (forgetScript_inputs ..).1.symm))
 rw [(forgetScript_inputs ..).2, (forgetScript_inputs ..).2]; exact SignedPerm.map (forgetInput v) DiskReading.Slot.h h

lemma reparam (h : F.Reparam G) : F.evaluation = G.evaluation := by
 rw [evaluation_eq v _, evaluation_eq v _]; apply Induction.reparam v; refine ⟨?_, ?_⟩
 · rw [(forgetScript_inputs ..).2, (forgetScript_inputs ..).2]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (h.1.imp (fun {_ _} p => forget_reparam v p)))
 rw [(forgetScript_inputs ..).2, (forgetScript_inputs ..).1, (forgetScript_inputs ..).1, forget_interiors]; exact h.2

private lemma forget_equivalent {l r : List (DiskReading.Slot (ballData v))}
    (i : List.Forall₂ Slot.Same l r) :
    List.Forall₂ Slot.Same (l.map (forgetInput v)) (r.map (forgetInput v)) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (i.imp (fun {_ _} h => ⟨congrArg (forgetInput v) h.1, h.2⟩)))

lemma invariant (k : F.Isotopy G) (A : ReparamIdentity H) (p : EulerShift.HasEulerShift H) :
    F.evaluation = G.evaluation := by
 rw [evaluation_eq v _, evaluation_eq v _]; refine Invariance.invariant_of_isotopy v p A ⟨k.e, k.positive, k.move, k.fixed_off_disk, ?_, ((congrArg (fun z : FramedSubmanifold AmbientSpace AmbientSpace 2 => z.pushforward k.e.toPartialDiffeomorph) (forgetScript_inputs v F).1).trans (k.transportsSheet.trans (forgetScript_inputs v G).1.symm))⟩
 rw [(forgetScript_inputs ..).2, (forgetScript_inputs ..).2]; have i := forget_equivalent v k.slots; rw [List.map_map]; rw [List.map_map] at i; exact i

lemma forget_parent (t : DiskReading.IndexedFilling (ballData v) K) (B : AmbientBall) :
    forgetInput v (t.parent B) = e.parentBall (forgetDrawing v t).list B := by
 let Y := forgetDrawing v t; let k := (show Y.list.degree = Y.degree from congrArg IndexedFilling.degree (list_toIndexed ..))
 exact (GradedPermutation.ball_cast k (e.value Y.list)).symm

lemma forget_children (t : DiskReading.IndexedFilling (ballData v) K) (B : AmbientBall) :
    (t.children B).map (forgetInput v) = (forgetDrawing v t).children B := by
  rw [IndexedFilling.children, List.map_ofFn]; rfl

lemma substitution (i : F.Substitution G) (A : ReparamIdentity H) (p : EulerShift.HasEulerShift H) :
    F.evaluation = G.evaluation := by
 rw [evaluation_eq v _, evaluation_eq v _]; refine Substitution.preservesValue_of_graft (w := (forgetDrawing v i.u).list) (P := i.t) (l := i.l.map (forgetInput v)) (r := i.r.map (forgetInput v)) ⟨?_, ?_, ?_, ?_⟩ v p A
 · rw [(forgetScript_inputs ..).2,i.first,List.map_append,List.map_cons,forget_parent]
 · have u := forget_equivalent v i.second; rw [List.map_append, List.map_append, Operations.forget_children] at u; rw [List.append_assoc, (forgetScript_inputs ..).2, list_toIndexed]; exact u
 · rw [(forgetScript_inputs ..).1, (forgetScript_inputs ..).1]; exact i.unchange
 rw [(forgetScript_inputs ..).1]; exact i.within

lemma unitLaw (i : UnitLaw e) : UnitLaw (labelEvaluation (ballData v)) := by
 intro K t u j x p h s; change u.evaluation = includeLabel (ballData v) K j x; rw [evaluation_eq v _]; exact i t (forgetScript v u) j x p (by rw [(forgetScript_inputs ..).2, h]; rfl) ((forgetScript_inputs v u).1.trans s)

lemma laws (p : EulerShift.HasEulerShift H) (h : ReparamIdentity H) (q : UnitLaw e) :
    DiskReading.EvaluationLaws (ballData v) := {
 exchange := fun i => Operations.graded_permutation v i
 reparam := Operations.reparam v
 substitute := fun i => substitution v i h p
 isotopy := fun i => invariant v i h p
 id := fun t => unitLaw v q t }

end Operations

end

end OAI.Geometry.Skein.BallContraction.Extension

/-!
## Generate with exactly two ports

One on each side of the cutting plane.
-/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut BallSplitting
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

variable {H : BallOperations}
namespace Splitting
open Evaluation Induction EnclosingBall
variable {V W : Set AmbientSpace} (q : AmbientSpace →L[ℝ] ℝ) {K : FramedLink}
  {t : DiskReading.Filling H K}

abbrev halfBall : Set AmbientSpace:= {x∈disk 4|0<q x}

lemma negative_halfBall (q): halfBall (-q)={x∈disk 4|q x<0}:= by ext x; change _∧0<(-q : AmbientSpace →L[ℝ] ℝ) x↔_; simp

private lemma isOpen_halfBall : IsOpen (halfBall q) :=
  EnclosingBall.isOpen_disk.inter (isOpen_Ioi.preimage q.continuous)

private lemma halves_subset_disk : (halfBall q∪halfBall (-q)) ⊆ disk 4 :=
  union_subset (fun _ h => h.1) (fun _ h => h.1)

private lemma disjoint_halves : Disjoint (halfBall q) (halfBall (-q)) := by
  rw [negative_halfBall]; exact Set.disjoint_left.mpr fun x i h => not_lt.mpr (le_of_lt i.2) h.2

private lemma isConnected_halfBall (k : q ≠ 0) : IsConnected (halfBall q) := by
 change IsConnected (disk 4∩ q ⁻¹' Ioi 0); refine ⟨?_, ((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage q.toLinearMap)).isPreconnected⟩
 have g : ∃ x : AmbientSpace, 0 < q x := by
   by_contra! d; apply k; exact ContinuousLinearMap.ext fun t => le_antisymm (d _) (by simpa using d (-t))
 obtain ⟨x, h⟩ := g
 have m :=
   Continuous.continuousAt (show Continuous (fun t : ℝ => t • x) from continuous_id.smul
       continuous_const) (x := 0) |>.eventually (isOpen_disk.mem_nhds (show (0 : ℝ) • x ∈
         disk 4 from (by simp)))
 obtain ⟨t, u, v⟩ :=
   Filter.nonempty_of_mem (inter_mem (self_mem_nhdsWithin : Ioi 0∈𝓝[>] (0 : ℝ))
       (mem_nhdsWithin_of_mem_nhds m))
 exact ⟨t • x, v, (show 0 < q (t • x) from (by rw [map_smul]; exact mul_pos u h))⟩

abbrev equator (q : AmbientSpace →L[ℝ] ℝ) := closedDisk 4 ∩ q ⁻¹' {0}

private lemma disjoint_equator : Disjoint (equator q) (halfBall q∪halfBall (-q)) := by
 rw [negative_halfBall]; rw [Set.disjoint_left]; exact fun x p i => i.elim (fun i => ne_of_gt i.2 p.2) (fun i => ne_of_lt i.2 p.2)

private lemma mem_halves_of_not_mem_equator (x : AmbientSpace) (h : x ∉ equator q)
    (p : x ∈ disk 4) :
    x ∈ halfBall q∪ halfBall (-q) := by
 rw [negative_halfBall]; have g : q x ≠ 0 := fun g => h ⟨Metric.ball_subset_closedBall p, g⟩; exact g.lt_or_gt.elim (fun i => Or.inr ⟨p, i⟩) (fun i => Or.inl ⟨p, i⟩)

private lemma bodies_eq_shells (t : DiskReading.IndexedFilling H K) :
    holeBodies t.list.holes = t.ball.ballUnion := by
 ext x; constructor
 · intro b; obtain ⟨a, v, k⟩ := mem_iUnion₂.mp b; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp v; exact mem_iUnion.mpr ⟨i, k⟩
 intro p; obtain ⟨v, k⟩ := mem_iUnion.mp p; exact subset_holeBodies (l := t.list.holes) (p := t.slot v) (List.mem_ofFn.mpr ⟨v, rfl⟩) k

abbrev AvoidsEquator (t : DiskReading.Filling H K) :=
  _root_.Disjoint (equator q) (t.sheet.support∪ holeBodies t.holes)

lemma splits_iff (t : DiskReading.IndexedFilling H K) :
    FillingAvoidsHyperplane H q t ↔ AvoidsEquator q t.list := by
  unfold FillingAvoidsHyperplane AvoidsEquator; rw [bodies_eq_shells]; rfl

private lemma bodies_subset_halves (g : AvoidsEquator q t) :
    holeBodies t.holes ⊆ halfBall q∪halfBall (-q) :=
  fun _ h => mem_halves_of_not_mem_equator q _ (Set.disjoint_right.mp g (Or.inr h))
    (Substitution.bodies_subset_disk _ h)

private lemma input_subset_half (g : AvoidsEquator q t) (x : DiskReading.Slot H) (i : x ∈ t.holes) :
    x.port.body ⊆ halfBall q ∨ x.port.body ⊆ halfBall (-q) :=
 (EnclosingBall.isPreconnected_body _).subset_or_subset (isOpen_halfBall q) (isOpen_halfBall (-q))
   (disjoint_halves q) ((subset_holeBodies i).trans (bodies_subset_halves q g))

private lemma split_inputs (g : AvoidsEquator q t) :
    ∃ a b : List (DiskReading.Slot H), t.holes.Perm (a++b) ∧ holeBodies a ⊆ halfBall q ∧
      holeBodies b ⊆ halfBall (-q) := by
 have z :
     ∀ r : List (DiskReading.Slot H), (∀ x ∈ r, x ∈ t.holes)→∃ a b, r.Perm (a++b) ∧ holeBodies a ⊆
       halfBall q ∧ holeBodies b ⊆ halfBall (-q) := by
    intro r; induction r with
    | nil=> intro r; exact ⟨[],[],by simp,by simp [holeBodies],by simp [holeBodies]⟩
    | cons x r y=>
      intro j; obtain ⟨a,b,c,d,w⟩:= y (fun _ v=> j _ (List.mem_cons_of_mem _ v)); rcases input_subset_half q g x (j _ List.mem_cons_self) with k|k
      · refine ⟨x::a, b, c.cons _, ?_, w⟩; rw [Decomposition.bodies_cons]; exact union_subset k d
      refine ⟨a, x::b, (List.Perm.cons x c).trans List.perm_middle.symm, d, ?_⟩; rw [Decomposition.bodies_cons]; exact union_subset k w
 exact z t.holes fun _ p => p

variable {e : Evaluation H} {l r : List (DiskReading.Slot H)} {B : AmbientBall}

private lemma contract_avoidsEquator {T} (i : Within B T l r t)
    (u : B.body ⊆ halfBall q∪halfBall (-q)) (j : AvoidsEquator q t) :
    AvoidsEquator q (e.contract i) := by
 apply Set.disjoint_left.mpr; intro x p h; have b : x ∉ B.body := mt (fun p => u p) (Set.disjoint_left.mp (disjoint_equator q) p)
 rcases h with h|h
 · exact Set.disjoint_left.mp j p (.inl (by rw [← t.sheet.frame_ne, ← (Decomposition.outerSheet_exterior i x (mt (fun p => B.inside_sub p) b)).self_of_nhds]; exact (e.contract i).sheet.frame_ne.mpr h))
 rw [contract_inputs,Decomposition.bodies_cons] at h; rcases h with l|l; exact b l
 exact Set.disjoint_left.mp j p (.inr ((EnclosingBall.bodies_perm_append t i.holes).symm ▸ Or.inr
       l))

abbrev splitPairValues (e : Evaluation H) (q : AmbientSpace →L[ℝ]ℝ) (K : FramedLink) := {x:Fiber H K| ∃ t:DiskReading.Filling H K, ∃ a b : DiskReading.Slot H,t.holes=[a,b] ∧ a.port.body⊆ halfBall q ∧ b.port.body⊆ halfBall (-q) ∧ AvoidsEquator q t ∧ x=e.gradedValue t }

variable (e)

lemma exists_split_pair_value (R : AllLaws e) (Q : EulerShift.HasEulerShift H)
    (u : ReparamIdentity H) (i : AvoidsEquator q t) (g : q ≠ 0) :
    ∃ c : ℂ, ∃ z ∈ splitPairValues e q K, e.gradedValue t = c • z := by
 obtain ⟨l, r, h, a, b⟩ := split_inputs q i
 have k : t.holes.Perm (r++l) := h.trans List.perm_append_comm
 obtain ⟨B, G, v, z⟩ :=
   exists_enclosure_in (V := halfBall (-q)) t (subset_union_right.trans (halves_subset_disk q))
     (isOpen_halfBall (-q)) (Splitting.isConnected_halfBall _ (neg_ne_zero.mpr g)) k b
     ((disjoint_halves q).symm.mono_right a)
 let G' := e.contract v; let p := e.parentBall v.restrictedDiagram B
 obtain ⟨C, T, w, y⟩ := exists_enclosure_in (V := halfBall q) G' (subset_union_left.trans (halves_subset_disk q)) (isOpen_halfBall q) (Splitting.isConnected_halfBall _ g) (r := [p]) (show G'.holes.Perm (l++[p]) from (show List.Perm ([p]++l) _ from List.perm_append_comm)) a ((disjoint_halves q).mono_right (by rw [Puncture.holeBodies_singleton]; exact z))
 rw [contraction Q u R v, signedValue, contraction Q u R w, signedValue, smul_smul]
 exact ⟨_, _, ⟨_, e.parentBall w.restrictedDiagram C, p, rfl, y, z, contract_avoidsEquator q w
       (y.trans subset_union_left) (contract_avoidsEquator q v (z.trans subset_union_right) i),
       rfl⟩, rfl⟩

def SplitPairsSpan (e : Evaluation H) :=
  ∀ (q : AmbientSpace →L[ℝ]ℝ) (K : FramedLink), LinkAvoidsHyperplane (L := K) q→ ∀ x : Fiber H K,
    x ∈ Submodule.span ℂ (splitPairValues e q K)

variable {e q}

theorem splitting_iff_splitPairsSpan (S : DiskReading.EvaluationLaws H)
    (u : EulerShift.HasEulerShift H) (h : ReparamIdentity H) :
    SplitFillingsSpan H ↔ SplitPairsSpan (labelEvaluation H) := by
 have g : AllLaws (labelEvaluation H) := fun n => (restrictLaws S n).evaluationLaws
 constructor
 · intro a q K p x; suffices h : Submodule.span ℂ {x | ∃ D : DiskReading.IndexedFilling H K,FillingAvoidsHyperplane H q D ∧ x=D.list.evaluation} ≤ Submodule.span ℂ (splitPairValues (labelEvaluation H) q K) by exact h (a q K p x)
   rw [Submodule.span_le]; rintro _ ⟨D, m, rfl⟩; obtain ⟨c, z, t, v⟩ := exists_split_pair_value q (labelEvaluation H) g u h ((splits_iff q D).mp m) p.1; change (labelEvaluation H).gradedValue D.list ∈ _; exact (v.symm ▸ ((Submodule.span ℂ (splitPairValues (labelEvaluation H) q K)).smul_mem c (Submodule.subset_span t) : _))
 intro i q K p x; apply (Submodule.span_mono ?_) (i q K p x)
 rintro _ ⟨t, y, z, h, l, r, g, rfl⟩; refine ⟨t.toIndexed, (splits_iff q t.toIndexed).2 (by rw [t.toIndexed_list]; exact g), ?_⟩; rw [t.toIndexed_list]; rfl

lemma splitPairsSpan_congr {F} (p : InductionStep.Agreement.AgreesThrough e F 2) :
    SplitPairsSpan e ↔ SplitPairsSpan F := by
 have v (q K) : splitPairValues e q K = splitPairValues F q K := by
   ext x;
   unfold splitPairValues; apply exists_congr; intro t; refine exists_congr fun a => exists_congr fun b => and_congr_right fun w => ?_
   rw [InductionStep.Agreement.gradedValue_eq p (s := t) (by rw [HasAtMost, w]; simp)]
 unfold SplitPairsSpan; simp_rw [v]

end Splitting

end

end OAI.Geometry.Skein.BallContraction

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut BallSplitting
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Evaluation Induction
variable {H : BallOperations}
namespace ChangeEvaluation

structure Operations (H : BallOperations) where
  enclose {m : ℕ} {l : Fin m→ FramedLink} {K : FramedLink} (D : BallDiagram l K) (j : Fin m→ Bidegree) : MultilinearMap ℂ (fun i => H.Label (l i) (j i)) (H.Label K (outputDegree j (H.qShift D)))

variable (A : Operations H)

abbrev ballData : BallOperations := {H with enclose := A.enclose}

def evaluation : Evaluation H :=
  ⟨fun s => A.enclose s.toIndexed.ball s.toIndexed.deg s.toIndexed.labels⟩

variable {K L : FramedLink}

def transportDrawing (g : DiskReading.IndexedFilling H K) :
    DiskReading.IndexedFilling (ballData A) K :=
  ⟨g.n, g.link, g.deg, g.ball, g.labels⟩

def transportScript (s : DiskReading.Filling H K) := (transportDrawing A s.toIndexed).list

def transportInput (a : DiskReading.Slot H) : DiskReading.Slot (ballData A) :=
  ⟨a.port, a.link, a.deg, a.label⟩

lemma transportScript_inputs (s : DiskReading.Filling H K) :
    (transportScript A s).holes = s.holes.map (transportInput A) := by
 rw [← s.toIndexed_list]; rw [transportScript, list_toIndexed s.toIndexed]; change List.ofFn _ = (List.ofFn _).map _; rw [List.map_ofFn]; rfl

lemma gradedValue_eq (s : DiskReading.Filling H K) :
    (ChangeEvaluation.evaluation A).gradedValue s = (transportScript A s).evaluation :=
  (evaluation_list (transportDrawing A s.toIndexed)).symm

lemma transport_reparam {a b : DiskReading.Slot H} (h : a.Reparam b) :
    (transportInput A a).Reparam (transportInput A b) := by
 obtain ⟨h⟩ := h; exact ⟨h.f, h.reparam, congrArg (transportInput A) h.label⟩

lemma transport_same {l r : List (DiskReading.Slot H)} (i : List.Forall₂ Slot.Same l r) :
    List.Forall₂ Slot.Same (l.map (transportInput A)) (r.map (transportInput A)) :=
  List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (i.imp (fun {_ _} h => ⟨congrArg (transportInput A) h.1, h.2⟩)))

lemma transport_regions (l:List (DiskReading.Slot H)) : slotInteriors (l.map (transportInput A))=slotInteriors l∧ holeBodies (l.map (transportInput A))=holeBodies l := by induction l with
 | nil=> simp [slotInteriors,holeBodies]
 | cons x l ih=> rw [List.map_cons,Decomposition.interiors_cons,Decomposition.interiors_cons,ih.1,Decomposition.bodies_cons,Decomposition.bodies_cons,ih.2]; exact ⟨rfl,rfl⟩

lemma transport_graft {P : AmbientBall} {l r : List (DiskReading.Slot H)}
    {u s : DiskReading.Filling H K} {t : DiskReading.Filling H L}
    (p : Substitution.Data (ChangeEvaluation.evaluation A) u s t P l r) :
    ∃ v : Filling.Substitution (transportScript A u) (transportScript A s), v.u.n =
      t.holes.length := by
 let w := t.toIndexed
 refine ⟨⟨L, transportDrawing A w, P, l.map (transportInput A), r.map (transportInput A), ?_, ?_,
       p.exterior_eq, p.interior_eq⟩, rfl⟩
 · rw [transportScript_inputs, p.parent_inputs, List.map_append, List.map_cons]; rfl
 rw [←List.append_assoc, transportScript_inputs]; have z := transport_same A p.expanded_inputs; rw [List.map_append, List.map_append, IndexedFilling.children, List.map_ofFn] at z; exact z

lemma evaluationLaws (n : ℕ) (i : BoundedLaws (ballData A) n) :
    BallContraction.EvaluationLaws (ChangeEvaluation.evaluation A) n := by
 have V {K : FramedLink} {a b : DiskReading.Filling H K} {c}
     (p : SignedPerm DiskReading.Slot.h a.holes b.holes c) (h : a.holes.length ≤ n)
     (u : a.sheet = b.sheet) :
     (ChangeEvaluation.evaluation A).gradedValue a = c • (ChangeEvaluation.evaluation A).gradedValue
       b := by
    rw [gradedValue_eq, gradedValue_eq]; refine (i.gradedPerm (by rw [transportScript_inputs, List.length_map]; exact h) (f := transportScript A a) (g := transportScript A b) ?_ u); rw [transportScript_inputs, transportScript_inputs]; exact p.map (transportInput A) DiskReading.Slot.h
 refine ⟨fun {K c' u v} => V, ?_, ?_, ?_⟩
 · intro K c d f g t e h; rw [gradedValue_eq,gradedValue_eq,gradedValue_eq]; apply i.linear (n:=n) _ (by rw [transportScript_inputs,List.length_map]; exact h); refine ⟨e.l.map (transportInput A),e.r.map (transportInput A),e.port,e.L,e.j,e.x,e.y,?_,?_,?_,e.fg,e.fk⟩ <;> (first|rw [transportScript_inputs,e.first,List.map_append,List.map_cons]|rw [transportScript_inputs,e.second,List.map_append,List.map_cons]|rw [transportScript_inputs,e.third,List.map_append,List.map_cons]) <;> rfl
 · intro K f g d h; rw [gradedValue_eq, gradedValue_eq]; apply i.reparam (by rw [transportScript_inputs, List.length_map]; exact h); refine ⟨?_, ?_⟩
   · rw [transportScript_inputs, transportScript_inputs]; exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr (d.1.imp (fun {_ _} p => ChangeEvaluation.transport_reparam A p)))
   rw [transportScript_inputs, (transport_regions A f.holes).1]; exact d.2
 intro K L F l r B h x y z; let s := F.perm _ h.holes; let t := (ChangeEvaluation.evaluation A).contract h
 have d : Substitution.Data (ChangeEvaluation.evaluation A) t s h.restrictedDiagram B [] r :=
   ⟨rfl, List.rel_append h.children_match (List.forall₂_refl _),
       fun x p => (Decomposition.outerSheet_exterior h x p).self_of_nhds,
       fun x p => (h.frame_eq_near _ (B.inside_sub p)).self_of_nhds⟩
 obtain ⟨u, v⟩ := transport_graft A d
 refine (V (a := F) (b := s) (GradedPermutation.permSign_spec h.holes) y rfl).trans (congrArg (GradedPermutation.permSign h.holes • ·) ?_); refine (gradedValue_eq A s).trans ((i.substitution u ?_ ?_ ?_).symm.trans (gradedValue_eq A t).symm)
 · rw [transportScript_inputs, List.length_map, Evaluation.contract_length]; exact z
 · rw [transportScript_inputs, List.length_map]; exact (h.holes.length_eq.ge.trans y)
 rw [v, Decomposition.restricted_length]; exact x

def PreservesThrough (n : ℕ) :=
  ∀ {m : ℕ} {l : Fin m→ FramedLink} {K : FramedLink} (D : BallDiagram l K) (j : Fin m→ Bidegree),
    m ≤ n→ A.enclose D j = H.enclose D j

lemma preservesThrough_iff (n) :
    PreservesThrough A n ↔ InductionStep.Agreement.AgreesThrough (labelEvaluation H)
      (ChangeEvaluation.evaluation A) n := by
 refine ⟨fun h K F k => ?_, fun v {m l K} D j h => MultilinearMap.ext fun x => ?_⟩
 · exact DFunLike.congr_fun (h F.toIndexed.ball F.toIndexed.deg k).symm F.toIndexed.labels
 let g : DiskReading.IndexedFilling H K := ⟨m, l, j, D, x⟩; apply (show Injective (includeLabel H K (outputDegree j (H.qShift D))) from DFinsupp.single_injective)
 have u := InductionStep.Agreement.gradedValue_eq v (s := g.list) (show HasAtMost _ n from (by rw [HasAtMost, IndexedFilling.list]; dsimp only; rw [List.length_ofFn]; exact h))
 rw [gradedValue_eq, transportScript, list_toIndexed] at u; exact (evaluation_list (transportDrawing A g)).symm.trans (u.trans (evaluation_list g))

private lemma transport_surjective (s : DiskReading.Filling (ballData A) K) :
    ∃ t : DiskReading.Filling H K, transportScript A t = s := by
 let u : DiskReading.IndexedFilling H K := ⟨s.toIndexed.n, s.toIndexed.link, s.toIndexed.deg, s.toIndexed.ball, s.toIndexed.labels⟩; use u.list; rw [transportScript, list_toIndexed]; exact s.toIndexed_list

open Splitting

lemma splitPairValues_eq (q K) :
    (splitPairValues (labelEvaluation (ballData A)) q K : Set _) = splitPairValues
      (ChangeEvaluation.evaluation A) q K := by
 ext x; constructor
 · rintro ⟨t, w, z, p, m, k, T, d⟩; obtain ⟨t, rfl⟩ := transport_surjective A t
   let i : DiskReading.Slot (ballData A)→ DiskReading.Slot H :=
     fun q => ⟨q.port, q.link, q.deg, q.label⟩
   have g:t.holes=[i w,i z] := by rw [transportScript_inputs] at p; have u:= congrArg (List.map i) p; rw [List.map_map,show i ∘ transportInput A=id from rfl,List.map_id] at u; exact u
   refine ⟨_, i w, i z, g, m, k, ?_, d.trans (gradedValue_eq A t).symm⟩
   unfold AvoidsEquator at *; rw [ChangeEvaluation.transportScript_inputs, (transport_regions A _).2] at T; exact T
 rintro ⟨s, a, b, p, h, k, t, v⟩; refine ⟨transportScript A s, transportInput A a, transportInput A b, ?_, h, k, ?_, v.trans (gradedValue_eq A s)⟩
 · rw [ChangeEvaluation.transportScript_inputs, p]; rfl
 unfold AvoidsEquator; rw [ChangeEvaluation.transportScript_inputs, (transport_regions A _).2]; exact t

lemma splitPairsSpan_iff :
    SplitPairsSpan (labelEvaluation (ballData A)) ↔ SplitPairsSpan
      (ChangeEvaluation.evaluation A) := by
 unfold SplitPairsSpan; simp_rw [splitPairValues_eq]

end ChangeEvaluation

end

end OAI.Geometry.Skein.BallContraction

/-! ## Comparison test at 3-place via *only* binary enclosures -/

namespace OAI.Geometry.Skein.BallContraction

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

variable {H : BallOperations} {e : Evaluation H}

def BinaryCoherence (e : Evaluation H) : Prop :=
  ∀ (K : FramedLink) (F : DiskReading.Filling H K), F.holes.length = 3 → ∀ {B C V T l r l' r'},
    ∀ i : Within B V l r F, ∀ k : Within C T l' r' F, l.length = 2→l'.length = 2→ e.signedValue i =
    e.signedValue k

namespace BinaryCoherence
open Induction InductionStep InductionStep.Agreement Evaluation Contraction

lemma of_threeInputLaws {f : Evaluation H} (p : BallContraction.EvaluationLaws f 3)
    (k : AgreesThrough e f 2) :
    BinaryCoherence e := by
 intro K F i V B C T l r l' r' t h e g
 have v := t.holes.length_eq; have z := h.holes.length_eq; rw [i, List.length_append] at v z
 rw [← Agreement.signedValue_eq k t e.le (by omega), ← Agreement.signedValue_eq k h g.le (by omega),
     ← p.binaryContraction t e.le (show HasAtMost _ 3 from i.le) (by omega),
     ← p.binaryContraction h g.le (show HasAtMost _ 3 from i.le) (by omega)]

private lemma exists_common_value (v : BinaryCoherence e) (p : EulerShift.HasEulerShift H) {K}
    (F : DiskReading.Filling H K) (h : F.holes.length = 3) :
    ∃ y : H.Label K F.degree,
   ∀ (B : AmbientBall) {l r T}, ∀ i : Within B T l r F, l.length = 2→ includeLabel H _ _ y =
     e.signedValue i := by
 obtain ⟨x, y, r, i⟩ := Confluence.two_or_more (l := F.holes) (by omega); obtain ⟨B, T, j⟩ := EnclosingBall.exists_enclosure (l := [x, y]) (r := r) F (List.Perm.of_eq i) (by simp)
 obtain ⟨x, hx⟩ := Confluence.exists_homogeneous_value (e := e) p j; exact ⟨x, fun B {_ _ _} i m => hx.symm.trans (v K F h j i rfl m)⟩

open Classical in
theorem exists_extension (p : EulerShift.HasEulerShift H) (h : ReparamIdentity H)
    (d : BallContraction.EvaluationLaws e 2) (v : BinaryCoherence e) :
    ∃ f : Evaluation H, AgreesThrough e f 2 ∧ AllLaws f := by
 let g : Evaluation H :=
   ⟨fun s => if q : s.holes.length = 3 then (exists_common_value v p s q).choose else e.value s⟩
 have a : AgreesThrough e g 2 := by
   intro K F h; unfold g; dsimp only; rw [dite_eq_right (Nat.ne_of_lt (show F.holes.length < 3 from Nat.lt_succ_of_le h))]
 have e' : ReducesPairs e g 2 := by
    intro K F q V B l r i j; unfold gradedValue g; dsimp only; rw [dite_eq_left q]; exact (exists_common_value v p F q).choose_spec _ i j
 obtain ⟨f, m, c⟩ := Induction.exists_extension p h (Laws.laws p h a d le_rfl e'); exact ⟨f, fun _ F v => (a _ F v).trans (m _ F (le_trans v (by decide : 2 ≤ 3))), c⟩

end BinaryCoherence

end

end OAI.Geometry.Skein.BallContraction

namespace OAI.Geometry.Skein.BallContraction.BinaryData

open scoped ContDiff _root_.Topology _root_.Manifold Function DirectSum
open Function Set Filter Manifold.PartialDiffeomorph
open Skein DiskReading SeparatingCut BallSplitting
open DiskLabels
open DiskLabels.Puncture DiskLabels.Substitution DiskLabels.Restriction DiskReading.Filling
noncomputable section

open Evaluation Induction InductionStep.Agreement Khovanov Khovanov.DiagramChoice
open Splitting ChangeEvaluation

section helper
variable {H : Skein.BallOperations}

lemma unit_of_agreement {f e : Evaluation H} (p : AgreesThrough f e 2) (j : UnitLaw f) :
    UnitLaw e :=
  fun t s k x u i a => (InductionStep.Agreement.gradedValue_eq p
      (show HasAtMost s 2 from (by rw [HasAtMost, i]; simp))).trans (j t s k x u i a)

lemma unit_of_laws (A : ChangeEvaluation.Operations H) (i : DiskReading.EvaluationLaws
      (ballData A)) :
    UnitLaw (ChangeEvaluation.evaluation A) :=
  fun t s k x u p h => (ChangeEvaluation.gradedValue_eq A s).trans
    (i.id t (ChangeEvaluation.transportScript A s) k x u
      (by rw [ChangeEvaluation.transportScript_inputs, p]; rfl) h)

lemma extension_criterion (v : EulerShift.HasEulerShift H) (h : ReparamIdentity H) :
    (∃ A : ChangeEvaluation.Operations H, PreservesThrough A 2 ∧ DiskReading.EvaluationLaws
        (ballData A) ∧ SplitFillingsSpan (ballData A)) ↔ (BallContraction.EvaluationLaws
        (labelEvaluation H) 2 ∧ UnitLaw (labelEvaluation H) ∧ BinaryCoherence (labelEvaluation H) ∧
        SplitPairsSpan (labelEvaluation H)) := by
 constructor
 · rintro ⟨A, i, b, w⟩; have t := ChangeEvaluation.evaluationLaws A 3 (restrictLaws b 3); have m := (preservesThrough_iff A 2).1 i
   exact ⟨laws_of_agreement (t.mono (by decide : 2 ≤ 3)) (fun K F i => (m K F i).symm),
       unit_of_agreement (fun K F i => (m K F i).symm) (unit_of_laws A b),
       BinaryCoherence.of_threeInputLaws t m, (splitPairsSpan_congr m).2
       ((splitPairsSpan_iff A).1 ((Splitting.splitting_iff_splitPairsSpan b v h).1 w))⟩
 rintro ⟨i, u, t, d⟩; obtain ⟨f, m, c⟩ := BinaryCoherence.exists_extension v h i t; let A : ChangeEvaluation.Operations H := ⟨Extension.Operations.enclose c⟩
 have k : PreservesThrough A 2 := fun D j h => Extension.Operations.enclose_agrees c D j m h
 have σ : DiskReading.EvaluationLaws (ballData A) :=
   Extension.Operations.laws c v h (unit_of_agreement m u)
 exact ⟨A, k, σ, (Splitting.splitting_iff_splitPairsSpan σ v h).2 ((splitPairsSpan_iff A).2
       ((splitPairsSpan_congr ((preservesThrough_iff A 2).1 k)).1 d))⟩

end helper

variable (F : DiagramChoice)

/-- Missing input on these label spaces. -/
structure Operations (F : DiagramChoice) where
 enclose {m} {l : Fin m→ FramedLink} {K} (D : BallDiagram l K) (j : Fin m→ Bidegree) : m ≤ 2 → MultilinearMap ℂ (fun i => F.labelGroup (l i) (j i)) (F.labelGroup K (ordinaryGrade D j))
 reparam {L R : FramedLink} (r : LinkEquiv L R) (j : Bidegree) : F.labelGroup L j→ₗ[ℂ] F.labelGroup R j
 reparam_id K j : reparam (LinkEquiv.refl K) j = LinearMap.id

namespace Operations
variable {F} (T : BinaryData.Operations F)

def extendByZero : DiagramChoice.BallOperations F where
 enclose {n _ _} D j := if p : n ≤ 2 then T.enclose D j p else 0
 reparam := T.reparam
 reparam_refl := T.reparam_id

abbrev Admissible (T : BinaryData.Operations F) :=
  BallContraction.EvaluationLaws (labelEvaluation (F.labels T.extendByZero)) 2 ∧
    UnitLaw (labelEvaluation (F.labels T.extendByZero)) ∧ BinaryCoherence
    (labelEvaluation (F.labels T.extendByZero)) ∧ SplitPairsSpan
    (labelEvaluation (F.labels T.extendByZero))

variable {A S : DiagramChoice.BallOperations F}

def Extends (A : DiagramChoice.BallOperations F) :=
  (∀ {L R : FramedLink} (r : LinkEquiv L R) j, A.reparam r j = T.reparam r j) ∧
    ∀ {m : ℕ} {l : Fin m→ FramedLink} {K} (D : BallDiagram l K) (j : Fin m→ Bidegree) (i : m ≤ 2),
      A.enclose D j = T.enclose D j i

private def install (V : ChangeEvaluation.Operations (F.labels S)) :
    DiagramChoice.BallOperations F where
 reparam := S.reparam
 enclose := V.enclose
 reparam_refl := S.reparam_refl

private def restrictOperations {F : DiagramChoice} (A S : DiagramChoice.BallOperations F) :
    ChangeEvaluation.Operations (F.labels S) := ⟨A.enclose⟩

private lemma labels_eq {F : DiagramChoice} (A S : DiagramChoice.BallOperations F)
    (p : ∀ {L M : FramedLink} (r : LinkEquiv L M) j, A.reparam r j = S.reparam r j) :
    ballData (restrictOperations A S) = F.labels A := by
 have e : @BallOperations.reparam (ballData (restrictOperations A S))=@BallOperations.reparam (F.labels A) := by funext a b r j; exact (p r j).symm

 rcases A with ⟨A, a, d⟩; rcases S with ⟨V, q, s⟩; change @q=@a at e; subst q; rfl

theorem exists_extension_iff :
    (∃ A : DiagramChoice.BallOperations F, T.Extends A ∧ DiskReading.EvaluationLaws (F.labels A) ∧
        SplitFillingsSpan (F.labels A)) ↔ T.Admissible := by
 rw [Admissible, ←extension_criterion (F.euler T.extendByZero) (show ReparamIdentity _ from F.preservesIdentity T.extendByZero)]; constructor
 · rintro ⟨A, i, s, h⟩; have t := labels_eq A T.extendByZero i.1
   exact ⟨restrictOperations A T.extendByZero, fun D j h => (i.2 D j h).trans (dite_eq_left h).symm,
       t.symm ▸ s, t.symm ▸ h⟩
 rintro ⟨A, k, s, h⟩; exact ⟨install A, ⟨fun r j => rfl, fun D j i => (k D j i).trans (dite_eq_left i)⟩, s, h⟩

end Operations

end

end OAI.Geometry.Skein.BallContraction.BinaryData
