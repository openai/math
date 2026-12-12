import OAI.Geometry.Skein.SignedMovie.ArcDiagram

/-!
Signed counts persist under continuation of isolated transverse crossings. For a real-valued path,
the signed count of integer crossings is the difference of the endpoint floors.
-/

/-!
## Geometric meaning of the mixed degree

On a neat `FramedCurve` the height used in computing writhe really is minus the signed count
of mixed crossings.
-/

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open OAI.Geometry.Skein.Projection
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Lee.Diagram
open scoped _root_.Topology Classical

open Set Filter

open Lee.BasedTangle

def boolSign (x : Bool) : ℤ := if x then 1 else -1

local instance : DecidableEq PointPair := fun _ _=>Classical.propDecidable _
variable {L : FramedCurve} {D : CrossingDiagram} {E : D.Realization} {l c r : ℝ}
  {A B : OrientedBoundary} {f : Space→Bool}

def coloredCrossingWeight (E : D.Realization) (f : Space→Bool) (j : PointPair) : ℤ :=
   if f (E.toCurve j.1) = f (E.toCurve j.2) then 0 else boolSign (D.crossingSign j)

private lemma shade_iff_eq {x y : Bool} :
    (!checkerboardColor x y) = false ↔ x=y := by cases x <;> cases y <;> decide

private lemma coloredCrossingWeight_at_crossing {n} {i : Position n} {e} {x y} {v w j}
   {u : SingularFiber E.curve l c r ⟨_, x⟩ ⟨_, y⟩} (h : CrossingLimits i e u.left u.right)
   (price : E.CrossingBranches l c r i e x u.left v w j)
   (t : ContinuousOn f E.curve.support)
   {r' : y = x ∘ Permutation.swap i} {k}
   (tag : LeftColors (singletonWord (Step.cross i e x y r')) k = fiberColors E.curve l _ f) :
   mixedSum _ k.val = coloredCrossingWeight E f j := by
  have on : ContinuousOn f u.left.support :=
     t.mono ((u.left.support_eq_band h.fiber_eq_range) ▸ (inter_subset_left (t := _) : E.curve.band l c ⊆ E.curve.support))
  have lab (m : Fin (n+2)) :
      f (u.left.param m c) = !checkerboardColor (x m) ((sourceDirections k.val) m) :=
    (u.left.end_value on m).trans (congrFun tag.symm m)

  let s := Step.cross i e x y r'
  have first : mixedSum _ k.val=s.mixed (sourceDirections (firstState k.val)) := by
    simp only [singletonWord, mixedSum, Word.localStates, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero];rfl
  rw [first,coloredCrossingWeight,boolSign,price.sign_eq,←show sourceDirections k.val=sourceDirections (firstState k.val) from
      congrArg (colour _) (colors_comp k.val).1]
  have rule (z m) (eq : E.toCurve z = u.left.param m c) :
     f (E.toCurve z) = false ↔ sourceDirections k.val m = x m := by
    rw [eq, lab, shade_iff_eq, eq_comm]
  have same : (f (E.toCurve j.1) = f (E.toCurve j.2)) ↔
      (sourceDirections k.val i.top = x i.top ↔ sourceDirections k.val i.bot = x i.bot) := by
    rw [←rule _ _ price.top, ←rule _ _ price.bot, price.pair_eq]
    split <;> simp only <;> cases f (E.toCurve v) <;> cases f (E.toCurve w)
    all_goals decide
  simp only [same, s, Step.mixed]

lemma degree_eq_crossingSum {x : Word A B} {s}
   (o : CrossingDiagram.Realization.CompatibleFraming D E L)
   (p : ∀c, GenericFiberAt (fun _ : ℝ => L) 0 c)
   (k : ReadsStates E.curve f l r x s)
   (t : ContinuousOn f E.curve.support) :
   (s.map mixedContribution).sum = ∑ j ∈ (E.strip l r).crossings, coloredCrossingWeight E f j := by
  induction k with
  | @box _ _ l r _ a i v _ =>
    cases a with
    | regularStrip w=>
      have u : (E.strip l r).crossings=∅ := by
        refine Finset.eq_empty_iff_forall_notMem.mpr fun j m => ?_
        obtain ⟨r, d⟩ := E.mem_strip_crossings.mp m
        exact E.regular_ne_crossing ⟨_, _, w.sorted_on_Icc d⟩ r rfl
      rw[u, Finset.sum_empty];rfl
    | @box _ d c z h =>
      cases z

      · rw[CrossingDiagram.Realization.fold_sign c.left c.right h (fun _ => c.unique_singular) o
            (p d)]
        simp [singletonWord, Word.localStates];rfl
      · rw[CrossingDiagram.Realization.fold_sign c.right c.left h (fun _ => c.unique_singular) o
            (p d)]
        simp [singletonWord, Word.localStates];rfl
      obtain ⟨v', w', j, g⟩ := CrossingDiagram.Realization.crossing_branches c h o (p d)
      rw[g.crossings_eq, Finset.sum_singleton]
      exact coloredCrossingWeight_at_crossing h g t v
  | chain m k h j =>
    obtain ⟨r, u, _⟩ := E.above ⟨_, k.ends.2.1⟩ m.ends.1.le k.ends.1.le
    rw [List.map_append, List.sum_append, h, j, u, Finset.sum_union r]

lemma finite_crossings (l : L.regular) (n : L.generic) : (CrossingPairs L.support).Finite :=
    GenericFiberAt.finite (σ := fun _ : ℝ => L) (ArcDiagram.generic_constant_family l n) l.1

lemma coloredDegree_eq_neg_sum (l : L.regular) (n : L.generic) (g : ContinuousOn f L.support) :
    coloredDegree L f = - (∑ j ∈ (finite_crossings l n).toFinset,
      if f j.1=f j.2 then 0 else boolSign (crossingSign L j)) := by
  have u := coloredDegree_spec l g _ (genericizingIsotopy_id n)
  simp only [FramedCurve.id_eq, Function.comp_id] at u
  obtain ⟨x, y, i, w, k, r, h⟩ := u
  obtain ⟨D, d⟩ :=
    exists_curvePresentation (σ := fun _ : ℝ => L) (ArcDiagram.generic_constant_family l n) l.1
  have m :=
    degree_eq_crossingSum (generic_identityRealization (σ := fun _ : ℝ => L) d
        (ArcDiagram.generic_constant_family l n)).2
     (ArcDiagram.generic_constant_family l n) r.1 g
  let E := identityRealization _ d
  have a : ContainsDiagram E x y := fun _ t => Ioo_subset_Icc_self (i _ t)
  have e : D.crossings = (finite_crossings l n).toFinset := Finset.coe_inj.mp (d.2.1.trans
    (finite_crossings l n).coe_toFinset.symm)
  rw [a.crossings_eq, e] at m
  have p := (mixedSum_congruence w k).2
  rw [←h]
  rw [mixedSum, m] at p
  change _ = - homDegree w k at p
  unfold coloredCrossingWeight at p
  rw [d.2.2.1] at p
  exact (congrArg Neg.neg p).trans (neg_neg _) |>.symm

end

end OAI.Geometry.Skein.SignedMovie.Framing

/-! ## Geometric mixed crossings -/

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open OAI.Geometry.Skein.Projection
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Lee.Diagram
open scoped _root_.Topology Classical

open Set Filter

universe u v
variable {α : Type u} {β : Type v}

/-- Total on finite sets. -/
def finiteSum (s : Set α) (f : α→ℤ) :=
  if h : s.Finite then ∑ x ∈ h.toFinset, f x else (0 : ℤ)

namespace finiteSum
variable {s t : Set α} {f g : α→ℤ} {h : β→ℤ}

lemma eq_sum (u : s.Finite) (f : α→ℤ) :
    finiteSum s f = ∑x ∈ u.toFinset, f x := dite_eq_left u

lemma union (u : s.Finite) (v : t.Finite) (i : Disjoint s t) :
    finiteSum (s∪t) f = finiteSum s f+finiteSum t f := by
  have w : Disjoint u.toFinset v.toFinset := by
    rw [←Finset.disjoint_coe, u.coe_toFinset, v.coe_toFinset]; exact i
  rw [eq_sum u, eq_sum v, eq_sum (u.union v), Set.Finite.toFinset_union u v,
    Finset.sum_union w]

lemma neg (u : s.Finite) :
   finiteSum s (fun x => -f x) = -finiteSum s f := by
  rw [eq_sum u, eq_sum u, Finset.sum_neg_distrib]

lemma reindex {r : Set β} {i : α→β} (u : s.Finite) (p : BijOn i s r)
   (v : EqOn f (h ∘ i) s) :
   finiteSum s f = finiteSum r h := by

  have z := (u.image _).subset p.surjOn
  rw[eq_sum u, eq_sum z]
  refine Finset.sum_nbij i (fun _ e => ?_) ?_ ?_ (fun _ m => v (u.mem_toFinset.mp m))
  · exact z.mem_toFinset.mpr (p.mapsTo (u.mem_toFinset.mp e))
  · rw [u.coe_toFinset] ; exact p.injOn
  rw [u.coe_toFinset, z.coe_toFinset]; exact p.surjOn

lemma of_zero_off (u : t.Finite) (j : s ⊆ t) (e : ∀ x ∈ t, x ∉ s→f x = 0) :
    finiteSum t f = finiteSum s f := by
  have v := u.subset j
  rw [eq_sum v, eq_sum u]
  refine (Finset.sum_subset ?_ ?_).symm
  · exact fun _ h => u.mem_toFinset.mpr (j (v.mem_toFinset.mp h))
  exact fun x z d => e _ (u.mem_toFinset.mp z) (mt v.mem_toFinset.mpr d)

end finiteSum

abbrev xy : Space→L[ℝ]TransversePlane :=
  (ContinuousLinearMap.fst ..).prod
    ((ContinuousLinearMap.fst ..).comp (.snd ..))

def det (x y : TransversePlane) := x.1*y.2-y.1*x.2

/-- Sign determines whether a mixed crossing is positive. -/
def crossingDet (x y : Space) (t u : Space) :=
    (x.2.2-y.2.2)*Framing.det (xy t) (xy u)

variable (L M : FramedCurve)

def mixedCrossings : Set PointPair := {p|p.1∈L.support ∧ p.2∈M.support ∧ xy p.1=xy p.2}

def mixedDet (x : PointPair) :=
  crossingDet x.1 x.2 (tangent (L.conormal x.1)) (tangent (M.conormal x.2))

def signOfPositive (t : ℝ) := boolSign (decide (0 < t))

def mixedSign := signOfPositive ∘ mixedDet L M

def signedCrossingSum := finiteSum (mixedCrossings L M) (mixedSign L M)

def Transverse := ∀x ∈ mixedCrossings L M, mixedDet L M x ≠ 0

lemma disjoint_of_transverse (h : Framing.Transverse L M) : Disjoint L.support M.support :=
  disjoint_left.mpr fun x u v => h (x, x) ⟨u, v, rfl⟩ (by simp [mixedDet, crossingDet])

lemma crossingSign_eq_mixedSign {x y : Space} (m : x ∈ L.support) (t : y ∈ M.support)
    (r : DisjointRegularLinks L M) (d : x.2.2 < y.2.2) :
    boolSign (crossingSign (curveUnion L M) (x, y)) = mixedSign L M (x, y) := by
  unfold crossingSign at *
  change boolSign (crossingOrientation (L.conormal _ + M.conormal _) (L.conormal _ +
        M.conormal _)) = boolSign (decide (0 < mixedDet L M _))
  congr 1
  rw[r.right_zeroOffSupport x (disjoint_left.mp r.disjoint m), add_zero,
      r.left_zeroOffSupport y (disjoint_right.mp r.disjoint t), zero_add]
  unfold crossingOrientation mixedDet crossingDet
  rw [decide_eq_decide, mul_pos_iff, or_iff_right (a := _ ∧ _)
      (fun t => (sub_neg.mpr d).not_gt t.1), and_iff_right (sub_neg.mpr d), Framing.det, sub_neg]
  rfl

lemma mixedDet_swap (x : PointPair) : mixedDet L M x = mixedDet M L x.swap := by
  simp only [mixedDet, crossingDet, Prod.fst_swap, Prod.snd_swap, Framing.det];ring

def orderByHeight (x : PointPair) := if x.1.2.2 < x.2.2.2 then x else x.swap

variable {L M}

def bicoloredCrossings (L M : FramedCurve) : Set PointPair :=
  CrossingPairs (curveUnion L M).support ∩
    {j|indicatorColor M.support j.1≠indicatorColor M.support j.2}

lemma linkUnion_comm : curveUnion M L = curveUnion L M := by
  unfold curveUnion; rw [add_comm, Set.union_comm]

lemma bijOn_orderByHeight (r : DisjointRegularLinks L M) :
    BijOn orderByHeight (mixedCrossings L M) (bicoloredCrossings L M) := by
  have a {x y : Space} : x ∈ L.support→y ∈ M.support→xy x = xy y→x.2.2 ≠ y.2.2 :=
    fun u v t d => r.disjoint.le_bot
       (show x ∈ L.support∩M.support from ⟨u, (show x = y from
          Prod.ext (show x.1 = y.1 from congrArg (fun z : TransversePlane => z.1) t)
            (Prod.ext (congrArg Prod.snd t) d)) ▸ v⟩)

  have c {x y : Space} :
      indicatorColor M.support x = true → indicatorColor M.support y = false→ x ∈ M.support ∧ y ∉
        M.support :=
     fun h j => ⟨of_decide_eq_true h, of_decide_eq_false j⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨u, v, t⟩
    have h : indicatorColor M.support x ≠ indicatorColor M.support y := by
      simp [indicatorColor, v, disjoint_left.mp r.disjoint u]
    rcases lt_or_gt_of_ne (a u v t) with k|k
    · rw [orderByHeight, ite_eq_left k]
      exact ⟨⟨Or.inl u, Or.inr v, congrArg (fun p : TransversePlane => p.1) t, congrArg Prod.snd t,
            k⟩, h⟩
    rw [orderByHeight, ite_eq_right k.not_gt]
    exact ⟨⟨Or.inr v, Or.inl u, congrArg (fun p : TransversePlane => p.1) t.symm,
      congrArg (fun p : TransversePlane => p.2) t.symm, k⟩, h.symm⟩
  · rintro p h q u eq
    unfold orderByHeight at eq;split_ifs at eq
    · exact eq
    · exact (disjoint_left.mp r.disjoint h.1 (congrArg Prod.fst eq ▸ u.2.1)).elim
    · exact (disjoint_left.mp r.disjoint u.1 (congrArg Prod.fst eq ▸ h.2.1)).elim
    simpa using eq

  rintro ⟨x, y⟩ ⟨⟨i, j, h, l, b⟩, u⟩
  change indicatorColor M.support x ≠ indicatorColor M.support y at u
  have t : xy x = xy y := Prod.ext h l
  by_cases v : indicatorColor M.support y = true
  · obtain ⟨p, q⟩ := c v (Bool.eq_false_iff.mpr (mt (fun h => h.trans v.symm) u))
    exact ⟨(x, y), ⟨Or.resolve_right i q, p, t⟩, ite_eq_left b⟩
  obtain ⟨p, q⟩ :=
    c (Bool.eq_true_of_not_eq_false (fun h => u (h.trans (Bool.eq_false_iff.mpr v).symm)))
      (Bool.eq_false_iff.mpr v)
  exact ⟨(y, x), ⟨Or.resolve_right j q, p, t.symm⟩, ite_eq_right b.not_gt⟩

lemma linkingDegree_of_regularDiagram (r : DisjointRegularLinks L M)
    (n : (curveUnion L M).generic) :
    (mixedCrossings L M).Finite ∧ linkingDegree L M = -signedCrossingSum L M := by
  let h := finite_crossings r.reg n
  have c : (bicoloredCrossings L M).Finite := h.inter_of_left _
  have d := bijOn_orderByHeight r
  have u := (c.subset d.mapsTo.image_subset).of_finite_image d.injOn

  let g (j : PointPair) :=
    if indicatorColor M.support j.1 = indicatorColor M.support j.2 then (0 : ℤ)
       else boolSign (crossingSign (curveUnion L M) j)
  have e : finiteSum (CrossingPairs (curveUnion L M).support) g = signedCrossingSum L M := by
    trans finiteSum (bicoloredCrossings L M) g
    · exact finiteSum.of_zero_off h inter_subset_left (fun j p q =>
         ite_eq_left (not_not.mp fun n => q ⟨p, n⟩))
    refine (finiteSum.reindex u d ?_).symm
    rintro p ⟨i, j, t⟩
    have hi := d.mapsTo (x := p) (by exact ⟨i, j, t⟩)
    rw [Function.comp_apply]
    unfold g
    rw [ite_eq_right hi.2]
    unfold orderByHeight at *
    split at hi
    · rename_i y
      rw [ite_eq_left y];exact (crossingSign_eq_mixedSign _ _ i j r y).symm

    rename_i y
    rw [ite_eq_right y, linkUnion_comm]
    rw [mixedSign, Function.comp_apply, mixedDet_swap]
    exact (crossingSign_eq_mixedSign _ _ j i ⟨r.right_zeroOffSupport, r.left_zeroOffSupport,
          r.right_regular, r.left_regular, r.disjoint.symm⟩ hi.1.2.2.2.2).symm
  rw [linkingDegree, coloredDegree_eq_neg_sum r.reg n r.cont, ←e, finiteSum.eq_sum h]
  exact ⟨u, rfl⟩

end

end OAI.Geometry.Skein.SignedMovie.Framing

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open OAI.Geometry.Skein.Projection
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Lee.Diagram
open scoped _root_.Topology Classical

open Set Filter

variable {T X : Type} [TopologicalSpace T] [TopologicalSpace X]
   {Z : T→Set X} {t : T} {x y : X}

structure PersistentRoot (Z : T→Set X) (t : T) (x : X) : Prop where
  exists_continuation : ∃ j : T→X, j t = x ∧ ContinuousAt j t ∧ (∀ᶠs in 𝓝 t, j s ∈ Z s) ∧
     ∀ᶠp : T×X in 𝓝 (t, x), p.2 ∈ Z p.1 → p.2 = j p.1

namespace PersistentRoot
variable (e : PersistentRoot Z t x)
include e
lemma isolated :
    ∀ᶠy in 𝓝 x, y ∈ Z t→y = x := by
  obtain ⟨j, r, _, _, h⟩ := e.exists_continuation
  exact ((continuousAt_const.prodMk continuousAt_id).eventually h).mono
    fun _ m v => (m v).trans r

def continuation := e.exists_continuation.choose

lemma continuation_self : e.continuation t = x := e.exists_continuation.choose_spec.1

lemma continuousAt_continuation : ContinuousAt e.continuation t :=
  e.exists_continuation.choose_spec.2.1

lemma eventually_mem : ∀ᶠs in 𝓝 t, e.continuation s ∈ Z s := e.exists_continuation.choose_spec.2.2.1

lemma eventually_unique : ∀ᶠp : T×X in 𝓝 (t, x), p.2 ∈ Z p.1 → p.2 = e.continuation p.1 :=
   e.exists_continuation.choose_spec.2.2.2

end PersistentRoot

variable [T2Space X]
/-- Conservation of finite zeros with continuity relative to the vanishing locus. -/
theorem eventually_signedSum_eq {f : T→X→ℝ}
    (h : UpperCompactAt Z t)
    (p : ∀x ∈ Z t, PersistentRoot Z t x)
    (v : ∀x ∈ Z t, f t x ≠ 0)
    (c:∀x∈Z t, ContinuousWithinAt (Function.uncurry f) {s|s.2∈ Z s.1} (t,x)) :
    ∀ᶠs in 𝓝 t, (Z s).Finite ∧ (∀x ∈ Z s, f s x ≠ 0) ∧
     finiteSum (Z s) (signOfPositive ∘ f s) = finiteSum (Z t) (signOfPositive ∘ f t) := by
  have z := isolates_finite h.compact fun x q => (p x q).isolated
  have : Finite (Z t) := z
  let g (s : T) (x : Z t) := (p x x.2).continuation s
  have reach : ∀ᶠs in 𝓝 t, ∀x ∈ Z s, x ∈ Set.range (g s) :=
    UpperCompactAt.through h fun x q => (p x q).eventually_unique.mono
      fun _ i j => ⟨⟨_, q⟩, (i j).symm⟩
  have inj : ∀ᶠs in 𝓝 t, ∀ x y : Z t, g s x = g s y→x = y := by
    refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
    by_cases r : x = y
    · exact .of_forall fun _ _ => r
    have m := ((p x x.2).continuousAt_continuation.prodMk (p y y.2).continuousAt_continuation)
    have n : g t x ≠ g t y := by
      simp only [g, PersistentRoot.continuation_self]
      exact Subtype.val_injective.ne r
    exact (m.eventually (isClosed_diagonal.isOpen_compl.eventually_mem n)).mono
       fun _ d i => (d i).elim

  have tags : ∀ᶠs in 𝓝 t, ∀x : Z t, g s x ∈ Z s ∧
     f s (g s x) ≠ 0 ∧ signOfPositive (f s (g s x)) = signOfPositive (f t x) := by
    refine eventually_all.mpr fun x => (p x x.2).eventually_mem.and ?_
    have m := ((continuousAt_id).prodMk (p x x.2).continuousAt_continuation)
    have n := (p x x.2).eventually_mem
    have a : Tendsto (fun s => f s (g s x)) (𝓝 t) (𝓝 (f t x)) :=
      (c x x.2).tendsto.comp ((tendsto_nhdsWithin_iff (f := fun s => (s, g s x))).mpr
        ⟨by simpa only [id_eq,PersistentRoot.continuation_self] using m.tendsto,n⟩)
    rcases lt_or_gt_of_ne (v x x.2) with u|u
    · exact (a.eventually (gt_mem_nhds u)).mono fun _ t =>
         ⟨t.ne, congrArg boolSign ((decide_eq_false t.not_gt).trans
             (decide_eq_false u.not_gt).symm)⟩

    exact (a.eventually (lt_mem_nhds u)).mono fun _ t =>
         ⟨t.ne', congrArg boolSign ((decide_eq_true t).trans
             (decide_eq_true u).symm)⟩
  filter_upwards [tags, reach, inj] with s h r i
  let a (x : X) := if h : x ∈ Z t then g s ⟨x, h⟩ else x
  have m : BijOn a (Z t) (Z s) :=
    ⟨fun x p=> by simpa [a,p] using (h ⟨x,p⟩).1,
     fun x p y q e => congrArg Subtype.val
       (i ⟨x, p⟩ ⟨y, q⟩ (by simpa [a, p, q] using e)),
     fun y z=>let ⟨x,e⟩:=r _ z; ⟨x,x.2,by simpa [a,x.2]⟩⟩
  refine ⟨(z.image _).subset m.surjOn, ?_, (finiteSum.reindex z m ?_).symm⟩
  · intro y v; obtain ⟨x, rfl⟩ := r _ v; exact (h x).2.1
  intro x u
  simpa only [Function.comp_apply, a, dite_eq_left u] using (h ⟨x, u⟩).2.2.symm

end

end OAI.Geometry.Skein.SignedMovie.Framing

/-! ## Real-variable argument lifts -/

namespace OAI.Geometry.Skein.SignedMovie.Framing

noncomputable section
open OAI.Geometry.Skein.Projection
open _root_.OAI.Geometry.Skein.SignedMovie.Projection Lee.Diagram
open scoped _root_.Topology Classical ContDiff

open Set Filter
open scoped _root_.Manifold

variable {a b : ℝ} {f : ℝ→ℝ}

def IsInteger (x : ℝ) := ∃i : ℤ, (i : ℝ) = x

def integerCrossings (f:ℝ→ℝ) (a b:ℝ) := {x∈Ioo a b|IsInteger (f x)}

lemma eventually_floor_eq {x : ℝ} (h:¬IsInteger x) :
    ∀ᶠy in 𝓝 x, ¬IsInteger y ∧ ⌊y⌋=⌊x⌋ := by
   have e : (⌊x⌋:ℝ) < x := lt_of_le_of_ne (Int.floor_le _) (fun v => h ⟨_, v⟩)
   filter_upwards [Ioo_mem_nhds e (Int.lt_floor_add_one x)] with y m
   have g := Int.floor_eq_iff.mpr ⟨m.1.le, m.2⟩
   refine ⟨?_, g⟩
   rintro ⟨i, rfl⟩
   rw [Int.floor_intCast] at g
   exact m.1.ne (congrArg _ g.symm)

lemma isClosed_integers : IsClosed {y|IsInteger y} :=
   isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun _ h => (eventually_floor_eq h).mono fun _
       v => v.1)

structure RegularCrossings (f : ℝ→ℝ) (a b : ℝ) : Prop where
  continuousOn : ContinuousOn f (Icc a b)
  left_noninteger:¬IsInteger (f a)
  right_noninteger:¬IsInteger (f b)
  deriv_ne_zero : ∀x ∈ integerCrossings f a b, deriv f x ≠ 0

def floorJump (f : ℝ→ℝ) (x y : ℝ) : ℤ :=
   if 0 < deriv f x then
      if x ≤ y then 1 else 0
   else
      if x < y then -1 else 0

namespace RegularCrossings
variable (h : RegularCrossings f a b)
include h
lemma inter_preimage_eq_crossings : Icc a b ∩ f ⁻¹' {y|IsInteger y} = integerCrossings f a b := by
   refine ext fun x => ⟨fun t => ⟨⟨t.1.1.lt_of_ne ?_, t.1.2.lt_of_ne ?_⟩, t.2⟩,
       fun v => ⟨Ioo_subset_Icc_self v.1, v.2⟩⟩
   · rintro rfl;exact h.left_noninteger t.2
   · rintro rfl;exact h.right_noninteger t.2

lemma hasDerivAt {x} (v : x ∈ integerCrossings f a b) : HasDerivAt f (deriv f x) x :=
   (show DifferentiableAt ℝ f x from not_not.mp fun t => h.deriv_ne_zero x v
       (deriv_zero_of_not_differentiableAt t)).hasDerivAt

lemma eventually_within_one {x} (v : x ∈ integerCrossings f a b) :
    ∀ᶠy in 𝓝 x, f y ∈ Ioo (f x -1) (f x +1) :=
    (h.hasDerivAt v).continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))

lemma finite : (integerCrossings f a b).Finite := by
   refine isolates_finite
     (h.inter_preimage_eq_crossings ▸ isCompact_Icc.of_isClosed_subset
       (h.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_integers) inter_subset_left)
     (fun x v => ?_)
   have d := (h.hasDerivAt v).eventually_ne (c := f x) (h.deriv_ne_zero x v)
   obtain ⟨i, n⟩ := v.2
   filter_upwards [h.eventually_within_one v, eventually_nhdsWithin_iff.mp d] with y r e k
   obtain ⟨t, w⟩ := k.2
   rw[←w, ←n] at r
   have a : t = i := by
      have a:i-1<t:= by exact_mod_cast r.1
      have b:t < i+1:= by exact_mod_cast r.2
      omega
   by_contra b
   exact e b (w.symm.trans (a ▸ n))

lemma eventually_floor_sub_jump {x} (v : x ∈ integerCrossings f a b) :
    ∀ᶠy in 𝓝 x,⌊f y⌋-floorJump f x y=⌊f x⌋-floorJump f x x := by
   obtain ⟨i, c⟩ := v.2
   have u : ⌊f x⌋=i := c ▸ Int.floor_intCast i
   have left (y) (t : f y ∈ Ioo (f x-1) (f x+1)) (n : f y < f x) : ⌊f y⌋=i-1 := by
     rw[Int.floor_eq_iff]; push_cast;rw[c]
     exact ⟨t.1.le, by linarith⟩
   have right (y) (t : f y ∈ Ioo (f x-1) (f x+1)) (n : f x < f y) : ⌊f y⌋=i := by
     rw[Int.floor_eq_iff, c]; exact ⟨n.le, t.2⟩
   rcases lt_or_gt_of_ne (h.deriv_ne_zero x v) with p|p
   · filter_upwards [h.eventually_within_one v, eventually_nhdsWithin_iff.mp
       ((h.hasDerivAt v).tendsto_slope.eventually (gt_mem_nhds p))] with y t m
     by_cases r : y = x
     · rw[r]
     have a : slope f x y < 0 := m r
     rw[slope_def_field, div_neg_iff] at a
     rcases a with ⟨a,b⟩|⟨a,b⟩
     · simp [floorJump, p.not_gt, u, (sub_neg.mp b).not_gt, right y t (sub_pos.mp a)]
     rw [left y t (sub_neg.mp a), u]
     simp [floorJump, p.not_gt, sub_pos.mp b]
   filter_upwards [h.eventually_within_one v, eventually_nhdsWithin_iff.mp
       ((h.hasDerivAt v).tendsto_slope.eventually (lt_mem_nhds p))] with y t m
   by_cases r : y = x
   · rw[r]
   have a : 0 < slope f x y := m r
   rw[slope_def_field, div_pos_iff] at a
   rcases a with ⟨a,b⟩|⟨a,b⟩
   · simp [floorJump, p, u, (sub_pos.mp b).le, right y t (sub_pos.mp a)]
   simp [floorJump, p, (sub_neg.mp b).not_ge, u, left y t (sub_neg.mp a)]

omit h in
lemma eventually_jump_eq {x y : ℝ} (f : ℝ→ℝ) (d : y ≠ x) :
   ∀ᶠv in 𝓝 x, floorJump f y v = floorJump f y x := by
  rcases lt_or_gt_of_ne d with p|p
  · exact (eventually_gt_nhds p).mono fun _ t => by
      simp [floorJump, t.le, t, p.le, p]
  exact (eventually_lt_nhds p).mono fun _ t => by
      simp [floorJump, t.not_ge, t.not_gt, p.not_ge, p.not_gt]

def correctedFloor (f : ℝ→ℝ) (a b x : ℝ) :=
   ⌊f x⌋ - finiteSum (integerCrossings f a b) (fun y => floorJump f y x)

lemma continuousOn_correctedFloor :
   ContinuousOn (correctedFloor f a b) (Icc a b) := by
  intro x w
  refine continuousWithinAt_const.congr_of_eventuallyEq ?_ (show correctedFloor f a b x =
      correctedFloor f a b x from rfl)
  have e :
      ∀ᶠz in 𝓝[Icc a b] x, ∀y ∈ h.finite.toFinset, y ≠ x→floorJump f y z = floorJump f y x := by
      refine (eventually_all_finite h.finite.toFinset.finite_toSet).mpr fun y _ => ?_
      by_cases y : y = x
      · exact Eventually.of_forall fun _ n => (n y).elim
      exact (eventually_jump_eq f y).filter_mono nhdsWithin_le_nhds |>.mono fun _ t _ => t
  by_cases d : IsInteger (f x)
  · have i:x∈integerCrossings f a b:= h.inter_preimage_eq_crossings ▸ (show _ ∈ Icc a b ∩ f ⁻¹' {y|IsInteger y} from ⟨w,d⟩)
    have j := h.finite.mem_toFinset.mpr i
    filter_upwards [(h.eventually_floor_sub_jump i).filter_mono nhdsWithin_le_nhds, e] with z p q
    rw [correctedFloor, correctedFloor, finiteSum.eq_sum h.finite, finiteSum.eq_sum h.finite,
        ←Finset.add_sum_erase _ (fun y => floorJump f y z) j,
        ←Finset.add_sum_erase _ (fun y => floorJump f y x) j,
        ←sub_sub, p, ←sub_sub]
    congr 1
    exact Finset.sum_congr rfl fun _ r => q _ (Finset.mem_erase.mp r).2 (Finset.mem_erase.mp r).1
  filter_upwards [(h.continuousOn x w).eventually (eventually_floor_eq d), e] with z p q
  rw [correctedFloor, correctedFloor, p.2, finiteSum.eq_sum h.finite, finiteSum.eq_sum h.finite]
  congr 1
  exact Finset.sum_congr rfl fun y r => q _ r
      (fun t => d (t ▸ (h.finite.mem_toFinset.mp r).2))

theorem signedSum_eq_floor_sub (i : a ≤ b) :
    finiteSum (integerCrossings f a b) (signOfPositive ∘ deriv f) =
       ⌊f b⌋-⌊f a⌋ := by
   have k := isPreconnected_Icc.constant h.continuousOn_correctedFloor
      (left_mem_Icc.mpr i) (right_mem_Icc.mpr i)
   have r : finiteSum (integerCrossings f a b) (fun y => floorJump f y a) = 0 := by
     rw[finiteSum.eq_sum h.finite]
     exact Finset.sum_eq_zero fun _ u => by
       have d := (h.finite.mem_toFinset.mp u).1.1
       simp [floorJump, d.not_ge, d.not_gt]
   have t : finiteSum (integerCrossings f a b) (signOfPositive ∘ deriv f) =
       finiteSum (integerCrossings f a b) (fun y => floorJump f y b) := by
     rw[finiteSum.eq_sum h.finite, finiteSum.eq_sum h.finite]
     exact Finset.sum_congr rfl fun y u => by
       have d := (h.finite.mem_toFinset.mp u).1.2
       by_cases p : 0 < deriv f y
       · simp [floorJump, p, d.le, signOfPositive, boolSign]
       simp [floorJump, p, d, signOfPositive, boolSign]
   rw [correctedFloor, correctedFloor, r, ←t] at k;omega

end RegularCrossings

open MeasureTheory Real

def halfTurns (f : ℝ→ℝ) (θ : ℝ) := fun x => (f x-θ)/π

lemma sin_eq_zero_iff_integer {θ x : ℝ} :
   sin (f x-θ) = 0 ↔ IsInteger (halfTurns f θ x) := by
   rw [sin_eq_zero_iff, halfTurns, IsInteger]; simp_rw [eq_div_iff pi_ne_zero]

lemma deriv_halfTurns (θ : ℝ) {x : ℝ} (p : DifferentiableAt ℝ f x) :
    deriv (halfTurns f θ) x = deriv f x / π :=
   (p.hasDerivAt.sub_const θ |>.div_const π).deriv

lemma ae_noninteger (f : ℝ→ℝ) (x) : ∀ᵐ θ : ℝ, ¬IsInteger (halfTurns f θ x) := by
   rw[ae_iff]
   refine measure_mono_null ?_
      ((countable_range (fun i : ℤ => f x-i*π)).measure_zero volume)
   intro θ m
   obtain ⟨i, e⟩ := show IsInteger (halfTurns f θ x) from not_not.mp m
   exact ⟨i, sub_eq_iff_eq_add.mpr
      (by dsimp [halfTurns] at *;rw [eq_div_iff pi_ne_zero] at e;linarith)⟩

lemma ae_notMem_criticalValues (f' : ℝ→ℝ) {S : Set ℝ} (h : ∀x ∈ S, HasDerivAt f' 0 x) :
    ∀ᵐ θ : ℝ, θ ∉ f' '' S := by
   rw [ae_iff]
   refine measure_mono_null (fun _ v => not_not.mp v)
      (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
         (f := f') (s := S) (f' := fun _ => ContinuousLinearMap.toSpanSingleton ℝ 0)
         (fun x v => (h x v).hasFDerivAt.hasFDerivWithinAt) (fun _ _ => ?_))
   rw[show ContinuousLinearMap.toSpanSingleton ℝ (0 : ℝ) = 0 from by ext;simp]
   change LinearMap.det (0 : ℝ→ₗ[ℝ]ℝ) = 0
   simp

theorem ae_regularCrossings (h : ContinuousOn f (Icc a b))
    (d : ∀x ∈ Ioo a b, DifferentiableAt ℝ f x) :
     ∀ᵐ θ : ℝ, RegularCrossings (halfTurns f θ) a b := by
  let S:={x∈Ioo a b|deriv f x=0}
  let g := fun i : ℤ => fun x => f x-i*π
  have r : ∀ᵐ θ : ℝ, ∀i, θ ∉ g i '' S :=
    ae_all_iff.mpr fun i => ae_notMem_criticalValues _ (fun x v => v.2 ▸ (d x v.1).hasDerivAt.sub_const (i*π))
  filter_upwards [ae_noninteger f a, ae_noninteger f b, r] with θ m n w
  refine ⟨(h.sub continuousOn_const).div_const _, m, n, fun x v e => ?_⟩
  rw [deriv_halfTurns θ (d _ v.1), div_eq_zero_iff] at e
  obtain ⟨i, u⟩ := v.2
  dsimp [halfTurns] at u
  rw [eq_div_iff pi_ne_zero] at u
  exact w i ⟨x, ⟨v.1, e.resolve_right pi_ne_zero⟩, by dsimp [g];linarith⟩

end

end OAI.Geometry.Skein.SignedMovie.Framing
