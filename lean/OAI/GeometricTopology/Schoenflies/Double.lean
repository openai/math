module

public import OAI.GeometricTopology.Schoenflies.CollarCollapse

/-! Folding the two sides of a collared double gives a quotient with two exceptional values. -/

namespace OAI

@[expose] public section
namespace GeometricTopology.Schoenflies
open Topology Filter Set Function Metric TopologicalSpace
variable (V E : Type*) [TopologicalSpace V] [NormedAddCommGroup E]
def zeroSection (x : UnitSphere E) : UnitSphere E × Ray := (x, ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩)
structure Collar where
 ray : UnitSphere E × Ray → V
 openEmbedding : IsOpenEmbedding ray
variable {V E}
namespace Collar
variable (e : Collar V E)
noncomputable section
abbrev boundary : Set V := Set.range (e.ray ∘ zeroSection E)
-- truncated body
abbrev strip (r : ℝ) : Set (UnitSphere E × Ray) := {x | x.2.val ≤ r}
variable [ProperSpace E]
theorem isCompact_strip (r : ℝ) : IsCompact (strip (E := E) r) := by
 let A : Set (UnitSphere E) := univ; let B : Set Ray := {x|x.val ≤ r}
 have a : IsCompact A := by
    let := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
    exact isCompact_univ
 have b : IsCompact B := IsEmbedding.subtypeVal.isCompact_iff.mpr (by
     rw [show Subtype.val '' B = Icc (0 : ℝ) r from by
         ext t; constructor; rintro ⟨y, h, rfl⟩; exact ⟨y.prop, h⟩
         intro v; exact ⟨⟨t, v.1⟩, v.2, rfl⟩]; exact isCompact_Icc)
 exact (show A ×ˢ B = strip r by ext x; exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩) ▸ a.prod b
variable {T : Type*} [TopologicalSpace T] (gamma : UnitSphere E × Ray → T) (z : T)
open scoped Classical in
def extend (v : V) := if u : v ∈ range e.ray then gamma u.choose else z
omit [ProperSpace E] [TopologicalSpace T] in
theorem extend_apply (x) : e.extend gamma z (e.ray x) = gamma x := by
 have h := mem_range_self (f := e.ray) x
 rw [extend, dite_eq_left h, e.openEmbedding.injective h.choose_spec]
omit [ProperSpace E] [TopologicalSpace T] in
theorem extend_outside {x} (h : x ∉ range e.ray) : e.extend gamma z x = z := dite_eq_right h
variable [T2Space V]
theorem continuous_extend {r : ℝ} (g : Continuous gamma)
    (h : ∀ x : (UnitSphere E × Ray), r ≤ x.2.val → gamma x = z) :
   Continuous (e.extend gamma z) := by
 apply continuous_iff_continuousAt.mpr; intro v
 by_cases t : v ∈ range e.ray
 · obtain ⟨x, rfl⟩ := t
   unfold ContinuousAt Tendsto
   rw [← e.openEmbedding.map_nhds_eq x, map_map, extend_apply, show e.extend gamma z ∘ e.ray = gamma from funext (fun y => extend_apply e gamma z y)]
   exact g.continuousAt
 apply (continuousAt_const (y := z)).congr_of_eventuallyEq
 filter_upwards [(isCompact_strip (E := E) r|>.image e.openEmbedding.continuous).isClosed.isOpen_compl.mem_nhds (x := v) (fun u => t (image_subset_range _ _ u))] with x hx
 by_cases i : x ∈ range e.ray
 · obtain ⟨y, rfl⟩ := i; exact (extend_apply ..).trans (h _ (le_of_lt (lt_of_not_ge (fun j => hx (mem_image_of_mem _ j)))))
 exact extend_outside _ _ _ i

variable (J : Set V)
/-- If collar starts at rim, any compact away rim stays uniformly far from station zero. -/
theorem exists_depth_disjoint (k : IsCompact J) (dis : ∀ x ∈ e.boundary, x ∉ J) :
 ∃ r > 0, ∀ x : UnitSphere E × Ray, e.ray x ∈ J → r ≤ x.2.val := by
 let := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : E) 1)
 let C : Set Ray := {⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩}
 obtain ⟨U, W,-, w, v, l, P⟩ := generalized_tube_lemma (isCompact_univ (X := UnitSphere E)) (isCompact_singleton (x :=
    (⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ : Ray))) (k.isClosed.isOpen_compl.preimage e.openEmbedding.continuous)
    (by rintro ⟨s, t⟩ ⟨h, e'⟩
        obtain rfl : t = (⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩ : Ray) := e'
        exact dis _ (show e.ray (zeroSection E s)∈e.boundary from mem_range_self _)) -- no [nonempty]? use explicit
 let m : Ray := ⟨0, (show (0 : ℝ) ≤ 0 from le_rfl)⟩
 have c : m ∈ W := l (mem_singleton _)
 obtain ⟨r, g, L⟩ := Metric.mem_nhds_iff.mp (w.mem_nhds c)
 refine ⟨r, g, fun x hx => le_of_not_gt (fun q => ?_)⟩
 apply (@P x ⟨v (mem_univ _), L ?_⟩) hx
 change dist x.2.val (0 : ℝ)<r
 rw [Real.dist_eq, sub_zero, abs_of_nonneg x.2.prop]
 exact q
end
end Collar

variable {Q : Type*} [TopologicalSpace Q]
structure Double (e : Collar V E) (Q : Type*) [TopologicalSpace Q] where
 l : V → Q
 r : V → Q
 closedEmbedding_left : IsClosedEmbedding l
 closedEmbedding_right : IsClosedEmbedding r
 overlap_iff : ∀ x y, l x = r y ↔ x = y ∧ x ∈ e.boundary
 cover : range l ∪ range r = univ

namespace Double
variable {e : Collar V E} (j : Double e Q)

theorem mem_left_or_right (q : Q) : q ∈ range j.l ∪ range j.r := j.cover ▸ mem_univ _
abbrev foldMap (q : Sum V V) : Q := Sum.elim j.l j.r q
theorem surjective_foldMap : Surjective j.foldMap := by
 intro q; rcases j.mem_left_or_right q with ⟨x, rfl⟩|⟨x, rfl⟩; exact ⟨.inl _, rfl⟩; exact ⟨.inr _, rfl⟩
variable [T2Space Q] [CompactSpace V]
def continuousFold : C(Sum V V, Q) :=
    ⟨j.foldMap, j.closedEmbedding_left.continuous.sumElim j.closedEmbedding_right.continuous⟩
theorem isQuotientMap_fold : IsQuotientMap (j.continuousFold : Sum V V → Q) :=
    .of_surjective_continuous j.surjective_foldMap j.continuousFold.continuous

-- chamber east of seam
abbrev leftInterior := j.l '' e.boundaryᶜ
omit [T2Space Q] [CompactSpace V] in
theorem leftInterior_eq_compl : j.leftInterior = (range j.r)ᶜ := by
 ext x; constructor; rintro ⟨x, w, rfl⟩ ⟨y, h⟩; exact w (((j.overlap_iff _ _).mp h.symm).2)
 intro v
 obtain ⟨x, rfl⟩ := (j.mem_left_or_right x).resolve_right v
 refine mem_image_of_mem _ (fun k => v ?_)
 exact ⟨_, ((j.overlap_iff x x).mpr ⟨rfl, k⟩).symm⟩
open RadialCollapse
variable [NormedSpace ℝ E] [ProperSpace E]
variable {u : ℝ} (p : 0<u)
noncomputable section
abbrev pointAtInfinity := @OnePoint.infty E
abbrev origin := OnePoint.some (0 : E)
abbrev collapseLeft : V → OnePoint E := e.extend (outward u) pointAtInfinity
abbrev collapseRight : V → OnePoint E := e.extend (inward u) origin
include p in
omit [T2Space Q] [CompactSpace V] [ProperSpace E] in
lemma collapse_respects_overlap (a b : Sum V V) (h : j.foldMap a = j.foldMap b) :
  Sum.elim (@collapseLeft V E _ _ e _ u) (@collapseRight V E _ _ e _ u) a = Sum.elim (@collapseLeft V E _ _ e _ u) (@collapseRight V E _ _ e _ u) b := by
 cases a with
 | inl a =>
  cases b with
  | inl b => obtain rfl : a = b := j.closedEmbedding_left.injective h; rfl
  | inr b =>
     obtain ⟨m, c, k⟩ := (j.overlap_iff a b).mp h
     subst b; subst a
     exact (e.extend_apply _ _ _).trans ((outward_zero p c).trans ((inward_zero p c).symm.trans (e.extend_apply _ _ _).symm))
 | inr a =>
   cases b with
   | inr b => obtain rfl : a = b := j.closedEmbedding_right.injective h; rfl
   | inl b =>
     obtain ⟨m, c, k⟩ := ((j.overlap_iff b a).mp h.symm)
     subst a; subst b
     exact (e.extend_apply _ _ _).trans ((inward_zero p c).trans ((outward_zero p c).symm.trans (e.extend_apply _ _ _).symm))

include p j in
theorem descend_collapse : ∃ f : C(Q, OnePoint E),
  (∀ v, f (j.l v) =@collapseLeft _ _ _ _ e _ u v) ∧ (∀ v, f (j.r v) =@collapseRight _ _ _ _ e _ u v) := by
 let : T2Space V := j.closedEmbedding_left.toIsEmbedding.t2Space
 let g : C(Sum V V, OnePoint E) := ⟨_, (e.continuous_extend (outward u) pointAtInfinity (continuous_outward p) (constant_tail_outward ·) ).sumElim
    (e.continuous_extend (inward u) origin continuous_inward (constant_tail_inward p))⟩
 have H : FactorsThrough (g : Sum V V → OnePoint E) j.continuousFold := fun _ _ h => j.collapse_respects_overlap p _ _ h
 exact ⟨j.isQuotientMap_fold.lift g H, fun v => DFunLike.congr_fun (j.isQuotientMap_fold.lift_comp g H) (.inl v),
     fun v => DFunLike.congr_fun (j.isQuotientMap_fold.lift_comp g H) (.inr v)⟩

include p j in
/-- Proper map of double with two singular values. Left points away from collar map to North;
the equator is marked. -/
theorem exists_properQuotient [Nonempty (UnitSphere E)] : ∃ c : ProperQuotient Q (OnePoint E)
    ({origin, pointAtInfinity} : Set (OnePoint E)),
   c.fiber pointAtInfinity ⊆ j.leftInterior ∧
   (∀ x, c.f (j.l (e.ray (zeroSection E x))) = OnePoint.some x.val) ∧
   (∀ y : V, (∀ x : UnitSphere E×Ray, e.ray x = y → u ≤ x.2.val) → c.f (j.l y) = pointAtInfinity) := by
 let : CompactSpace Q := ⟨j.surjective_foldMap.range_eq ▸ isCompact_range j.continuousFold.continuous⟩
 obtain ⟨f, w, v⟩ := j.descend_collapse p
 have rN (x : V) : f (j.r x) ≠ pointAtInfinity := by
   rw [v]; by_cases t : x ∈ range e.ray
   · obtain ⟨x, rfl⟩ := t; rw [show collapseRight _ = inward .. from e.extend_apply ..]; exact inward_ne_infty x
   rw [show collapseRight _ (u := u) = origin from e.extend_outside _ _ t]; exact OnePoint.coe_ne_infty _
 have lOff (x : V) (k : f (j.l x) ≠ pointAtInfinity) : ∃ h : UnitSphere E × Ray, e.ray h = x ∧ f (j.l x) = outward u h := by
   by_cases t : x ∈ range e.ray
   · obtain ⟨x, rfl⟩ := t; exact ⟨_, rfl, (w _).trans (e.extend_apply ..)⟩
   exact (k ((w _).trans (e.extend_outside _ _ t))).elim
 have rOff (x : V) (k : f (j.r x) ≠ origin) : ∃ h : UnitSphere E × Ray, e.ray h = x ∧ f (j.r x) = inward u h := by
   by_cases t : x ∈ range e.ray
   · obtain ⟨x, rfl⟩ := t; exact ⟨_, rfl, (v _).trans (e.extend_apply ..)⟩
   exact (k ((v _).trans (e.extend_outside _ _ t))).elim
 have cross (x y : V) (h : f (j.l x) = f (j.r y)) (n : f (j.l x) ∉ ({origin, pointAtInfinity} : Set (OnePoint E))) : j.l x = j.r y := by
   have l : f (j.l x) ≠ pointAtInfinity := fun k => n (k ▸ mem_insert_of_mem _ (mem_singleton _))
   have r : f (j.r y) ≠ origin := fun k => n ((h.trans k) ▸ mem_insert _ _)
   obtain ⟨g, rfl, g1⟩ := lOff x l; obtain ⟨b, rfl, b1⟩ := rOff y r
   obtain ⟨a, rfl, rfl⟩ := overlap p (g1.symm.trans (h.trans b1))
   exact (j.overlap_iff _ _).mpr ⟨rfl, mem_range_self (f := e.ray ∘ zeroSection E) _⟩
 refine ⟨{ f := f
           surjective := by
             intro a; rcases RadialCollapse.inward_or_outward p a with ⟨x, rfl⟩|⟨x, rfl⟩
             · exact ⟨_, (w (e.ray x)).trans (e.extend_apply ..)⟩
             exact ⟨_, (v (e.ray x)).trans (e.extend_apply ..)⟩
           proper := by
             -- compact source & Hausdorff => proper
             exact f.continuous.isProperMap
           injective_off := by
             intro x y h n
             rcases j.mem_left_or_right x with ⟨x, rfl⟩|⟨x, rfl⟩ <;> rcases j.mem_left_or_right y with ⟨y, rfl⟩|⟨y, rfl⟩
             · have l : f (j.l x) ≠ pointAtInfinity := fun k => n (k ▸ mem_insert_of_mem _ (mem_singleton _))
               obtain ⟨g, rfl, g1⟩ := lOff x l; obtain ⟨b, rfl, b1⟩ := lOff y (h ▸ l)
               rw [outward_inj p (g1.symm.trans (h.trans b1)) (g1 ▸ l)]
             · exact cross _ _ h n
             · exact (cross _ _ h.symm (h ▸ n)).symm
             have r : f (j.r x) ≠ origin := fun k => n (k ▸ mem_insert _ _)
             obtain ⟨g, rfl, g1⟩ := rOff x r; obtain ⟨b, rfl, b1⟩ := rOff y (h ▸ r)
             rw [inward_inj p (g1.symm.trans (h.trans b1)) (g1 ▸ r)] }, ?_,?_,?_⟩
 · rw [j.leftInterior_eq_compl]
   rintro _ k ⟨x, rfl⟩; exact rN x k
 · intro x; exact (w _).trans ((e.extend_apply ..).trans (outward_zero p x))
 intro y h; by_cases s : y ∈ range e.ray
 · obtain ⟨x, rfl⟩ := s; exact (w _).trans ((e.extend_apply ..).trans (constant_tail_outward _ (h _ rfl)))
 exact (w _).trans (e.extend_outside _ _ s)
end
end Double
end GeometricTopology.Schoenflies

end

end OAI
