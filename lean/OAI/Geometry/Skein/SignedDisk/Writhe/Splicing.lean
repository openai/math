import OAI.Geometry.Skein.SignedDisk.Writhe.FramingIndex

/-!
Locality of the signed counts controls the framing index under cutting and regluing.
-/

/-! ## A diagram-cut lemma -/

namespace OAI.Geometry.Skein.SignedDisk

noncomputable section

open MovieMap Framing
open SignedMovie.Framing hiding framingNumber_formula
open Projection hiding zeroSurfaceColor boundaryCard
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : Projection.FramedCurve}

open MeasureTheory

variable {z : TransversePlane}

structure Writhe.RegularFiber (L : Projection.FramedCurve) (z : TransversePlane) : Prop where
  vertical_ne_zero : ∀ p ∈ L.support, xy p = z → L.conormal p e₃ ≠ 0
  cross : ∀ p ∈ L.support, xy p = z → ∀ q ∈ L.support, xy q = z → p ≠ q →
    SignedMovie.Framing.det (xy (tangent (L.conormal p))) (xy (tangent (L.conormal q))) ≠ 0

lemma Writhe.regularProjection_iff : RegularProjection L ↔ ∀ z, Writhe.RegularFiber L z := by
  constructor
  · intro d z
    exact ⟨fun p m _ => d.vertical_ne_zero p m, fun p m e q n f => d.cross p m q n (e.trans f.symm)⟩
  · intro d
    exact ⟨fun p m => (d _).vertical_ne_zero p m rfl,
      fun p m q n e => (d _).cross p m e q n rfl⟩

/-- No crossings or direction events. -/
structure Writhe.BlackboardFiber (L : Projection.FramedCurve) (z : TransversePlane) : Prop where
  blackboard : ∀ p ∈ L.support, xy p = z → Writhe.PositiveHorizontal (L.conormal p e₃)
  unique : ∀ p ∈ L.support, xy p = z → ∀ q ∈ L.support, xy q = z → p = q

lemma Writhe.BlackboardFiber.regularFiber (h : Writhe.BlackboardFiber L z) :
    Writhe.RegularFiber L z :=
  ⟨fun p m e => (h.blackboard p m e).ne_zero,
    fun p m e q n f a => (a (h.unique p m e q n f)).elim⟩

lemma Writhe.BlackboardFiber.vacant (h : ∀ p ∈ L.support, xy p ≠ z) : Writhe.BlackboardFiber L z :=
  ⟨fun p m e => (h p m e).elim, fun p m e => (h p m e).elim⟩

/-- Germ agreement over a site. -/
def Writhe.AgreesNearFiber (L M : Projection.FramedCurve) (z : TransversePlane) :=
  ∀ p : Space, xy p = z → ∀ᶠ q in 𝓝 p, (q ∈ L.support ↔ q ∈ M.support) ∧ L.conormal q = M.conormal q

def Writhe.EqualContribution (L M : Projection.FramedCurve) (z : TransversePlane) :=
  Writhe.AgreesNearFiber L M z ∨ Writhe.BlackboardFiber L z ∧ Writhe.BlackboardFiber M z

lemma Writhe.AgreesNearFiber.symm (h : Writhe.AgreesNearFiber L M z) :
    Writhe.AgreesNearFiber M L z :=
  fun p e => (h p e).mono fun _ i => ⟨i.1.symm, i.2.symm⟩

lemma Writhe.AgreesNearFiber.mem (h : Writhe.AgreesNearFiber L M z) {p} (e : xy p = z) :
    p ∈ L.support ↔ p ∈ M.support :=
  (h p e).self_of_nhds.1

lemma Writhe.AgreesNearFiber.frame (h : Writhe.AgreesNearFiber L M z) {p} (e : xy p = z) :
    L.conormal p = M.conormal p :=
  (h p e).self_of_nhds.2

lemma Writhe.EqualContribution.symm (h : Writhe.EqualContribution L M z) :
    Writhe.EqualContribution M L z :=
  Or.imp Writhe.AgreesNearFiber.symm And.symm h

lemma Writhe.EqualContribution.regularFiber (h : Writhe.EqualContribution L M z)
    (s : Writhe.RegularFiber L z) :
    Writhe.RegularFiber M z := by
  rcases h.symm with c|q
  · constructor
    · intro p m e
      rw [c.frame e]; exact s.vertical_ne_zero p ((c.mem e).mp m) e
    · intro p m e q n f
      rw [c.frame e, c.frame f]
      exact s.cross p ((c.mem e).mp m) e q ((c.mem f).mp n) f
  · exact q.1.regularFiber

lemma Writhe.EqualContribution.cross (h : Writhe.EqualContribution L M z) {x}
    (m : x ∈ doublePoints L) (e : xy x.1 = z) :
    x ∈ doublePoints M ∧ mixedSign L L x = mixedSign M M x := by
  obtain ⟨⟨a, b, w⟩, n⟩ := m
  have f := w.symm.trans e
  rcases h with c|q
  · refine ⟨⟨⟨(c.mem e).mp a, (c.mem f).mp b, w⟩, n⟩, ?_⟩
    apply congrArg signOfPositive
    rw [mixedDet, mixedDet, c.frame e, c.frame f]
  · exact (n (q.1.unique _ a e _ b f)).elim

variable {h : FrameExtension L} {k : FrameExtension M} {D : TransversePlane}

lemma Writhe.AgreesNearFiber.rate (c : Writhe.AgreesNearFiber L M z) (h : FrameExtension L)
    (k : FrameExtension M)
    (D : TransversePlane) {x} (m : x ∈ L.support) (t : Writhe.HasPositiveCurve L x) (e : xy x = z) :
    h.rootWeight D x = k.rootWeight D x := by
  obtain ⟨f, s, a, rfl, p, d, g⟩ := t

  have eq : h.normalCoeff D ∘ f =ᶠ[𝓝 s] k.normalCoeff D ∘ f := by
    filter_upwards [d.continuousAt.eventually (c _ e), g] with u i j
    simp only [FrameExtension.normalCoeff, comp_apply, h.agrees j, k.agrees (i.1.mp j), i.2]
  have w :=
    (((h.smooth_normalCoeff D).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s d).unique
    ((((k.smooth_normalCoeff D).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s d).congr_of_eventuallyEq eq)
  rw [map_smul, map_smul] at w
  have r := mul_left_cancel₀ p.ne' w
  unfold FrameExtension.rootWeight FrameExtension.verticalCoeff FrameExtension.normalDeriv
  rw [comp_apply, comp_apply, h.agrees m, k.agrees ((c.mem e).mp m), ← c.frame e, r]

lemma Writhe.EqualContribution.root (a : Writhe.EqualContribution L M z) (d : D.2 ≠ 0) {n}
    (i : Writhe.WindingFormula h D n) (k : FrameExtension M)
    {x} (m : x ∈ h.roots D) (e : xy x = z) :
    x ∈ k.roots D ∧ h.rootWeight D x = k.rootWeight D x := by
  have w := m.2
  rw [FrameExtension.normalCoeff, comp_apply, h.agrees m.1] at w
  rcases a with c|q
  · have v := (c.mem e).mp m.1
    refine ⟨⟨v, ?_⟩, c.rate h k D m.1 (i.test _ m) e⟩
    rw [FrameExtension.normalCoeff, comp_apply, k.agrees v, ← c.frame e, w]
  · obtain ⟨p, b⟩ := q.1.blackboard x m.1 e
    rw [normalCoeff, SignedMovie.Framing.det, b, mul_zero, zero_sub, neg_eq_zero] at w
    exact (mul_ne_zero p.ne' d w).elim

def Writhe.ExchangesFibers (L₁ L₂ M₁ M₂ : Projection.FramedCurve) :=
  ∀ z, Writhe.EqualContribution L₁ M₁ z ∧ Writhe.EqualContribution L₂ M₂ z ∨
    Writhe.EqualContribution L₁ M₂ z ∧ Writhe.EqualContribution L₂ M₁ z

variable {L₁ L₂ M₁ M₂ : Projection.FramedCurve}

lemma Writhe.ExchangesFibers.diag (s : Writhe.ExchangesFibers L₁ L₂ M₁ M₂)
    (l₁ : RegularProjection L₁) (l₂ : RegularProjection L₂) :
    RegularProjection M₁ ∧ RegularProjection M₂ := by
  rw [Writhe.regularProjection_iff] at l₁ l₂
  rw [Writhe.regularProjection_iff, Writhe.regularProjection_iff, ← forall_and]
  intro z
  rcases s z with a|a
  · exact ⟨a.1.regularFiber (l₁ z), a.2.regularFiber (l₂ z)⟩
  · exact ⟨a.2.regularFiber (l₂ z), a.1.regularFiber (l₁ z)⟩

section
variable {α : Type}

private lemma Writhe.ind {s t : Set α} {f g : α → ℤ} {x}
    (h : x ∈ s → x ∈ t ∧ f x = g x) (k : x ∈ t → x ∈ s) :
    s.indicator f x = t.indicator g x := by
  by_cases m : x ∈ s
  · rw [indicator_of_mem m, indicator_of_mem (h m).1, (h m).2]
  · rw [indicator_of_notMem m, indicator_of_notMem (mt k m)]

private lemma Writhe.sum_move {s t u v : Set α} {f g h k : α → ℤ}
    (p : s.Finite) (q : t.Finite) (r : u.Finite) (w : v.Finite)
    (a : ∀ x, s.indicator f x + t.indicator g x = u.indicator h x + v.indicator k x) :
    finiteSum s f + finiteSum t g = finiteSum u h + finiteSum v k := by
  have e {s : Set α} (b : s.Finite) (f : α → ℤ) : finiteSum s f = ∑ᶠ x, s.indicator f x := by
    rw [finiteSum.eq_sum b, ← finsum_mem_eq_finite_toFinset_sum, finsum_mem_def]
  have fin {s : Set α} (b : s.Finite) (f : α → ℤ) :
      HasFiniteSupport (s.indicator f) :=
    b.subset support_indicator_subset
  rw [e p, e q, e r, e w, ← finsum_add_distrib (fin p _) (fin q _),
    ← finsum_add_distrib (fin r _) (fin w _)]
  simp_rw [a]

end

lemma Writhe.EqualContribution.cross_eq (x : Space × Space)
    (a : Writhe.EqualContribution L M (xy x.1)) :
    (doublePoints L).indicator (mixedSign L L) x = (doublePoints M).indicator (mixedSign M M) x :=
  Writhe.ind (fun m => a.cross m rfl) (fun m => (a.symm.cross m rfl).1)

lemma Writhe.EqualContribution.root_eq (x : Space) (a : Writhe.EqualContribution L M (xy x))
    (d : D.2 ≠ 0) {n n'}
    (i : Writhe.WindingFormula h D n) (j : Writhe.WindingFormula k D n') :
    (h.roots D).indicator (signOfPositive ∘ h.rootWeight D) x =
      (k.roots D).indicator (signOfPositive ∘ k.rootWeight D) x :=
  Writhe.ind (fun m =>
    let e := a.root d i k m rfl
    ⟨e.1, congrArg signOfPositive e.2⟩)
    (fun m => (a.symm.root d j h m rfl).1)

lemma Writhe.ExchangesFibers.framingIndex_add (s : Writhe.ExchangesFibers L₁ L₂ M₁ M₂)
    (l₁ : Writhe.RegularDiagram L₁) (l₂ : Writhe.RegularDiagram L₂) (m₁ : Writhe.RegularDiagram M₁)
      (m₂ : Writhe.RegularDiagram M₂) :
    omega L₁ + omega L₂ = omega M₁ + omega M₂ := by
  obtain ⟨h₁⟩ := l₁.extend
  obtain ⟨h₂⟩ := l₂.extend
  obtain ⟨k₁⟩ := m₁.extend
  obtain ⟨k₂⟩ := m₂.extend
  obtain ⟨θ, ⟨_, d⟩, i₁, i₂, j₁, j₂⟩ := (Writhe.exists_regular_direction.and_eventually
    ((l₁.ae_omega h₁).and ((l₂.ae_omega h₂).and ((m₁.ae_omega k₁).and (m₂.ae_omega k₂))))).exists

  apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
  rw [mul_add, mul_add, ← i₁.sign_sum, ← i₂.sign_sum, ← j₁.sign_sum, ← j₂.sign_sum]
  conv_lhs => rw [add_add_add_comm]
  conv_rhs => rw [add_add_add_comm]
  refine congrArg₂ _ (Writhe.sum_move l₁.finite l₂.finite m₁.finite m₂.finite ?_)
    (Writhe.sum_move i₁.finite i₂.finite j₁.finite j₂.finite ?_)
  · intro x
    rcases s (xy x.1) with a|a
    · rw [a.1.cross_eq x, a.2.cross_eq x]
    · rw [a.1.cross_eq x, a.2.cross_eq x, add_comm]
  · intro x
    rcases s (xy x) with a|a
    · rw [a.1.root_eq x d i₁ j₁, a.2.root_eq x d i₂ j₂]
    · rw [a.1.root_eq x d i₁ j₂, a.2.root_eq x d i₂ j₁, add_comm]

lemma Writhe.regularProjection_single (u : ∀ p ∈ L.support, 0 < (L.conormal p e₃).1)
    (inj : InjOn xy L.support) :
    RegularProjection L :=
  ⟨fun p m e => (u p m).ne' (congrArg Prod.fst e),
    fun _ m _ n e q => (q (inj m n e)).elim⟩

lemma Writhe.zero_writhe (inj : InjOn xy L.support) : writhe L = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun x =>
    let m := Writhe.under_sub L x.prop
    (m.2 (inj m.1.1 m.1.2.1 m.1.2.2)).elim

def Writhe.PartitionsFibers (L₁ L₂ M : Projection.FramedCurve) :=
  ∀ z, Writhe.EqualContribution L₁ M z ∧ Writhe.BlackboardFiber L₂ z ∨ Writhe.BlackboardFiber L₁ z ∧
    Writhe.EqualContribution L₂ M z

private def Writhe.emptyLink : FramedCurve := ⟨∅, 0⟩

private lemma Writhe.emptyLink_q (z) : Writhe.BlackboardFiber Writhe.emptyLink z :=
  Writhe.BlackboardFiber.vacant (fun _ m => m.elim)

private lemma Writhe.emptyLink_p : Writhe.RegularDiagram emptyLink :=
  ⟨isCompact_empty, fun _ m => m.elim,
    Writhe.regularProjection_iff.mpr (fun z => (Writhe.emptyLink_q z).regularFiber), fun _ m => m.elim⟩

private lemma Writhe.PartitionsFibers.swap' (s : Writhe.PartitionsFibers L₁ L₂ M) :
    Writhe.ExchangesFibers L₁ L₂ M emptyLink :=
  fun z => (s z).imp
    (fun a => ⟨a.1, .inr ⟨a.2, Writhe.emptyLink_q z⟩⟩)
    (fun a => ⟨.inr ⟨a.1, Writhe.emptyLink_q z⟩, a.2⟩)

lemma Writhe.PartitionsFibers.diag (s : Writhe.PartitionsFibers L₁ L₂ M) (l₁ : RegularProjection L₁)
    (l₂ : RegularProjection L₂) :
    RegularProjection M :=
  (s.swap'.diag l₁ l₂).1

lemma Writhe.PartitionsFibers.framingIndex_add (s : Writhe.PartitionsFibers L₁ L₂ M)
    (l₁ : Writhe.RegularDiagram L₁) (l₂ : Writhe.RegularDiagram L₂) (m : Writhe.RegularDiagram M) :
    omega M = omega L₁ + omega L₂ := by
  rw [s.swap'.framingIndex_add l₁ l₂ m Writhe.emptyLink_p, Writhe.emptyLink_p.blackboard
      (fun _ m => m.elim),
    Writhe.zero_writhe (L := Writhe.emptyLink) (fun _ m => m.elim), add_zero]

lemma MovieMap.Tangle.HasBlackboardEnds.framingIndex_zero [FramingLaws] (h : X.HasBlackboardEnds)
    (u : ∀ p ∈ support X.field, 0 < (X.field p e₃).1)
    (inj : InjOn xy (support X.field)) : X.framingIndex = 0 :=
  (h.framingIndex_blackboardFramed (Writhe.regularProjection_single u inj) u).trans
    (Writhe.zero_writhe (inj.mono (fun _ m => m.1)))

end

end OAI.Geometry.Skein.SignedDisk

namespace OAI.Geometry.Skein.SignedDisk.Writhe

noncomputable section

open MovieMap Framing
open SignedMovie.Framing hiding framingNumber_formula
open Projection hiding zeroSurfaceColor boundaryCard
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : Projection.FramedCurve}

abbrev framedLink (s : ConormalField Space) : FramedCurve := ⟨MovieMap.support s, s⟩

lemma fst_inj {s : ConormalField TransversePlane} (h : HasBoundary s A) :
    InjOn Prod.fst (MovieMap.support s) := by
  obtain ⟨p, r, m, _⟩ := h
  rw [r]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e
  exact congrArg p (m.injective e)

lemma blackboardFiber_hold {s : ConormalField Space} {v : ConormalField TransversePlane}
    {z : TransversePlane}
    (h : IsProductAt s z.1 v) (r : HasBoundary v A) (b : BlackboardEnds v) :
    BlackboardFiber (framedLink s) z := by
  obtain ⟨x, y⟩ := z
  constructor
  · rintro ⟨x', p⟩ m e
    have a : x' = x := congrArg Prod.fst e
    subst x'
    exact holds_blackboard h b m
  · rintro ⟨x', p⟩ m e ⟨x'', q⟩ n f
    have a : x' = x := congrArg Prod.fst e
    have a' : x'' = x := congrArg Prod.fst f
    subst x' x''
    exact Prod.ext rfl (fst_inj r (h.mem.mp m) (h.mem.mp n)
      (congrArg Prod.snd (e.trans f.symm)))

lemma west_zone (X : Tangle A B) {x} (l : x ≤ -1) :
    ∀ᶠ x' in 𝓝 x, IsProductAt X.field x' X.leftEnd := by
  obtain ⟨d, k, h, _⟩ := X.tangleFamily.productEnds
  exact (gt_mem_nhds (l.trans_lt (neg_lt_neg k))).mono fun _ e => h 0 _ e

lemma east_zone (X : Tangle A B) {x} (l : 1 ≤ x) :
    ∀ᶠ x' in 𝓝 x, IsProductAt X.field x' X.rightEnd := by
  obtain ⟨d, k, _, h⟩ := X.tangleFamily.productEnds
  exact (lt_mem_nhds (k.trans_le l)).mono fun _ e => h 0 _ e

lemma boundaryCollar_cases {x : ℝ} (g : 1 ≤ |x|) : x ≤ -1 ∨ 1 ≤ x :=
  (le_max_iff.mp g).symm.imp_left (fun e => by linarith)

variable {z : TransversePlane}

lemma side_blackboardFiber (b : X.HasBlackboardEnds) (g : 1 ≤ |z.1|) : BlackboardFiber (framedLink X.field) z := by
  rcases boundaryCollar_cases g with e|e
  · exact blackboardFiber_hold (west_zone X e).self_of_nhds X.west b.1
  · exact blackboardFiber_hold (east_zone X e).self_of_nhds X.east b.2

lemma BlackboardFiber.diagramLink (h : BlackboardFiber (framedLink X.field) z) :
    BlackboardFiber X.diagramLink z :=
  ⟨fun p m => h.blackboard p m.1, fun p m e q n => h.unique p m.1 e q n.1⟩

lemma diagramLink_diag (h : X.Diagram) : RegularProjection X.diagramLink :=
  ⟨fun p m => h.vertical_ne_zero p m.1, fun p m q n => h.cross p m.1 q n.1⟩

lemma width {p} (g : |z.1| < 1) (e : xy p = z) :
    ∀ᶠ q in 𝓝 p, q.1 ∈ Icc (-1) 1 := by
  subst z
  obtain ⟨l, u⟩ := abs_lt.mp g
  exact continuousAt_fst.eventually (Icc_mem_nhds l u)

lemma front_equalContribution {s : ConormalField Space} (g : |z.1| < 1)
    (f : ∀ p, xy p = z → s =ᶠ[𝓝 p] X.field) :
    EqualContribution (framedLink s) X.diagramLink z := by
  left
  intro p e
  filter_upwards [f p e, width g e] with q h m
  refine ⟨?_, h⟩
  change s q ≠ 0 ↔ X.field q ≠ 0 ∧ _
  rw [h, and_iff_left m]

lemma blackboard_diag (b : X.HasBlackboardEnds) (d : RegularProjection X.diagramLink) :
    X.Diagram := by
  refine regularProjection_iff.mpr (fun z => ?_)
  rcases le_or_gt 1 |z.1| with g|g
  · exact (side_blackboardFiber b g).regularFiber
  · exact (front_equalContribution g (fun _ _ => EventuallyEq.refl ..)).symm.regularFiber
      (regularProjection_iff.mp d z)

lemma equalContribution_diagramLink {U : Tangle A' B'}
    (h : ∀ p, xy p = z → X.field =ᶠ[𝓝 p] U.field) :
    EqualContribution X.diagramLink U.diagramLink z := by
  left
  intro p e
  filter_upwards [h p e] with q v
  refine ⟨?_, v⟩
  change (X.field q ≠ 0 ∧ _) ↔ U.field q ≠ 0 ∧ _
  rw [v]

lemma partitionsFibers_pair {U : Tangle A' B'} (d : X.lower U) :
    PartitionsFibers X.diagramLink U.diagramLink (X.pair U d).diagramLink := by
  intro z
  by_cases h : ∃ p ∈ MovieMap.support X.field, xy p = z
  · obtain ⟨p, m, e⟩ := h
    have k : ∀ q ∈ MovieMap.support U.field, xy q ≠ z :=
      fun _ n f => (d m n).ne (congrArg Prod.snd (e.trans f.symm))
    left
    refine ⟨equalContribution_diagramLink (fun q f => ?_), BlackboardFiber.vacant
        (fun q n => k q n.1)⟩
    filter_upwards [U.regularFamily.closed.isOpen_compl.eventually_mem (fun n => k q n f)]
      with v b
    change X.field v = X.field v + U.field v
    rw [off_support.mp b, add_zero]
  · have k : ∀ q ∈ MovieMap.support X.field, xy q ≠ z := fun q n f => h ⟨q, n, f⟩
    right
    refine ⟨BlackboardFiber.vacant (fun q n => k q n.1), equalContribution_diagramLink
        (fun q f => ?_)⟩
    filter_upwards [X.regularFamily.closed.isOpen_compl.eventually_mem (fun n => k q n f)]
      with v b
    change U.field v = X.field v + U.field v
    rw [off_support.mp b, zero_add]

lemma partitionsFibers_stack {U : Tangle B C} (b : X.HasBlackboardEnds) (c : U.HasBlackboardEnds)
    (e : X.rightEnd = U.leftEnd) (a : AdjacentIntervals) :
    PartitionsFibers (X.fit a.left).diagramLink (U.fit a.right).diagramLink
      (X.stack U e a).diagramLink := by
  have m : Mate X.field U.field := ⟨X.tangleFamily.productEnds, U.tangleFamily.productEnds, e⟩
  intro z
  have pr {p} (h : xy p = z) : Tendsto Prod.fst (𝓝 p) (𝓝 z.1) :=
    h ▸ continuousAt_fst
  rcases le_total z.1 a.right.lo with l|l
  · have g := west_zone U (a.right.mono.le_iff_le.mp ((a.right.at_read _).le.trans l))
    left
    refine ⟨equalContribution_diagramLink (fun p h => ?_),
      BlackboardFiber.diagramLink (blackboardFiber_hold (a.right.send_holds g.self_of_nhds) U.west c.1)⟩
    filter_upwards [(pr h).eventually ((a.right.inv.has _).continuousAt.eventually g)] with q k
    exact (m.left_of (a := a) k q.2).symm
  · have g := east_zone X (a.left.mono.le_iff_le.mp ((a.gap.trans l).trans (a.left.at_read _).ge))
    right
    refine ⟨BlackboardFiber.diagramLink (blackboardFiber_hold (a.left.send_holds g.self_of_nhds)
          X.east b.2),
      equalContribution_diagramLink (fun p h => ?_)⟩
    filter_upwards [(pr h).eventually ((a.left.inv.has _).continuousAt.eventually g)] with q k
    exact (Mate.right_of (a := a) k q.2).symm

/-!
## Diagonal coordinates

Read T maps over a site of the target.
-/

structure RescaledFrame (a b c : ℝ) (G F : Frame) : Prop where
  x : G e₁ = a • F e₁
  y : G e₂ = b • F e₂
  z : G e₃ = c • F e₃

lemma RescaledFrame.proj {a b c G F} (h : RescaledFrame a b c G F) :
    xy (tangent G) =
      (b * c * (xy (tangent F)).1, c * a * (xy (tangent F)).2) := by
  change (vx G, vy G) = (b * c * vx F, c * a * vy F)
  ext <;> simp [vx, vy, h.x, h.y, h.z, Projection.det] <;> ring

lemma RescaledFrame.cross {a b c G F G' F'} (h : RescaledFrame a b c G F)
    (k : RescaledFrame a b c G' F') :
    SignedMovie.Framing.det (xy (tangent G)) (xy (tangent G')) =
    a * b * c^2 * SignedMovie.Framing.det (xy (tangent F)) (xy (tangent F')) := by
  rw [h.proj, k.proj]
  simp only [SignedMovie.Framing.det]
  ring

lemma RegularFiber.transport (d : RegularProjection L) (T : Space → Space) (w : TransversePlane)
    (inj : Injective T)
    {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (g : ∀ p ∈ M.support, xy p = z →
      T p ∈ L.support ∧ xy (T p) = w ∧ RescaledFrame a b c (M.conormal p) (L.conormal (T p))) :
    Writhe.RegularFiber M z := by
  constructor
  · intro p m e
    obtain ⟨n, _, f⟩ := g p m e
    rw [f.z]; exact smul_ne_zero hc (d.vertical_ne_zero _ n)
  · intro p m e q n f h
    obtain ⟨p', s, u⟩ := g p m e
    obtain ⟨q', t, v⟩ := g q n f
    rw [u.cross v]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (pow_ne_zero _ hc))
      (d.cross _ p' _ q' (s.trans t.symm) (inj.ne h))

lemma fit_diag (d : X.Diagram) (a : Subinterval) : (X.fit a).Diagram := by
  have inj : Injective (a.arg (E := TransversePlane)) := by
    intro p q e
    obtain ⟨s, t⟩ := Prod.ext_iff.mp e
    exact Prod.ext (a.inv.mono.injective s) t
  refine regularProjection_iff.mpr fun z => RegularFiber.transport d a.arg (a.read z.1, z.2) inj
    a.inv.pos.ne' one_ne_zero one_ne_zero (fun p m e => ?_)
  subst z
  refine ⟨a.support_send.mp m, rfl, ?_⟩
  change RescaledFrame a.radius⁻¹ 1 1 (a.send X.field (p.1, p.2)) (X.field (a.read p.1, p.2))
  constructor
  · rw [Scale.send_apply, ← map_smul]
    simp [e₁]
  · rw [Scale.send_apply]; simp [e₂]
  · rw [Scale.send_apply]; simp [e₃]

/-! ## Side slices of movies -/

structure BoundaryCollar (s : ConormalField SpaceTime) (t x : ℝ) : Prop where
  span : ∀ q, (t, x, q) ∈ MovieMap.support s → ∀ u : TransversePlane,
    ∃ dy dz, ∀ dx, s (t, x, q) (0, dx, dy, dz) = u
  blackboard : ∀ q, (t, x, q) ∈ MovieMap.support s → PositiveHorizontal (s (t, x, q) (0, e₃))
  unique : InjOn Prod.fst {q : TransversePlane | (t,x,q) ∈ MovieMap.support s}

lemma boundaryCollar_of_hold {s : ConormalField SpaceTime} {x t} {w}
    (h : IsProductAt (transpose s) x w) (v : PreservesOrder w A)
      (b : BlackboardEnds (restrict w t)) :
    BoundaryCollar s t x := by
  have m (q) (a : (t, x, q) ∈ MovieMap.support s) : q ∈ MovieMap.support (restrict w t) :=
    (v t).2 q (h.mem.mp (support_transpose.mpr a))
  have e (q dx dy dz) :
      s (t, x, q) (0, dx, dy, dz) = restrict w t q (dy, dz) :=
    h.apply (t, q) (dx, 0, dy, dz)

  constructor
  · intro q a u
    obtain ⟨⟨dy, dz⟩, rfl⟩ := (v t).1.rank (m q a) u
    exact ⟨dy, dz, fun dx => e q dx dy dz⟩
  · intro q a
    rw [e₃, e]
    exact b q (m q a)
  · exact (fst_inj (v t).1).mono (fun q => m q)

lemma side_boundaryCollar {m : Movie X Y} (b : m.HasBlackboardEnds) (t) {x} (g : 1 ≤ |x|) : BoundaryCollar m.field t x := by
  obtain ⟨d, k, l, r⟩ := m.movieFamily.side
  rcases boundaryCollar_cases g with e|e
  · exact boundaryCollar_of_hold (l 0 x (e.trans_lt (neg_lt_neg k))) m.west (b.1 t)
  · exact boundaryCollar_of_hold (r 0 x (k.trans_le e)) m.east (b.2 t)

end

end OAI.Geometry.Skein.SignedDisk.Writhe

/-! ## Compact-ended sheets -/

namespace OAI.Geometry.Skein.SignedDisk.Writhe

noncomputable section

open MovieMap Framing
open SignedMovie.Framing hiding framingNumber_formula
open Projection hiding zeroSurfaceColor boundaryCard
open Lee.Diagram (OrientedBoundary)
open Set Function Filter
open scoped Classical _root_.Topology ContDiff

variable {A B C A' B' : OrientedBoundary} {X Y Z : Tangle A B}
variable {L M : Projection.FramedCurve}

open Projection.PushOff

structure BoundedSurface (s : ConormalField SpaceTime) : Prop where
  reg : RegularField s
  bound : ∃ K, IsCompact K ∧ MapsTo Prod.snd (MovieMap.support s) K

abbrev wall (s : ConormalField SpaceTime) : FramedSurface := ⟨MovieMap.support s, s⟩

abbrev sliceLink (s : ConormalField SpaceTime) (t) := framedLink (restrict s t)

namespace BoundedSurface

variable {s : ConormalField SpaceTime} {a b t : ℝ}

lemma compact (h : BoundedSurface s) (r : TransverseSlice s t) :
    RegularFramedLink (sliceLink s t) := by
  have reg : RegularField (restrict s t) :=
    RegularFamily.etch h.reg (fun _ p => (t, p)) (fun _ _ => .inr ℝ ℝ Space)
      (contDiff_const.prodMk contDiff_snd)
      (fun _ _ => (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
      (fun _ _ => rfl)
      (fun _ => r)
  obtain ⟨K, c, k⟩ := h.bound
  exact ⟨⟨c.of_isClosed_subset reg.closed (fun _ m => k (support_restrict m)),
    reg.regularAt⟩, fun _ => off_support.mp⟩

lemma read (r : TransverseSlice s t) : (wall s).slice t = sliceLink s t :=
  congrArg (fun u => FramedCurve.mk u (restrict s t)) (Set.ext fun _ => r.mem)

lemma regularBetween (h : BoundedSurface s) : regularOnSlab (wall s) a b := by
  intro t _
  obtain ⟨K, c, k⟩ := h.bound
  exact RegularSlice.of_framedLocus (fun _ => h.reg.regularAt _)
    ⟨K, c, Eventually.of_forall (fun _ _ m => k m)⟩

lemma stable (h : BoundedSurface s) (l : a < b) (r : TransverseSlice s a)
    (u : TransverseSlice s b) :
    (sliceLink s a).framingNumber = (sliceLink s b).framingNumber := by
  have f := PushOff.framingNumber_invariant h.regularBetween l (fun _ => off_support.mp)
  rw [read r, read u] at f
  exact f (h.compact r) (h.compact u)

end BoundedSurface

/-! ## Closed takes -/

variable {U W : Tangle nil nil}

lemma nil_away {v : ConormalField TransversePlane} (h : HasBoundary v nil) (p) : p ∉ MovieMap.support v := by
  obtain ⟨_, e, _⟩ := h
  rw [e]
  rintro ⟨i, _⟩
  exact Fin.elim0 i

lemma nil_bounds (m : Movie U W) {t x q} (n : (t, x, q) ∈ MovieMap.support m.field) :
    x ∈ Icc (-1) 1 := by
  obtain ⟨d, k, l, r⟩ := m.movieFamily.side
  have h : (x, t, q) ∈ MovieMap.support (transpose m.field) := support_transpose.mpr n
  constructor
  · by_contra! s
    have v := (l 0 x (s.trans (neg_lt_neg k))).mem.mp h
    exact nil_away (m.west t).1 q ((m.west t).2 q v)
  · by_contra! s
    have v := (r 0 x (k.trans s)).mem.mp h
    exact nil_away (m.east t).1 q ((m.east t).2 q v)

lemma crosses_bot (m : Movie X Y) : TransverseSlice m.field (-1) :=
  (m.movieFamily.productEnds.end_hold false 0).transverseSlice m.regularFamily

lemma crosses_top (m : Movie X Y) : TransverseSlice m.field 1 :=
  (m.movieFamily.productEnds.end_hold true 0).transverseSlice m.regularFamily

lemma nil_boundedSurface (m : Movie U W) : BoundedSurface m.field := by
  obtain ⟨K, c, k⟩ := m.movieFamily.uniformlyBounded
  exact ⟨m.regularFamily, Icc (-1) 1 ×ˢ K, isCompact_Icc.prod c,
    fun _ n => ⟨nil_bounds m n, k 0 n⟩⟩

lemma nil_stable (m : Movie U W) :
    (framedLink U.field).framingNumber = (framedLink W.field).framingNumber := by
  rw [← m.bottom, ← m.top_eq]
  exact (nil_boundedSurface m).stable (by norm_num) (crosses_bot m) (crosses_top m)

lemma nil_compact (U : Tangle nil nil) : RegularFramedLink (framedLink U.field) := by
  rw [← U.still.bottom]
  exact (nil_boundedSurface _).compact (crosses_bot _)

lemma nil_diagramLink (U : Tangle nil nil) : U.diagramLink = framedLink U.field := by
  refine congrArg (fun s => FramedCurve.mk s U.field) (Set.ext fun p => ?_)
  exact ⟨And.left, fun m =>
    ⟨m, nil_bounds U.still (support_restrict (x := -1) (U.still.bottom.symm ▸ m))⟩⟩

lemma nil_omega (d : U.Diagram) :
    omega U.diagramLink = (framedLink U.field).framingNumber := by
  rw [nil_diagramLink]
  exact omega_screw (nil_compact U) d

end

end OAI.Geometry.Skein.SignedDisk.Writhe
