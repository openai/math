module

public import OAI.NumberTheory.Langlands.AG.ChowCut
public import OAI.NumberTheory.Langlands.AG.ChowPush
public import OAI.NumberTheory.Langlands.AG.Pullback
public import OAI.NumberTheory.Langlands.AG.Op.Post
public import OAI.NumberTheory.Langlands.AG.Units

/-!
# Cycle actions in expected dimension

A convenient form of the usual refined intersection product on properly
intersecting cycles. In an iterated cut/push one can work on the supports
and project to actual cycles as soon as support dimension agrees with
expected dimension.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

open Space CycleAPI locus

variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [CycleAPI k]
variable {X Y Z : Space k} [Good X] [Good Y] [Good Z]

namespace Cy

variable {f : Y ⟶ X} {g : Z ⟶ Y} {h : Z ⟶ X}
variable {s : Set X.Pt} {z : Cy X} {i d d' : ℤ}

omit [ChowBM k] [Biv (Space k)] [CycleAPI k] [Good X] [Good Y] [Good Z] in
private lemma pre_eq (s : Set X.Pt) (w : g ≫ f = h) :
    ptMap g ⁻¹' ptMap f ⁻¹' s = ptMap h ⁻¹' s := by
  ext; simp [← w]

/-- Compatibility on any support with any presentation of the
preimage support. -/
lemma rep_cut_act (α : Op f) (hs : IsClosed s) (hz : z ∈ supported s)
    [Good (locus s)] {t : Set Y.Pt} (e : t = ptMap f ⁻¹' s)
    {p : locus t ⟶ locus s} (w : IsPullback (incl t) p f (incl s)) :
    rep t (cut α z) = α.act w (rep s z) := by
  subst t
  have e : p = preMap f s := (cancel_mono (incl s)).mp w.w.symm
  subst e
  rw [rep_cut α hs hz, Op.locAct_eq]

lemma rep_cut_cut (α : Op f) (β : Op g) (w : g ≫ f = h)
    (hs : IsClosed s) (hz : z ∈ supported s) :
    rep (ptMap h ⁻¹' s) (cut β (cut α z)) =
      (α.thenAs β w).locAct s (rep s z) := by
  -- via rep cut composite
  rw [← rep_cut _ hs hz]
  subst h
  have e : ptMap g ⁻¹' ptMap f ⁻¹' s = ptMap (g ≫ f) ⁻¹' s := by ext; simp
  have ht := hs.preimage (continuous_ptMap f)
  have := good hs
  have := good ht
  rw [← e, rep_cut_act (α.thenAs β _) hs hz e
      ((locus.pb g _).paste_vert (locus.pb f s)),
    Op.thenAs_act _ _ (.of_good _) (.of_good _) _ _ rfl,
    rep_cut_act β ht (cut_supported _ hs hz) rfl (locus.pb g _),
    rep_cut_act α hs hz rfl (locus.pb f s)]

lemma cut_cut {α : Op f} {β : Op g} (w : g ≫ f = h)
    (ha : α.HasDegree d) (hb : β.HasDegree d')
    (hi : z ∈ graded X i)
    (l : ptMap h ⁻¹' carrier z ⊆ dimLE Z (i-(d+d'))) :
    cut β (cut α z) = cut (α.thenAs β w) z := by
  have hs := closed_carrier z
  have hz := supported_carrier z
  refine rep_inj (hs.preimage (continuous_ptMap h)) l ?_ ?_
    (cut_supported _ hs hz) (cut_graded (ha.thenAs hb w) hi) ?_
  · rw [← pre_eq _ w]
    exact cut_supported _ (hs.preimage (continuous_ptMap _)) (cut_supported _ hs hz)
  · rw [← _root_.sub_sub]
    exact cut_graded hb (cut_graded ha hi)
  · rw [rep_cut_cut α β w hs hz, rep_cut _ hs hz]

lemma rep_push_cut (α : Op h) (hg : BProper g) (w : g ≫ f = h)
    (hs : IsClosed s) (hz : z ∈ supported s) :
    rep (ptMap f ⁻¹' s) (push g (cut α z)) =
      (α.post g w).locAct s (rep s z) := by
  have e := pre_eq s w
  subst h
  have ht := hs.preimage (continuous_ptMap f)
  have hu := ht.preimage (continuous_ptMap g)
  have hz' := cut_supported α hs hz
  rw [← e] at hz'
  have := good hs
  rw [rep_push hg hu ht (fun _ h => h) hz',
    rep_cut_act α hs hz e ((locus.pb g _).paste_vert (locus.pb f s)),
    Op.locAct_eq,
    Op.post_act α hg (.of_good _) (locus.pb f s) (locus.pb g _) rfl
      ((locus.pb g _).paste_vert (locus.pb f s))]

lemma push_cut {α : Op h} (hg : BProper g) (w : g ≫ f = h)
    (ha : α.HasDegree d) (hi : z ∈ graded X i)
    (l : ptMap f ⁻¹' carrier z ⊆ dimLE Y (i-d)) :
    push g (cut α z) = cut (α.post g w) z := by
  have hs := closed_carrier z
  have hz := supported_carrier z
  refine rep_inj (hs.preimage (continuous_ptMap f)) l ?_
    (push_graded hg (cut_graded ha hi))
    (cut_supported _ hs hz) (cut_graded (ha.post w) hi) ?_
  · have hh := cut_supported α hs hz
    rw [← pre_eq _ w] at hh
    exact push_supported (fun _ h => h) hh
  · rw [rep_push_cut α hg w hs hz, rep_cut _ hs hz]

section

variable {T U : Space k} [Good T] [Good U]
variable {a : T ⟶ X} {b : U ⟶ Y} {p : U ⟶ T} {w : Cy T}

/-- Compatibility of cutting, base change and pushing in expected dimension.
The hypothesis is imposed on a support downstairs that contains the image
of the input support. -/
lemma cut_push (e : IsPullback b p f a) (ha : BProper a)
    {α : Op f} (hα : α.HasDegree d)
    (hi : w ∈ graded T i) (hs : IsClosed s)
    (hw : w ∈ supported (ptMap a ⁻¹' s)) (l : ptMap f ⁻¹' s ⊆ dimLE Y (i-d)) :
    cut α (push a w) = push b (cut (α.base e) w) := by
  have hb := ha.base e.flip
  have ht := hs.preimage (continuous_ptMap a)
  have hy := hs.preimage (continuous_ptMap f)
  have hu := ht.preimage (continuous_ptMap p)
  have hs' : push a w ∈ supported s := push_supported (fun _ h => h) hw
  have hw' := cut_supported (α.base e) ht hw
  have j : Set.MapsTo (ptMap b) (ptMap p ⁻¹' ptMap a ⁻¹' s) (ptMap f ⁻¹' s) := by
    rw [pre_eq _ e.w.symm, ← pre_eq s (show b ≫ f = _ from rfl)]
    exact fun _ h => h
  refine rep_inj hy l (cut_supported _ hs hs') (cut_graded hα (push_graded ha hi))
    (push_supported j hw') (push_graded hb (cut_graded (hα.base e) hi)) ?_
  have := good hs
  have := good ht
  rw [rep_cut α hs hs', rep_push ha ht hs (fun _ h => h) hw,
    rep_push hb hu hy j hw', rep_cut _ ht hw,
    Op.locAct_eq, Op.locAct_eq, Op.base_act]
  refine α.natural _ _ (proper_map ht ha _) ?_ ?_ ?_ _
  · rfl
  · rfl
  · apply (cancel_mono (incl s)).mp
    exact congrArg (incl _ ≫ ·) e.w

end

lemma cut_unit (z : Cy X) : cut (Op.unit X) z = z := by
  induction z using Cy.inductionOn with
  | gen x =>
    have hs := isClosed_closure (s := ({x} : Set X.Pt))
    have hx := gen_supported.mpr (subset_closure (s := {x}) (Set.mem_singleton x))
    have e : closure {x} = ptMap (𝟙 X) ⁻¹' closure {x} := by ext; simp
    refine rep_inj hs (dimLE_closurePt (dim_finite X) x) ?_ ?_ hx (gen_mem_graded.mpr rfl) ?_
    · rw [e]; exact cut_supported _ hs hx
    · simpa using cut_graded (Op.unit_degree X) (gen_mem_graded.mpr (Eq.refl (iDim x)))
    · rw [rep_cut_act _ hs hx e (.id_vert (incl _)), Op.unit_act]
  | _ => simp only [map_zero, map_add, map_smul, *]

lemma cut_zero (f : Y ⟶ X) (z : Cy X) : cut (0 : Op f) z = 0 := by
  -- zero operation every degree, so preserves all shifts; on a
  -- generator its lift therefore lies in the zero intersection.
  induction z using Cy.inductionOn with
  | gen x =>
    have hh (d : ℤ) := cut_graded (α := (0 : Op f)) (d := d)
      ((Op.graded f d).zero_mem) (gen_mem_graded.mpr (Eq.refl (iDim x)))
    ext y
    simp only [Finsupp.zero_apply]
    by_contra h
    have hy := Finsupp.mem_support_iff.mpr h
    have := mem_graded.mp (hh 0) y hy
    have := mem_graded.mp (hh 1) y hy
    omega
  | _ => simp [*]

end Cy
end OAI.NumberTheory.Langlands.AG
