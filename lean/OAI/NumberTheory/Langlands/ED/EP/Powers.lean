module

public import OAI.NumberTheory.Langlands.ED.CurveLaw
public import OAI.NumberTheory.Langlands.AG.MorphismsClosedPts
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
public import OAI.NumberTheory.Langlands.AG.Finite
public import OAI.NumberTheory.Langlands.AG.Section

/-! # Geometry of the finite powers -/

namespace OAI.NumberTheory.Langlands.ED.EP

open _root_.CategoryTheory AG Space QC

variable [Curve] {d : Type}

omit [Curve] in
private lemma index_induction
    (P : (d : Type) → [Fintype d] → Prop)
    (base : ∀ d [Fintype d] [IsEmpty d], P d)
    (step : ∀ d [Fintype d] [DecidableEq d] (i : d), P {j // j ≠ i} → P d)
    (d : Type) [Fintype d] : P d := by
  classical
  cases isEmpty_or_nonempty d with
  | inl _ => exact base _
  | inr h =>
    let i := h.some
    have ht : Fintype.card {j // j ≠ i} < Fintype.card d :=
      Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
    exact step d i (index_induction P base step _)
termination_by Fintype.card d

private local instance empty [IsEmpty d] : IsIso (toPt (EP d)) :=
  (Space.isIso_iff_bijective _).mpr fun _ =>
    ⟨fun _ _ _ => funext fun j => isEmptyElim j, fun _ => ⟨fun j => isEmptyElim j, rfl⟩⟩

private def omitAt (i : d) : EP d ⟶ EP {j // j ≠ i} where
  app x j := x j
  naturality _ _ := rfl

private lemma split (i : d) :
    IsPullback (proj i) (omitAt i) (toPt _) (toPt _) := by
  classical
  refine isPullback_of_app rfl (fun _ _ _ hx hy =>
    (Equiv.funSplitAt i _).injective (Prod.ext hx hy)) ?_
  intro _ x y _
  obtain ⟨z, h⟩ := (Equiv.funSplitAt i _).surjective (x, y)
  exact ⟨z, congrArg Prod.fst h, congrArg Prod.snd h⟩

omit [Curve] in
private lemma of_iso {X Y : Space K0} (e : X ≅ Y) (h : Reduced Y) : Reduced X := by
  intro A x
  obtain ⟨y, rfl⟩ := (equivOfIso e.symm A).surjective x
  exact map_mem_red (T := Set.univ) e.inv (fun _ _ => trivial) (h y)

variable [OriginData] [CurveLaw] (d) [Fintype d]

public lemma proper : Proper (toPt (EP d)) :=
  index_induction (fun d => Proper (toPt (EP d))) (fun _ _ _ => .of_isIso _)
    (fun _ _ _ i ih => (CurveLaw.proper.base (split i)).comp ih) d

public lemma reduced : Reduced (EP d) := by
  apply index_induction (fun d => Reduced (EP d)) _ _ d
  · intro _ _ _
    apply of_iso (asIso (toPt _))
    intro A x
    rw [mem_red]
    refine FLocal.of_forall fun {_} _ =>
      ⟨baseAlg K0, inferInstance, (), fun _ => trivial, fromBase _, rfl⟩
  · intro _ _ _ i ih
    exact of_iso ((split i).isoIsPullback _ _ (Space.prod.isPullback _ _))
      (CurveLaw.reduced.prod ih)

omit [Curve] [OriginData] [CurveLaw] in
private lemma finite_prod {X Y X' Y' : Space K0} {f : X ⟶ X'} {g : Y ⟶ Y'}
    (hf : FiniteMap f) (hg : FiniteMap g) : FiniteMap (Space.prod.map f g) := by
  have ha : IsPullback Space.prod.fst (Space.prod.map f (𝟙 Y)) f Space.prod.fst :=
    isPullback_of_app rfl (fun _ _ _ h e => Prod.ext h (by have := congrArg Prod.snd e; exact this))
      (fun _ x y h => ⟨(x, y.2), rfl, Prod.ext h rfl⟩)
  have hb : IsPullback Space.prod.snd (Space.prod.map (𝟙 X') g) g Space.prod.snd :=
    isPullback_of_app rfl (fun _ _ _ h e => Prod.ext (by have := congrArg Prod.fst e; exact this) h)
      (fun _ x y h => ⟨(y.1, x), rfl, Prod.ext rfl h⟩)
  exact (hf.base ha).comp (hg.base hb)

public lemma finite_mul (z : GaussianInt) (hz : z ≠ 0) : FiniteMap (mul (d := d) z) := by
  apply index_induction (fun d => FiniteMap (mul (d := d) z)) _ _ d
  · intro d _ _
    rw [show mul z = 𝟙 (EP d) from Space.hom_ext fun _ _ => funext fun i => isEmptyElim i]
    exact .of_isIso _
  · intro d _ _ i ih
    let p := Space.prod.lift (proj i) (omitAt i)
    have : IsIso p := (Space.isIso_iff_bijective _).mpr (fun _ =>
      (Equiv.funSplitAt i _).bijective)
    have e : mul z ≫ p = p ≫ Space.prod.map (eMul z) (mul z) := rfl
    rw [← Category.comp_id (mul _), ← IsIso.hom_inv_id p, ← Category.assoc, e]
    exact ((FiniteMap.of_isIso p).comp (finite_prod (CurveLaw.finite_mul z hz) ih)).comp
      (.of_isIso _)

public lemma exists_ample [AmpleAPI] :
    ∃ L : Line (EP d), Ample L ∧ L.cls = ∑ i, (theta.pull (proj i)).cls := by
  revert d
  refine index_induction _ ?_ ?_
  · intro d _ _
    have ha : IsAffine (EP d) := ⟨_, ⟨((asIso (toPt _)) ≪≫ ptIso _).symm⟩⟩
    exact ⟨Line.one _, ha.ample _, by simp⟩
  · intro d _ _ i ih
    obtain ⟨L, a, e⟩ := ih
    have h := (CurveLaw.ample.relAmple QcSepScheme.separated).pb_mul
      (a.relAmple QcSepScheme.separated) (split i)
    refine ⟨_, h.ample IsAffine.pt, ?_⟩
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i, Line.cls_mul]
    rw [← Pic.pull_cls _ L, e, map_sum]
    rfl

section Slice
variable {d} [DecidableEq d]

private noncomputable def slice (x : EP d (baseAlg K0)) (i : d) : E ⟶ EP d where
  app y j := if j = i then y else E.map (fromBase _) (x j)
  naturality f y := funext fun j => by
    change (if _ then _ else _) = E.map f (if _ then _ else _)
    split
    · rfl
    · rw [← Curve.E.map_comp, fromBase_comp]

omit [OriginData] [CurveLaw] in
private lemma propagate (P : EP d (baseAlg K0) → Prop) (s : Set (E (baseAlg K0)))
    (h : ∀ x : EP d (baseAlg K0), (∀ i, x i ∈ s) → P x)
    (step : ∀ x i, (∀ y ∈ s, P ((slice x i).app y)) → P x) : ∀ x, P x := by
  suffices ∀ (t : Finset d) x, (∀ i ∉ t, x i ∈ s) → P x from
    fun _ => this Finset.univ _ (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using h
  | @insert i t _ ih =>
    intro x hx
    refine step x i fun y hy => ih _ fun j hj => ?_
    change (if _ then y else E.map _ _) ∈ s
    split
    · exact hy
    · rw [fromBase_baseAlg, Space.map_id]
      exact hx j (by rw [Finset.mem_insert, not_or]; exact ⟨by assumption, hj⟩)

omit [OriginData] [CurveLaw] [Fintype d] in
private lemma slice_self (x : EP d (baseAlg K0)) (i : d) : (slice x i).app (x i) = x :=
  funext fun j => by simp [slice]; grind

end Slice

private lemma dense_rat : DenseRange (ratPt (X := EP d)) :=
  (proper d).finiteType.locallyFiniteType.denseRange_ratPt

public lemma dense (s : Set (E (baseAlg K0))) (hs : s.Infinite) :
    Dense (ratPt '' {x : EP d (baseAlg K0) | ∀ i, x i ∈ s}) := by
  classical
  set S := ratPt (X := EP d) '' _
  suffices ∀ x, ratPt x ∈ closure S from fun p =>
    closure_minimal (Set.range_subset_iff.mpr this) isClosed_closure (dense_rat d p)
  refine propagate _ s (fun x h => subset_closure ⟨x, h, rfl⟩) (fun x i ih => ?_)
  rw [← slice_self x i, ← ptMap_ratPt]
  have h : ratPt '' s ⊆ ptMap (slice x i) ⁻¹' closure S :=
    Set.image_subset_iff.mpr (fun _ hy => ih _ hy)
  exact closure_minimal h
    (isClosed_closure.preimage (continuous_ptMap (slice x i))) (CurveLaw.dense s hs _)

public lemma constants : Function.Surjective (algebraMap K0 (unit (EP d)).Sec) := by
  classical
  intro s
  let z : EP d (baseAlg K0) := fun _ => 0
  have h : ∀ x : EP d (baseAlg K0), s.eval x = s.eval z := by
    refine propagate _ {0} (fun x hx => by rw [show x = z from funext hx])
      (fun x i ih => ?_)
    obtain ⟨c, hc⟩ := CurveLaw.constants (s.pull (slice x i))
    have v (y : E (baseAlg K0)) : s.eval ((slice x i).app y) = c :=
      congrArg (fun t : (unit E).Sec => t.eval y) hc.symm
    rw [← ih 0 rfl, v, ← slice_self x i, v]
  refine ⟨s.eval z, sub_eq_zero.mp ((Line.one _).zero_of_dense_zeroSet _ (reduced d)
    ((dense_rat d).mono (Set.range_subset_iff.mpr fun x =>
      Sec.mem_zeroSet _ ?_ _)))⟩
  exact sub_eq_zero.mpr (h x).symm

end OAI.NumberTheory.Langlands.ED.EP
