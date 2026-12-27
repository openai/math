module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Laurent.Model.Prefix

/-!
# Splitting on streams

Given integers k_v, the projection from joint Laurent tails
(starting at k_v) to Y is split epi if total k is low,
split mono if total k is high.

We work first on the full streams; then cut to finite rectangles
for `Overflow`. Finally tameness of the constructions.
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open BSD.Depth BSD.Depth.DSeq
open BSD.P4 Laurent Wide

noncomputable section

namespace BSD.P4.Spec.Flood

variable {V : Type}
variable {C : Type*} [Category* C] [Preadditive C]
  [∀ a b : C, TopologicalSpace (a ⟶ b)] [IsTopCat C]
variable {s : Finset V}

section Split

variable {X : Wide V C} {c : X.Coords}
variable (M : Model c s 0) (F : X.Frame)

private def mark (k : s → ℤ) : Pole V :=
  ∑ v : s, Finsupp.single v.1 (-(k v : ℝ))

variable (k : s → ℤ)

private lemma mark_inside (v : s) : (k v : ℝ) = -(mark k) v := by
  classical
  rw [mark, Finsupp.finsetSum_apply, Finset.sum_eq_single v]
  · simp
  · intro w _ h
    rw [Finsupp.single_apply, _root_.ite_eq_right (Subtype.val_injective.ne h)]
  · simp

private lemma mark_out {v} (h : v ∉ s) : mark k v = 0 := by
  classical
  rw [mark, Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro w _
  rw [Finsupp.single_apply, _root_.ite_eq_right (ne_of_mem_of_not_mem w.2 h)]

private lemma degree : deg (mark k) = -((∑ v, k v : ℤ) : ℝ) := by
  classical
  unfold mark
  induction (Finset.univ : Finset s) using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih =>
    rw [Finset.sum_insert h, Finset.sum_insert h, deg_add, deg_single, ih,
      Int.cast_add, neg_add]

public structure Safe : Prop where
  ceiling : X.ceil ≤ M.H
  floor : -X.floor ≤ M.H

private lemma rim (safe : Safe M) (hk : ∑ v, k v ≤ -M.H) : M.Edge (mark k) k where
  high := safe.ceiling.trans (by rw [degree]; norm_cast; omega)
  closed _ h := mark_out k h
  edge := mark_inside k

/-- If total k is low: section supported on the k tails. -/
public def lo (safe : Safe M) (hk : ∑ v, k v ≤ -M.H) : M.Y ⟶ X.LA s :=
  (M.tailSplit F (rim M k safe hk)).s ≫ (X.LA s).incl _

private lemma split_epi (safe : Safe M) (hk : ∑ v, k v ≤ -M.H) :
    let q := lo M F k safe hk
    q ≫ M.proj = 𝟙 _ ∧ ∀ i j, q i j ≠ 0 → M.here k i := by
  let t := M.tailSplit F (rim M k safe hk)
  dsimp only [lo]
  constructor
  · rw [Category.assoc]
    exact t.s_p
  · intro i j h
    exact (comp_mask_eq_self_iff _ (M.here k) (t.s ≫ (X.LA s).incl _)).mp
      (by rw [mask, Category.assoc, incl_proj_assoc]) h

public lemma lo_deep (safe : Safe M) (hk : ∑ v, k v ≤ -M.H) (i j)
    (hj : M.H ≤ M.Y.d j) (hle : ∀ v, k v ≤ M.Y.d j) :
    lo M F k safe hk i j = M.sec i j := by
  cases j with
  | none => exact (M.pos.not_ge hj).elim
  | some x =>
    have eq : M.Y.ιCore (some x) ≫ lo M F k safe hk = M.Y.ιCore (some x) ≫ M.sec := by
      rw [lo, M.tailSplit_s_some_assoc F _ x (hle _), ιCore_incl, M.sec_col]
    have := ent_congr eq i ()
    rwa [ιCore_comp_apply, ιCore_comp_apply] at this

private structure Splice (v : s) (l : s → ℤ) : Prop where
  low : X.Low (mark k)
  lt : l ≤ k
  bump : Bump v.val (mark k) (mark l)
  edge : M.Edge (mark l) l

open Classical in
private def swelling (v : s) (w : s) :=
  k w - (if w = v then (∑ u, k u) + M.H else 0)

/-- If total k is high we may make it low by changing just one place. -/
private lemma swell (safe : Safe M) (v : s) (hk : M.H ≤ ∑ w, k w) :
    Splice M k v (swelling M k v) := by
  classical
  let t := (∑ w, k w) + M.H
  have hn := M.pos.le
  have ht : 0 ≤ t := add_nonneg (hn.trans hk) hn
  let l (w) := k w - (if w = v then t else 0)
  have lt : l ≤ k := fun w => sub_le_self _ (by split; exact ht; exact le_rfl)
  have away (u : V) (h : u ≠ v) : mark k u = mark l u := by
    by_cases hu : u ∈ s
    · have : l ⟨u, hu⟩ = k ⟨u, hu⟩ := by
        simp [l, show (⟨u, hu⟩ : s) ≠ v from fun e => h (congrArg Subtype.val e)]
      apply neg_injective
      rw [← mark_inside k ⟨u, hu⟩, ← mark_inside l ⟨u, hu⟩, this]
    · rw [mark_out _ hu, mark_out _ hu]
  change Splice M k v l
  refine ⟨?_, lt, ⟨fun u => ?_, away _⟩, rim M l safe ?_⟩
  · unfold Data.Low
    rw [degree]
    have := safe.floor.trans (Int.cast_le.mpr hk)
    linarith
  · by_cases h : u = v
    · subst u
      rw [← neg_le_neg_iff, ← mark_inside k v, ← mark_inside l v]
      exact Int.cast_le.mpr (lt v)
    · exact (away u h).le
  · simp [l, Finset.sum_sub_distrib, t]

section

variable (v : s) {l : s → ℤ} (h : Splice M k v l)

/-- Recovery from expansion at high pole -l, reading just heads below k. -/
private def recovery : X.LA s ⟶ core (X.E (mark l)) :=
  σπ _ v ≫ (c.band v).proj (l v) (k v) ≫ coreMap
    (F.detect' h.low h.edge.high h.bump (h.edge.edge v) (mark_inside k v)).retraction

private lemma recovery_spec :
    let r := recovery M F k v h
    c.expandAll s h.edge.high ≫ r = 𝟙 _ ∧
      ∀ i, M.here k i → (X.LA s).ιCore i ≫ r = 0 := by
  dsimp only [recovery]
  constructor
  · let d := F.detect' h.low h.edge.high h.bump (h.edge.edge v) (mark_inside k v)
    rw [c.expandAll_σπ_assoc, c.expand_proj_assoc v h.edge.high (h.edge.edge v).le,
      coreMap_comp, d.id, coreMap_id]
  · intro i hi
    have hcol : DSeq.Hom.Allows ((X.LA s).ιCore i ≫ σπ _ v) 0 (k v) := by
      intro j _ h _
      have : (⟨v, j⟩ : (X.LA s).ι) = i := by_contra fun ne => h (by
        rw [comp_σπ_apply, ιCore_apply]
        simp [ne])
      subst i
      exact hi
    rw [← Category.assoc, ← Category.assoc,
      ((c.band v).proj_zero (hcol.mono le_rfl (h.lt v))).mpr hcol, Limits.zero_comp]

private def hiOf : M.Y ⟶ X.LA s :=
  (M.tailSplit F h.edge).s ≫ (X.LA s).incl _ ≫
    (𝟙 _ - recovery M F k v h ≫ c.expandAll s h.edge.high)

private lemma hiOf_spec (i) (hi : M.here k i) :
    (X.LA s).ιCore i ≫ M.proj ≫ hiOf M F k v h = (X.LA s).ιCore i := by
  obtain ⟨recovers, kills⟩ := recovery_spec M F k v h
  let q := hiOf M F k v h
  let z := 𝟙 _ - recovery M F k v h ≫ c.expandAll s h.edge.high
  have on_tail : (X.LA s).incl (M.here l) ≫ M.proj ≫ q = (X.LA s).incl _ ≫ z := by
    rw [← Category.assoc]
    refine (M.tailSplit F h.edge).factor_p _ ?_
    rw [M.tailIn_incl_assoc]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
      recovers, Category.id_comp, sub_self]
  calc
    _ = (X.LA s).ιCore i ≫ z := by
      rw [← ιCore_incl _ (M.here l) ⟨i, (h.lt i.1).trans hi⟩,
        Category.assoc, on_tail, Category.assoc]
    _ = (X.LA s).ιCore i := by
      unfold z
      rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
        kills i hi, Limits.zero_comp, sub_zero]

end

/-- If total k is high: left inverse on k tails.

Enlarge to l, giving Y as quotient of l tails by sections.
Use detection at one place to split off the sections by reading
just the extra coordinates. -/
public def hi (v : s) (safe : Safe M) (hk : M.H ≤ ∑ w, k w) : M.Y ⟶ X.LA s :=
  hiOf M F k v (swell M k safe v hk)

private lemma split_mono (v : s) (safe : Safe M) (hk : M.H ≤ ∑ w, k w) (i) (h : M.here k i) :
    (X.LA s).ιCore i ≫ M.proj ≫ hi M F k v safe hk = (X.LA s).ιCore i :=
  hiOf_spec M F k v _ i h

public lemma hi_deep (v : s) (safe : Safe M) (hk : M.H ≤ ∑ w, k w) (i j)
    (hj : M.H ≤ M.Y.d j) (hle : ∀ v, k v ≤ M.Y.d j) :
    hi M F k v safe hk i j = M.sec i j := by
  have h : M.Y.ιCore j ≫ hi M F k v safe hk = M.Y.ιCore j ≫ M.sec := by
    cases j with
    | none => exact (M.pos.not_ge hj).elim
    | some x =>
      rw [← M.sec_proj_assoc (hi M F k v safe hk), M.sec_col_assoc, M.sec_col,
        split_mono M F k v safe hk x.1 (hle _)]
  have := ent_congr h i ()
  rwa [ιCore_comp_apply, ιCore_comp_apply] at this

/-! ## Finite rectangles -/

variable (d : ℤ)

private lemma within (S : Shape) (p : S.ι → Prop) (a b : ℤ)
    (h : ∀ i, p i → a ≤ S.d i ∧ S.d i < b) :
    ∃ t : Finset S.ι, ∀ i, i ∈ t ↔ p i := by
  have e : {i | p i}.Finite := Set.Finite.subset
    (show {i | (S.d i).natAbs ≤ a.natAbs + b.natAbs}.Finite from S.finite _)
    (fun i hi => by have := h i hi; simp only [_root_.Set.mem_ofPred]; omega)
  exact ⟨_, fun _ => e.mem_toFinset⟩

private lemma entry_sum {U Z W : DSeq C} (f : U ⟶ Z) (g : Z ⟶ W) (t : Finset Z.ι)
    (i j) (h : ∀ l ∉ t, f l i ≫ g j l = 0) :
    ∑ l ∈ t, f l i ≫ g j l = (f ≫ g) j i :=
  (hasSum_sum_of_ne_finset_zero h).unique (f.hasSum g j i)

/-- Epi on finite rectangle of projection: truncating the section gives
a section of the rectangle. (In this direction the k_v ≤ d assumption
is not even needed, since we don't need to descend the section.) -/
public lemma low (safe : Safe M) (hd : M.H ≤ d) (hk : ∑ v, k v ≤ -M.H) :
    ∃ t : Finset (X.LA s).ι,
      (∀ i, i ∈ t ↔ M.here k i ∧ (X.LA s).d i < d) ∧
      ∀ j j', M.Y.d j < d → M.Y.d j' < d →
        (∑ i ∈ t, lo M F k safe hk i j ≫ M.proj j' i) = Mat.id M.Y j' j := by
  obtain ⟨t, ht⟩ := within (X.LA s).toShape
    (fun i => M.here k i ∧ (X.LA s).d i < d) (-M.cost k) d (fun i hi =>
      ⟨(abs_le.mp (M.abs_le_cost i.1)).1.trans hi.1, hi.2⟩)
  let q := lo M F k safe hk
  obtain ⟨eq, hq⟩ := split_epi M F k safe hk
  refine ⟨t, ht, fun j j' _ hj => ?_⟩
  refine (entry_sum q M.proj t j j' ?_).trans (ent_congr eq j' j)
  intro i hi
  by_cases hz : q i j = 0
  · rw [hz, Limits.zero_comp]
  · have hx : d ≤ (X.LA s).d i :=
      le_of_not_gt (fun ih => hi ((ht i).mpr ⟨hq i j hz, ih⟩))
    have : M.proj j' i = 0 :=
      by_contra fun e => hj.not_ge (M.proj_allows hd e hx)
    rw [this, Limits.comp_zero]

/-- Mono on finite rectangle of projection: left inverse truncates. -/
public lemma high (v : s) (safe : Safe M) (hd : M.H ≤ d) (hle : ∀ v, k v ≤ d)
    (hk : M.H ≤ ∑ v, k v) :
    ∃ t : Finset M.Y.ι, (∀ j, j ∈ t ↔ M.Y.d j < d) ∧
      ∀ i i', (M.here k i ∧ (X.LA s).d i < d) →
        (M.here k i' ∧ (X.LA s).d i' < d) →
          (∑ j ∈ t, M.proj j i ≫ hi M F k v safe hk i' j) = Mat.id (X.LA s) i' i := by
  obtain ⟨t, ht⟩ := within M.Y.toShape (fun j => M.Y.d j < d) 0 d
    (fun j hj => ⟨M.Y_nonneg j, hj⟩)
  refine ⟨t, ht, fun i i' hi hi' => ?_⟩
  have e := ent_congr (split_mono M F k v safe hk i hi.1) i' ()
  rw [ιCore_comp_apply, ιCore_apply] at e
  refine (entry_sum _ _ t _ _ ?_).trans e
  intro j hj
  have dj : d ≤ M.Y.d j := le_of_not_gt (mt (ht j).mpr hj)
  have pos := M.pos.trans_le hd
  have u := hi_deep M F k v safe hk i' j (hd.trans dj) (fun w => (hle w).trans dj)
  have : M.sec i' j = 0 := by_contra fun h => hi'.2.not_ge (M.sec_allows pos h dj)
  rw [u, this, Limits.comp_zero]

end Split

/-! ## Uniform control -/

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Bound
variable {I : Type} {h : V → ℝ} {u : I → ℝ}
  {X : I → Wide V C} {c : ∀ i, (X i).Coords}
  {M : ∀ i, Model (c i) s 0} {F : ∀ i, (X i).Frame}
  {T : TameSys C} [T.Law]
  (hM : Model.Tame T h u M) (hF : Frame.Tame T h u F)
  {k : I → s → ℤ} (mk : ∀ v, Moderate u (fun i => k i v))

include mk

private lemma small : SmallPole h u (fun i => mark (k i)) := by
  classical
  unfold mark
  induction (Finset.univ : Finset s) using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero ..
  | insert a _ ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact .add (.single (.const ..) (mk a).neg) ih

include hM

omit [T.Law] in
private lemma small_swell (v w : s) :
    Moderate u (fun i => swelling (M i) (k i) v w) := by
  classical
  have mt : Moderate u (fun i => ∑ x, (k i x : ℝ)) := by
    induction (Finset.univ : Finset s) using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact .const ..
    | insert a _ ha ih => simp_rw [Finset.sum_insert ha]; exact (mk a).add ih
  by_cases hw : w = v
  · simp only [swelling, _root_.ite_eq_left hw, Int.cast_sub, Int.cast_add, Int.cast_sum]
    exact (mk w).sub (mt.add hM.mH)
  · simp only [swelling, _root_.ite_eq_right hw, sub_zero]
    exact mk w

include hF

public lemma lo_tame (safe : ∀ i, Safe (M i)) (hk : ∀ i, ∑ v, k i v ≤ -(M i).H) :
    DSeq.Tame T u (fun i => lo (M i) (F i) (k i) (safe i) (hk i)) :=
  (hM.tailSplit hF (small mk) _).s.comp (.incl hM.LA _)

private lemma hiOf_tame (v : s) {l : I → s → ℤ} (ml : ∀ w, Moderate u (fun i => l i w))
    (e : ∀ i, Splice (M i) (k i) v (l i)) :
    DSeq.Tame T u (fun i => hiOf (M i) (F i) (k i) v (e i)) := by
  have mv : Moderate u (fun _ => h (v : V)) := .const ..
  have areas : RTame T (fun p : Σ _ : I, s => u p.1) (fun p => (X p.1).areas s p.2) :=
    ((hM.obj.reindex Sigma.fst).band ((hM.ms.comp Sigma.fst).mem (fun p => p.2.2))).LA
  have det := hF.here.detect' mv (small mk) (small ml)
    (fun i => (e i).low) (fun i => (e i).edge.high) (fun i => (e i).bump)
    (fun i => (e i).edge.edge v) (fun i => mark_inside (k i) v)
  have hr : DSeq.Tame T u (fun i => recovery (M i) (F i) (k i) v (e i)) :=
    ((DSeq.Tame.σπ hM.LA areas).reindex (fun i => ⟨i, v⟩)).comp
      (((hM.coords.band mv).proj (ml v) (mk v)).comp
        (.coreMap ((hM.obj.here.band mv).B (ml v) (mk v))
          (hM.obj.here.E (small ml) (fun i => (e i).edge.high)) det))
  exact (hM.tailSplit hF (small ml) _).s.comp ((DSeq.Tame.incl hM.LA _).comp
    ((DSeq.Tame.id hM.LA).sub (hr.comp (hM.coords.expandAll hM.ms (small ml) _))))

public lemma hi_tame (v : s) (safe : ∀ i, Safe (M i)) (hk : ∀ i, (M i).H ≤ ∑ v, k i v) :
    DSeq.Tame T u (fun i => hi (M i) (F i) (k i) v (safe i) (hk i)) :=
  hiOf_tame hM hF mk v (small_swell hM mk v) _

end BSD.P4.Spec.Flood

end
end OAI.NumberTheory.BirchSwinnertonDyer
