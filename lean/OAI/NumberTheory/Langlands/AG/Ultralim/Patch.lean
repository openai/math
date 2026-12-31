module

public import OAI.NumberTheory.Langlands.AG.Ultralim
public import OAI.NumberTheory.Langlands.AG.QuasiCompact
public import OAI.NumberTheory.Langlands.AG.InvSystem.AffineLimitDefs

/-!
Taking ultralimits of points of qcqs schemes over local rings
(with no finite type assumption).
-/

public section

namespace OAI.NumberTheory.Langlands.AG.Ultralim

open _root_.CategoryTheory Space Filter IsLocalRing

variable {k : Type} [CommRing k] {I : Type} {u : Ultrafilter I}
  {A : I → CommAlgCat.{0} k} [∀ t, IsLocalRing (A t)]
  {X Y : Space k}

/-- In a qc scheme, points over local rings give a point over their product,
after restriction to a suitable element of the ultrafilter. -/
theorem assemble [IsScheme X] [CompactSpace X.Pt]
    (i : Idx u) (x : ∀ t : ind i, X (A t)) :
    ∃ (j : Idx u) (h : i ≤ j) (z : X (patch A j)),
      ∀ t : ind j, X.map (ev A j t) z = x ⟨t,h t.2⟩ := by
  classical
  have : Nonempty (ind i) := Set.nonempty_coe_sort.mpr (Filter.nonempty_of_mem i.2)
  let p (t : I) := point (x (if h : t ∈ ind i then ⟨t,h⟩ else this.some)) (closedPoint _)
  obtain ⟨q,_,hq⟩ := isCompact_univ.ultrafilter_le_nhds (u.map p) (by simp)
  obtain ⟨c,hc⟩ := Chart.cover q
  have hu : p ⁻¹' c.range ∈ u := hq (c.isOpen_range.mem_nhds hc)
  let j : Idx u := .toDual ⟨ind i ∩ p ⁻¹' c.range, Filter.inter_mem i.2 hu⟩
  let h : i ≤ j := Set.inter_subset_left
  have hl (t : ind j) : ∃ z, c.ι.app z = x ⟨t,h t.2⟩ := by
    apply c.openImm.exists_lift_localRing
    rw [c.range_ptMap]
    have hm : p t ∈ c.range := t.2.2
    unfold p at hm
    rw [dite_eq_left (show t.val ∈ ind i from h t.2)] at hm
    exact hm
  choose z hz using hl
  let g : c.A ⟶ patch A j := CommAlgCat.ofHom (AlgHom.pi fun t => (z t).hom)
  refine ⟨j,h,c.ι.app g,fun t => ?_⟩
  erw [← c.ι.naturality]
  exact hz t

/-- Relative version of `assemble`. -/
theorem assemble_over {f : X ⟶ Y} (hr : Representable f) (hq : QuasiCompact f)
    (i : Idx u) (x : ∀ t : ind i, X (A t)) (y : Y (patch A i))
    (he : ∀ t : ind i, f.app (x t) = Y.map (ev A i t) y) :
    ∃ (j : Idx u) (h : i ≤ j) (z : X (patch A j)), f.app z = Y.map (res A h) y ∧
      ∀ t : ind j, X.map (ev A j t) z = x ⟨t,h t.2⟩ := by
  let P := pb f (ofPoint y)
  have : IsScheme P := hr (pb.isPullback ..)
  have : CompactSpace P.Pt := (hq (pb.isPullback ..)).compact
  let pt (t : ind i) : P (A t) := ⟨(x t, ev A i t), he t⟩
  obtain ⟨j,h,z,hz⟩ := assemble i pt
  refine ⟨j,h,z.1.1, z.2.trans ?_, fun t => congrArg (fun w => w.1.1) (hz t)⟩
  have e (t : ind j) : z.1.2 ≫ ev A j t = ev A i ⟨t,h t.2⟩ :=
    congrArg (fun w => w.1.2) (hz t)
  have eq : Eq (res A h) z.1.2 := by
    symm
    ext a t
    exact ConcreteCategory.congr_hom (e t) a
  rw [← eq]
  rfl

variable [QcqsScheme X]

/-- Uniqueness up to shrinking, by quasi-separatedness. -/
theorem assemble_uniq (i : Idx u) (x x' : X (patch A i))
    (h : ∀ t : ind i, X.map (ev A i t) x = X.map (ev A i t) x') :
    ∃ (j : Idx u) (e : i ≤ j), X.map (res A e) x = X.map (res A e) x' := by
  obtain ⟨j,e,z,hz,-⟩ := assemble_over (representable _)
    (QcqsScheme.quasiSeparated (X := X)).diagonal i (fun t => X.map (ev A i t) x)
    ⟨(x,x'), rfl⟩ (fun t => Subtype.ext (Prod.ext rfl (h t)))
  have h1 : z = X.map (res A e) x := congrArg (fun w => w.1.1) hz
  have h2 : z = X.map (res A e) x' := congrArg (fun w => w.1.2) hz
  exact ⟨j,e,h1.symm.trans h2⟩

theorem assemble_equal {i j : Idx u} (x : X (patch A i)) (x' : X (patch A j))
    (h : ∀ (t : I) (hi : t ∈ ind i) (hj : t ∈ ind j),
      X.map (ev A i ⟨t,hi⟩) x = X.map (ev A j ⟨t,hj⟩) x') :
    X.map (push A i) x = X.map (push A j) x' := by
  obtain ⟨k,e,f⟩ := exists_ge_ge i j
  obtain ⟨l,a,hx⟩ := assemble_uniq k (X.map (res A e) x) (X.map (res A f) x')
    (fun t => by rw [← X.map_comp, ← X.map_comp, res_ev, res_ev]; exact h ..)
  simpa only [← X.map_comp, Category.assoc, res_push] using congrArg (X.map (push A l)) hx

/-- From points at varying stages, a point over the ultraproduct at the limit. -/
theorem assemble_limit {ι : Type} [Preorder ι] {s : InvSystem k ι} {L : Space k}
    {π : (i : ι) → L ⟶ s.obj i} (hs : s.IsAffineLimit π)
    (stage : I → ι) (hu : ∀ i, ∀ᶠ t in u, i ≤ stage t)
    (x : ∀ t, s.obj (stage t) (A t)) :
    ∃ z : L (atU u A), ∀ i, ∃ (j : Idx u) (y : s.obj i (patch A j)),
      (s.obj i).map (push A j) y = (π i).app z ∧
      ∀ (t : ind j) (e : i ≤ stage t),
        (s.obj i).map (ev A j t) y = (s.map e).app (x t) := by
  let tail (i : ι) : Idx u := .toDual ⟨_,hu i⟩
  have := hs.stage
  choose j h y hy using fun (i : ι) => assemble (tail i) (fun t =>
    (s.map (show i ≤ stage t from t.2)).app (x t))
  let w (i : ι) := (s.obj i).map (push A (j i)) (y i)
  have hw {a b : ι} (e : a ≤ b) : (s.map e).app (w b) = w a := by
    unfold w
    rw [Hom.naturality]
    apply assemble_equal
    intro t ht ht'
    rw [← Hom.naturality, hy, hy, ← comp_app, s.map_trans]
  obtain ⟨z,hz⟩ := hs.lift w hw
  exact ⟨z, fun i => ⟨j i,y i,(hz i).symm,fun t _ => hy i t⟩⟩

end OAI.NumberTheory.Langlands.AG.Ultralim
