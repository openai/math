module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Cell.Rows
public import OAI.NumberTheory.Langlands.BlochKato.TP.DC.Hom.Augment

/-!
# One-axis and augmentation lemmas
-/

@[expose] public section

noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.BlochKato.TP
namespace Cell

variable {R : Type} [Ring R] {ι : Type}

open DC Finset

variable (C : Cell R ι)

section Edge

variable [LinearOrder ι]

@[simp] theorem hor_empty (x : C.cochains) : C.hor x ∅ = 0 := by simp [hor_apply]

theorem hor_singleton (x : C.cochains) (i : ι) :
    C.hor x {i} = (C.arr (empty_subset {i})).f (x ∅) := by
  have h : sign {i} i = 1 := by simp [sign, filter_singleton]
  rw [hor_apply, sum_singleton, h, one_smul]
  exact C.arr_congr (by simp) _ _ x

@[simp] theorem total_d_empty (x : C.cochains) :
    C.total.d x ∅ = (C.full ∅).d (x ∅) := by simp [total_d]

theorem total_d_singleton (x : C.cochains) (i : ι) :
    C.total.d x {i} = (C.arr (empty_subset {i})).f (x ∅) - (C.full {i}).d (x {i}) := by
  simp [total_d, hor_singleton, sub_eq_add_neg]

/-- Projection to the edge in direction i out of ∅. -/
def edge (i : ι) : C.total ⟶d (C.arr (empty_subset {i})).fiber where
  f := (LinearMap.proj ∅).prod (-LinearMap.proj {i})
  d_f x := by
    rw [DC.Hom.fiber_d]
    simp [total_d_singleton, sub_eq_add_neg]
  p_f n x := by rw [DC.Hom.fiber_p]; simp

@[simp] theorem edge_f (i : ι) (x) : (C.edge i).f x = (x ∅, -x {i}) := rfl

theorem edge_surjective (i : ι) : Surjective (C.edge i).f := by
  rintro ⟨x, y⟩
  refine ⟨Pi.single ∅ x + Pi.single {i} (-y), ?_⟩
  simp

theorem edge_bijective (i : ι)
    (h : ∀ s, C.live s → s = ∅ ∨ s = {i}) : Bijective (C.edge i).f := by
  refine ⟨?_, C.edge_surjective i⟩
  intro x y e
  rw [edge_f, edge_f, Prod.mk.injEq, neg_inj] at e
  funext s
  by_cases hs : C.live s
  · rcases h s hs with rfl | rfl
    · exact e.1
    · exact e.2
  · exact (C.dead hs).elim ..

def edgeLive (i : ι) (h : C.live ∅) (k : C.live {i}) :
    C.total ⟶d (C.res (empty_subset {i}) h k).fiber :=
  ((C.arr (empty_subset {i})).fiberMap _ (padEval _ h) (padEval _ k)
    (fun x ↦ (C.arr_f _ h k x).symm)).comp (C.edge i)

theorem edgeLive_f (i : ι) (h : C.live ∅) (k : C.live {i}) (x) :
    (C.edgeLive i h k).f x = (x ∅ ⟨h⟩, -x {i} ⟨k⟩) := rfl

theorem edgeLive_bijective (i : ι) (h : C.live ∅) (k : C.live {i})
    (hh : ∀ s, C.live s → s = ∅ ∨ s = {i}) :
    Bijective (C.edgeLive i h k).f := by
  exact ((padEval_bijective (C.X ∅) h).prodMap (padEval_bijective (C.X _) k)).comp
    (C.edge_bijective i hh)

end Edge

/-! Delete or contract an axis. -/

variable (i : ι)

theorem convex_avoid : FaceConvex (fun s : Finset ι ↦ i ∉ s) :=
  fun _ b _ hu ht ↦ hu (b ht)

/-- Lower side: faces s not containing i. -/
@[instance_reducible] def side0 : Cell R ι := C.cut _ (convex_avoid i)

@[simp] theorem side0_live (s) :
    (C.side0 i).live s ↔ C.live s ∧ i ∉ s := .rfl

section

variable [DecidableEq ι]

theorem mono_insert : Monotone (insert i : Finset ι → Finset ι) :=
  fun _ _ h ↦ insert_subset_insert i h

/-- Upper side: faces s not containing i with values pulled back from `insert i s`. -/
@[instance_reducible] def side1 : Cell R ι :=
  (C.pull _ (mono_insert i)).cut _ (convex_avoid i)

@[simp] theorem side1_live (s) :
    (C.side1 i).live s ↔ C.live (insert i s) ∧ i ∉ s := .rfl

/-- Restriction between sides. -/
def axis : C.side0 i ⟶c C.side1 i :=
  (C.pullArr monotone_id (mono_insert i) (fun _ ↦ subset_insert _ _)).cut _
    (convex_avoid i)

def side0At (s) : C.full s ⟶d (C.side0 i).full s :=
  C.cutAt (convex_avoid i) s

def side1At (s) : C.full (insert i s) ⟶d (C.side1 i).full s :=
  (C.pull _ (mono_insert i)).cutAt (convex_avoid i) s

omit [DecidableEq ι] in
theorem side0At_bijective (s) (hs : i ∉ s) : Bijective (C.side0At i s).f :=
  C.cutAt_bijective (convex_avoid i) hs

theorem side1At_bijective (s) (hs : i ∉ s) : Bijective (C.side1At i s).f :=
  (C.pull _ (mono_insert i)).cutAt_bijective (convex_avoid i) hs

theorem axis_map (s) (x) :
    ((C.axis i).map s).f ((C.side0At i s).f x) =
      (C.side1At i s).f ((C.arr (subset_insert i s)).f x) :=
  (C.pullArr monotone_id (mono_insert i) (fun _ ↦ subset_insert _ _)).cut_map
    (convex_avoid i) s x

theorem axis_app (s h k) :
    (C.axis i).app s h k = C.res (subset_insert i s) h.1 k.1 := by
  apply DC.Hom.ext_apply
  intro x
  let y : C.full s := fun _ ↦ x
  calc
    _ = ((C.axis i).map s).f ((C.side0At i s).f y) ⟨k⟩ := rfl
    _ = (C.arr (subset_insert i s)).f y ⟨k.1⟩ := by rw [axis_map]; rfl
    _ = _ := C.arr_f _ h.1 _ y

end

variable [LinearOrder ι]

/-- We carry out the axis identification via rows. Auxiliary version which
permits rewriting the face-reindexing functions wholesale. -/
theorem axis_aux
    (u v : Finset ι → Finset ι) (p : Finset ι → Prop)
    (hu : Monotone u) (hv : Monotone v) (h : u ≤ v) (hp : FaceConvex p)
    (eu : u = (∅ ∪ ·)) (ev : v = ({i} ∪ ·))
    (ep : p = fun s : Finset ι ↦ (s : Set ι) ⊆ ({i} : Set ι)ᶜ) :
    ∃ f : C.total ⟶d ((C.pullArr hu hv h).cut p hp).total.fiber,
      Bijective f.f ∧
      (∀ x s k, (f.f x).1 s ⟨k⟩ = x (u s) ⟨k.1⟩) ∧
      (∀ x s k, (f.f x).2 s ⟨k⟩ = -(sign s i • x (v s) ⟨k.1⟩)) := by
  subst u v p
  let a := ({i} : Set ι)ᶜ
  have h0 : (C.rows a).live ∅ := by simp
  have h1 : (C.rows a).live {i} := by simp [a]
  have hb := (C.rows a).edgeLive_bijective i h0 h1 (by
    intro s hs
    rw [← subset_singleton_iff, ← coe_subset]
    simpa [a] using hs)
  refine ⟨((C.rows a).edgeLive i h0 h1).comp (C.toRows a),
    hb.comp (C.toRows_bijective a), ?_, ?_⟩
  · intro x s k
    change shuffle ∅ s • x _ ⟨k.1⟩ = _
    rw [shuffle_empty, one_smul]
  · intro x s k
    change -(shuffle {i} s • x _ ⟨k.1⟩) = _
    rw [shuffle_singleton]

theorem exists_axis :
    ∃ f : C.total ⟶d (C.axis i).total.fiber,
      Bijective f.f ∧
      (∀ x s k, (f.f x).1 s ⟨k⟩ = x s ⟨k.1⟩) ∧
      (∀ x s k, (f.f x).2 s ⟨k⟩ = -(sign s i • x (insert i s) ⟨k.1⟩)) := by
  refine C.axis_aux i _ _ _ monotone_id (mono_insert i) (fun s ↦ subset_insert i s)
    (convex_avoid i) (funext fun _ ↦ (empty_union _).symm)
    (funext fun _ ↦ (singleton_union ..).symm) ?_
  funext s; apply propext
  exact ⟨fun h _ hs e ↦ h ((show _ = i from e) ▸ (show _ ∈ s from hs)),
    fun h hs ↦ h hs rfl⟩

/-- Split the total complex as fiber of the restriction along axis i. -/
def splitAxis : C.total ⟶d (C.axis i).total.fiber := (C.exists_axis i).choose

theorem splitAxis_bijective : Bijective (C.splitAxis i).f :=
  (C.exists_axis i).choose_spec.1

theorem splitAxis_quasi : (C.splitAxis i).Quasi :=
  DC.Hom.quasi_of_bijective _ (C.splitAxis_bijective i)

theorem splitAxis_fst (x s k) : ((C.splitAxis i).f x).1 s ⟨k⟩ = x s ⟨k.1⟩ :=
  (C.exists_axis i).choose_spec.2.1 x s k

theorem splitAxis_snd (x s k) :
    ((C.splitAxis i).f x).2 s ⟨k⟩ = -(sign s i • x (insert i s) ⟨k.1⟩) :=
  (C.exists_axis i).choose_spec.2.2 x s k

/-- Vanishing criterion on total axis map. -/
theorem van_iff_axis (n) :
    C.total.Van n ↔ (C.axis i).total.cone.Van (n-1) := by
  rw [(C.splitAxis_quasi i).van, DC.Hom.fiber_van]

/-- If restrictions in one direction are quasi-isomorphisms, the
total complex is acyclic. -/
theorem van_of_axis (h : ∀ s, i ∉ s → (C.arr (subset_insert i s)).Quasi) (n) :
    C.total.Van n := by
  have hq : (C.axis i).total.Quasi := by
    apply Hom.total_quasi
    intro s
    by_cases hs : i ∈ s
    · apply Hom.map_quasi_of_same
      · simp [hs]
      · intro k; exact (k.2 hs).elim
    · exact (DC.Hom.quasi_congr _ _ _ _ (C.axis_map i s)
        (DC.Hom.quasi_of_bijective _ (C.side0At_bijective i s hs))
        (DC.Hom.quasi_of_bijective _ (C.side1At_bijective i s hs))).mp (h s hs)
  exact (C.van_iff_axis i n).mpr (DC.Hom.quasi_iff _ |>.mp hq _)

theorem van_of_axis_live
    (h : ∀ s, i ∉ s → (C.live s ↔ C.live (insert i s)))
    (hq : ∀ s, i ∉ s → ∀ k k', (C.res (subset_insert i s) k k').Quasi)
    (n) : C.total.Van n := by
  have t : (C.axis i).total.Quasi := by
    apply Hom.total_quasi_of_same
    · intro s
      by_cases hs : i ∈ s
      · simp [hs]
      · simp [hs, h s hs]
    · intro s k k'
      rw [axis_app]; exact hq s k.2 _ _
  exact (C.van_iff_axis i n).mpr (DC.Hom.quasi_iff _ |>.mp t _)

/-! Comparing a kernel with the total complex. -/

section

variable {K : DC R} (u : K ⟶d (C.side0 i).total)
variable (h : ∀ x, (C.axis i).total.f (u.f x) = 0)

/-- Augment from a kernel of the total axis map. For kernel diagrams,
take `u := f.total` and use `Cell.total_ses` for the SES premise. -/
def augment (h : ∀ x, (C.axis i).total.f (u.f x) = 0) : K ⟶d C.total :=
  ((C.splitAxis i).inv (C.splitAxis_bijective i)).comp ((C.axis i).total.intoFiber u h)

theorem splitAxis_augment (x) :
    (C.splitAxis i).f ((C.augment i u h).f x) = (u.f x, 0) := by simp [augment]

theorem augment_out (x s) (hs : i ∉ s) (k) :
    (C.augment i u h).f x s ⟨k⟩ = u.f x s ⟨⟨k, hs⟩⟩ := by
  rw [← C.splitAxis_fst i ((C.augment i u h).f x) s ⟨k, hs⟩, splitAxis_augment]

theorem augment_in (x s) (hs : i ∈ s) :
    (C.augment i u h).f x s = 0 := by
  obtain ⟨t, ht, rfl⟩ : ∃ t, i ∉ t ∧ insert i t = s :=
    ⟨s.erase i, by simp, insert_erase hs⟩
  funext ⟨k⟩
  have e := C.splitAxis_snd i ((C.augment i u h).f x) t ⟨k, ht⟩
  rw [splitAxis_augment] at e
  exact (alt_eq_zero ..).mp (neg_eq_zero.mp e.symm)

theorem augment_quasi (s : SES u.f (C.axis i).total.f) :
    (C.augment i u s.zero).Quasi := by
  apply DC.Hom.Quasi.of_comp_left (g := C.splitAxis i) _ (C.splitAxis_quasi i)
  have e : (C.splitAxis i).comp (C.augment i u s.zero) = (C.axis i).total.intoFiber u s.zero :=
    DC.Hom.ext_apply (C.splitAxis_augment i u s.zero)
  rw [e]
  exact DC.Hom.intoFiber_quasi _ _ s

end

/-- Cokernel comparison; use the split formula to compute. -/
def toCoker {K : DC R} (u : (C.side1 i).total ⟶d K)
    (h : ∀ x, u.f ((C.axis i).total.f x) = 0) :
    C.total ⟶d K.shift (-1) :=
  (((C.axis i).total.fromCone u h).shift (-1)).comp (C.splitAxis i)

theorem toCoker_f {K : DC R} (u : (C.side1 i).total ⟶d K) (h) (x) :
    (C.toCoker i u h).f x = u.f ((C.splitAxis i).f x).2 := rfl

theorem toCoker_quasi {K : DC R} (u : (C.side1 i).total ⟶d K)
    (s : SES (C.axis i).total.f u.f) :
    (C.toCoker i u s.zero).Quasi :=
  DC.Hom.Quasi.comp ((DC.Hom.quasi_shift _ _).mpr (DC.Hom.fromCone_quasi _ _ s))
    (C.splitAxis_quasi i)

/-! Naturality. -/

namespace Hom

variable {C i} {D : Cell R ι}

def side0 (f : C ⟶c D) (i : ι) : C.side0 i ⟶c D.side0 i :=
  f.cut _ (convex_avoid i)

def side1 (f : C ⟶c D) (i : ι) : C.side1 i ⟶c D.side1 i :=
  (f.pull _ (mono_insert i)).cut _ (convex_avoid i)

omit [LinearOrder ι] in
theorem side0_map (f : C ⟶c D) (i s x) :
    ((f.side0 i).map s).f ((C.side0At i s).f x) = (D.side0At i s).f ((f.map s).f x) :=
  f.cut_map (convex_avoid i) s x

theorem side1_map (f : C ⟶c D) (i s x) :
    ((f.side1 i).map s).f ((C.side1At i s).f x) =
      (D.side1At i s).f ((f.map (insert i s)).f x) :=
  (f.pull _ (mono_insert i)).cut_map (convex_avoid i) s x

omit [LinearOrder ι] in
theorem side0_app (f : C ⟶c D) (i s h k) :
    (f.side0 i).app s h k = f.app s h.1 k.1 :=
  f.cut_app (convex_avoid i) s h k

theorem side1_app (f : C ⟶c D) (i s h k) :
    (f.side1 i).app s h k = f.app (insert i s) h.1 k.1 :=
  (f.pull _ (mono_insert i)).cut_app (convex_avoid i) s h k

theorem axis_natural (f : C ⟶c D) (i) :
    (D.axis i).comp (f.side0 i) = (f.side1 i).comp (C.axis i) := by
  apply Hom.ext
  funext s
  apply DC.Hom.ext_apply
  intro x
  have hs : Surjective (C.side0At i s).f := C.cutAt_surjective (convex_avoid i) s
  obtain ⟨x, rfl⟩ := hs x
  simp [side0_map, axis_map, side1_map, f.natural]

theorem axis_total_natural (f : C ⟶c D) (i x) :
    (D.axis i).total.f ((f.side0 i).total.f x) = (f.side1 i).total.f ((C.axis i).total.f x) := by
  have e := congrArg Hom.total (f.axis_natural i)
  rw [comp_total, comp_total] at e
  exact congrArg (fun g ↦ g.f x) e

theorem splitAxis_fst_natural (f : C ⟶c D) (i x) :
    ((D.splitAxis i).f (f.total.f x)).1 = (f.side0 i).total.f ((C.splitAxis i).f x).1 := by
  funext s
  have e : ((C.splitAxis i).f x).1 s = (C.side0At i s).f (x s) :=
    funext fun _ ↦ C.splitAxis_fst i x s _
  rw [total_f, e, side0_map]
  exact funext fun _ ↦ D.splitAxis_fst i (f.total.f x) s _

theorem splitAxis_snd_natural (f : C ⟶c D) (i x) :
    ((D.splitAxis i).f (f.total.f x)).2 = (f.side1 i).total.f ((C.splitAxis i).f x).2 := by
  funext s
  have e : ((C.splitAxis i).f x).2 s = -(sign s i • (C.side1At i s).f (x (insert i s))) :=
    funext fun _ ↦ C.splitAxis_snd i x s _
  rw [total_f, e, map_neg, map_zsmul, side1_map]
  exact funext fun _ ↦ D.splitAxis_snd i (f.total.f x) s _

theorem splitAxis_natural (f : C ⟶c D) (i x) :
    (D.splitAxis i).f (f.total.f x) =
      ((C.axis i).total.fiberMap (D.axis i).total _ _ (f.axis_total_natural i)).f
        ((C.splitAxis i).f x) :=
  Prod.ext (f.splitAxis_fst_natural i x) (f.splitAxis_snd_natural i x)

end Hom

end Cell
end OAI.NumberTheory.Langlands.BlochKato.TP
