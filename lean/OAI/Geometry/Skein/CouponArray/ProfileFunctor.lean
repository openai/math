import OAI.Geometry.Skein.CouponArray.MarkedArrays

/-!
The functor from marked arrays to rectangular contexts respects projections and realizes every
profile.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra OAI.CategoryTheory.DG Function

structure Numbering (α : Type) where
  n (s : Set α) : ℕ
  e (s : Set α) : Fin (n s) ≃ s
  mono {s t : Set α} (h : t ⊆ s) :
    StrictMono (fun i => (e s).symm ⟨(e t i).1, h (e t i).2⟩)

private theorem exists_numbering (α : Type) [Finite α] : Nonempty (Numbering α) := by
  let := LinearOrder.lift' _ (Finite.equivFin α).injective
  let (s : Set α) : Fintype s := Fintype.ofFinite s
  let e (s : Set α) := Fintype.orderIsoFinOfCardEq s rfl
  exact ⟨⟨fun s => Fintype.card s, fun s => (e s).toEquiv, by
    intro s t h i j p
    apply (e s).symm.strictMono
    exact (e t).strictMono p⟩⟩

def numbers (α : Type) [Finite α] : Numbering α := Classical.choice (exists_numbering α)

variable {H : Decoration} {v : ArrayAction} {P : Topology.Prism}

namespace MarkedContext

open MarkedArrays

def width (x : MarkedContext v H) := (numbers x.base.Cells).n x.subset

abbrev Pos (x : MarkedContext v H) := Fin x.width

def positionEquiv (x : MarkedContext v H) : x.Pos ≃ x.subset := (numbers x.base.Cells).e x.subset

def selectedCell (x : MarkedContext v H) (k : x.Pos) : x.base.Cells := (x.positionEquiv k).val

theorem in_selectedCell (x : MarkedContext v H) (k : x.Pos) : x.selectedCell k ∈ x.subset :=
  (x.positionEquiv k).property

theorem selectedCell_inj (x : MarkedContext v H) : Injective x.selectedCell :=
  Subtype.val_injective.comp x.positionEquiv.injective

theorem selectedCell_exists (x : MarkedContext v H) {i} (h : i ∈ x.subset) :
    ∃ k, i = x.selectedCell k :=
  ⟨x.positionEquiv.symm ⟨i, h⟩, congrArg Subtype.val (x.positionEquiv.apply_symm_apply ⟨i, h⟩).symm⟩

def profile (x : MarkedContext v H) : RectangleIndex H :=
  Index.atCell ⟨x.width, fun k => x.base.color (x.selectedCell k)⟩

section
variable (x : MarkedContext v H) (U : Set x.base.Cells) (s : U ⊆ x.subset)

open Classical in

def cellTerm (i : x.base.Cells) : Operation x.profile.colors (x.base.color i) :=
  if h : i ∈ U then
    selectOperation x.profile.colors (x.selectedCell_exists (s h)).choose _
      (congrArg x.base.color (x.selectedCell_exists (s h)).choose_spec.symm)
  else Operation.null _ (x.base.fill i)

theorem cellTerm_selectedCell (k : x.Pos) (h : x.selectedCell k ∈ U) :
    x.cellTerm U s (x.selectedCell k) = Operation.var x.profile.colors k := by
  rw [cellTerm, dite_eq_left h]
  suffices ∀ m (e : x.selectedCell m = x.selectedCell k),
      selectOperation x.profile.colors m _ (congrArg x.base.color e) = Operation.var x.profile.colors k from
    this _ (x.selectedCell_exists (s h)).choose_spec.symm
  intro m e
  cases x.selectedCell_inj e; rfl

theorem cellTerm_null {i} (h : i ∉ U) : x.cellTerm U s i = Operation.null _ (x.base.fill i) := by
  rw [cellTerm, dite_eq_right h]

theorem uses_cellTerm (i : x.base.Cells) (k : x.Pos) :
    k ∈ (x.cellTerm U s i).used ↔ i = x.selectedCell k ∧ i ∈ U := by
  by_cases h : i ∈ U
  · obtain ⟨m, rfl⟩ := x.selectedCell_exists (s h)
    rw [cellTerm_selectedCell x U s m h, x.selectedCell_inj.eq_iff, and_iff_left h]
    exact eq_comm
  · rw [cellTerm_null x U s h]
    simp [h, Operation.null]

theorem disjointUses_cellTerm : DisjointUses (x.cellTerm U s) := by
  intro i j k
  rw [uses_cellTerm, uses_cellTerm]
  exact fun h h' => h.1.trans h'.1.symm

theorem cellTerm_agree (V) (t : V ⊆ x.subset) {i} (h : i ∈ U ↔ i ∈ V) :
    x.cellTerm U s i = x.cellTerm V t i := by
  by_cases p : i ∈ U
  · obtain ⟨k, rfl⟩ := x.selectedCell_exists (s p)
    rw [cellTerm_selectedCell x U s k p, cellTerm_selectedCell x V t k (h.mp p)]
  · rw [cellTerm_null x U s p, cellTerm_null x V t (mt h.mpr p)]

end

variable {x y z : MarkedContext v H}

def operation (f : x ⟶ y) (l : y.Pos) :
    Operation (Index.pull x.profile f.base.base).colors (y.profile.colors l) :=
  (f.base.cellOp (y.selectedCell l)).sub
    (fun i => (x.cellTerm f.domain f.sub i).pull f.base.base)
    (x.disjointUses_cellTerm _ _)

theorem uses_operation (f : x ⟶ y) (k : x.Pos) (l : y.Pos) :
    k ∈ (operation f l).used ↔ f.base.arrayMap.hit (x.selectedCell k) (y.selectedCell l) ∧
      x.selectedCell k ∈ f.domain := by
  rw [operation, Operation.used_sub]
  change (∃ i ∈ (f.base.cellOp (y.selectedCell l)).used, k ∈ (x.cellTerm f.domain f.sub i).used) ↔ _
  simp_rw [uses_cellTerm, Hom.used]
  exact ⟨by rintro ⟨_, p, rfl, h⟩; exact ⟨p, h⟩, fun ⟨p, h⟩ => ⟨_, p, rfl, h⟩⟩

theorem operation_disjointUses (f : x ⟶ y) : DisjointUses (operation f) := by
  intro l l' k
  rw [uses_operation, uses_operation]
  exact fun h h' => y.selectedCell_inj (f.base.linear h.1 h'.1)

theorem operation_id (x : MarkedContext v H) (k : x.Pos) :
    operation (𝟙 x) k = Operation.var x.profile.colors k := by
  unfold operation

  change ((𝟙 x.base : x.base ⟶ x.base).cellOp (x.selectedCell k)).sub
    (x.cellTerm x.subset Set.Subset.rfl) (x.disjointUses_cellTerm _ _) = _
  erw [Hom.cellOp_id, Operation.var_sub, cellTerm_selectedCell _ _ _ k (x.in_selectedCell k)]

open OperationOps

private theorem boundary (f : x ⟶ y) (g : y ⟶ z) (j)
    (h : j ∈ (cellIndex v H).preimage g.base z.subset) :
    (f.base.cellOp j).sub
        (fun i => (x.cellTerm (f ≫ g).domain (f ≫ g).sub i).pull f.base.base)
        (x.disjointUses_cellTerm _ _) =
      (y.cellTerm g.domain g.sub j).sub (operation f) (operation_disjointUses f) := by
  by_cases u : j ∈ g.domain
  · obtain ⟨l, rfl⟩ := y.selectedCell_exists (g.sub u)
    erw [cellTerm_selectedCell _ _ _ _ u, Operation.var_sub]
    apply sub_eq
    intro i p
    refine congrArg (·.pull _) (cellTerm_agree _ _ _ _ _ ?_)
    exact and_iff_left (show i ∈ (cellIndex v H).preimage f.base g.domain from
      ⟨_, (f.base.used ..).mp p, u⟩)
  ·
    have m := (g.markedCompl h).resolve_left u
    have m' : y.base.fill j = (f.base.cellOp j).evaluate
        (fun i => (x.base.fill i).pull f.base.base) :=
      (y.base.fits j m).trans (f.base.fits x.base.fits j m).symm
    erw [cellTerm_null _ _ _ u, null_sub, m', ← sub_null]
    apply sub_eq
    intro i p
    have t : i ∉ (f ≫ g).domain := fun w =>
      u (((cellIndex v H).preimage_hit (f := f.base) ((f.base.used ..).mp p)).mp w.2)
    erw [cellTerm_null _ _ _ t, pull_null]

private theorem square {P : Topology.Prism} {I J K L : Type} [Finite I] [Finite J] [Finite K]
    {a : I → Color (Rectangles H) P} {b : J → Color (Rectangles H) P} {c : K →
        Color (Rectangles H) P}
    {d : L → Color (Rectangles H) P} {t : Color (Rectangles H) P}
    {u : ∀ i, Operation b (a i)} {w : ∀ i, Operation c (a i)}
    {r : ∀ j, Operation d (b j)} {s : ∀ k, Operation d (c k)}
    {hu : DisjointUses u} {hw : DisjointUses w} {hr : DisjointUses r} {hs : DisjointUses s}
    (n : Operation a t)
    (h : ∀ i ∈ n.used, (u i).sub r hr = (w i).sub s hs) :
    (n.sub u hu).sub r hr = (n.sub w hw).sub s hs :=
  (sub_sub_eq n h).trans (n.sub_sub w hw s hs (disjointUses_sub hw hs)).symm

theorem operation_comp (f : x ⟶ y) (g : y ⟶ z) (l : z.Pos) :
    operation (f ≫ g) l =
      (operation g l).sub (fun k => (operation f k).pull g.base.base)
        (operation_disjointUses f) := by
  erw [operation, operation, Hom.cellOp_comp f.base g.base]
  apply square
  intro j p
  have e := congrArg (·.pull g.base.base)
    (boundary f g j ⟨_, (g.base.used ..).mp p, z.in_selectedCell l⟩)
  erw [Operation.pull_sub, Operation.pull_sub] at e
  exact e

end MarkedContext

namespace MarkedArrays
open MarkedContext

def profileFunctor (v : ArrayAction) (H : Decoration) : MarkedContext v H ⥤ RectangleIndex H where
  obj := profile
  map f := Index.event f.base.base (operation f) (operation_disjointUses f)
  map_id x := Index.ext rfl (operation_id x)
  map_comp f g := Index.ext rfl (operation_comp f g)

theorem profileFunctor_wire {x y : MarkedContext v H} (f : x ⟶ y) (k : x.Pos) (l : y.Pos) :
    slotMap ((profileFunctor v H).map f) k = some l ↔ slotMap f (x.positionEquiv k) =
      some (y.positionEquiv l) := by
  erw [Index.routes, SlotSubset.slotMap_iff]
  exact uses_operation f k l

end MarkedArrays

namespace Renaming

variable {I J : Type} {a : I → Color (Rectangles H) P} {c : Color (Rectangles H) P}
    {b : J → Color (Rectangles H) P} {Q : Topology.Prism}

def Var (z : Operation a c) (i : I) : Prop :=
  ∃ e, z = selectOperation a i c e

theorem Var.refl (i : I) : Var (Operation.var a i) i := ⟨rfl, rfl⟩

theorem Var.eq {z z' : Operation a c} {i} (h : Var z i) (h' : Var z' i) : z = z' := by
  rcases h with ⟨_, rfl⟩; rcases h' with ⟨_, rfl⟩; rfl

theorem Var.pull {z : Operation a c} {i} (h : Var z i) (r : Q ⟶ P) :
    Var (z.pull r) i := by
  rcases h with ⟨e, rfl⟩; subst c; exact ⟨rfl, Operation.pull_var ..⟩

theorem Var.sub [Finite I] {z : Operation a c} {i} (h : Var z i)
    (w : ∀ i, Operation b (a i)) (s : DisjointUses w)
    {j} (k : Var (w i) j) : Var (z.sub w s) j := by
  rcases h with ⟨e, rfl⟩; subst c
  change Var ((Operation.var _ _).sub _ _) _
  rwa [Operation.var_sub]

variable {x y z : TermContext (Color (Rectangles H) P)}

theorem projects (f : x ⟶ y) (r : y.Pos → x.Pos)
    (hr : StrictMono r) (h : ∀ j, Var (f.term j) (r j)) :
    Projects f := by
  have e : f = x.select y r hr.injective (fun j => (h j).choose) :=
    TermContext.hom_ext (fun j => (h j).choose_spec)
  rw [e]
  exact TermContext.projects_select _ hr _

theorem perm_inv (f : x ⟶ y) (g : y ⟶ x)
    (r : y.Pos ≃ x.Pos) (hf : ∀ j, Var (f.term j) (r j))
    (hg : ∀ i, Var (g.term i) (r.symm i)) :
    f ≫ g = 𝟙 _ := by
  refine TermContext.hom_ext (fun i => ?_)
  have h := (hg i).sub f.term f.apart (hf _)
  rw [r.apply_symm_apply] at h
  exact h.eq (.refl _)

theorem isIso (f : x ⟶ y) (r : y.Pos ≃ x.Pos)
    (hf : ∀ j, Var (f.term j) (r j)) : IsIso f := by
  have e (i) : y.color (r.symm i) = x.color i :=
    (hf (r.symm i)).choose.symm.trans (by rw [r.apply_symm_apply])
  let g := y.select x r.symm r.symm.injective e
  have hg (i) : Var (g.term i) (r.symm i) := ⟨e i, rfl⟩
  exact ⟨g, perm_inv f g r hf hg, perm_inv g f r.symm hg hf⟩

end Renaming
open Renaming MarkedContext

namespace MarkedArrays
variable {x y : MarkedContext v H}

theorem selectedOperation_var (f : x ⟶ y) (hf : f.base.arrayMap.Select)
    {k : x.Pos} {l : y.Pos} (h : f.base.arrayMap.hit (x.selectedCell k) (y.selectedCell l))
    (u : x.selectedCell k ∈ f.domain) :
    Var (operation f l) k := by
  have v' : Var (f.base.cellOp (y.selectedCell l)) (x.selectedCell k) := f.base.select hf h
  refine v'.sub _ _ (Var.pull ?_ f.base.base)
  rw [x.cellTerm_selectedCell _ _ k u]
  exact .refl _

theorem profileFunctor_projects (f : x ⟶ y) (hf : Projects f) :
    Projects ((profileFunctor v H).map f) := by
  rcases hf with ⟨T, h⟩
  let y : MarkedContext v H := ⟨x.base, T⟩
  let r (l : y.Pos) : x.Pos := x.positionEquiv.symm ⟨y.selectedCell l, h (y.in_selectedCell l)⟩
  have e (l) : x.selectedCell (r l) = y.selectedCell l :=
    congrArg Subtype.val (x.positionEquiv.apply_symm_apply ⟨_, h (y.in_selectedCell l)⟩)
  refine Grothendieck.Proj.mk (s := IndexedSubstitution.indexedCat (ColorsOverPrism (Rectangles H)))
    (i := x.profile.base)
    (a := x.profile.fiber) (b := y.profile.fiber) ((profileFunctor v H).map (x.proj T h)).fiber ?_
  refine projects _ r ((numbers x.base.Cells).mono h) ?_
  intro l
  exact selectedOperation_var (x.proj T h) .id ((ArrayMap.id_hit ..).mpr (e l))
    (show x.selectedCell (r l) ∈ T from (e l).symm ▸ y.in_selectedCell l)

theorem tight_profileFunctor (v : ArrayAction) (H : Decoration) :
    PreservesSlots (profileFunctor v H) := by
  refine PreservesSlots.of_slotMap _ (fun x => x.positionEquiv.symm) ?_ profileFunctor_projects
  intro x y f i j
  exact (profileFunctor_wire f _ _).trans
    (by erw [x.positionEquiv.apply_symm_apply, y.positionEquiv.apply_symm_apply])

abbrev profileStructure (v : ArrayAction) (H : Decoration) :=
  (tight_profileFunctor v H).toPreservesCuts.activeCat

theorem W_perm {x y : ActiveCat (MarkedContext v H)} {f : x ⟶ y} (hf : W v H f) :
    ∃ r : y.underlying.Pos ≃ x.underlying.Pos,
      ∀ l, f.underlying.base.arrayMap.hit (x.underlying.selectedCell (r l))
        (y.underlying.selectedCell l) := by
  have ex (l : y.underlying.Pos) :
      ∃ k, f.underlying.base.arrayMap.hit (x.underlying.selectedCell k)
        (y.underlying.selectedCell l) := by
    obtain ⟨i, p, _⟩ := hf.1.left (y.underlying.selectedCell l)
    have hi : i ∈ x.underlying.subset :=
      hf.2 ▸ (show i ∈ _ from ⟨_, p, y.underlying.in_selectedCell l⟩)
    obtain ⟨k, rfl⟩ := x.underlying.selectedCell_exists hi
    exact ⟨k, p⟩
  choose r hr using ex
  have hinj : Injective r := by
    intro l m e
    exact y.underlying.selectedCell_inj (f.underlying.base.linear (hr l) (by rw [e]; exact hr m))
  have hsurj : Surjective r := by
    intro k
    obtain ⟨j, p, h⟩ := SlotSubset.activeCat_domainSubset f (x.underlying.in_selectedCell k)
    obtain ⟨l, rfl⟩ := y.underlying.selectedCell_exists h
    exact ⟨l, x.underlying.selectedCell_inj ((hf.1.left _).unique (hr l) p)⟩
  exact ⟨Equiv.ofBijective r ⟨hinj, hsurj⟩, hr⟩

theorem W_fiber {x y : ActiveCat (MarkedContext v H)} {f : x ⟶ y} (hf : W v H f) :
    IsIso ((profileStructure v H).map f).underlying.fiber := by
  obtain ⟨r, hr⟩ := W_perm hf
  refine Renaming.isIso _ r (fun l => ?_)
  exact selectedOperation_var f.underlying hf.1 (hr l)
    (by rw [(SlotSubset.active_iff _).mp f.active]; exact x.underlying.in_selectedCell _)

end MarkedArrays

namespace MarkedContext

open MarkedArrays ArrayFamily

/-- Unmarked, all-slot band. -/
def band (v : ArrayAction) (H : Decoration) (P : Topology.Prism) (I : FiniteIndex)
    (x : LayoutFamily P (ArrayFamily.band I)) :
    MarkedContext v H :=
  ⟨bare v H P _ x, Set.univ⟩

theorem reduce (x : ActiveCat (MarkedContext v H)) :
    ∃ (I : FiniteIndex) (y : LayoutFamily Topology.Prism.unit (ArrayFamily.band I))
      (f : x ⟶ ⟨MarkedContext.band v H Topology.Prism.unit I y⟩), W v H f := by
  let r : Topology.Prism.unit ⟶ x.underlying.base.prism :=
    Topology.Prism.const _ (Topology.Prism.point _)
  let I := FiniteIndex.fin x.underlying.width
  let w := ArrayMap.selectCells H Topology.Prism.unit (I := I) x.underlying.selectedCell
  let y := v.layouts.mapArrays w (x.underlying.base.layoutFamily.pull r)
  let l := MarkedContext.band v H Topology.Prism.unit I y
  let g : x.underlying.base ⟶ l.base :=
    x.underlying.base.toBare r w (ArrayMap.linear_pins _ x.underlying.selectedCell_inj) rfl
  have e : (cellIndex v H).preimage g l.subset = x.underlying.subset := by
    ext i
    change (∃ j, w.hit i j ∧ j ∈ @Set.univ _) ↔ _
    simp_rw [w, ArrayMap.pins_hit]
    constructor
    · rintro ⟨j, rfl, _⟩
      exact x.underlying.in_selectedCell _
    · intro h
      obtain ⟨k, rfl⟩ := x.underlying.selectedCell_exists h
      exact ⟨⟨k, unitCell⟩, rfl, trivial⟩
  exact ⟨I, y, SlotSubset.exactActive g e, ArrayMap.select_pins _, e⟩

private def widthI (I : FiniteIndex) : ℕ :=
  (numbers (ArrayFamily.band I).Cells).n Set.univ

private def enumerationEquiv (I : FiniteIndex) : Fin (widthI I) ≃ I :=
  ((numbers (ArrayFamily.band I).Cells).e Set.univ).trans
    ((Equiv.Set.univ _).trans (bandCells I).symm)

private theorem realize (v : ArrayAction) (I : FiniteIndex) (n : ℕ) (e : n = widthI I)
    (colors : Fin n → Color (Rectangles H) P) :
    ∃ x, (MarkedContext.band v H P I x).profile = Index.atCell ⟨n, colors⟩ := by
  subst n
  have h (i : I) : ∃ z : Layout P (1, 1),
      z.color H unitCell = colors ((enumerationEquiv I).symm i) := by
    obtain ⟨z, hz⟩ :=
      (v.single P).2 ((Decoration.forgetDecoration H).color (colors ((enumerationEquiv I).symm i)))
    exact ⟨z, (Decoration.forgetDecoration H).color.injective hz⟩
  choose x hx using h
  let l := MarkedContext.band v H P I x
  refine ⟨x, congrArg (fun c => Index.atCell ⟨widthI I, c⟩) (funext fun k => ?_)⟩
  change (x (enumerationEquiv I k)).color H (l.selectedCell k).2 = _
  rw [unique_pin (l.selectedCell k).2, hx, Equiv.symm_apply_apply]

end MarkedContext

theorem MarkedArrays.profileFunctor_surjective (v : ArrayAction) (H : Decoration) :
    Surjective (MarkedArrays.profileFunctor v H).obj := by
  rintro ⟨P, n, colors⟩
  have e : n = widthI (.fin n) := by
    simpa using @Nat.card_congr (Fin n) _ (enumerationEquiv (.fin n)).symm
  obtain ⟨x, h⟩ := realize v (.fin n) n e colors
  exact ⟨band v H P.unop _ x, h⟩

end

end OAI.Geometry.Skein.CouponArray
