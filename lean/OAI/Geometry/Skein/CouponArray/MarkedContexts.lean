import OAI.Geometry.Skein.CouponArray.ProfileFunctor

/-!
Pullback and deletion of labels give the basic morphisms of marked array contexts.
-/

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory SpatialAlgebra OAI.CategoryTheory.DG

variable {H : Decoration} {v : ArrayAction} {P : Topology.Prism}

/-! ## Prism motion -/

namespace MarkedArrays
variable {x y : MarkedArrays v H}

theorem step_universal (x : MarkedArrays v H) (r : P ⟶ x.prism) (s : y.prism ⟶ P)
    (f : x ⟶ y) (h : s ≫ r = f.base) :
    ∃! g : x.pull r ⟶ y, g.base = s ∧ x.step r ≫ g = f := by
  refine ⟨(x.step r).lift (x.keeps_step r) f s f.arrayMap f.linear h f.arrayMap.id_seq,
    ⟨rfl, Hom.ext h f.arrayMap.id_seq⟩, ?_⟩
  rintro g ⟨e, k⟩
  exact Hom.ext e ((g.arrayMap.id_seq).symm.trans (congrArg Hom.arrayMap k))

end MarkedArrays

namespace MarkedContext

open MarkedArrays
variable {x y : MarkedContext v H}

def pull (x : MarkedContext v H) (r : P ⟶ x.base.prism) : MarkedContext v H :=
  ⟨x.base.pull r, x.subset⟩

theorem pre_step (x : MarkedContext v H) (r : P ⟶ x.base.prism) :
    (cellIndex v H).preimage (x.base.step r) (x.pull r).subset = x.subset :=
  (cellIndex v H).preimage_id x.subset

def step (x : ActiveCat (MarkedContext v H)) (r : P ⟶ x.underlying.base.prism) :
    x ⟶ ⟨x.underlying.pull r⟩ :=
  SlotSubset.exactActive _ (pre_step _ _)

theorem w_step (x : ActiveCat (MarkedContext v H)) (r : P ⟶ x.underlying.base.prism) :
    W v H (MarkedContext.step x r) :=
  ⟨.id, pre_step _ _⟩

def prismFunctor (v : ArrayAction) (H : Decoration) :
    ActiveCat (MarkedContext v H) ⥤ Topology.Prismᵒᵖ where
  obj x := .op x.underlying.base.prism
  map f := f.underlying.base.base.op
  map_id _ := rfl
  map_comp _ _ := rfl

theorem step_universal (x : ActiveCat (MarkedContext v H)) (r : P ⟶ x.underlying.base.prism)
    {y : ActiveCat (MarkedContext v H)} (s : y.underlying.base.prism ⟶ P) (f : x ⟶ y)
    (h : s ≫ r = f.underlying.base.base) :
    ∃! g : (⟨x.underlying.pull r⟩ : ActiveCat (MarkedContext v H)) ⟶ y,
      g.underlying.base.base = s ∧ MarkedContext.step x r ≫ g = f := by
  obtain ⟨g, ⟨e, k⟩, u⟩ := MarkedArrays.step_universal x.underlying.base r s f.underlying.base h
  have t :
      (cellIndex v H).preimage g y.underlying.subset = (cellIndex v H).preimage f.underlying.base
        y.underlying.subset := by
    rw [← k, MarkedSlots.preimage_comp]
    exact ((cellIndex v H).preimage_id _).symm

  refine ⟨SlotSubset.active g
    ((SlotSubset.activeCat_domainSubset f).trans t.ge)
    (t.le.trans (SlotSubset.activeCat_markedCompl f)), ⟨e, SlotSubset.activeCat_ext k⟩, ?_⟩
  rintro p ⟨l, j⟩
  exact SlotSubset.activeCat_ext (u _ ⟨l, congrArg (fun f => f.underlying.base) j⟩)

abbrev Tags (x : MarkedContext v H) := ObjectTuple x.profile

def selectedLabels (x : MarkedContext v H) (n : x.base.Cast) : x.Tags :=
  fun k => n (x.selectedCell k)

def assign (x : MarkedContext v H) (t : x.Tags) : x.base.Cast :=
  fun i => (x.cellTerm x.subset Set.Subset.rfl i).evaluate t

theorem names_assign (x : MarkedContext v H) (t : x.Tags) : x.selectedLabels (x.assign t) = t := by
  funext k
  rw [selectedLabels, assign, cellTerm_selectedCell _ _ _ _ (x.in_selectedCell k)]
  rfl

theorem assign_mark (x : MarkedContext v H) (t : x.Tags) {i : x.base.Cells}
    (h : i ∉ x.subset) (m : i ∈ x.base.M) :
    x.assign t i = x.base.mark i m := by
  rw [assign, cellTerm_null _ _ _ h]
  exact x.base.fits i m

theorem act_actOnLabels (f : x ⟶ y) (t : x.Tags) (n : x.base.Cast) (l : y.Pos)
    (used : ∀ k, x.selectedCell k ∈ f.domain → f.base.arrayMap.hit (x.selectedCell k)
        (y.selectedCell l) →
      x.selectedLabels n k = t k)
    (owed : ∀ i, i ∉ f.domain → f.base.arrayMap.hit i (y.selectedCell l) →
      ∀ m : i ∈ x.base.M, n i = x.base.mark i m) :
    actOnObjects ((profileFunctor v H).map f) t l = y.selectedLabels (f.base.actOnLabels n) l := by

  let n' : x.base.Cast := fun i => (x.cellTerm f.domain f.sub i).evaluate t
  refine Eq.trans (show actOnObjects ((profileFunctor v H).map f) t l = f.base.actOnLabels n'
      (y.selectedCell l) from rfl) ?_
  refine v.actOnLabels_agree _ _ _ _ (fun i p => ?_)
  change (n' i).pull _ = (n i).pull _
  refine congrArg (fun a => ObjectFamily.pull a f.base.base) ?_
  unfold n'
  by_cases h : i ∈ f.domain
  · obtain ⟨k, rfl⟩ := x.selectedCell_exists (f.sub h)
    rw [cellTerm_selectedCell _ _ _ _ h]
    exact (used k h p).symm
  · rw [cellTerm_null _ _ _ h]
    have m : i ∈ x.base.M := (f.markedCompl ⟨_, p, y.in_selectedCell l⟩).resolve_left h
    exact (x.base.fits i m).trans (owed i h p m).symm

theorem act_names (f : x ⟶ y) (n : x.base.Cast) (h : x.base.Fits n) :
    actOnObjects ((profileFunctor v H).map f) (x.selectedLabels n) = y.selectedLabels
      (f.base.actOnLabels n) :=
  funext fun l => act_actOnLabels _ _ _ l (fun _ _ _ => rfl) (fun i _ _ => h i)

theorem act_active (f : x ⟶ y) (t : x.Tags) (a : Active f) :
    actOnObjects ((profileFunctor v H).map f) t = y.selectedLabels
      (f.base.actOnLabels (x.assign t)) :=
  funext fun l => act_actOnLabels _ _ _ l (by intros; rw [names_assign])
    (fun i h _ => x.assign_mark t (by rwa [← (SlotSubset.active_iff _).mp a]))

end MarkedContext

theorem MarkedArrays.W_proj {x y x' y' : ActiveCat (MarkedContext v H)} {f : x ⟶ y} {g : x' ⟶ y'}
    {p : x.underlying ⟶ x'.underlying} {q : y.underlying ⟶ y'.underlying}
    (hp : Projects p) (hq : Projects q) (e : f.underlying ≫ q = p ≫ g.underlying)
    (hf : W v H f) : W v H g := by
  cases x'; cases y'
  rcases hp with ⟨S, s⟩
  rcases hq with ⟨T, t⟩
  have b : g.underlying.base = f.underlying.base :=
    ((SlotSubset.proj_comp_base _ S s _).symm.trans
      (congrArg SlotSubset.Hom.base e.symm)).trans (Category.comp_id _)
  have k : (cellIndex v H).preimage f.underlying.base T ⊆ f.underlying.domain :=
    ((cellIndex v H).preimage_mono _ t).trans (hf.2.trans ((SlotSubset.active_iff _).mp f.active).symm).le
  constructor
  · exact b.symm ▸ hf.1
  · change (cellIndex v H).preimage g.underlying.base T = _
    rw [b, ← (SlotSubset.active_iff _).mp g.active, ← SlotSubset.proj_comp_domain _ S s, ← e]
    exact (Set.inter_eq_self_of_subset_right k).symm

namespace MarkedContext
open MarkedArrays

variable {x y : MarkedContext v H}

def Unmarked (x : MarkedContext v H) := ∀ i, i ∈ x.subset → i ∉ x.base.M

def erase (x : MarkedContext v H) : MarkedContext v H where
  base := { x.base with M := x.base.M \ x.subset, mark := fun i h => x.base.mark i h.1 }
  subset := x.subset

theorem unmarked_erase (x : MarkedContext v H) : x.erase.Unmarked :=
  fun _ h m => m.2 h

private def deleteBase (x : MarkedContext v H) : x.base ⟶ x.erase.base where
  base := 𝟙 _
  arrayMap := .id ..
  linear := .id
  actsOn := .id
  locked := by intro i j p; cases (ArrayMap.id_hit ..).mp p; exact fun m => m.1
  fits := by intro n h; rw [v.actOnLabels_id]; exact fun i m => h i m.1

private theorem pre_deleteBase (x : MarkedContext v H) :
    (cellIndex v H).preimage (deleteBase x) x.erase.subset = x.subset :=
  (cellIndex v H).preimage_id x.subset

def delete (x : ActiveCat (MarkedContext v H)) : x ⟶ ⟨x.underlying.erase⟩ :=
  SlotSubset.exactActive _ (pre_deleteBase _)

theorem w_delete (x : ActiveCat (MarkedContext v H)) : W v H (delete x) :=
  ⟨.id, pre_deleteBase _⟩

theorem profileFunctor_delete (x : ActiveCat (MarkedContext v H)) :
    (profileFunctor v H).map (delete x).underlying = 𝟙 ((profileFunctor v H).obj x.underlying) :=
  Index.ext rfl (fun k => (selectedOperation_var (delete x).underlying .id
        ((ArrayMap.id_hit ..).mpr rfl)
    (x.underlying.in_selectedCell k)).eq (.refl k))

variable {x y : ActiveCat (MarkedContext v H)}

private def eraseBase (f : x ⟶ y) (hy : y.underlying.Unmarked) :
    x.underlying.erase.base ⟶ y.underlying.base := by
  let g := f.underlying.base
  have locked {i j} (p : g.arrayMap.hit i j) (m : j ∈ y.underlying.base.M) :
      i ∈ x.underlying.erase.base.M := by
    refine ⟨g.locked p m, fun hi => ?_⟩
    exact hy j (((cellIndex v H).preimage_hit (f := g) p).mp
        (SlotSubset.activeCat_domainSubset f hi)) m
  refine ⟨_, _, g.linear, g.actsOn, fun _ _ => locked, ?_⟩
  intro n h j m
  refine Eq.trans ?_ (g.fits x.underlying.base.fits j m)
  refine v.actOnLabels_agree _ _ _ _ (fun i p => ?_)
  exact congrArg (fun a => ObjectFamily.pull a g.base)
    ((h i (locked p m)).trans (x.underlying.base.fits i (locked p m).1).symm)

theorem delete_factor (f : x ⟶ y) (hy : y.underlying.Unmarked) :
    ∃ g, delete x ≫ g = f := by
  have hMarked : (cellIndex v H).preimage (eraseBase f hy) y.underlying.subset ⊆
      x.underlying.erase.subset ∪ x.underlying.erase.base.M := by
    intro i h
    by_cases s : i ∈ x.underlying.subset
    · exact .inl s
    · exact .inr ⟨(SlotSubset.activeCat_markedCompl f h).resolve_left s, s⟩
  exact ⟨SlotSubset.active (eraseBase f hy) (SlotSubset.activeCat_domainSubset f) hMarked,
    SlotSubset.activeCat_ext (Hom.ext rfl f.underlying.base.arrayMap.id_seq)⟩

instance : Epi (delete x) where
  left_cancellation {y} f g h := by
    refine SlotSubset.activeCat_ext (Hom.ext (congrArg (fun l => l.underlying.base.base) h) ?_)
    exact (f.underlying.base.arrayMap.id_seq.symm.trans
      (congrArg (fun l => l.underlying.base.arrayMap) h)).trans g.underlying.base.arrayMap.id_seq

end MarkedContext

end

end OAI.Geometry.Skein.CouponArray

namespace OAI.Geometry.Skein.CouponArray

noncomputable section

set_option backward.isDefEq.respectTransparency false

open _root_.CategoryTheory OAI.CategoryTheory.DG SpatialAlgebra

variable {v : ArrayAction} {H : Decoration}

/-- W arrows induce slot bijections. -/
lemma MarkedArrays.W_inert {x y : ActiveCat (MarkedContext v H)} {f : x ⟶ y} (h : W v H f) :
    Inert f.underlying := by
  intro j
  obtain ⟨i, p, u⟩ := h.1.left j.val
  have hx : i ∈ x.underlying.subset := h.2 ▸ (show i ∈ _ from ⟨_, p, j.property⟩)
  refine ⟨⟨i, hx⟩, (SlotSubset.slotMap_iff ..).mpr ⟨p,
        (SlotSubset.active_iff _ |>.mp f.active).symm ▸ hx⟩, ?_⟩
  exact fun k e => Subtype.ext (u _ ((SlotSubset.slotMap_iff ..).mp e).1)

namespace MarkedContext
open MarkedArrays

abbrev labelFunctor (v : ArrayAction) (H : Decoration) : ActiveCat (MarkedContext v H) ⥤ Type where
  obj x := x.underlying.Tags
  map f := ↾(actOnObjects ((profileFunctor v H).map f.underlying))
  map_id x := by rw [ActiveCat.underlying_id, (profileFunctor v H).map_id]; rfl
  map_comp f g := by rw [ActiveCat.underlying_comp, (profileFunctor v H).map_comp]; rfl

abbrev LabeledContexts (v : ArrayAction) (H : Decoration) := (labelFunctor v H).Elements

variable (x : LabeledContexts v H)

def unmarked : LabeledContexts v H :=
  (labelFunctor v H).elementsMk ⟨x.1.underlying.erase⟩ ((labelFunctor v H).map (delete x.1) x.2)

def forgetMarkings : x ⟶ unmarked x := ⟨delete _, rfl⟩

lemma forgetMarkings_square {x y : LabeledContexts v H} (f : x ⟶ y) :
    ∃ g, forgetMarkings x ≫ g = f ≫ forgetMarkings y := by
  obtain ⟨g, e⟩ := delete_factor (f ≫ forgetMarkings y).hom (unmarked_erase _)
  refine ⟨⟨g, ?_⟩, CategoryTheory.Functor.Elements.Hom.ext e⟩
  change (labelFunctor v H).map g ((labelFunctor v H).map (delete _) _) = _
  rw [← Functor.map_comp_apply, e]
  exact (f ≫ forgetMarkings y).map_val

/-- Fill in slot marks from an assignment. -/
def markedBase : ActiveCat (MarkedContext v H) :=
  ⟨⟨{ x.1.underlying.base with
        M := x.1.underlying.subset ∪ x.1.underlying.base.M
        mark := fun i _ => x.1.underlying.assign x.2 i }, ∅⟩⟩

lemma markedBase_blank : IsEmpty (Slot (markedBase x).underlying) := ⟨fun i => i.2⟩

def markedContext : LabeledContexts v H :=
  (labelFunctor v H).elementsMk (markedBase x) ((markedBase x).underlying.selectedLabels
      (markedBase x).underlying.base.fill)

variable (d : x.1.underlying.Unmarked)

include d in
lemma markedBase_fits {n : (markedBase x).underlying.base.Cast}
    (h : (markedBase x).underlying.base.Fits n) :
    x.1.underlying.base.Fits n :=
  fun i m => (h i (.inr m)).trans
    (x.1.underlying.assign_mark x.2 (fun e => d i e m) m)

lemma markedBase_names {n : (markedBase x).underlying.base.Cast}
    (h : (markedBase x).underlying.base.Fits n) :
    x.1.underlying.selectedLabels n = x.2 := by
  apply Eq.trans _ (names_assign x.1.underlying x.2)
  exact funext fun k => h _ (.inl (x.1.underlying.in_selectedCell k))

include d in
lemma fits_markedBase (n : x.1.underlying.base.Cast) (h : x.1.underlying.base.Fits n)
    (e : x.1.underlying.selectedLabels n = x.2) : (markedBase x).underlying.base.Fits n := by
  rintro i (s | m)
  · obtain ⟨k, rfl⟩ := x.1.underlying.selectedCell_exists s
    exact congrFun (e.trans (names_assign x.1.underlying x.2).symm) k
  · exact (h i m).trans (x.1.underlying.assign_mark x.2 (fun e => d i e m) m).symm

def includeMarkingsMarkedArrays (d : x.1.underlying.Unmarked) :
    (markedBase x).underlying.base ⟶ x.1.underlying.base where
  base := 𝟙 _
  arrayMap := .id ..
  linear := .id
  actsOn := .id
  locked := by intro i j p; cases (ArrayMap.id_hit ..).mp p; exact fun m => .inr m
  fits := by intro n h; rw [v.actOnLabels_id]; exact markedBase_fits x d h

def includeMarkingsEnv (d : x.1.underlying.Unmarked) : markedBase x ⟶ x.1 :=
  SlotSubset.active (includeMarkingsMarkedArrays x d) (Set.empty_subset _) (by
    rintro i ⟨j, p, s⟩
    cases (ArrayMap.id_hit ..).mp p
    exact .inr (.inl s))

def includeMarkings (d : x.1.underlying.Unmarked) : markedContext x ⟶ x :=
  ⟨includeMarkingsEnv x d, (act_names (includeMarkingsEnv x d).underlying _
        (markedBase x).underlying.base.fits).trans (by
    change x.1.underlying.selectedLabels (v.actOnLabels .id _) = _
    rw [v.actOnLabels_id]
    exact markedBase_names x (markedBase x).underlying.base.fits)⟩

variable {x} {y : LabeledContexts v H}

def markedContextMarkedArrays (f : x ⟶ y) (d : x.1.underlying.Unmarked)
    (e : y.1.underlying.Unmarked) :
    (markedBase x).underlying.base ⟶ (markedBase y).underlying.base where
  base := f.hom.underlying.base.base
  arrayMap := f.hom.underlying.base.arrayMap
  linear := f.hom.underlying.base.linear
  actsOn := f.hom.underlying.base.actsOn
  locked := by
    rintro i j p (s|m)
    · exact SlotSubset.activeCat_markedCompl f.hom ⟨j, p, s⟩
    · exact .inr (f.hom.underlying.base.locked p m)
  fits := by
    intro n h
    have a := markedBase_fits x d h
    refine fits_markedBase y e (f.hom.underlying.base.actOnLabels n) (f.hom.underlying.base.fits a)
      ?_
    rw [← act_names f.hom.underlying n a, markedBase_names x h]
    exact f.map_val

private lemma markedBase_unique (y : LabeledContexts v H)
    (a b : (labelFunctor v H).obj (markedBase y)) :
    a = b :=
  funext fun i => ((markedBase_blank y).false ((markedBase y).underlying.positionEquiv i)).elim

lemma includeMarkings_square (f : x ⟶ y) (d : x.1.underlying.Unmarked)
    (e : y.1.underlying.Unmarked) :
    ∃ g, g ≫ includeMarkings y e = includeMarkings x d ≫ f := by
  let g : markedBase x ⟶ markedBase y :=
    SlotSubset.active (markedContextMarkedArrays f d e) (Set.empty_subset _) (by
      rintro _ ⟨_, _, s⟩
      exact (show False from s).elim)
  refine ⟨⟨g, markedBase_unique y _ _⟩, ?_⟩
  apply CategoryTheory.Functor.Elements.Hom.ext
  change g ≫ includeMarkingsEnv y e = includeMarkingsEnv x d ≫ f.hom
  apply SlotSubset.activeCat_ext
  change markedContextMarkedArrays f d e ≫ includeMarkingsMarkedArrays y e =
    includeMarkingsMarkedArrays x d ≫ f.hom.underlying.base
  exact Hom.ext rfl (f.hom.underlying.base.arrayMap.seq_id.trans
      f.hom.underlying.base.arrayMap.id_seq.symm)

abbrev NoFreeCells (x : LabeledContexts v H) := IsEmpty (Slot x.1.underlying)

lemma unique_extension (F : LabeledContexts v H ⥤ Type*)
    (bij : ∀ x, Function.Bijective (F.map (forgetMarkings x)))
    (s : ∀ x, NoFreeCells x → F.obj x)
    (nat : ∀ ⦃x y⦄ (hx : NoFreeCells x) (hy : NoFreeCells y) (f : x ⟶ y),
      F.map f (s x hx) = s y hy) :
    ∃! t : ∀ x, F.obj x, (∀ x h, t x = s x h) ∧
      ∀ ⦃x y⦄ (f : x ⟶ y), F.map f (t x) = t y := by
  choose t eq using fun x => (bij x).2
    (F.map (includeMarkings (unmarked x) (unmarked_erase _)) (s _ (markedBase_blank (unmarked x))))
  refine ⟨t, ⟨?_, ?_⟩, ?_⟩
  · intro x h
    apply (bij x).1
    have hw : NoFreeCells (unmarked x) := h
    rw [eq x, nat _ hw, nat h hw]
  · intro x y f
    apply (bij y).1
    obtain ⟨g, eg⟩ := forgetMarkings_square f
    obtain ⟨p, ep⟩ := includeMarkings_square g (unmarked_erase _) (unmarked_erase _)

    rw [eq y, ← Functor.map_comp_apply, ← eg, Functor.map_comp_apply, eq x,
      ← Functor.map_comp_apply, ← ep, Functor.map_comp_apply, nat _ (markedBase_blank (unmarked y))]
  · rintro u ⟨a, b⟩
    funext x
    apply (bij x).1
    rw [b, eq x, ← a, b]

lemma w_forgetMarkings (x : LabeledContexts v H) :
    MarkedArrays.W v H (forgetMarkings x).hom := w_delete _

end MarkedContext

end

end OAI.Geometry.Skein.CouponArray
