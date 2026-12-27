module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Package
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Sheet.Gap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.InfRank
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Len.LenFunctor
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Volume
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.LatTerm
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PolesWidth


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory MonoidalCategory Limits Filter BSD.SharedCat

attribute [local instance 2000] Preorder.smallCategory
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Fintype K] {P : K → Pencil} {u : Factorial}
variable (L : TilePackage.{0} u P) (I : Type) [Fintype I]
variable {D : Type} [SmallCategory D] [Abelian D] [LengthInf D]

/-- Tensor across axes at one rectangle; using a common rectangle
suffices by directedness. -/
abbrev Bundle (r : Rectangle K) := tensorPi (fun _ : I => L.T.W.obj r)

abbrev link {r R : Rectangle K} (h : r ≤ R) : Bundle L I r ⟶ Bundle L I R :=
  tensorPi.map fun _ => L.T.W.incl h

/-- Exact length-preserving realization with mounts into X. -/
structure Reel (X : D) where
  F : L.C ⥤ D
  [add : F.Additive]
  [lim : PreservesFiniteLimits F]
  [colim : PreservesFiniteColimits F]
  length Y : elen (F.obj Y) = ENNReal.ofReal (len Y)
  mount r : F.obj (Bundle L I r) ⟶ X
  [mono : ∀ r, Mono (mount r)]
  compat {r R} (h : r ≤ R) : F.map (link L I h) ≫ mount R = mount r

attribute [instance] Reel.add Reel.lim Reel.colim Reel.mono

/-- The chosen rectangle captures the prescribed pieces on all axes. -/
def Holds (A : I → L.T.W.Patch) (r : Rectangle K) : Prop :=
  ∀ i, A i ≤ L.T.W.span r

lemma holds (A : I → L.T.W.Patch) : ∀ᶠ r in atTop, Holds L I A r := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨r,h⟩ := L.T.W.exists_le_span (A i)
  exact (eventually_ge_atTop r).mono fun _ e => h.trans (L.T.W.span_mono e)

/-- Present the pieces at r and tensor them. -/
def tensorAt (A : I → L.T.W.Patch) (r : Rectangle K) : Subobject (Bundle L I r) :=
  Subobject.tensorAll fun i => L.T.W.unput r (A i)

variable {L I}

lemma tensorAt_push {A} {r} (hr : Holds L I A r) {R} (h : r ≤ R) :
    (tensorAt L I A r).push (link L I h) = tensorAt L I A R := by
  unfold tensorAt
  rw [Subobject.push_tensorAll]
  refine congrArg _ (funext fun i => ?_)
  rw [← Sheet.put_inj, Sheet.put_push, L.T.W.put_unput_of_le (hr i),
    L.T.W.put_unput_of_le ((hr i).trans (L.T.W.span_mono h))]

namespace Reel

variable {X : D} (e : Reel L I X)

/-- Realize and mount. -/
def view (r : Rectangle K) (S : Subobject (Bundle L I r)) : Subobject X :=
  (S.fmap e.F).push (e.mount r)


lemma view_mono (r) : Monotone (e.view r) :=
  fun _ _ h => Subobject.push_mono _ (Subobject.fmap_mono _ h)

lemma view_inf (r) (S T : Subobject (Bundle L I r)) :
    e.view r (S ⊓ T) = e.view r S ⊓ e.view r T := by
  simp [view, Subobject.fmap_inf, Subobject.push_inf]

lemma view_sup (r) (S T : Subobject (Bundle L I r)) :
    e.view r (S ⊔ T) = e.view r S ⊔ e.view r T := by
  simp [view, Subobject.fmap_sup, Subobject.push_sup]

lemma view_esize (r) (S : Subobject (Bundle L I r)) :
    esize (e.view r S) = ENNReal.ofReal (size S) := by
  rw [view, esize_push_of_mono]
  exact ((LengthInf.std D).size_fmap _ _).trans (e.length S)

/-- Tensor the pieces and view in X. -/
def image (A : I → L.T.W.Patch) : Subobject X :=
  let r := (holds L I A).exists.choose
  e.view r (tensorAt L I A r)

lemma image_eq {A r} (hr : Holds L I A r) :
    e.image A = e.view r (tensorAt L I A r) := by
  have v {r R} (hr : Holds L I A r) (h : r ≤ R) :
      e.view R (tensorAt L I A R) = e.view r (tensorAt L I A r) := by
    rw [← tensorAt_push hr h, view, Subobject.fmap_push, ← Subobject.push_comp, e.compat]
    rfl
  obtain ⟨R,h,h'⟩ := exists_ge_ge (holds L I A).exists.choose r
  exact (v (holds L I A).exists.choose_spec h).symm.trans (v hr h')


lemma image_mono : Monotone e.image := by
  intro A B h
  obtain ⟨r,a,b⟩ := ((holds L I A).and (holds L I B)).exists
  rw [e.image_eq a, e.image_eq b]
  exact e.view_mono r (Subobject.tensorAll_mono fun i => L.T.W.unput_mono r (h i))

lemma image_inf (A B) : e.image (fun i => A i ⊓ B i) = e.image A ⊓ e.image B := by
  obtain ⟨r,a,b⟩ := ((holds L I A).and (holds L I B)).exists
  rw [e.image_eq a, e.image_eq b,
    e.image_eq (r := r) (fun i => inf_le_left.trans (a i)), ← e.view_inf]
  simp only [tensorAt, Sheet.unput_inf, Subobject.tensorAll_inf]

lemma image_esize (A) : esize (e.image A) = ENNReal.ofReal (∏ i, (A i).size) := by
  obtain ⟨r,a⟩ := (holds L I A).exists
  rw [e.image_eq a, e.view_esize, tensorAt, size_tensorAll]
  simp only [Sheet.size_unput, inf_eq_left.mpr (a _)]

lemma image_cover {J : Type} [Fintype J] (A) (B : J → I → L.T.W.Patch) (i : I)
    (h : A i ≤ Finset.univ.sup (fun j => B j i))
    (he : ∀ j k, k ≠ i → A k = B j k) :
    e.image A ≤ Finset.univ.sup (fun j => e.image (B j)) := by
  obtain ⟨r,a,b⟩ := ((holds L I A).and (eventually_all.mpr (fun j => holds L I (B j)))).exists
  suffices g : tensorAt L I A r ≤ Finset.univ.sup fun j => tensorAt L I (B j) r by
    rw [e.image_eq a]
    refine (e.view_mono r g).trans ?_
    simp only [fun j => e.image_eq (b j), view,
      Subobject.fmap_finset_sup, Subobject.push_finset_sup]
    exact le_rfl
  have g : L.T.W.unput r (A i) ≤ Finset.univ.sup (fun j => L.T.W.unput r (B j i)) := by
    rw [← Sheet.put_le_put, L.T.W.put_unput_of_le (a i)]
    refine h.trans (Finset.sup_le fun j hj => ?_)
    rw [← L.T.W.put_unput_of_le (b j i)]
    exact L.T.W.put_mono (Finset.le_sup_of_le hj le_rfl)
  rw [← Subobject.push_le_push_iff (tensorPi.extract i (fun _ => L.T.W.obj r)).hom,
    Subobject.push_finset_sup]
  simp only [tensorAt, Subobject.push_tensorAll_extract]
  refine (Subobject.tensor_mono g le_rfl).trans ?_
  refine Finset.sup_induction (p := fun z => Subobject.tensor z _ ≤ _) ?_ ?_ ?_
  · simp
  · intro _ h₁ _ h₂
    rw [Subobject.sup_tensor]
    exact sup_le h₁ h₂
  · intro j hj
    simp_rw [fun k : {k // k ≠ i} => he j k.1 k.2]
    exact Finset.le_sup_of_le hj le_rfl

variable {D' : Type} [SmallCategory D'] [Abelian D'] [LengthInf D']
variable (G : D ⥤ D') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
variable (hG : ∀ Y, elen (G.obj Y) = elen Y)

/-- Continue the realization. -/
def post (hG : ∀ Y, elen (G.obj Y) = elen Y) : Reel L I (G.obj X) where
  F := e.F ⋙ G
  lim := comp_preservesFiniteLimits _ _
  colim := comp_preservesFiniteColimits _ _
  length Y := (hG _).trans (e.length Y)
  mount r := G.map (e.mount r)
  compat h := by rw [Functor.comp_map, ← G.map_comp, e.compat]

lemma image_post (A) : (e.post G hG).image A = (e.image A).fmap G := by
  obtain ⟨r,a⟩ := (holds L I A).exists
  rw [(e.post G hG).image_eq a, e.image_eq a, view, view, Subobject.fmap_push]
  simp only [post, Subobject.fmap_comp]

end Reel

/-! ## Pair table in the image -/

/-- Evaluating pair terms through two axis extraction. The spectators
have length one; the active pair is pushed along a common mono. -/
theorem size_pair {C : Type} [SmallCategory C] [Abelian C]
    [MonoidalCategory C] [SymmetricCategory C] [TensorExact C]
    [Length C] [Length.Multiplicative C]
    {X Y : C} {i j : I} (hne : i ≠ j) (S : Subobject X) (hs : size S = 1)
    (f : Y ⟶ X ⊗ X) [Mono f] {L : Type} (A : L → Subobject Y)
    (B : L → I → Subobject X) (t : LatTerm L)
    (hp : ∀ l, (A l).push f = (B l i).tensor (B l j))
    (ho : ∀ l k, k ≠ i → k ≠ j → B l k = S) :
    size (t.eval (fun l => Subobject.tensorAll (B l))) = size (t.eval A) := by
  classical
  let j' : {k // k ≠ i} := ⟨j,hne.symm⟩
  let R := Subobject.tensorAll (fun _ : {k // k ≠ j'} => S)
  have hr : size R = 1 := by simp [R,size_tensorAll,hs]
  let p :=
    (tensorPi.extract i (fun _ => X)).hom ≫
      (X ◁ (tensorPi.extract j' (fun _ => X)).hom)
  have match_leaf (l) :
      (Subobject.tensorAll (B l)).push p =
        (((A l).push f).tensor R).push (α_ _ _ _).hom := by
    rw [hp, Subobject.push_tensor_associator, Subobject.push_comp,
      Subobject.push_tensorAll_extract, Subobject.push_tensor_whiskerLeft,
      Subobject.push_tensorAll_extract]
    simp only [fun k : {k // k ≠ j'} => ho l k.val.val k.val.property
      (fun e => k.property (Subtype.ext e))]
    rfl
  let F (U : Subobject Y) := ((U.push f).tensor R).push (α_ _ _ _).hom
  have hi (u v) : F (u ⊓ v) = F u ⊓ F v := by simp only [F,Subobject.push_inf,Subobject.inf_tensor]
  have hj (u v) : F (u ⊔ v) = F u ⊔ F v := by simp only [F,Subobject.push_sup,Subobject.sup_tensor]
  rw [← size_push_of_mono p, LatTerm.map_eval _ (Subobject.push_inf _) (Subobject.push_sup _)]
  simp_rw [match_leaf]
  rw [← LatTerm.map_eval F hi hj A]
  simp [F,size_push_of_mono,size_tensor,hr]

/-- Vary ordinary poles on two axes while fixing the spectator
rectangles at unit length (unit cubes). All lattice-term lengths
are those of the original pair. -/
lemma Reel.image_pair {X : D} (e : Reel L I X) {i j : I} (hne : i ≠ j)
    (c : Pole × Pole) (t : LatTerm (Pole × Pole)) (A : Pole × Pole → I → L.T.W.Patch)
    (hi : ∀ p, A p i = L.T.W.span (((c-p) ⊓ c).1, 1))
    (hj : ∀ p, A p j = L.T.W.span (((c-p) ⊓ c).2, 1))
    (ho : ∀ p k, k ≠ i → k ≠ j → A p k = L.T.W.span (Pole.H, 1)) :
    esize (t.eval (fun p => e.image (A p))) =
      ENNReal.ofReal (size (t.eval ((L.T.wire 1).square.lower c))) := by
  obtain ⟨r,hi',hj',ho'⟩ : ∃ r : Rectangle K, (c.1,1) ≤ r ∧ (c.2,1) ≤ r ∧ (Pole.H,1) ≤ r :=
    ((eventually_ge_atTop _).and ((eventually_ge_atTop _).and (eventually_ge_atTop _))).exists
  have hr (p) : Holds L I (A p) r := by
    intro k
    rcases eq_or_ne k i with rfl | h
    · rw [hi]; exact L.T.W.span_mono (hi'.trans' ⟨inf_le_right,le_rfl⟩)
    rcases eq_or_ne k j with rfl | h'
    · rw [hj]; exact L.T.W.span_mono (hj'.trans' ⟨inf_le_right,le_rfl⟩)
    rw [ho p k h h']; exact L.T.W.span_mono ho'
  simp_rw [fun p => e.image_eq (hr p)]
  rw [← LatTerm.map_eval (e.view r) (e.view_inf r) (e.view_sup r), e.view_esize]
  refine congrArg _ (size_pair hne (L.T.W.cut ho') ?_ (L.T.W.incl hi' ⊗ₘ L.T.W.incl hj')
    _ (fun p k => L.T.W.unput r (A p k)) t ?_ ?_)
  · rw [Sheet.size_cut, L.diag.laws.len]
    simp [Rectangle.vol]
  · intro p
    change (((L.T.wire 1).square.cut (inf_le_right : (c-p) ⊓ c ≤ c))).push _ = _
    rw [Wire.square_cut, Panel.wire_cut, Panel.wire_cut, Subobject.push_tensor,
      Sheet.push_cut, Sheet.push_cut, ← Sheet.unput_span, ← Sheet.unput_span, hi, hj]
  · intro p k h h'
    rw [← Sheet.unput_span, ho p k h h']

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Ops.Sequence
