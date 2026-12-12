import OAI.Geometry.ExoticSphere.SlotAction.CentralCharges

/-!
Tensor splitting and generation by thin objects reduce polynomial charge identities to elementary
tests.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction
open _root_.CategoryTheory Category
open OAI.CategoryTheory.DG Inputs VertexActions

namespace Reindexing
variable {C : Type} (x y : ContextPresentation C)

def swap : Reindexing (x.sum y) (y.sum x) :=
  ⟨Equiv.sumComm _ _,by rintro (_|_) <;> rfl⟩

lemma swap_arrow [LinearGrammar C] :
    (Reindexing.swap x y).arrow = Inputs.swap _ _ := by
  apply sum_ext
  · rw [swap_fst, fst, arrow, pick_comp]; rfl
  · rw [swap_snd, snd, arrow, pick_comp]; rfl

end Reindexing

namespace VertexActions

variable (x y : Inputs SignedColor) (j : y.ι) (w : (y.color j).slots) (r : Bool)

lemma attachBand_inr_fst :
    attachBand (x.sum y) (.inr j) w r ≫ fst x y = fst _ _ ≫ fst x y := by
  apply hom_ext
  intro i
  rw [term_comp_fst, term_comp_fst, term_fst, term_ne]
  simp

lemma attachBand_inr_snd :
    attachBand (x.sum y) (.inr j) w r ≫ snd x y =
      sumMap (snd x y) (𝟙 band) ≫ attachBand y j w r :=
  attachBand_pick (x := x.sum y) Sum.inr Sum.inr_injective (fun _ => rfl) j w r

lemma attachBand_inr :
    attachBand (x.sum y) (.inr j) w r =
      x.assoc y band ≫ sumMap (𝟙 x) (attachBand y j w r) := by
  apply sum_ext
  · rw [attachBand_inr_fst, Category.assoc, sumMap_fst, comp_id, assoc_fst]
  rw [attachBand_inr_snd, Category.assoc, sumMap_snd, ← Category.assoc]
  congr 1
  apply sum_ext
  · rw [sumMap_fst, Category.assoc, assoc_snd_fst]
  · rw [sumMap_snd, comp_id, Category.assoc, assoc_snd_snd]

end VertexActions

namespace VacuumCharge
attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

variable {F : SplitDiagram (TermContext SignedColor) DGCat} (s : VacuumCharge F bandContext)
    (x y : ContextPresentation SignedColor)

lemma slotCharge_swap (i : x.ι) (r w a) :
    ((s.slotCharge (x.sum y) (.inl i) r w).markedEnd a).map
      (F.totalMap (x.sum y) (y.sum x) (total_swap _ _)) =
    (s.slotCharge (y.sum x) (.inr i) r w).markedEnd
      ((F.totalMap (x.sum y) (y.sum x) (total_swap _ _)).obj a) := by
  rw [← F.totalMap_congr _ _ (Reindexing.swap x y).total (total_swap _ _)
      (Reindexing.swap_arrow x y)]
  exact s.slotCharge_realization (Reindexing.swap x y) (.inr i) r w a

lemma slotCharge_inr (j : y.ι) (r w a) :
    ((s.slotCharge (x.sum y) (.inr j) r w).markedEnd a).map (F.splitSum x y) =
      (BasedEnd₀.one ((F.splitSum x y).obj a).1).pair
      ((s.slotCharge y j r w).markedEnd ((F.splitSum x y).obj a).2) := by
  rw [slotCharge_markedEnd, slotCharge_markedEnd,
      s.transportCharge_congr _ _ _
        ((total_assoc _ _ _).comp ((Total.id _).sumMap (total_attachBand _ _ _ _))) _
        (attachBand_inr ..),
      s.transportCharge_split x y x y (.id _) (total_attachBand _ j w r), F.totalMap_id]
  rfl

lemma slotCharge_inl (i : x.ι) (r w a) :
    ((s.slotCharge (x.sum y) (.inl i) r w).markedEnd a).map (F.splitSum x y) =
      ((s.slotCharge x i r w).markedEnd ((F.splitSum x y).obj a).1).pair
      (BasedEnd₀.one ((F.splitSum x y).obj a).2) := by
  apply BasedEnd₀.cancel (DGCat.dk_iso (β_ (F.obj x.ctx) (F.obj y.ctx)).hom).1
  · rfl
  rw [← BasedEnd₀.map_comp, ← F.swap_splitSum, BasedEnd₀.map_comp, slotCharge_swap, slotCharge_inr,
      BasedEnd₀.pair_swap]
  let z := F.totalMap (x.sum y) (y.sum x) (total_swap _ _)
  have e : (F.splitSum y x).obj (z.obj a) =
      (((F.splitSum x y).obj a).2, ((F.splitSum x y).obj a).1) :=
    DGCat.obj_congr (F.swap_splitSum x y) a
  rw [e]

lemma polynomialMap_inl (i : x.ι) (r p a) :
    ((s.polynomialMap (x.sum y) (.inl i) r p).markedEnd a).map (F.splitSum x y) =
      ((s.polynomialMap x i r p).markedEnd ((F.splitSum x y).obj a).1).map
        (DGCat.rightPt (F.obj x.ctx) ((F.splitSum x y).obj a).2) := by
  refine ((s.polynomialMap_actionFamily (x.sum y) (.inl i) r a).map (F.splitSum x y)).ext
    ((s.polynomialMap_actionFamily x i r ((F.splitSum x y).obj a).1).map
      (DGCat.rightPt _ ((F.splitSum x y).obj a).2)) rfl ?_ p
  intro w
  rw [polynomialMap_X, polynomialMap_X, slotCharge_inl, BasedEnd₀.map_rightPt]

lemma polynomialMap_inr (j : y.ι) (r p a) :
    ((s.polynomialMap (x.sum y) (.inr j) r p).markedEnd a).map (F.splitSum x y) =
      ((s.polynomialMap y j r p).markedEnd ((F.splitSum x y).obj a).2).map
        (DGCat.leftPt ((F.splitSum x y).obj a).1 (F.obj y.ctx)) := by
  refine ((s.polynomialMap_actionFamily (x.sum y) (.inr j) r a).map (F.splitSum x y)).ext
    ((s.polynomialMap_actionFamily y j r ((F.splitSum x y).obj a).2).map
      (DGCat.leftPt ((F.splitSum x y).obj a).1 _)) rfl ?_ p
  intro w
  rw [polynomialMap_X, polynomialMap_X, slotCharge_inr, BasedEnd₀.map_leftPt]

end VacuumCharge
end SlotAction

end

end OAI.Geometry.ExoticSphere

/-! ## Thin generation -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction
open _root_.CategoryTheory MonoidalCategory OAI.CategoryTheory.DG

namespace ContextPresentation

variable {C : Type}

private abbrev cut (n : ℕ) : Fin n ⊕ Unit ≃ Fin (n+1) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) (show Unit ≃ Fin 1 from
    ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun i => (Fin.eq_zero i).symm⟩)).trans finSumFinEquiv

lemma via_sum (P : ContextPresentation C → Prop)
    (reel : ∀ x y, Reindexing x y → P x → P y)
    (empty : ∀ x, IsEmpty x.ι → P x)
    (atom : ∀ c, P (.atom c))
    (add : ∀ x y, P x → P y → P (x.sum y))
    (x : ContextPresentation C) : P x := by
  suffices ∀ n, (x.ι ≃ Fin n) → P x from this _ x.key
  intro n
  induction n generalizing x with
  | zero =>
    exact fun e => empty x ⟨fun i => Fin.elim0 (e i)⟩
  | succ n ih =>
    intro e
    let k := (cut n).trans e.symm
    let l := index (fun i => x.color (k (.inl i))) (Equiv.refl (Fin n))
    let r := ContextPresentation.atom (x.color (k (.inr ())))
    let u : Reindexing x (l.sum r) := ⟨k, by rintro (_|_) <;> rfl⟩
    exact reel _ _ u.symm (add l r (ih l (Equiv.refl (Fin n))) (atom _))

end ContextPresentation

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

private lemma pairs {X Y : DGCat} {x : X.Obj} {y : Y.Obj}
    {p : X.Obj → Prop} {q : Y.Obj → Prop} {r : (X ⊗ Y).Obj → Prop}
    (hl : X.bundled.BuiltFrom p x)
    (hr : Y.bundled.BuiltFrom q y)
    (one : ∀ i, p i → ∀ j, q j → (X ⊗ Y).bundled.BuiltFrom r (i, j)) :
    (X ⊗ Y).bundled.BuiltFrom r (x, y) :=
  hl.map (DGCat.quasiFunctor (DGCat.rightPt X y)) fun i h =>
    hr.map (DGCat.quasiFunctor (DGCat.leftPt i Y)) (one i h)

namespace VacuumCharge

variable {F : SplitDiagram (TermContext SignedColor) DGCat} (s : VacuumCharge F bandContext)
    (x y : ContextPresentation SignedColor)

lemma independentOfTurn_lift {a} {b c}
    (h : (F.obj x.ctx ⊗ F.obj y.ctx).bundled.Isomorphic ((F.splitSum x y).obj a) (b, c))
    (hb : s.IndependentOfTurn x b) (hc : s.IndependentOfTurn y c) :
    s.IndependentOfTurn (x.sum y) a := by
  intro i r r' w
  apply (BasedEnd₀.ext_mk _).mp
  refine (s.slotCharge _ i r' w).markedEnd_eq (x := (s.slotCharge _ i r w).markedEnd a)
    (i := a) ?_ rfl
  apply BasedEnd₀.reflect_map (s.splitSum_ff x y)
  let p := (F.splitSum x y).obj a
  cases i with
  | inl i =>
    rw [slotCharge_inl, slotCharge_inl]
    have k (v : Bool) :=
      (s.slotCharge x i v w).isomorphic_l (T := (F.obj y.ctx).bundled) (p := p) (p' := (b, c)) h
    refine (k r).trans ?_
    rw [show (b, c).1 = b from rfl, hb.slotCharge_markedEnd_eq _ r r']
    exact (k r').symm
  | inr j =>
    rw [slotCharge_inr, slotCharge_inr]
    have k (v : Bool) :=
      (s.slotCharge y j v w).isomorphic_r (S := (F.obj x.ctx).bundled) (p := p) (p' := (b, c)) h
    refine (k r).trans ?_
    rw [show (b, c).2 = c from rfl, hc.slotCharge_markedEnd_eq _ r r']
    exact (k r').symm

def Generates : Prop :=
  ∀ a, (F.obj x.ctx).bundled.BuiltFrom (s.IndependentOfTurn x) a

lemma generates_sum (dk : DGCat.DKEquivalence (F.splitSum x y))
    (l : s.Generates x) (r : s.Generates y) :
    s.Generates (x.sum y) := by
  intro a
  apply (CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.map_iff
      (DGCat.quasiFunctor (F.splitSum x y))
    ((DGCat.qff_iff_quasiFunctor _).mp dk.1)).mp
  let p := (F.splitSum x y).obj a
  refine pairs (l p.1) (r p.2) ?_
  intro b hb c hc
  obtain ⟨a', h⟩ := dk.2 (b, c)
  refine CategoryTheory.BigradedDG.Morita.BundledCategory.BuiltFrom.isomorphic (.of ?_) h
  exact ⟨a', s.independentOfTurn_lift x y h hb hc, rfl⟩

lemma generates_realization (e : Reindexing x y) (l : s.Generates x) : s.Generates y := by
  intro b
  obtain ⟨a, h⟩ := (DGCat.dk_iso (e.iso F).hom).2 b
  exact ((l a).map (DGCat.quasiFunctor (e.iso F).hom) fun _ ha =>
    .of (s.independentOfTurn_realization e ha)).isomorphic h

open Inputs VertexActions

lemma slotCharge_nonband (i : x.ι) (h : x.color i ≠ .band) (r r' w) (a) :
    (s.slotCharge x i r w).markedEnd a = (s.slotCharge x i r' w).markedEnd a := by
  rw [slotCharge_markedEnd, slotCharge_markedEnd]
  apply transportCharge_congr
  apply hom_ext
  intro j
  by_cases e : j = i
  · subst j
    apply VertexOperation.ext
    · rw [vertexInput_attachBand, vertexInput_attachBand]
    funext d
    rw [bandWord_attachBand, bandWord_attachBand, ite_eq_left h, ite_eq_left h]
  · rw [term_ne _ _ _ _ e, term_ne _ _ _ _ e]

lemma generates_nonband (h : ∀ i, x.color i ≠ .band) : s.Generates x :=
  fun a => .of fun i r r' w =>
    (BasedEnd₀.ext_mk _).mp (s.slotCharge_nonband x i (h i) r r' w a)

lemma generates_all (dk : ∀ x y : ContextPresentation SignedColor, DGCat.DKEquivalence
      (F.splitSum x y))
    (hub' : s.Generates bandContext) :
    ∀ x, s.Generates x :=
  ContextPresentation.via_sum _ (s.generates_realization)
    (fun x h => s.generates_nonband x fun i => (h.false i).elim)
    (fun c => if h : c = .band then h.symm ▸ hub' else s.generates_nonband _ fun _ => h)
    (fun x y => s.generates_sum x y (dk x y))

end VacuumCharge
end SlotAction

end

end OAI.Geometry.ExoticSphere

/-! ## Pure denominator tests -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000

namespace SlotAction
open OAI.CategoryTheory.DG _root_.CategoryTheory Category MonoidalCategory

section Reeling
variable {C : Type} [LinearGrammar C]
attribute [local instance] asGrammar
open ContextPresentation

private lemma sum_bij {I J K : Type} {r : I → K} {s : J → K}
    (hr : Function.Injective r) (hs : Function.Injective s)
    (e : Set.range s = (Set.range r)ᶜ) :
    Function.Bijective (Sum.elim r s) := by
  have aux (i j) (h : r i = s j) : False := by
    have h' : s j ∈ (Set.range r)ᶜ := by rw [← e]; exact ⟨_,rfl⟩
    exact h' ⟨i, h⟩
  constructor
  · rintro (i|j) (i'|j') h
    · exact congrArg _ (hr h)
    · exact (aux _ _ h).elim
    · exact (aux _ _ h.symm).elim
    · exact congrArg _ (hs h)
  · intro k
    by_cases h : k ∈ Set.range r
    · obtain ⟨i, hi⟩ := h
      exact ⟨.inl i, hi⟩
    · obtain ⟨j, hj⟩ := (show k ∈ Set.range s by rwa [e])
      exact ⟨.inr j, hj⟩

lemma cut_realization (F : SplitDiagram (TermContext C) DGCat)
    {x l r : TermContext C} {p : x ⟶ l} {q : x ⟶ r} (c : Cuts p q) :
    ∃ e : Reindexing (ofCtx x) ((ofCtx l).sum (ofCtx r)),
      F.totalMap _ _ e.total ≫ F.splitSum (ofCtx l) (ofCtx r) = F.split c := by
  obtain ⟨⟨f, hf⟩, ⟨g, hg⟩, h⟩ := c
  rw [TermContext.pick_live, TermContext.pick_live] at h
  let e : Reindexing (ofCtx x)
      ((ofCtx (x.pre f)).sum (ofCtx (x.pre g))) :=
    ⟨Equiv.ofBijective _ (sum_bij hf.injective hg.injective h), by rintro (_|_) <;> rfl⟩
  use e
  apply F.to_splitSum
  · rw [Reindexing.arrow, Inputs.fst, Inputs.pick_comp, contextMap_pick]
    rfl
  · rw [Reindexing.arrow, Inputs.snd, Inputs.pick_comp, contextMap_pick]
    rfl

end Reeling

attribute [local irreducible] CategoryTheory.BigradedDG.Cochain.coh CategoryTheory.BigradedDG.tensor

namespace VacuumCharge

variable {F : SplitDiagram (TermContext SignedColor) DGCat} (s : VacuumCharge F bandContext)
    (x y : ContextPresentation SignedColor)
    {Z : DGCat}

lemma inverts_splitSum (dk : DGCat.DKEquivalence (F.splitSum x y))
    (g : F.obj x.ctx ⊗ F.obj y.ctx ⟶ Z) :
    InvertsClasses (s.pointwiseDenominators (x.sum y)) (F.splitSum x y ≫ g) ↔
      (∀ c, InvertsClasses (s.pointwiseDenominators x) (DGCat.rightPt _ c ≫ g)) ∧
      (∀ b, InvertsClasses (s.pointwiseDenominators y) (DGCat.leftPt b _ ≫ g)) := by
  constructor
  · intro k
    constructor
    · rintro c _ ⟨_, ⟨i, r, p, hp, rfl⟩, b, rfl⟩
      obtain ⟨a, h⟩ := dk.2 (b, c)
      have u := k _ (s.polynomialMap_pointwiseDenominators (x.sum y) (.inl i) r p hp a)
      rw [HomogeneousClass.map_comp, BasedEnd₀.map_denominator, polynomialMap_inl,
          BasedEnd₀.map_rightPt] at u
      rw [HomogeneousClass.map_comp, BasedEnd₀.map_denominator, BasedEnd₀.map_rightPt]
      exact ((s.polynomialMap x i r p).isomorphic_l (T := (F.obj y.ctx).bundled)
        (p := (F.splitSum x y).obj a) (p' := (b, c)) h).inverts g u
    · rintro b _ ⟨_, ⟨i, r, p, hp, rfl⟩, c, rfl⟩
      obtain ⟨a, h⟩ := dk.2 (b, c)
      have u := k _ (s.polynomialMap_pointwiseDenominators (x.sum y) (.inr i) r p hp a)
      rw [HomogeneousClass.map_comp, BasedEnd₀.map_denominator, polynomialMap_inr,
          BasedEnd₀.map_leftPt] at u
      rw [HomogeneousClass.map_comp, BasedEnd₀.map_denominator, BasedEnd₀.map_leftPt]
      exact ((s.polynomialMap y i r p).isomorphic_r (S := (F.obj x.ctx).bundled)
        (p := (F.splitSum x y).obj a) (p' := (b, c)) h).inverts g u
  · rintro ⟨l, r⟩ _ ⟨_, ⟨i, t, p, hp, rfl⟩, a, rfl⟩
    rw [HomogeneousClass.map_comp, BasedEnd₀.map_denominator]
    cases i with
    | inl i =>
      rw [polynomialMap_inl, ← BasedEnd₀.map_denominator, ← HomogeneousClass.map_comp]
      exact l _ _ (s.polynomialMap_pointwiseDenominators x i t p hp _)
    | inr i =>
      rw [polynomialMap_inr, ← BasedEnd₀.map_denominator, ← HomogeneousClass.map_comp]
      exact r _ _ (s.polynomialMap_pointwiseDenominators y i t p hp _)

lemma inverts_realization (e : Reindexing x y) (g : F.obj y.ctx ⟶ Z) :
    InvertsClasses (s.pointwiseDenominators x) (F.totalMap _ _ e.total ≫ g) ↔
    InvertsClasses (s.pointwiseDenominators y) g := by
  rw [invertsClasses_comp, ← s.pointwiseDenominators_realization e]
  rfl

lemma split_test (dk : ∀ x y : ContextPresentation SignedColor, DGCat.DKEquivalence
      (F.splitSum x y))
    {a l r : TermContext SignedColor} {p : a ⟶ l} {q : a ⟶ r} (c : Cuts p q)
    (g : F.obj l ⊗ F.obj r ⟶ Z) :
    InvertsClasses (s.denominators a) (F.split c ≫ g) ↔
      (∀ c, InvertsClasses (s.denominators l) (DGCat.rightPt _ c ≫ g)) ∧
      (∀ b, InvertsClasses (s.denominators r) (DGCat.leftPt b _ ≫ g)) := by
  obtain ⟨e, h⟩ := cut_realization F c
  rw [← h, Category.assoc, VacuumCharge.denominators, s.inverts_realization _ _ e]
  exact s.inverts_splitSum (.ofCtx l) (.ofCtx r) (dk _ _) g

lemma active_test (b : CategoryTheory.BigradedDG.Morita.FractionCalculus) (σ : s.TurnInvariant)
    (gen : ∀ x, s.Generates x) {x y : TermContext SignedColor} {f : x ⟶ y} (hf : Active f)
    (g : F.obj y ⟶ Z) (h : InvertsClasses (s.denominators y) g) :
    InvertsClasses (s.denominators x) (F.map hf ≫ g) := by
  let a := ContextPresentation.ofCtx x
  let d := ContextPresentation.ofCtx y
  have ht : Inputs.Total (a.decode d f) := by
    rw [← a.active_contextMap d, ContextPresentation.contextMap_decode]
    exact hf
  have k : F.totalMap a d ht = F.map hf := by
    unfold SplitDiagram.totalMap
    congr 1; exact ContextPresentation.contextMap_decode _ _ _
  rw [← k]
  exact s.inverts_active σ a d ht b (gen a) h

lemma empty_test {x : TermContext SignedColor} (h : IsEmpty (Slot x)) :
    ∀ d ∈ s.denominators x, d.Invertible := by
  rintro _ ⟨_, ⟨i, _⟩, _⟩
  exact (h.false i).elim

end VacuumCharge
end SlotAction

end

end OAI.Geometry.ExoticSphere
