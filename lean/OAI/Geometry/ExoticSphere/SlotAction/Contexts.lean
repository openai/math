import OAI.Geometry.ExoticSphere.SlotAction.LinearGrammar

/-!
Finite indexed families of colors present ordered contexts and their disjoint sums.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open OAI.CategoryTheory.DG Function _root_.CategoryTheory

structure ContextPresentation (C : Type) extends Inputs C where
  ctx : TermContext C
  key : ι ≃ ctx.Pos
  spell (i) : ctx.color (key i) = color i

variable {C D : Type}

namespace ContextPresentation

variable (X : ContextPresentation C)

theorem read (j) : X.color (X.key.symm j) = X.ctx.color j :=
  (X.spell _).symm.trans (congrArg _ (X.key.apply_symm_apply j))

abbrev ofCtx (x : TermContext C) : ContextPresentation C where
  toInputs := inputs x
  ctx := x
  key := Equiv.refl _
  spell _ := rfl

abbrev post (p : C → D) : ContextPresentation D where
  toInputs := X.toInputs.post p
  ctx := (X.ctx.post p).normalize
  key := X.key
  spell i := ((X.ctx.post p).normalize_color _).trans (congrArg _ (X.spell i))

abbrev nil : ContextPresentation C where
  ι := Empty
  color := Empty.elim
  ctx := ctx⟦⟧
  key := ⟨Empty.elim, Fin.elim0, fun i => i.elim, fun i => Fin.elim0 i⟩
  spell i := i.elim

abbrev atom (c : C) : ContextPresentation C where
  ι := Unit
  color _ := c
  ctx := ctx⟦c⟧
  key := show Unit ≃ Fin 1 from
    ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun j => (Fin.eq_zero j).symm⟩
  spell _ := rfl

abbrev index {I : Type} (a : I → C) {n} (r : I ≃ Fin n) : ContextPresentation C where
  ι := I
  color := a
  ctx := (TermContext.mk n (fun j => a (r.symm j))).normalize
  key := r
  spell i :=
    ((TermContext.mk n (fun j => a (r.symm j))).normalize_color _).trans
      (congrArg a (r.symm_apply_apply i))

abbrev any {I : Type} (a : I → C) [Finite I] : ContextPresentation C :=
  letI := Fintype.ofFinite I
  index a (Fintype.equivFin I)

abbrev sum (Y : ContextPresentation C) : ContextPresentation C :=
  index (Sum.elim X.color Y.color)
    ((Equiv.sumCongr X.key Y.key).trans finSumFinEquiv)

end ContextPresentation

attribute [local instance] asGrammar
open LinearGrammar
variable [LinearGrammar C] [LinearGrammar D]

namespace Inputs

variable {x y z : Inputs C}

def usedInputs (f : x ⟶ y) : Set x.ι := {i | ∃ j, i ∈ used (f.term j)}

theorem usedInputs_comp (f : x ⟶ y) (g : y ⟶ z) :
    usedInputs (f ≫ g) = {i | ∃ j ∈ usedInputs g, i ∈ used (f.term j)} := by
  ext i
  simp only [usedInputs, Set.mem_ofPred, term_comp, used_sub]
  exact ⟨fun ⟨k, j, h, h'⟩ => ⟨j, ⟨k, h⟩, h'⟩, fun ⟨j, ⟨k, h⟩, h'⟩ => ⟨k, j, h, h'⟩⟩

theorem usedInputs_comp_total (f : x ⟶ y) {g : y ⟶ z} (h : Total g) :
    usedInputs (f ≫ g) = usedInputs f := by
  rw [usedInputs_comp]
  ext i
  exact ⟨fun ⟨j, _, k⟩ => ⟨j, k⟩, fun ⟨j, k⟩ => ⟨j, h j, k⟩⟩

theorem usedInputs_pick (r : y.ι → x.ι) (hr : Injective r) (hc) :
    usedInputs (x.pick y r hr hc) = Set.range r := by
  ext i
  simp [usedInputs, term_pick, eq_comm]

theorem pick_id (x : Inputs C) :
    x.pick x id injective_id (fun _ => rfl) = 𝟙 x :=
  hom_ext fun _ => ascribe_refl _

theorem pick_comp (r : y.ι → x.ι) (hr : Injective r)
    (hc : ∀ i, x.color (r i) = y.color i)
    (s : z.ι → y.ι) (hs : Injective s)
    (hd : ∀ i, y.color (s i) = z.color i) :
    x.pick y r hr hc ≫ y.pick z s hs hd =
      x.pick z (r ∘ s) (hr.comp hs) (fun i => (hc _).trans (hd i)) := by
  apply hom_ext; intro
  rw [term_comp_pick, term_pick, chase_ascribe, term_pick]
  rfl

theorem pick_congr {r s : y.ι → x.ι} (e : ∀ i, r i = s i)
    {hr : Injective r} {hs : Injective s} {hc hd} :
    x.pick y r hr hc = x.pick y s hs hd := by cases funext e; rfl

end Inputs

namespace ContextPresentation

variable (X Y Z : ContextPresentation C)

def fromContext : inputs X.ctx ⟶ X.toInputs :=
  (inputs X.ctx).pick X.toInputs X.key X.key.injective X.spell

def toContext : X.toInputs ⟶ inputs X.ctx :=
  X.toInputs.pick (inputs X.ctx) X.key.symm X.key.symm.injective X.read

@[reassoc] theorem on_off : X.fromContext ≫ X.toContext = 𝟙 _ := by
  rw [fromContext, toContext, Inputs.pick_comp, ← Inputs.pick_id]
  exact Inputs.pick_congr X.key.apply_symm_apply

@[reassoc] theorem off_on : X.toContext ≫ X.fromContext = 𝟙 _ := by
  rw [fromContext, toContext, Inputs.pick_comp, ← Inputs.pick_id]
  exact Inputs.pick_congr X.key.symm_apply_apply

def contextMap (f : X.toInputs ⟶ Y.toInputs) : X.ctx ⟶ Y.ctx :=
  asHom (X.fromContext ≫ f ≫ Y.toContext)

def decode (f : X.ctx ⟶ Y.ctx) : X.toInputs ⟶ Y.toInputs :=
  X.toContext ≫ asInputs f ≫ Y.fromContext

theorem contextMap_decode (f : X.ctx ⟶ Y.ctx) :
    contextMap X Y (decode X Y f) = f := by
  unfold contextMap decode
  simp only [Category.assoc, on_off, on_off_assoc, Category.comp_id]
  rfl

theorem contextMap_id : contextMap X X (𝟙 _) = 𝟙 X.ctx := by
  rw [contextMap, Category.id_comp, on_off]
  rfl

theorem contextMap_comp (f : X.toInputs ⟶ Y.toInputs) (g : Y.toInputs ⟶ Z.toInputs) :
    contextMap X Z (f ≫ g) = contextMap X Y f ≫ contextMap Y Z g := by
  change asHom _ = asHom ((X.fromContext ≫ f ≫ Y.toContext) ≫ (Y.fromContext ≫ g ≫ Z.toContext))
  simp only [Category.assoc, off_on_assoc]

theorem term_contextMap (f : X.toInputs ⟶ Y.toInputs) (j : Y.ctx.Pos) :
    (contextMap X Y f).term j =
      ascribe (Inputs.pull X.fromContext (f.term (Y.key.symm j))) _ (Y.read j) := by
  rw [contextMap, ← Category.assoc]
  exact Inputs.term_comp_pick (x := Y.toInputs) (y := inputs Y.ctx)
    _ _ _ (X.fromContext ≫ f) j

theorem used_term_contextMap (f : X.toInputs ⟶ Y.toInputs) (j : Y.ctx.Pos) :
    LinearGrammar.used (x := inputs X.ctx) ((contextMap X Y f).term j) =
      X.key '' LinearGrammar.used (f.term (Y.key.symm j)) := by
  rw [term_contextMap, used_ascribe, Inputs.pull, used_sub, fromContext]
  ext i
  simp only [Inputs.term_pick, used_ascribe, used_var, Set.mem_singleton_iff, Set.mem_ofPred]
  exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩

theorem wire_contextMap (f : X.toInputs ⟶ Y.toInputs) (i : X.ι) (j : Y.ι) :
    slotMap (contextMap X Y f) (X.key i) = some (Y.key j) ↔ i ∈ used (f.term j) := by
  rw [TermContext.slotMap_some_iff]
  change _ ∈ LinearGrammar.used (x := inputs X.ctx) _ ↔ _
  rw [used_term_contextMap, Set.mem_image_iff_of_inverse
      X.key.symm_apply_apply X.key.apply_symm_apply,
    X.key.symm_apply_apply, Y.key.symm_apply_apply]

theorem live_contextMap (f : X.toInputs ⟶ Y.toInputs) (i : X.ι) :
    X.key i ∈ live (contextMap X Y f) ↔ i ∈ Inputs.usedInputs f := by
  constructor
  · rintro ⟨k, h⟩
    obtain ⟨j, rfl⟩ := Y.key.surjective k
    exact ⟨j, (wire_contextMap ..).mp h⟩
  · rintro ⟨j, h⟩
    exact ⟨Y.key j, (wire_contextMap ..).mpr h⟩

theorem active_contextMap (f : X.toInputs ⟶ Y.toInputs) :
    Active (contextMap X Y f) ↔ Inputs.Total f := by
  constructor
  · exact fun h i => (live_contextMap ..).mp (h _)
  · intro h j
    obtain ⟨i, rfl⟩ := X.key.surjective j
    exact (live_contextMap ..).mpr (h i)

theorem act {f : X.toInputs ⟶ Y.toInputs} (hf : Inputs.Total f) :
    Active (contextMap X Y f) :=
  (active_contextMap ..).mpr hf

end ContextPresentation

private theorem asVar_eq {x : TermContext C} (i : x.Pos) (c : C) (h : x.color i = c) :
    x.asVar i c h = ascribe (var (inputs x) i) c h := by
  subst h; rw [ascribe_refl]; rfl

theorem asInputs_select {x y : TermContext C} (r : y.Pos → x.Pos) (hr : Injective r)
    (hc : ∀ i, x.color (r i) = y.color i) :
    asInputs (x.select y r hr hc) = (inputs x).pick (inputs y) r hr hc :=
  Inputs.hom_ext fun _ => asVar_eq _ _ _

namespace ContextPresentation

variable (X Y : ContextPresentation C)

theorem contextMap_pick (r : Y.ι → X.ι) (hr : Injective r)
    (hc : ∀ i, X.color (r i) = Y.color i) :
    contextMap X Y (X.toInputs.pick Y.toInputs r hr hc) =
      X.ctx.select Y.ctx (X.key ∘ r ∘ Y.key.symm)
        (X.key.injective.comp (hr.comp Y.key.symm.injective))
        (fun j => (X.spell _).trans ((hc _).trans (Y.read j))) := by
  unfold contextMap fromContext toContext
  rw [Inputs.pick_comp, Inputs.pick_comp, ← asInputs_select]
  rfl

variable {p : C → D} (r : ChangeOfColors p)

private theorem on_post :
    (X.post p).fromContext = asInputs (X.ctx.post p).fromNormalized ≫ r.arrow X.fromContext := by
  unfold TermContext.fromNormalized fromContext
  erw [asInputs_select, r.arrow_pick, Inputs.pick_comp]
  rfl

private theorem off_post :
    (X.post p).toContext = r.arrow X.toContext ≫ asInputs (X.ctx.post p).toNormalized := by
  unfold TermContext.toNormalized toContext
  erw [asInputs_select, r.arrow_pick, Inputs.pick_comp]
  rfl

theorem contextMap_post (f : X.toInputs ⟶ Y.toInputs) :
    contextMap (X.post p) (Y.post p) (r.arrow f) =
      r.rename.functor.map (contextMap X Y f) := by
  unfold contextMap
  change asHom _ = asHom (asInputs (X.ctx.post p).fromNormalized ≫
    r.arrow (X.fromContext ≫ f ≫ Y.toContext) ≫ asInputs (Y.ctx.post p).toNormalized)
  simp only [on_post _ r, off_post _ r, r.arrow_comp, Category.assoc]

theorem projects_contextMap_pick (r : Y.ι → X.ι) (hr : Injective r)
    (hc : ∀ i, X.color (r i) = Y.color i)
    (h : StrictMono (X.key ∘ r ∘ Y.key.symm)) :
    Projects (contextMap X Y (X.toInputs.pick Y.toInputs r hr hc)) := by
  rw [contextMap_pick]; exact TermContext.projects_select _ h _

def fst : (X.sum Y).toInputs ⟶ X.toInputs :=
  Inputs.pick _ _ Sum.inl Sum.inl_injective (fun _ => rfl)

def snd : (X.sum Y).toInputs ⟶ Y.toInputs :=
  Inputs.pick _ _ Sum.inr Sum.inr_injective (fun _ => rfl)

omit [LinearGrammar C] in
theorem key_sum_inl (i : X.ι) :
    (X.sum Y).key (.inl i) = Fin.castAdd Y.ctx.len (X.key i) :=
  finSumFinEquiv_apply_left _

omit [LinearGrammar C] in
theorem key_sum_inr (i : Y.ι) :
    (X.sum Y).key (.inr i) = Fin.natAdd X.ctx.len (Y.key i) :=
  finSumFinEquiv_apply_right _

theorem cuts :
    Cuts (contextMap (X.sum Y) X (X.fst Y)) (contextMap (X.sum Y) Y (X.snd Y)) := by
  constructor
  · apply projects_contextMap_pick (X.sum Y) X
    intro i j h
    dsimp only [Function.comp_apply]
    rw [key_sum_inl X Y _, key_sum_inl X Y _, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  · apply projects_contextMap_pick (X.sum Y) Y
    intro i j h
    dsimp only [Function.comp_apply]
    rw [key_sum_inr X Y _, key_sum_inr X Y _, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h _)

  ext i
  obtain ⟨i, rfl⟩ := (X.sum Y).key.surjective i
  erw [Set.mem_compl_iff, live_contextMap, live_contextMap]
  erw [fst, snd, Inputs.usedInputs_pick, Inputs.usedInputs_pick]
  change i ∈ Set.range (@Sum.inr X.ι Y.ι) ↔ i ∉ Set.range (@Sum.inl X.ι Y.ι)
  cases i <;> simp [Set.mem_range]

end ContextPresentation
end SlotAction

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace SlotAction
open _root_.CategoryTheory LinearGrammar
variable {C D : Type}

namespace Inputs

/-- `Inputs` sum. -/
abbrev sum (x y : Inputs C) : Inputs C :=
  ⟨x.ι ⊕ y.ι, Sum.elim x.color y.color⟩

abbrev atom (c : C) : Inputs C := (ContextPresentation.atom c).toInputs

variable [LinearGrammar C]
variable {x y z w : Inputs C}

abbrev fst (x y : Inputs C) : x.sum y ⟶ x :=
  pick _ _ Sum.inl Sum.inl_injective (fun _ => rfl)

abbrev snd (x y : Inputs C) : x.sum y ⟶ y :=
  pick _ _ Sum.inr Sum.inr_injective (fun _ => rfl)

theorem term_fst (x y : Inputs C) (i : x.ι) : (x.fst y).term i = var (x.sum y) (.inl i) :=
  ascribe_refl _

theorem term_snd (x y : Inputs C) (i : y.ι) : (x.snd y).term i = var (x.sum y) (.inr i) :=
  ascribe_refl _

theorem term_comp_fst (f : x ⟶ y.sum z) (i : y.ι) :
    (f ≫ y.fst z).term i = f.term (.inl i) :=
  (term_comp_pick ..).trans (ascribe_refl _)

theorem term_comp_snd (f : x ⟶ y.sum z) (i : z.ι) :
    (f ≫ y.snd z).term i = f.term (.inr i) :=
  (term_comp_pick ..).trans (ascribe_refl _)

theorem sum_ext {f g : x ⟶ y.sum z}
    (h : f ≫ y.fst z = g ≫ y.fst z) (k : f ≫ y.snd z = g ≫ y.snd z) : f = g := by
  apply hom_ext
  rintro (i|i)
  · rw [← term_comp_fst, ← term_comp_fst, h]
  · rw [← term_comp_snd, ← term_comp_snd, k]

def pairing (f : x ⟶ y) (g : x ⟶ z)
    (h : Disjoint (usedInputs f) (usedInputs g)) : x ⟶ y.sum z where
  term
    | .inl i => f.term i
    | .inr i => g.term i
  disjointInputs := by
    rintro (i|i) (j|j) a hi hj
    · exact congrArg Sum.inl (f.disjointInputs hi hj)
    · exact (Set.disjoint_left.mp h ⟨_, hi⟩ ⟨_, hj⟩).elim
    · exact (Set.disjoint_left.mp h ⟨_, hj⟩ ⟨_, hi⟩).elim
    · exact congrArg Sum.inr (g.disjointInputs hi hj)

@[reassoc] theorem pairing_fst (f : x ⟶ y) (g : x ⟶ z) (h) :
    pairing f g h ≫ y.fst z = f :=
  hom_ext fun _ => term_comp_fst _ _

@[reassoc] theorem pairing_snd (f : x ⟶ y) (g : x ⟶ z) (h) :
    pairing f g h ≫ y.snd z = g :=
  hom_ext fun _ => term_comp_snd _ _

theorem usedInputs_split (f : x ⟶ y.sum z) :
    usedInputs f = usedInputs (f ≫ y.fst z) ∪ usedInputs (f ≫ y.snd z) := by
  ext i
  simp [usedInputs, term_comp_fst, term_comp_snd]

theorem usedInputs_comp_subset (f : x ⟶ y) (g : y ⟶ z) : usedInputs (f ≫ g) ⊆ usedInputs f := by
  rw [usedInputs_comp]
  rintro i ⟨j, _, h⟩
  exact ⟨_, h⟩

theorem usedInputs_disjoint (x y : Inputs C) :
    Disjoint (usedInputs (x.fst y)) (usedInputs (x.snd y)) := by
  erw [fst, snd, usedInputs_pick, usedInputs_pick, Set.disjoint_left]
  rintro _ ⟨_, rfl⟩ ⟨_, h⟩
  cases h

/-- Side-by-side maps. -/
def sumMap (f : x ⟶ z) (g : y ⟶ w) : x.sum y ⟶ z.sum w :=
  pairing _ _ <| (usedInputs_disjoint x y).mono
    (usedInputs_comp_subset _ f) (usedInputs_comp_subset _ g)

theorem term_sumMap_inl (f : x ⟶ z) (g : y ⟶ w) (i : z.ι) :
    (sumMap f g).term (.inl i) = (x.fst y ≫ f).term i := rfl

theorem term_sumMap_inr (f : x ⟶ z) (g : y ⟶ w) (i : w.ι) :
    (sumMap f g).term (.inr i) = (x.snd y ≫ g).term i := rfl

@[reassoc] theorem sumMap_fst (f : x ⟶ z) (g : y ⟶ w) :
    sumMap f g ≫ z.fst w = x.fst y ≫ f :=
  pairing_fst ..

@[reassoc] theorem sumMap_snd (f : x ⟶ z) (g : y ⟶ w) :
    sumMap f g ≫ z.snd w = x.snd y ≫ g :=
  pairing_snd ..

theorem Total.sumMap {f : x ⟶ z} {g : y ⟶ w}
    (hf : Total f) (hg : Total g) : Total (Inputs.sumMap f g) := by
  intro i
  change i ∈ usedInputs _
  erw [usedInputs_split, sumMap_fst, sumMap_snd, usedInputs_comp_total _ hf,
      usedInputs_comp_total _ hg,
    fst, snd, usedInputs_pick, usedInputs_pick]
  cases i
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

def zero (x y : Inputs C) : x ⟶ y where
  term i := vac _ _
  disjointInputs := by simp [CategoryTheory.DG.DisjointSupports]

theorem term_zero (x y : Inputs C) (i) : (zero x y).term i = vac _ _ := rfl

theorem zero_iff {f : x ⟶ y} : f = zero x y ↔ usedInputs f = ∅ := by
  constructor
  · rintro rfl; simp [usedInputs, term_zero]
  · intro h
    apply hom_ext
    intro i
    rw [term_zero, ← used_empty]
    refine Set.eq_empty_of_forall_notMem ?_
    intro j hj
    exact Set.notMem_empty j (h ▸ show j ∈ usedInputs f from ⟨_, hj⟩)

theorem usedInputs_zero (x y : Inputs C) : usedInputs (zero x y) = ∅ := zero_iff.mp rfl

@[reassoc] theorem comp_zero (f : x ⟶ y) (z : Inputs C) : f ≫ zero y z = zero x z := by
  simp [zero_iff, usedInputs_comp, usedInputs_zero]

@[reassoc] theorem zero_comp (x : Inputs C) (g : y ⟶ z) : zero x y ≫ g = zero x z :=
  zero_iff.mpr <| Set.subset_empty_iff.mp <|
    (usedInputs_comp_subset _ g).trans (usedInputs_zero _ _).subset

def left (x y : Inputs C) : x ⟶ x.sum y :=
  pairing (𝟙 _) (zero _ _) (by simp [usedInputs_zero])

def right (x y : Inputs C) : y ⟶ x.sum y :=
  pairing (zero _ _) (𝟙 _) (by simp [usedInputs_zero])

@[reassoc] theorem left_fst (x y : Inputs C) : x.left y ≫ x.fst y = 𝟙 x :=
  pairing_fst ..

@[reassoc] theorem left_snd (x y : Inputs C) : x.left y ≫ x.snd y = zero x y :=
  pairing_snd ..

@[reassoc] theorem right_fst (x y : Inputs C) : x.right y ≫ x.fst y = zero y x :=
  pairing_fst ..

@[reassoc] theorem right_snd (x y : Inputs C) : x.right y ≫ x.snd y = 𝟙 y :=
  pairing_snd ..

@[reassoc] theorem left_sumMap (f : x ⟶ z) (g : y ⟶ w) :
    x.left y ≫ sumMap f g = f ≫ z.left w := by
  apply sum_ext
  · simp only [Category.assoc, sumMap_fst, left_fst, left_fst_assoc, Category.comp_id]
  · simp only [Category.assoc, sumMap_snd, left_snd, left_snd_assoc, zero_comp, comp_zero]

theorem Total.of_comp {f : x ⟶ y} (g : y ⟶ z) (h : Total (f ≫ g)) :
    Total f :=
  fun i => usedInputs_comp_subset _ _ (h i)

theorem total_left (x y : Inputs C) : Total (x.left y) :=
  .of_comp (x.fst y) (by rw [left_fst]; exact .id _)

theorem total_right (x y : Inputs C) : Total (x.right y) :=
  .of_comp (x.snd y) (by rw [right_snd]; exact .id _)

def swap (x y : Inputs C) : x.sum y ⟶ y.sum x :=
  pairing (x.snd y) (x.fst y) (usedInputs_disjoint ..).symm

@[reassoc] theorem swap_fst (x y : Inputs C) :
    x.swap y ≫ y.fst x = x.snd y := pairing_fst ..

@[reassoc] theorem swap_snd (x y : Inputs C) :
    x.swap y ≫ y.snd x = x.fst y := pairing_snd ..

@[reassoc] theorem swap_swap (x y : Inputs C) :
    x.swap y ≫ y.swap x = 𝟙 _ := by
  apply sum_ext <;> simp only [Category.id_comp, Category.assoc, swap_fst, swap_snd]

theorem total_swap (x y : Inputs C) : Total (x.swap y) :=
  .of_comp (y.swap x) (by rw [swap_swap]; exact .id _)

variable (x y z) in
def assoc : (x.sum y).sum z ⟶ x.sum (y.sum z) :=
  pick _ _ _ (Equiv.sumAssoc ..).symm.injective (by rintro (_|(_|_)) <;> rfl)

@[reassoc] theorem assoc_fst (x y z : Inputs C) :
    x.assoc y z ≫ x.fst (y.sum z) = (x.sum y).fst z ≫ x.fst y := by
  unfold assoc fst
  erw [pick_comp, pick_comp]; rfl

@[reassoc] theorem assoc_snd_fst (x y z : Inputs C) :
    x.assoc y z ≫ x.snd (y.sum z) ≫ y.fst z = (x.sum y).fst z ≫ x.snd y := by
  unfold assoc fst snd
  erw [pick_comp, pick_comp, pick_comp]; rfl

@[reassoc] theorem assoc_snd_snd (x y z : Inputs C) :
    x.assoc y z ≫ x.snd (y.sum z) ≫ y.snd z = (x.sum y).snd z := by
  unfold assoc snd
  erw [pick_comp, pick_comp]; rfl

theorem total_assoc (x y z : Inputs C) : Total (x.assoc y z) :=
  total_pick _ _ _ (Equiv.sumAssoc ..).symm.surjective

def unassoc (x y z : Inputs C) : x.sum (y.sum z) ⟶ (x.sum y).sum z :=
  pick _ _ _ (Equiv.sumAssoc ..).injective (by rintro ((_|_)|_) <;> rfl)

theorem total_unassoc (x y z : Inputs C) : Total (x.unassoc y z) :=
  total_pick _ _ _ (Equiv.sumAssoc ..).surjective

@[reassoc] theorem unassoc_assoc (x y z : Inputs C) :
    x.unassoc y z ≫ x.assoc y z = 𝟙 _ := by
  rw [unassoc, assoc, pick_comp, ← pick_id]
  exact pick_congr (Equiv.sumAssoc ..).apply_symm_apply

variable [LinearGrammar D]

def sumToReindex (p : C → D) (x y : Inputs C) :
    (x.post p).sum (y.post p) ⟶ (x.sum y).post p :=
  pick _ _ id Function.injective_id (by rintro (_|_) <;> rfl)

omit [LinearGrammar C] in
theorem total_sumToReindex (p : C → D) (x y : Inputs C) : Total (sumToReindex p x y) :=
  total_pick _ _ _ Function.surjective_id

@[reassoc] theorem sumToReindex_fst {p : C → D} (r : ChangeOfColors p) (x y : Inputs C) :
    sumToReindex p x y ≫ r.arrow (x.fst y) = (x.post p).fst (y.post p) := by
  erw [sumToReindex, fst, ChangeOfColors.arrow_pick, pick_comp]; rfl

@[reassoc] theorem sumToReindex_snd {p : C → D} (r : ChangeOfColors p) (x y : Inputs C) :
    sumToReindex p x y ≫ r.arrow (x.snd y) = (x.post p).snd (y.post p) := by
  erw [sumToReindex, snd, ChangeOfColors.arrow_pick, pick_comp]; rfl

def reindexToSum (p : C → D) (x y : Inputs C) :
    (x.sum y).post p ⟶ (x.post p).sum (y.post p) :=
  pick _ _ id Function.injective_id (by rintro (_|_) <;> rfl)

omit [LinearGrammar C] in
theorem total_reindexToSum (p : C → D) (x y : Inputs C) : Total (reindexToSum p x y) :=
  total_pick _ _ _ Function.surjective_id

omit [LinearGrammar C] in
@[reassoc] theorem sumToReindex_reindexToSum (p : C → D) (x y : Inputs C) :
    sumToReindex p x y ≫ reindexToSum p x y = 𝟙 _ := by
  rw [sumToReindex, reindexToSum, pick_comp, ← pick_id]; rfl

omit [LinearGrammar C] in
@[reassoc] theorem reindexToSum_sumToReindex (p : C → D) (x y : Inputs C) :
    reindexToSum p x y ≫ sumToReindex p x y = 𝟙 _ := by
  rw [reindexToSum, sumToReindex, pick_comp, ← pick_id]; rfl

@[reassoc] theorem reindexToSum_fst {p : C → D} (r : ChangeOfColors p) (x y : Inputs C) :
    reindexToSum p x y ≫ (x.post p).fst (y.post p) = r.arrow (x.fst y) := by
  rw [← sumToReindex_fst r, reindexToSum_sumToReindex_assoc]

@[reassoc] theorem reindexToSum_snd {p : C → D} (r : ChangeOfColors p) (x y : Inputs C) :
    reindexToSum p x y ≫ (x.post p).snd (y.post p) = r.arrow (x.snd y) := by
  rw [← sumToReindex_snd r, reindexToSum_sumToReindex_assoc]

end Inputs

end SlotAction

end

end OAI.Geometry.ExoticSphere
