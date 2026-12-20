module
public import OAI.NumberTheory.BSD.Cat.Gen.Core
public import OAI.NumberTheory.BSD.Cat.Mat.Matrix
public import OAI.NumberTheory.BSD.C06.Transfer.Free.Linear
public import OAI.NumberTheory.BSD.C06.Transfer.Biprod

/-!
# Additive completion

Matrices over a preadditive category (application: linearization
of tiles with coefficients), and key identities for pivots (a
position with vanishing rest of row and rest of column).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Transfer.Free
open Cat SMC SMC.Obj Preadd
open scoped ShaFiniteness.AddSeed
open scoped Classical

namespace Mat

structure Family (C : SMC) where
  I : Type
  [fintype : Fintype I]
  get : I → C.Obj

attribute [instance] Family.fintype

variable {C : SMC} [Preadd C]
  {W X Y Z : Family C}

/-- Source index first. -/
@[implicit_reducible] def Arrow (X Y : Family C) :=
  ∀ i j, X.get i ⟶ˢ Y.get j

instance : AddCommGroup (Arrow X Y) := by unfold Arrow; infer_instance

@[simp] theorem zero_apply (i j) : (0 : Arrow X Y) i j = 0 := rfl
@[simp] theorem add_apply (f g : Arrow X Y) (i j) : (f + g) i j = f i j + g i j := rfl

def comp (g : Arrow Y Z) (f : Arrow X Y) : Arrow X Z :=
  fun i k => ∑ j, g j k ∘ˢ f i j

theorem comp_apply (g : Arrow Y Z) (f : Arrow X Y) (i k) :
    comp g f i k = ∑ j, g j k ∘ˢ f i j := rfl

theorem assoc (h : Arrow Y Z) (g : Arrow X Y) (f : Arrow W X) :
    comp (comp h g) f = comp h (comp g f) := by
  funext i j
  simp only [comp_apply, sum_comp, comp_sum, Hom.assoc]
  rw [Finset.sum_comm]

theorem add_comp (g g' : Arrow Y Z) (f : Arrow X Y) :
    comp (g + g') f = comp g f + comp g' f := by
  funext i j
  simp [comp_apply, Preadd.add_comp, Finset.sum_add_distrib]

theorem comp_add (g : Arrow Y Z) (f f' : Arrow X Y) :
    comp g (f + f') = comp g f + comp g f' := by
  funext i j
  simp [comp_apply, Preadd.comp_add, Finset.sum_add_distrib]

structure Pivot (f : Arrow X Y) (i : X.I) (j : Y.I)
    (v : X.get i ⟶ˢ Y.get j) : Prop where
  eq : f i j = v
  src : ∀ i', i' ≠ i → f i' j = 0
  tgt : ∀ j', j' ≠ j → f i j' = 0

variable {f : Arrow X Y} {i : X.I} {j : Y.I} {v : X.get i ⟶ˢ Y.get j}

theorem Pivot.post (hf : Pivot f i j v) (g : Arrow Y Z) (k : Z.I) :
    comp g f i k = g j k ∘ˢ v := by
  rw [comp_apply, Fintype.sum_eq_single j, hf.eq]
  intro j' h
  rw [hf.tgt j' h, comp_zero]

theorem Pivot.pre (hf : Pivot f i j v) (g : Arrow W X) (k : W.I) :
    comp f g k j = v ∘ˢ g k i := by
  rw [comp_apply, Fintype.sum_eq_single i, hf.eq]
  intro i' h
  rw [hf.src i' h, zero_comp]

theorem Pivot.comp {g : Arrow Y Z} {k : Z.I} {u : Y.get j ⟶ˢ Z.get k}
    (hg : Pivot g j k u) (hf : Pivot f i j v) :
    Pivot (comp g f) i k (u ∘ˢ v) where
  eq := by rw [hf.post, hg.eq]
  src i' h := by rw [hg.pre, hf.src i' h, comp_zero]
  tgt k' h := by rw [hf.post, hg.tgt k' h, zero_comp]

theorem Pivot.ext {g : Arrow X Y} {w} (hf : Pivot f i j v) (hg : Pivot g i j w)
    (e : v = w) (k : Y.I) : f i k = g i k := by
  by_cases h : k = j
  · subst k; rw [hf.eq, hg.eq, e]
  · rw [hf.tgt k h, hg.tgt k h]

def scatter (p : X.I → Y.I) (v : ∀ i, X.get i ⟶ˢ Y.get (p i)) : Arrow X Y :=
  fun i => Pi.single (p i) (v i)

def gather (p : X.I → Y.I) (v : ∀ i, Y.get (p i) ⟶ˢ X.get i) : Arrow Y X :=
  fun j i => Pi.single (M := fun j => Y.get j ⟶ˢ X.get i) (p i) (v i) j

theorem scatter_off {p : X.I → Y.I} (v : ∀ i, X.get i ⟶ˢ Y.get (p i)) (h : j ≠ p i) :
    scatter (X := X) (Y := Y) p v i j = 0 := Pi.single_eq_of_ne h _

theorem gather_off {p : X.I → Y.I} (v : ∀ i, Y.get (p i) ⟶ˢ X.get i) (h : j ≠ p i) :
    gather (X := X) (Y := Y) p v j i = 0 := Pi.single_eq_of_ne h _

theorem scatter_pivot {p : X.I → Y.I} (hp : Function.Injective p)
    (u : ∀ i, X.get i ⟶ˢ Y.get (p i)) (i : X.I) :
    Pivot (scatter (X := X) (Y := Y) p u) i (p i) (u i) where
  eq := Pi.single_eq_same _ _
  src _ h := scatter_off u (hp.ne h.symm)
  tgt _ h := scatter_off u h

theorem gather_pivot {p : X.I → Y.I} (hp : Function.Injective p)
    (u : ∀ i, Y.get (p i) ⟶ˢ X.get i) (i : X.I) :
    Pivot (gather (X := X) (Y := Y) p u) (p i) i (u i) where
  eq := Pi.single_eq_same _ _
  src _ h := gather_off u h
  tgt _ h := gather_off u (hp.ne h.symm)

def ident (X : Family C) : Arrow X X :=
  scatter id (fun i => (X.get i).id)

theorem id_pivot (X : Family C) (i : X.I) : Pivot (ident X) i i (X.get i).id :=
  scatter_pivot Function.injective_id _ i

theorem id_comp (f : Arrow X Y) : comp (ident Y) f = f := by
  funext i j
  rw [(id_pivot Y j).pre, Hom.id_comp]

theorem comp_id (f : Arrow X Y) : comp f (ident X) = f := by
  funext i j
  rw [(id_pivot X i).post, Hom.comp_id]

/-! ## Binary biproducts -/

section
variable (X Y)

@[implicit_reducible] def both : Family C where
  I := X.I ⊕ Y.I
  get := Sum.elim X.get Y.get

def inl : Arrow X (both X Y) := scatter Sum.inl fun i => (X.get i).id
def inr : Arrow Y (both X Y) := scatter Sum.inr fun i => (Y.get i).id
def fst : Arrow (both X Y) X := gather Sum.inl fun i => (X.get i).id
def snd : Arrow (both X Y) Y := gather Sum.inr fun i => (Y.get i).id

theorem inl_pivot (i) : Pivot (inl X Y) i (.inl i) (X.get i).id :=
  scatter_pivot Sum.inl_injective _ i
theorem inr_pivot (i) : Pivot (inr X Y) i (.inr i) (Y.get i).id :=
  scatter_pivot Sum.inr_injective _ i
theorem fst_pivot (i) : Pivot (fst X Y) (.inl i) i (X.get i).id :=
  gather_pivot Sum.inl_injective _ i
theorem snd_pivot (i) : Pivot (snd X Y) (.inr i) i (Y.get i).id :=
  gather_pivot Sum.inr_injective _ i

theorem fst_inl : comp (fst X Y) (inl X Y) = ident X := by
  funext i j
  exact ((fst_pivot X Y i).comp (inl_pivot X Y i)).ext (id_pivot X i) (Hom.id_comp _) j

theorem snd_inr : comp (snd X Y) (inr X Y) = ident Y := by
  funext i j
  exact ((snd_pivot X Y i).comp (inr_pivot X Y i)).ext (id_pivot Y i) (Hom.id_comp _) j

set_option backward.isDefEq.respectTransparency false in
theorem fst_inr : comp (fst X Y) (inr X Y) = 0 := by
  funext i j
  rw [(inr_pivot X Y i).post, (fst_pivot X Y j).src _ (by simp), Preadd.zero_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem snd_inl : comp (snd X Y) (inl X Y) = 0 := by
  funext i j
  rw [(inl_pivot X Y i).post, (snd_pivot X Y j).src _ (by simp), Preadd.zero_comp]
  rfl

theorem total : comp (inl X Y) (fst X Y) + comp (inr X Y) (snd X Y) = ident (both X Y) := by
  funext i j
  rw [add_apply]
  cases i with
  | inl i =>
    rw [((inl_pivot X Y i).comp (fst_pivot X Y i)).ext
      (id_pivot (both X Y) (.inl i)) (Hom.id_comp _)]
    apply add_eq_left.mpr
    rw [comp_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(snd_pivot X Y k).src _ (by simp), Preadd.comp_zero]
  | inr i =>
    rw [((inr_pivot X Y i).comp (snd_pivot X Y i)).ext
      (id_pivot (both X Y) (.inr i)) (Hom.id_comp _)]
    apply add_eq_right.mpr
    rw [comp_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [(fst_pivot X Y k).src _ (by simp), Preadd.comp_zero]

end

variable (C) in
@[implicit_reducible] def seed : ShaFiniteness.AddSeed where
  Obj := Family C
  nonempty := ⟨{ I := Empty, get := Empty.elim }⟩
  Hom := Arrow
  id := ident
  comp := comp
  prod := both
  fst := fst
  snd := snd
  inl := inl
  inr := inr
  id_comp := id_comp
  comp_id := comp_id
  assoc := assoc
  add_comp := add_comp
  comp_add := comp_add
  fst_inl := fst_inl
  fst_inr := fst_inr
  snd_inl := snd_inl
  snd_inr := snd_inr
  total := total

/-! ## Monomial isomorphisms -/

def iso (e : X.I ≃ Y.I) (u : ∀ i, X.get i ≅ˢ Y.get (e i)) : (seed C).Iso X Y where
  hom := scatter e (fun i => (u i).hom)
  inv := gather e (fun i => (u i).inv)
  hom_inv := by
    funext i j
    obtain ⟨k, rfl⟩ := e.surjective i
    exact ((scatter_pivot (X := X) (Y := Y) e.injective (fun i => (u i).hom) k).comp
      (gather_pivot e.injective (fun i => (u i).inv) k)).ext
      (id_pivot Y (e k)) (u k).hom_inv j
  inv_hom := by
    funext i j
    exact ((gather_pivot (X := X) (Y := Y) e.injective (fun i => (u i).inv) i).comp
      (scatter_pivot e.injective (fun i => (u i).hom) i)).ext
      (id_pivot X i) (u i).inv_hom j

theorem iso_pivot (e : X.I ≃ Y.I) (u : ∀ i, X.get i ≅ˢ Y.get (e i)) (i) :
    Pivot (iso e u).hom i (e i) (u i).hom :=
  scatter_pivot e.injective _ i

/-! ## Singleton families -/

@[implicit_reducible] def one (A : C.Obj) : Family C where
  I := Unit
  get _ := A

variable {A B D : C.Obj}

def single (f : A ⟶ˢ B) : Arrow (one A) (one B) := fun _ _ => f

theorem single_pivot (f : A ⟶ˢ B) : Pivot (single f) () () f :=
  ⟨rfl, fun _ h => (h rfl).elim, fun _ h => (h rfl).elim⟩

theorem single_id (A : C.Obj) : single A.id = ident (one A) := by
  funext _ _
  exact (id_pivot (one A) ()).eq.symm

theorem single_comp (g : B ⟶ˢ D) (f : A ⟶ˢ B) :
    single (g ∘ˢ f) = comp (single g) (single f) := by
  funext _ _
  exact ((single_pivot g).comp (single_pivot f)).eq.symm

theorem single_add (f g : A ⟶ˢ B) : single (f + g) = single f + single g := rfl

/-! ## Decomposition -/

def incl (X : Family C) (i : X.I) : Arrow (one (X.get i)) X :=
  scatter (fun _ => i) (fun _ => (X.get i).id)

def proj (X : Family C) (i : X.I) : Arrow X (one (X.get i)) :=
  gather (fun _ => i) (fun _ => (X.get i).id)

theorem incl_pivot (X : Family C) (i) : Pivot (incl X i) () i (X.get i).id :=
  scatter_pivot (fun _ _ _ => rfl) _ _

theorem proj_pivot (X : Family C) (i) : Pivot (proj X i) i () (X.get i).id :=
  gather_pivot (fun _ _ _ => rfl) _ _

theorem proj_comp_incl (f : Arrow X Y) (i : X.I) (j : Y.I) :
    comp (proj Y j) (comp f (incl X i)) = single (f i j) := by
  funext _ _
  change _ = f i j
  erw [(proj_pivot Y j).pre, (incl_pivot X i).post, Hom.id_comp, Hom.comp_id]

theorem sum_apply {K : Type*} [Fintype K] (f : K → Arrow X Y) (i j) :
    (∑ k, f k) i j = ∑ k, f k i j :=
  map_sum (AddMonoidHom.mk' (fun f : Arrow X Y => f i j) (fun _ _ => rfl)) f _

def bip (X : Family C) :
    (seed C).Biproduct X (fun i => one (X.get i)) where
  proj := proj X
  incl := incl X
  diag i := by
    funext _ _
    exact ((proj_pivot X i).comp (incl_pivot X i)).ext (id_pivot (one (X.get i)) ()) (Hom.id_comp _) ()
  off {i j} h := by
    funext _ _
    change comp (proj X i) (incl X j) () () = _
    rw [(incl_pivot X j).post, (proj_pivot X i).src j h.symm, zero_comp]
    rfl
  total := by
    change ∑ i, comp (incl X i) (proj X i) = ident X
    funext i j
    rw [sum_apply, Fintype.sum_eq_single i]
    · exact ((incl_pivot X i).comp (proj_pivot X i)).ext (id_pivot X i) (Hom.id_comp _) j
    · intro k h
      rw [comp_apply]
      refine Finset.sum_eq_zero fun _ _ => ?_
      erw [(proj_pivot X k).src i h.symm, comp_zero]

/-! ## Size -/

structure Profile (R : Type 1) where
  I : Type
  finite : Fintype I
  get : I → R

theorem small {R : Type 1} (r : R → C.Obj) (hr : ∀ A, ∃ i, Nonempty (A ≅ˢ r i)) :
    (seed C).EssSmall := by
  refine ⟨Profile R, fun p => @Family.mk _ p.I p.finite (r ∘ p.get), ?_⟩
  intro (X : Family C)
  choose v ev using fun i => hr (X.get i)
  exact ⟨⟨X.I,X.fintype,v⟩, ⟨iso (.refl X.I) (fun i => (ev i).some)⟩⟩

/-! ## Evaluation -/

open ShaFiniteness ShaFiniteness.Stage

variable {S : Stage} (F : LinFun C S.smc)

abbrev val (X : Family C) : S.Obj :=
  S.pi fun i => F.obj (X.get i)

def eval (f : Arrow X Y) : val F X ⟶ₒ val F Y :=
  Stage.Obj.Hom.matrix (fun j i => F.map (f i j))

theorem eval_entry (f : Arrow X Y) (i j) :
    (eval F f).entry j i = F.map (f i j) :=
  by rw [eval, Stage.Obj.Hom.entry_matrix]

theorem eval_comp (g : Arrow Y Z) (f : Arrow X Y) :
    eval F (comp g f) = eval F g ∘ₒ eval F f := by
  apply Stage.Obj.Hom.entry_ext
  intro k i
  rw [eval_entry, comp_apply, F.map_sum, Stage.Obj.Hom.entry_comp]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_entry, eval_entry]
  exact F.map_comp _ _

theorem eval_ident (X : Family C) : eval F (ident X) = (val F X).id := by
  apply Stage.Obj.Hom.ext
  intro x
  funext i
  rw [eval, Stage.Obj.Hom.matrix_apply, Fintype.sum_eq_single i]
  · erw [(id_pivot X i).eq, F.map_id]
    rfl
  · intro j h
    erw [(id_pivot X i).src j h, F.map_zero]
    rfl

@[implicit_reducible] def model : (seed C).Model S where
  obj := val F
  map := eval F
  map_id := eval_ident F
  map_comp := eval_comp F
  map_add f g := by
    apply Stage.Obj.Hom.entry_ext
    intro k i
    rw [Stage.Obj.Hom.entry_add, eval_entry, eval_entry, eval_entry]
    exact F.map_add _ _

def modelIso (A : C.Obj) : val F (one A) ≅ₒ F.obj A where
  hom := Stage.Obj.eval _ ()
  bijective := by
    constructor
    · intro _ _ e
      exact funext fun _ => e
    · intro x
      exact ⟨fun _ => x, rfl⟩

theorem modelIso_nat (f : A ⟶ˢ B) :
    (modelIso F B).hom ∘ₒ eval F (single f) =
      F.map f ∘ₒ (modelIso F A).hom := by
  apply Stage.Obj.Hom.ext
  intro x
  change eval F (single f) x () = _
  erw [eval, Stage.Obj.Hom.matrix_apply, Fintype.sum_eq_single ()]
  · rfl
  · intro _ h; exact (h rfl).elim

/-! ## Natural transformations -/

theorem edge (f : Arrow X Y) (i j) :
    (bip Y).proj j ∘ₚ f ∘ₚ (bip X).incl i = single (f i j) :=
  proj_comp_incl f i j

theorem bip_proj_one (A : C.Obj) :
    (bip (one A)).proj () = (seed C).id (one A) := by
  funext _ _
  exact (proj_pivot (one A) ()).ext (id_pivot (one A) ()) rfl ()

section

open AddSeed.Biproduct

variable {T : AddSeed} {M L : (seed C).AddFun T}
  (t : ∀ A, M.obj (one A) ⟶ₚ L.obj (one A))

def lift (X : Family C) : M.obj X ⟶ₚ L.obj X :=
  ((bip X).map M).mapHom ((bip X).map L) (fun i => t (X.get i))

theorem lift_one (A : C.Obj) : lift t (one A) = t A := by
  have eq := ((bip (one A)).map M).proj_mapHom
    ((bip (one A)).map L) (fun i => t ((one A).get i)) ()
  rw [map_proj, map_proj, bip_proj_one, L.map_id, M.map_id,
      T.id_comp, T.comp_id] at eq
  exact eq

theorem lift_nat
    (h : ∀ {A B} (f : A ⟶ˢ B),
      t B ∘ₚ M.map (single f) = L.map (single f) ∘ₚ t A)
    (f : Arrow X Y) :
    lift t Y ∘ₚ M.map f = L.map f ∘ₚ lift t X := by
  refine ((bip X).map M).incl_ext fun i => ((bip Y).map L).proj_ext fun j => ?_
  simp only [lift, T.assoc]
  rw [mapHom_incl, ← T.assoc, proj_mapHom]
  simp only [map_proj, map_incl]
  rw [T.assoc, ← M.map_comp, ← M.map_comp,
      ← T.assoc (L.map f), ← T.assoc (L.map _), ← L.map_comp, ← L.map_comp,
      edge, h]

end

section

variable (M L : (seed C).Model S)

theorem liftTrans
    (t : ∀ A, M.obj (one A) ⟶ₒ L.obj (one A))
    (h : ∀ {A B} (f : A ⟶ˢ B),
      t B ∘ₒ M.map (single f) = L.map (single f) ∘ₒ t A) :
    ∃ u : M.NatTrans L, ∀ A, u.app (one A) = t A :=
  ⟨⟨lift (M := M.toAddFun) (L := L.toAddFun) t,
    lift_nat (M := M.toAddFun) (L := L.toAddFun) t h⟩,
    lift_one (M := M.toAddFun) (L := L.toAddFun) t⟩

theorem liftIso
    (t : ∀ A, M.obj (one A) ≅ₒ L.obj (one A))
    (h : ∀ {A B} (f : A ⟶ˢ B),
      (t B).hom ∘ₒ M.map (single f) = L.map (single f) ∘ₒ (t A).hom) :
    ∃ u : M.NatIso L, ∀ A, u.app (one A) = t A := by
  let a (X : Family C) : M.obj X ≅ₒ L.obj X :=
    (((bip X).map M.toAddFun).mapIso ((bip X).map L.toAddFun)
      (fun i => (t (X.get i)).toSeed)).toStage
  refine ⟨⟨a, lift_nat (M := M.toAddFun) (L := L.toAddFun) (fun A => (t A).hom) h⟩, ?_⟩
  intro A
  have e : (a (one A)).hom = (t A).hom :=
    lift_one (M := M.toAddFun) (L := L.toAddFun) (fun A => (t A).hom) A
  ext x
  exact DFunLike.congr_fun e x

end
end Mat
end OAI.NumberTheory.BSD.Transfer.Free
