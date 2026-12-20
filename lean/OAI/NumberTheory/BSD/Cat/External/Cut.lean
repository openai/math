module
public import OAI.NumberTheory.BSD.Cat.Mat.Defs
public import OAI.NumberTheory.BSD.Cat.External.Basic
public import OAI.NumberTheory.BSD.Cat.Ultra.Exact

/-!
# Cut and biproduct operations on Externals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

variable {ι : Type*} {C : ι → Stage} {D : Stage} {P : Transport C D}
variable {X Y Z : P.External}

section Exact
variable [P.Exact]

instance : PartialOrder X.Cut :=
  PartialOrder.lift Cut.fin (fun _ _ h => Cut.ext <| congrFun h)

theorem Cut.le_iff {U V : X.Cut} : U ≤ V ↔ ∀ i, U.fin i ≤ V.fin i := Iff.rfl

theorem Cut.fin_mono (i : ι) : Monotone (fun U : X.Cut => U.fin i) := fun _ _ h => h i

theorem Cut.lim_mono : Monotone (fun U : X.Cut => U.lim) := by
  intro U V h
  exact U.link.le V.link h

instance : Top X.Cut :=
  ⟨⟨fun _ => ⊤, ⊤, X.link.cut_top⟩⟩

@[simp, extproj] theorem Cut.top_fin (i : ι) :
    (⊤ : X.Cut).fin i = ⊤ := rfl
@[simp, extproj] theorem Cut.top_lim :
    (⊤ : X.Cut).lim = ⊤ := rfl

instance : Bot X.Cut :=
  ⟨⟨fun _ => ⊥, ⊥, X.link.cut_bot⟩⟩

@[simp, extproj] theorem Cut.bot_fin (i : ι) :
    (⊥ : X.Cut).fin i = ⊥ := rfl
@[simp, extproj] theorem Cut.bot_lim :
    (⊥ : X.Cut).lim = ⊥ := rfl

instance : Min X.Cut :=
  ⟨fun U V => ⟨fun i => (U.fin i) ⊓ (V.fin i), U.lim ⊓ V.lim, U.link.inf V.link⟩⟩

@[simp, extproj] theorem Cut.inf_fin (U V : X.Cut) (i : ι) :
    (U ⊓ V).fin i = (U.fin i) ⊓ (V.fin i) := rfl
@[simp, extproj] theorem Cut.inf_lim (U V : X.Cut) :
    (U ⊓ V).lim = U.lim ⊓ V.lim := rfl

instance : Max X.Cut :=
  ⟨fun U V => ⟨fun i => (U.fin i) ⊔ (V.fin i), U.lim ⊔ V.lim, U.link.sup V.link⟩⟩

@[simp, extproj] theorem Cut.sup_fin (U V : X.Cut) (i : ι) :
    (U ⊔ V).fin i = (U.fin i) ⊔ (V.fin i) := rfl
@[simp, extproj] theorem Cut.sup_lim (U V : X.Cut) :
    (U ⊔ V).lim = U.lim ⊔ V.lim := rfl

instance : Lattice X.Cut where
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h k i := sup_le (h i) (k i)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k i := le_inf (h i) (k i)

instance : BoundedOrder X.Cut where
  le_top _ _ := le_top
  bot_le _ _ := bot_le

private def finMap (i : ι) : BoundedLatticeHom X.Cut (X.fin i).Cut where
  toFun U := U.fin i
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

private def limMap : BoundedLatticeHom X.Cut X.lim.Cut where
  toFun U := U.lim
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl

@[simp, extproj] theorem Cut.finset_sup_fin {κ : Type*} (s : Finset κ) (f : κ → X.Cut) (i : ι) :
    (s.sup f).fin i = s.sup (fun j => (f j).fin i) :=
  map_finset_sup (finMap i) s f

@[simp, extproj] theorem Cut.finset_sup_lim {κ : Type*} (s : Finset κ) (f : κ → X.Cut) :
    (s.sup f).lim = s.sup (fun j => (f j).lim) :=
  map_finset_sup limMap s f

@[simp, extproj] theorem Cut.finset_inf_fin {κ : Type*} (s : Finset κ) (f : κ → X.Cut) (i : ι) :
    (s.inf f).fin i = s.inf (fun j => (f j).fin i) :=
  map_finset_inf (finMap i) s f

@[simp, extproj] theorem Cut.finset_inf_lim {κ : Type*} (s : Finset κ) (f : κ → X.Cut) :
    (s.inf f).lim = s.inf (fun j => (f j).lim) :=
  map_finset_inf limMap s f

@[implicit_reducible] def Hom.map (f : X ⟶ₓ Y) (U : X.Cut) : Y.Cut :=
  ⟨fun i => (f.fin i).map (U.fin i), f.lim.map U.lim, f.link.map U.link⟩

@[simp, extproj] theorem Hom.map_fin (f : X ⟶ₓ Y) (U : X.Cut) (i : ι) :
    (Hom.map f U).fin i = (f.fin i).map (U.fin i) := rfl
@[simp, extproj] theorem Hom.map_lim (f : X ⟶ₓ Y) (U : X.Cut) :
    (Hom.map f U).lim = f.lim.map U.lim := rfl

@[implicit_reducible] def Hom.comap (f : X ⟶ₓ Y) (V : Y.Cut) : X.Cut :=
  ⟨fun i => (f.fin i).comap (V.fin i), f.lim.comap V.lim, f.link.comap V.link⟩

@[simp, extproj] theorem Hom.comap_fin (f : X ⟶ₓ Y) (V : Y.Cut) (i : ι) :
    (Hom.comap f V).fin i = (f.fin i).comap (V.fin i) := rfl
@[simp, extproj] theorem Hom.comap_lim (f : X ⟶ₓ Y) (V : Y.Cut) :
    (Hom.comap f V).lim = f.lim.comap V.lim := rfl

@[implicit_reducible] def Hom.ker (f : X ⟶ₓ Y) : X.Cut :=
  ⟨fun i => (f.fin i).ker, f.lim.ker, (f.comap ⊥).link⟩

@[simp, extproj] theorem Hom.ker_fin (f : X ⟶ₓ Y) (i : ι) :
    (Hom.ker f).fin i = (f.fin i).ker := rfl
@[simp, extproj] theorem Hom.ker_lim (f : X ⟶ₓ Y) :
    (Hom.ker f).lim = f.lim.ker := rfl

@[implicit_reducible] def Hom.range (f : X ⟶ₓ Y) : Y.Cut :=
  ⟨fun i => (f.fin i).range, f.lim.range, (f.map ⊤).link⟩

@[simp, extproj] theorem Hom.range_fin (f : X ⟶ₓ Y) (i : ι) :
    (Hom.range f).fin i = (f.fin i).range := rfl
@[simp, extproj] theorem Hom.range_lim (f : X ⟶ₓ Y) :
    (Hom.range f).lim = f.lim.range := rfl

@[implicit_reducible] def Cut.sub (U : X.Cut) : P.External :=
  ⟨fun i => (U.fin i).sub, U.lim.sub, X.link.sub U.link⟩

@[simp, extproj] theorem Cut.sub_fin (U : X.Cut) (i : ι) :
    (Cut.sub U).fin i = (U.fin i).sub := rfl
@[simp, extproj] theorem Cut.sub_lim (U : X.Cut) :
    (Cut.sub U).lim = U.lim.sub := rfl

@[implicit_reducible] def Cut.quot (U : X.Cut) : P.External :=
  ⟨fun i => (U.fin i).quot, U.lim.quot, X.link.quot U.link⟩

@[simp, extproj] theorem Cut.quot_fin (U : X.Cut) (i : ι) :
    (Cut.quot U).fin i = (U.fin i).quot := rfl
@[simp, extproj] theorem Cut.quot_lim (U : X.Cut) :
    (Cut.quot U).lim = U.lim.quot := rfl

@[implicit_reducible] def Cut.incl (U : X.Cut) : U.sub ⟶ₓ X :=
  ⟨fun i => (U.fin i).incl, U.lim.incl, X.link.rel_incl U.link⟩

@[simp, extproj] theorem Cut.incl_fin (U : X.Cut) (i : ι) :
    (Cut.incl U).fin i = (U.fin i).incl := rfl
@[simp, extproj] theorem Cut.incl_lim (U : X.Cut) :
    (Cut.incl U).lim = U.lim.incl := rfl

@[implicit_reducible] def Cut.proj (U : X.Cut) : X ⟶ₓ U.quot :=
  ⟨fun i => (U.fin i).proj, U.lim.proj, X.link.rel_proj U.link⟩

@[simp, extproj] theorem Cut.proj_fin (U : X.Cut) (i : ι) :
    (Cut.proj U).fin i = (U.fin i).proj := rfl
@[simp, extproj] theorem Cut.proj_lim (U : X.Cut) :
    (Cut.proj U).lim = U.lim.proj := rfl

@[implicit_reducible] def Hom.restrict (f : X ⟶ₓ Y) (V : Y.Cut) (h : f.range ≤ V) : X ⟶ₓ V.sub :=
  ⟨fun i => (f.fin i).restrict (V.fin i) (h i),
   f.lim.restrict V.lim (Cut.lim_mono h),
   f.link.restrict V.link h⟩

@[simp, extproj] theorem Hom.restrict_fin (f : X ⟶ₓ Y) (V : Y.Cut) (h : f.range ≤ V) (i : ι) :
    (Hom.restrict f V h).fin i = (f.fin i).restrict (V.fin i) (h i) := rfl
@[simp, extproj] theorem Hom.restrict_lim (f : X ⟶ₓ Y) (V : Y.Cut) (h : f.range ≤ V) :
    (Hom.restrict f V h).lim = f.lim.restrict V.lim (Cut.lim_mono h) := rfl

@[implicit_reducible] def Hom.descend (f : X ⟶ₓ Y) (U : X.Cut) (h : U ≤ f.ker) : U.quot ⟶ₓ Y :=
  ⟨fun i => (f.fin i).descend (U.fin i) (h i),
   f.lim.descend U.lim (Cut.lim_mono h),
   f.link.descend U.link h⟩

@[simp, extproj] theorem Hom.descend_fin (f : X ⟶ₓ Y) (U : X.Cut) (h : U ≤ f.ker) (i : ι) :
    (Hom.descend f U h).fin i = (f.fin i).descend (U.fin i) (h i) := rfl
@[simp, extproj] theorem Hom.descend_lim (f : X ⟶ₓ Y) (U : X.Cut) (h : U ≤ f.ker) :
    (Hom.descend f U h).lim = f.lim.descend U.lim (Cut.lim_mono h) := rfl

@[implicit_reducible] def Hom.subMap (f : X ⟶ₓ Y) (U : X.Cut) (V : Y.Cut) (h : f.map U ≤ V) :
    U.sub ⟶ₓ V.sub :=
  ⟨fun i => (f.fin i).subMap (U.fin i) (V.fin i) (h i),
   f.lim.subMap U.lim V.lim (Cut.lim_mono h),
   f.link.subMap U.link V.link h⟩

@[simp, extproj] theorem Hom.subMap_fin (f : X ⟶ₓ Y) (U : X.Cut) (V : Y.Cut) (h : f.map U ≤ V) (i : ι) :
    (Hom.subMap f U V h).fin i = (f.fin i).subMap (U.fin i) (V.fin i) (h i) := rfl
@[simp, extproj] theorem Hom.subMap_lim (f : X ⟶ₓ Y) (U : X.Cut) (V : Y.Cut) (h : f.map U ≤ V) :
    (Hom.subMap f U V h).lim = f.lim.subMap U.lim V.lim (Cut.lim_mono h) := rfl

@[implicit_reducible] def Hom.quotMap (f : X ⟶ₓ Y) (U : X.Cut) (V : Y.Cut) (h : f.map U ≤ V) :
    U.quot ⟶ₓ V.quot :=
  ⟨fun i => (f.fin i).quotMap (U.fin i) (V.fin i) (h i),
   f.lim.quotMap U.lim V.lim (Cut.lim_mono h),
   f.link.quotMap U.link V.link h⟩

@[simp, extproj] theorem Hom.quotMap_fin (f : X ⟶ₓ Y) (U : X.Cut) (V : Y.Cut) (h : f.map U ≤ V) (i : ι) :
    (Hom.quotMap f U V h).fin i = (f.fin i).quotMap (U.fin i) (V.fin i) (h i) := rfl
@[simp, extproj] theorem Hom.quotMap_lim (f : X ⟶ₓ Y) (U : X.Cut) (V : Y.Cut) (h : f.map U ≤ V) :
    (Hom.quotMap f U V h).lim = f.lim.quotMap U.lim V.lim (Cut.lim_mono h) := rfl

end Exact

/-! ## Biproducts -/

@[implicit_reducible] def prod (X Y : P.External) : P.External :=
  ⟨fun i => (X.fin i) ×ₒ (Y.fin i), X.lim ×ₒ Y.lim, X.link.prod Y.link⟩

@[simp, extproj] theorem prod_fin (X Y : P.External) (i : ι) :
    (prod X Y).fin i = ((X.fin i) ×ₒ (Y.fin i)) := rfl
@[simp, extproj] theorem prod_lim (X Y : P.External) :
    (prod X Y).lim = (X.lim ×ₒ Y.lim) := rfl

scoped infixr:35 " ×ₓ " => prod

variable {W : P.External}

@[implicit_reducible] def fst (X Y : P.External) : X ×ₓ Y ⟶ₓ X :=
  ⟨fun i => (X.fin i).fst (Y.fin i), X.lim.fst Y.lim, X.link.rel_fst Y.link⟩

@[simp, extproj] theorem fst_fin (X Y : P.External) (i : ι) :
    (fst X Y).fin i = (X.fin i).fst (Y.fin i) := rfl
@[simp, extproj] theorem fst_lim (X Y : P.External) :
    (fst X Y).lim = X.lim.fst Y.lim := rfl

@[implicit_reducible] def snd (X Y : P.External) : X ×ₓ Y ⟶ₓ Y :=
  ⟨fun i => (X.fin i).snd (Y.fin i), X.lim.snd Y.lim, X.link.rel_snd Y.link⟩

@[simp, extproj] theorem snd_fin (X Y : P.External) (i : ι) :
    (snd X Y).fin i = (X.fin i).snd (Y.fin i) := rfl
@[simp, extproj] theorem snd_lim (X Y : P.External) :
    (snd X Y).lim = X.lim.snd Y.lim := rfl

@[implicit_reducible] def inl (X Y : P.External) : X ⟶ₓ X ×ₓ Y :=
  ⟨fun i => (X.fin i).inl (Y.fin i), X.lim.inl Y.lim, X.link.rel_inl Y.link⟩

@[simp, extproj] theorem inl_fin (X Y : P.External) (i : ι) :
    (inl X Y).fin i = (X.fin i).inl (Y.fin i) := rfl
@[simp, extproj] theorem inl_lim (X Y : P.External) :
    (inl X Y).lim = X.lim.inl Y.lim := rfl

@[implicit_reducible] def inr (X Y : P.External) : Y ⟶ₓ X ×ₓ Y :=
  ⟨fun i => (X.fin i).inr (Y.fin i), X.lim.inr Y.lim, X.link.rel_inr Y.link⟩

@[simp, extproj] theorem inr_fin (X Y : P.External) (i : ι) :
    (inr X Y).fin i = (X.fin i).inr (Y.fin i) := rfl
@[simp, extproj] theorem inr_lim (X Y : P.External) :
    (inr X Y).lim = X.lim.inr Y.lim := rfl

@[implicit_reducible] def Hom.prod (f : X ⟶ₓ Y) (g : X ⟶ₓ Z) : X ⟶ₓ Y ×ₓ Z :=
  ⟨fun i => (f.fin i).prod (g.fin i), f.lim.prod g.lim, f.link.prod g.link⟩

@[simp, extproj] theorem Hom.prod_fin (f : X ⟶ₓ Y) (g : X ⟶ₓ Z) (i : ι) :
    (Hom.prod f g).fin i = (f.fin i).prod (g.fin i) := rfl
@[simp, extproj] theorem Hom.prod_lim (f : X ⟶ₓ Y) (g : X ⟶ₓ Z) :
    (Hom.prod f g).lim = f.lim.prod g.lim := rfl

@[implicit_reducible] def Hom.prodMap (f : X ⟶ₓ Y) (g : Z ⟶ₓ W) : X ×ₓ Z ⟶ₓ Y ×ₓ W :=
  ⟨fun i => (f.fin i).prodMap (g.fin i), f.lim.prodMap g.lim, f.link.prodMap g.link⟩

@[simp, extproj] theorem Hom.prodMap_fin (f : X ⟶ₓ Y) (g : Z ⟶ₓ W) (i : ι) :
    (Hom.prodMap f g).fin i = (f.fin i).prodMap (g.fin i) := rfl
@[simp, extproj] theorem Hom.prodMap_lim (f : X ⟶ₓ Y) (g : Z ⟶ₓ W) :
    (Hom.prodMap f g).lim = f.lim.prodMap g.lim := rfl

@[implicit_reducible] def Cut.prod [P.Exact] (U : X.Cut) (V : Y.Cut) : (X ×ₓ Y).Cut :=
  ⟨fun i => (U.fin i).prod (V.fin i), U.lim.prod V.lim, U.link.prod V.link⟩

@[simp, extproj] theorem Cut.prod_fin [P.Exact] (U : X.Cut) (V : Y.Cut) (i : ι) :
    (Cut.prod U V).fin i = (U.fin i).prod (V.fin i) := rfl
@[simp, extproj] theorem Cut.prod_lim [P.Exact] (U : X.Cut) (V : Y.Cut) :
    (Cut.prod U V).lim = U.lim.prod V.lim := rfl

@[implicit_reducible] def Hom.graph [P.Exact] (f : X ⟶ₓ Y) : (X ×ₓ Y).Cut :=
  ⟨fun i => (f.fin i).graph, f.lim.graph, f.link.graph⟩

@[simp, extproj] theorem Hom.graph_fin [P.Exact] (f : X ⟶ₓ Y) (i : ι) :
    (Hom.graph f).fin i = (f.fin i).graph := rfl
@[simp, extproj] theorem Hom.graph_lim [P.Exact] (f : X ⟶ₓ Y) :
    (Hom.graph f).lim = f.lim.graph := rfl

variable {κ : Type} [Finite κ] {A B : κ → P.External}

section
variable (P)

@[implicit_reducible] def _root_.OAI.NumberTheory.ShaFiniteness.Stage.Transport.pi (A : κ → P.External) : P.External :=
  ⟨fun i => (C i).pi (fun j => (A j).fin i), D.pi (fun j => (A j).lim), Link.pi fun j => (A j).link⟩

@[simp, extproj] theorem pi_fin (A : κ → P.External) (i : ι) :
    (P.pi A).fin i = (C i).pi (fun j => (A j).fin i) := rfl
@[simp, extproj] theorem pi_lim (A : κ → P.External) :
    (P.pi A).lim = D.pi (fun j => (A j).lim) := rfl

end

@[implicit_reducible] def eval (A : κ → P.External) (j : κ) : P.pi A ⟶ₓ A j :=
  ⟨fun i => Obj.eval (fun j => (A j).fin i) j,
   Obj.eval (fun j => (A j).lim) j,
   without_expected_type Link.rel_eval (fun j => (A j).link) j⟩

@[simp, extproj] theorem eval_fin (A : κ → P.External) (j : κ) (i : ι) :
    (eval A j).fin i = Obj.eval (fun j => (A j).fin i) j := rfl
@[simp, extproj] theorem eval_lim (A : κ → P.External) (j : κ) :
    (eval A j).lim = Obj.eval (fun j => (A j).lim) j := rfl

@[implicit_reducible] def single [DecidableEq κ] (A : κ → P.External) (j : κ) : A j ⟶ₓ P.pi A :=
  ⟨fun i => Obj.single (fun j => (A j).fin i) j,
   Obj.single (fun j => (A j).lim) j,
   without_expected_type Link.rel_single (fun j => (A j).link) j⟩

@[simp, extproj] theorem single_fin [DecidableEq κ] (A : κ → P.External) (j : κ) (i : ι) :
    (single A j).fin i = Obj.single (fun j => (A j).fin i) j := rfl
@[simp, extproj] theorem single_lim [DecidableEq κ] (A : κ → P.External) (j : κ) :
    (single A j).lim = Obj.single (fun j => (A j).lim) j := rfl

@[implicit_reducible] def Hom.pi (f : ∀ j, X ⟶ₓ A j) : X ⟶ₓ P.pi A :=
  ⟨fun i => Obj.Hom.pi (fun j => (f j).fin i),
   Obj.Hom.pi (fun j => (f j).lim),
   without_expected_type Link.rel_pi fun j => (f j).link⟩

@[simp, extproj] theorem Hom.pi_fin (f : ∀ j, X ⟶ₓ A j) (i : ι) :
    (Hom.pi f).fin i = Obj.Hom.pi (fun j => (f j).fin i) := rfl
@[simp, extproj] theorem Hom.pi_lim (f : ∀ j, X ⟶ₓ A j) :
    (Hom.pi f).lim = Obj.Hom.pi (fun j => (f j).lim) := rfl

@[implicit_reducible] def Hom.piMap (f : ∀ j, A j ⟶ₓ B j) : P.pi A ⟶ₓ P.pi B :=
  ⟨fun i => Obj.Hom.piMap (fun j => (f j).fin i),
   Obj.Hom.piMap (fun j => (f j).lim),
   without_expected_type Link.rel_piMap fun j => (f j).link⟩

@[simp, extproj] theorem Hom.piMap_fin (f : ∀ j, A j ⟶ₓ B j) (i : ι) :
    (Hom.piMap f).fin i = Obj.Hom.piMap (fun j => (f j).fin i) := rfl
@[simp, extproj] theorem Hom.piMap_lim (f : ∀ j, A j ⟶ₓ B j) :
    (Hom.piMap f).lim = Obj.Hom.piMap (fun j => (f j).lim) := rfl

@[implicit_reducible] def Cut.pi [P.Exact] (U : ∀ j, (A j).Cut) : (P.pi A).Cut :=
  ⟨fun i => Obj.Cut.pi (fun j => (U j).fin i),
   Obj.Cut.pi (fun j => (U j).lim),
   without_expected_type Link.rel_pi_cut fun j => (U j).link⟩

@[simp, extproj] theorem Cut.pi_fin [P.Exact] (U : ∀ j, (A j).Cut) (i : ι) :
    (Cut.pi U).fin i = Obj.Cut.pi (fun j => (U j).fin i) := rfl
@[simp, extproj] theorem Cut.pi_lim [P.Exact] (U : ∀ j, (A j).Cut) :
    (Cut.pi U).lim = Obj.Cut.pi (fun j => (U j).lim) := rfl

@[implicit_reducible] def Iso.prod (e : X ≅ₓ Y) (f : Z ≅ₓ W) : X ×ₓ Z ≅ₓ Y ×ₓ W :=
  ⟨fun i => (e.fin i).prod (f.fin i), e.lim.prod f.lim, (e.hom.prodMap f.hom).link⟩

@[simp, extproj] theorem Iso.prod_fin (e : X ≅ₓ Y) (f : Z ≅ₓ W) (i : ι) :
    (Iso.prod e f).fin i = (e.fin i).prod (f.fin i) := rfl
@[simp, extproj] theorem Iso.prod_lim (e : X ≅ₓ Y) (f : Z ≅ₓ W) :
    (Iso.prod e f).lim = e.lim.prod f.lim := rfl

@[implicit_reducible] def Iso.pi (e : ∀ j, A j ≅ₓ B j) : P.pi A ≅ₓ P.pi B :=
  ⟨fun i => Obj.Iso.pi (fun j => (e j).fin i),
   Obj.Iso.pi (fun j => (e j).lim),
   (Hom.piMap fun j => (e j).hom).link⟩

@[simp, extproj] theorem Iso.pi_fin (e : ∀ j, A j ≅ₓ B j) (i : ι) :
    (Iso.pi e).fin i = Obj.Iso.pi (fun j => (e j).fin i) := rfl
@[simp, extproj] theorem Iso.pi_lim (e : ∀ j, A j ≅ₓ B j) :
    (Iso.pi e).lim = Obj.Iso.pi (fun j => (e j).lim) := rfl

@[implicit_reducible] def Hom.desc (f : X ⟶ₓ Z) (g : Y ⟶ₓ Z) : X ×ₓ Y ⟶ₓ Z :=
  ⟨fun i => (f.fin i).desc (g.fin i), f.lim.desc g.lim, (f ∘ₓ X.fst Y + g ∘ₓ X.snd Y).link⟩

@[simp, extproj] theorem Hom.desc_fin (f : X ⟶ₓ Z) (g : Y ⟶ₓ Z) (i : ι) :
    (Hom.desc f g).fin i = (f.fin i).desc (g.fin i) := rfl
@[simp, extproj] theorem Hom.desc_lim (f : X ⟶ₓ Z) (g : Y ⟶ₓ Z) :
    (Hom.desc f g).lim = f.lim.desc g.lim := rfl

@[implicit_reducible] def Hom.descPi (f : ∀ j, A j ⟶ₓ X) : P.pi A ⟶ₓ X :=
  ⟨fun i => Obj.Hom.descPi (fun j => (f j).fin i), Obj.Hom.descPi (fun j => (f j).lim), by
    cases nonempty_fintype κ
    simp only [Obj.Hom.descPi_eq]
    exact without_expected_type Link.relHom.sum (s := Finset.univ) (fun j _ => (f j ∘ₓ eval A j).link)⟩

@[simp, extproj] theorem Hom.descPi_fin (f : ∀ j, A j ⟶ₓ X) (i : ι) :
    (Hom.descPi f).fin i = Obj.Hom.descPi (fun j => (f j).fin i) := rfl
@[simp, extproj] theorem Hom.descPi_lim (f : ∀ j, A j ⟶ₓ X) :
    (Hom.descPi f).lim = Obj.Hom.descPi (fun j => (f j).lim) := rfl

end OAI.NumberTheory.ShaFiniteness.Stage.Transport.External
