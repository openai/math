module
public import OAI.NumberTheory.BSD.Cat.Cyl.Ambient
public import OAI.NumberTheory.BSD.Cat.SeedWhisker
public import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
public import OAI.NumberTheory.BSD.Cat.IsoCut
import OAI.NumberTheory.BSD.Cat.Grid.CutFlat
import OAI.NumberTheory.BSD.Cat.LinkCoherence

/-!
# Cylinders with shared background

The action on a cut in the primary variable has exactness, hence
commutes with images and preimages. In the other variable maps
carry cylinder into cylinder.

Moreover on old cuts (`A.old`), cylinders amount to ordinary cylinders
in the base followed by transport. See `right_old` and
`map_rightIso_left_old`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.Cat.Ambient
open ShaFiniteness Stage Obj
open scoped ShaFiniteness.AddSeed
open HeckeWeil.AR

variable {S : AddSeed} {G : Stage} [G.Tensor] {M : S.Model G} (A : Ambient M)
variable {x x' y y' z : S.Obj}

instance : A.F.Vol := ⟨A.volF⟩

theorem vol_act (X : G.Obj) : (A.act.obj X).vol = A.b.vol * X.vol := by
  change (A.b ⊗ₒ A.F.obj X).vol = _
  rw [TensorVol.vol_tens, A.volF]

theorem vol_plain (x : S.Obj) : (A.plain.obj x).vol = (M.obj x).vol :=
  A.volF _

theorem vol_obj (x : S.Obj) : (A.obj x).vol = A.b.vol * (M.obj x).vol :=
  A.vol_act _

instance : A.act.Exact := by unfold act; infer_instance

theorem act_vol (h : A.b.vol = 1) : A.act.Vol :=
  ⟨fun X => by rw [A.vol_act, h, one_mul]⟩

@[simp] theorem old_bot : A.old (x := x) ⊥ = ⊥ := A.act.cut_bot
@[simp] theorem old_top : A.old (x := x) ⊤ = ⊤ := A.act.cut_top

theorem old_mono : Monotone (A.old (x := x)) := A.act.cut_mono

theorem old_inf (U U' : (M.obj x).Cut) :
    A.old (U ⊓ U') = A.old U ⊓ A.old U' :=
  A.act.cut_inf ..

theorem old_sup (U U' : (M.obj x).Cut) :
    A.old (U ⊔ U') = A.old U ⊔ A.old U' :=
  A.act.cut_sup ..

theorem old_map (f : M.obj x ⟶ₒ M.obj y) (U : (M.obj x).Cut) :
    A.old (f.map U) = (A.act.map f).map (A.old U) :=
  A.act.cut_map ..

theorem old_comap (f : M.obj x ⟶ₒ M.obj y) (V : (M.obj y).Cut) :
    A.old (f.comap V) = (A.act.map f).comap (A.old V) :=
  A.act.cut_comap ..

theorem old_ker (f : M.obj x ⟶ₒ M.obj y) : A.old f.ker = (A.act.map f).ker :=
  A.act.cut_ker ..

theorem old_range (f : M.obj x ⟶ₒ M.obj y) : A.old f.range = (A.act.map f).range :=
  A.act.cut_range ..

theorem old_eq_tens (U : (M.obj x).Cut) :
    A.old U = (⊤ : A.b.Cut) ⊗ₛ A.F.cut U := by
  exact (A.b.tensLeft.comp_cut A.F U).trans (tensLeft_cut ..)

theorem len_old (U : (M.obj x).Cut) : len (A.old U) = A.b.vol * len U := by
  rw [old_eq_tens, Cut.len_top_tens, A.F.len_cut]

theorem gap_old (U U' : (M.obj x).Cut) : gap (A.old U) (A.old U') = A.b.vol * gap U U' := by
  rw [gap_eq, ← old_inf, len_old, len_old, gap_eq, mul_sub]

theorem dist_old [G.Full] (U U' : (M.obj x).Cut) :
    dist (A.old U) (A.old U') = A.b.vol * dist U U' := by
  rw [dist_eq_d1, d1, gap_old, gap_old, dist_eq_d1, d1, mul_add]

@[fun_prop] theorem continuous_old [G.Full] : Continuous (A.old (x := x)) :=
  LipschitzWith.continuous (K := ⟨A.b.vol, A.b.vol_nonneg⟩)
    (LipschitzWith.of_dist_le_mul fun U U' => (A.dist_old U U').le)

variable [S.Tensor] [M.Monoidal]

theorem map_rightIso_right (y : S.Obj) (U : (A.obj x).Cut) :
    (A.rightIso x y).hom.map (A.right y U) = (A.plain.obj y).tensRight.cut U :=
  (A.rightIso x y).hom_symm_map _

theorem braid_right (y : S.Obj) (U : (A.obj x).Cut) :
    (A.model.map (S.braid x y).hom).map (A.right y U) = A.left y U := rfl

theorem braid_left (x : S.Obj) (V : (A.obj y).Cut) :
    (A.model.map (S.braid x y).hom).map (A.left x V) = A.right x V := by
  have h : (S.braid x y).hom ∘ₚ (S.braid y x).hom = S.id (y ⊗ₚ x) :=
    AddSeed.Tensor.symmetry ..
  rw [left, ← Hom.comp_map, ← A.model.map_comp, h, A.model.map_id, Hom.id_map]

/-! ## Lattice operations -/

@[simp] theorem right_bot : A.right y (x := x) ⊥ = ⊥ := (A.rightLink x y).cut_bot
@[simp] theorem right_top : A.right y (x := x) ⊤ = ⊤ := (A.rightLink x y).cut_top

theorem right_mono (y : S.Obj) : Monotone (A.right y (x := x)) :=
  (A.rightLink x y).cut_mono

theorem right_inf (y : S.Obj) (U U' : (A.obj x).Cut) :
    A.right y (U ⊓ U') = A.right y U ⊓ A.right y U' :=
  (A.rightLink x y).cut_inf ..

theorem right_sup (y : S.Obj) (U U' : (A.obj x).Cut) :
    A.right y (U ⊔ U') = A.right y U ⊔ A.right y U' :=
  (A.rightLink x y).cut_sup ..

@[simp] theorem left_bot : A.left x (y := y) ⊥ = ⊥ := by simp [left]
@[simp] theorem left_top : A.left x (y := y) ⊤ = ⊤ := by
  rw [left, right_top]
  exact (A.model.mapIso _).hom_map_top

theorem left_mono (x : S.Obj) : Monotone (A.left x (y := y)) :=
  (Hom.map_mono _).comp (A.right_mono x)

theorem left_inf (x : S.Obj) (V V' : (A.obj y).Cut) :
    A.left x (V ⊓ V') = A.left x V ⊓ A.left x V' := by
  rw [left, right_inf]
  exact (A.model.mapIso _).hom_map_inf ..

theorem left_sup (x : S.Obj) (V V' : (A.obj y).Cut) :
    A.left x (V ⊔ V') = A.left x V ⊔ A.left x V' := by
  rw [left, right_sup, Hom.map_sup]
  rfl

/-! ## Naturality

Here we vary the generators by arrows of the base **stage**,
so tensor products on generator expressions use `M.tensMap`.
-/

theorem plainIso_sq (f : M.obj x ⟶ₒ M.obj x') (g : M.obj y ⟶ₒ M.obj y') :
    Sq (A.plainIso x y).hom (A.plainIso x' y').hom
      (A.F.map (M.tensMap f g)) (A.F.map f ⊗ₕ A.F.map g) := by
  have h : Sq (M.tensIso x y).hom (M.tensIso x' y').hom
      (M.tensMap f g) (f ⊗ₕ g) := ⟨M.tensIso_tensMap ..⟩
  exact (h.map A.F).vert (A.F.tensIso_sq f g)

theorem rightIso_sq (f : M.obj x ⟶ₒ M.obj x') (g : M.obj y ⟶ₒ M.obj y') :
    Sq (A.rightIso x y).hom (A.rightIso x' y').hom
      (A.act.map (M.tensMap f g)) (A.act.map f ⊗ₕ A.F.map g) :=
  ((Sq.vid A.b.id).tens (A.plainIso_sq f g)).vert (assoc_sq _ _ _).vinv

theorem braid_sq (f : M.obj x ⟶ₒ M.obj x') (g : M.obj y ⟶ₒ M.obj y') :
    Sq (A.model.mapIso (S.braid x y)).hom (A.model.mapIso (S.braid x' y')).hom
      (A.act.map (M.tensMap f g)) (A.act.map (M.tensMap g f)) := by
  have h : Sq (M.map (S.braid x y).hom) (M.map (S.braid x' y').hom)
      (M.tensMap f g) (M.tensMap g f) := ⟨M.tensMap_braid ..⟩
  exact h.map A.act

theorem rightLink_rel (y : S.Obj) (f : M.obj x ⟶ₒ M.obj x') :
    (A.rightLink x y).relHom (A.rightLink x' y) (A.act.map f)
      (A.act.map (M.tensMap f (M.obj y).id)) := by
  apply (AddFun.Link.relHom_iff_sq ..).mpr
  have h := (A.rightIso_sq f (M.obj y).id).vinv
  rw [A.F.map_id] at h
  exact h

theorem right_map (y : S.Obj) (f : M.obj x ⟶ₒ M.obj x') (U : (A.obj x).Cut) :
    A.right y ((A.act.map f).map U) =
      (A.act.map (M.tensMap f (M.obj y).id)).map (A.right y U) :=
  (A.rightLink_rel y f).map (A.rightLink x y |>.rel_cut U)

theorem right_comap (y : S.Obj) (f : M.obj x ⟶ₒ M.obj x') (U' : (A.obj x').Cut) :
    A.right y ((A.act.map f).comap U') =
      (A.act.map (M.tensMap f (M.obj y).id)).comap (A.right y U') :=
  (A.rightLink_rel y f).comap (A.rightLink x' y |>.rel_cut U')

theorem left_map (x : S.Obj) (g : M.obj y ⟶ₒ M.obj y') (V : (A.obj y).Cut) :
    A.left x ((A.act.map g).map V) =
      (A.act.map (M.tensMap (M.obj x).id g)).map (A.left x V) := by
  rw [left, right_map]
  exact (A.braid_sq g (M.obj x).id).w_map _

theorem left_comap (x : S.Obj) (g : M.obj y ⟶ₒ M.obj y') (V' : (A.obj y').Cut) :
    A.left x ((A.act.map g).comap V') =
      (A.act.map (M.tensMap (M.obj x).id g)).comap (A.left x V') := by
  rw [left, right_comap]
  exact (A.braid_sq g (M.obj x).id).w_map_comap _

/-! Specializations to seed arrows. -/

theorem map_tens (f : x ⟶ₚ x') (g : y ⟶ₚ y') :
    A.model.map (f ⊗ₘₚ g) = A.act.map (M.tensMap (M.map f) (M.map g)) := by
  rw [M.tensMap_map]; rfl

theorem right_map_model (y : S.Obj) (f : x ⟶ₚ x') (U : (A.obj x).Cut) :
    A.right y ((A.model.map f).map U) =
      (A.model.map (f ⊗ₘₚ S.id y)).map (A.right y U) := by
  rw [map_tens, M.map_id, ← right_map]; rfl

theorem right_comap_model (y : S.Obj) (f : x ⟶ₚ x') (U' : (A.obj x').Cut) :
    A.right y ((A.model.map f).comap U') =
      (A.model.map (f ⊗ₘₚ S.id y)).comap (A.right y U') := by
  rw [map_tens, M.map_id, ← right_comap]; rfl

theorem left_map_model (x : S.Obj) (g : y ⟶ₚ y') (V : (A.obj y).Cut) :
    A.left x ((A.model.map g).map V) =
      (A.model.map (S.id x ⊗ₘₚ g)).map (A.left x V) := by
  rw [map_tens, M.map_id, ← left_map]; rfl

theorem left_comap_model (x : S.Obj) (g : y ⟶ₚ y') (V' : (A.obj y').Cut) :
    A.left x ((A.model.map g).comap V') =
      (A.model.map (S.id x ⊗ₘₚ g)).comap (A.left x V') := by
  rw [map_tens, M.map_id, ← left_comap]; rfl

/-! ## Backing down to ordinary boxes -/

theorem map_rightIso_right_tens (y : S.Obj) (U : (A.obj x).Cut) :
    (A.rightIso x y).hom.map (A.right y U) = U ⊗ₛ ⊤ := by
  rw [map_rightIso_right, tensRight_cut]

theorem map_plainIso_tens (U : (M.obj x).Cut) (V : (M.obj y).Cut) :
    (A.plainIso x y).hom.map (A.F.cut ((M.tensIso x y).symm.hom.map (U ⊗ₛ V))) =
      A.F.cut U ⊗ₛ A.F.cut V := by
  change ((A.F.tensIso _ _).hom ∘ₒ A.F.map (M.tensIso x y).hom).map _ = _
  rw [Hom.comp_map, ← A.F.cut_map, Iso.hom_symm_map, A.F.map_tensIso_tens]

theorem map_rightIso_old_tens (U : (M.obj x).Cut) (V : (M.obj y).Cut) :
    (A.rightIso x y).hom.map (A.old ((M.tensIso x y).symm.hom.map (U ⊗ₛ V))) =
      A.old U ⊗ₛ A.F.cut V := by
  rw [old_eq_tens, rightIso, Iso.trans_hom, Iso.tens_hom, Iso.refl_hom,
    Hom.comp_map, Hom.map_tens, Hom.id_map, map_plainIso_tens, map_assoc_symm_tens,
    old_eq_tens]

theorem right_old (y : S.Obj) (U : (M.obj x).Cut) :
    A.right y (A.old U) = A.old (M.rightCut y U) := by
  apply (A.rightIso x y).hom_map_injective
  rw [map_rightIso_right_tens, AddSeed.Model.rightCut, tensRight_cut,
    map_rightIso_old_tens, A.F.cut_top]

private theorem braid_rightCut (M : S.Model G) [M.Monoidal] (y : S.Obj) (U : (M.obj x).Cut) :
    (M.map (S.braid x y).hom).map (M.rightCut y U) = M.leftCut y U := by
  have h : Sq (M.tensIso x y).hom (M.tensIso y x).hom
      (M.map (S.braid x y).hom) ((M.obj x).braid (M.obj y)).hom :=
    ⟨AddSeed.Model.Monoidal.braid ..⟩
  rw [AddSeed.Model.rightCut, ← h.vinv.w_map, tensRight_cut, map_braid_tens,
    AddSeed.Model.leftCut, tensLeft_cut]

theorem left_old (x : S.Obj) (V : (M.obj y).Cut) :
    A.left x (A.old V) = A.old (M.leftCut x V) := by
  rw [left, right_old, ← braid_rightCut, old_map]; rfl

theorem map_rightIso_left_old_tens (x : S.Obj) (V : (M.obj y).Cut) :
    (A.rightIso x y).hom.map (A.left x (A.old V)) = ⊤ ⊗ₛ A.F.cut V := by
  rw [left_old, AddSeed.Model.leftCut, tensLeft_cut, map_rightIso_old_tens, old_top]

theorem map_rightIso_left_old (x : S.Obj) (V : (M.obj y).Cut) :
    (A.rightIso x y).hom.map (A.left x (A.old V)) =
      (A.obj x).tensLeft.cut (A.F.cut V) := by
  rw [map_rightIso_left_old_tens, tensLeft_cut]

/-! ## Varying the secondary argument -/

theorem map_rightIso_map_right (U : (A.obj x).Cut) (g : M.obj y ⟶ₒ M.obj y') :
    (A.rightIso x y').hom.map
      ((A.act.map (M.tensMap (M.obj x).id g)).map (A.right y U)) =
      U ⊗ₛ A.F.cut g.range := by
  rw [(A.rightIso_sq _ g).w_map, map_rightIso_right_tens, Hom.map_tens,
    A.act.map_id, A.F.cut_range]
  exact congrArg₂ Cut.tens (Hom.id_map U) rfl

theorem map_right_le (U : (A.obj x).Cut) (g : M.obj y ⟶ₒ M.obj y') :
    (A.act.map (M.tensMap (M.obj x).id g)).map (A.right y U) ≤ A.right y' U := by
  rw [← (A.rightIso x y').hom_map_le_map, map_rightIso_map_right, map_rightIso_right_tens]
  exact Cut.tens_mono le_rfl le_top

theorem map_right_of_surjective (U : (A.obj x).Cut) {g : M.obj y ⟶ₒ M.obj y'}
    (hg : Function.Surjective g) :
    (A.act.map (M.tensMap (M.obj x).id g)).map (A.right y U) = A.right y' U := by
  apply (A.rightIso x y').hom_map_injective
  rw [map_rightIso_map_right, map_rightIso_right_tens, Hom.range_eq_top.mpr hg, A.F.cut_top]

theorem map_left_le (f : M.obj x ⟶ₒ M.obj x') (V : (A.obj y).Cut) :
    (A.act.map (M.tensMap f (M.obj y).id)).map (A.left x V) ≤ A.left x' V := by
  refine le_trans ((A.braid_sq _ f).w_map (A.right x V)).ge ?_
  exact Hom.map_mono _ (A.map_right_le V f)

theorem map_left_of_surjective {f : M.obj x ⟶ₒ M.obj x'} (hf : Function.Surjective f)
    (V : (A.obj y).Cut) :
    (A.act.map (M.tensMap f (M.obj y).id)).map (A.left x V) = A.left x' V := by
  refine ((A.braid_sq _ f).w_map (A.right x V)).symm.trans ?_
  rw [A.map_right_of_surjective V hf]; rfl

theorem model_map_right_le (U : (A.obj x).Cut) (g : y ⟶ₚ y') :
    (A.model.map (S.id x ⊗ₘₚ g)).map (A.right y U) ≤ A.right y' U := by
  rw [map_tens, M.map_id]; exact A.map_right_le ..

theorem model_map_right (U : (A.obj x).Cut) (g : y ≅ₚ y') :
    (A.model.map (S.id x ⊗ₘₚ g.hom)).map (A.right y U) = A.right y' U := by
  rw [map_tens, M.map_id]
  exact A.map_right_of_surjective U (M.mapIso g).surjective

theorem model_map_left (f : x ≅ₚ x') (V : (A.obj y).Cut) :
    (A.model.map (f.hom ⊗ₘₚ S.id y)).map (A.left x V) = A.left x' V := by
  rw [map_tens, M.map_id]
  exact A.map_left_of_surjective (M.mapIso f).surjective V

/-!
## Coherence

The basic pentagon (`rightIso_assoc`) uses the target-stage pentagon
on the four slots including the background slot. From this we obtain
associativity of right cylinders. Moving the marked slot with the braid
gives middle and left cases. Unit laws now follow without further unit
coherence calculations: apply the triangle with two unit slots.
-/

section Pentagon
variable {C : Stage} [C.Tensor] (b : C.Obj) {X Y Z XY YZ L R : C.Obj}

private def rp (m : L ⟶ₒ X ⊗ₒ Y) :
    b ⊗ₒ L ⟶ₒ (b ⊗ₒ X) ⊗ₒ Y :=
  (b.assoc X Y).symm.hom ∘ₒ b.id ⊗ₕ m

private theorem gather (m : L ⟶ₒ X ⊗ₒ Y) :
    (b.assoc X Y).hom ∘ₒ rp b m = b.id ⊗ₕ m := by
  rw [rp, ← Hom.assoc, Iso.hom_symm_comp, Hom.id_comp]

private theorem gather_nat {X' Y' : C.Obj} (m : L ⟶ₒ X ⊗ₒ Y)
    (f : X ⟶ₒ X') (g : Y ⟶ₒ Y') :
    (b.assoc X' Y').hom ∘ₒ (b.id ⊗ₕ f) ⊗ₕ g ∘ₒ rp b m =
      b.id ⊗ₕ (f ⊗ₕ g ∘ₒ m) := by
  rw [(assoc_sq b.id f g).w_assoc, gather, Hom.tens_comp_tens, Hom.id_comp]

private theorem gather_left (m : XY ⟶ₒ X ⊗ₒ Y) (l : L ⟶ₒ XY ⊗ₒ Z) :
    (b.assoc X (Y ⊗ₒ Z)).hom ∘ₒ ((b ⊗ₒ X).assoc Y Z).hom ∘ₒ
      rp b m ⊗ₕ Z.id ∘ₒ rp b l =
      b.id ⊗ₕ ((X.assoc Y Z).hom ∘ₒ m ⊗ₕ Z.id ∘ₒ l) := by
  rw [← Hom.assoc, ← pentagon, Hom.assoc, Hom.assoc,
    Hom.tens_comp_tens_assoc, gather, Hom.id_comp,
    gather_nat, Hom.tens_comp_tens, Hom.id_comp]

private theorem gather_right (n : YZ ⟶ₒ Y ⊗ₒ Z) (r : R ⟶ₒ X ⊗ₒ YZ) (a : L ⟶ₒ R) :
    (b.assoc X (Y ⊗ₒ Z)).hom ∘ₒ (b ⊗ₒ X).id ⊗ₕ n ∘ₒ rp b r ∘ₒ b.id ⊗ₕ a =
      b.id ⊗ₕ (X.id ⊗ₕ n ∘ₒ r ∘ₒ a) := by
  rw [← id_tens_id b X, ← Hom.assoc _ (rp b r), ← Hom.assoc, gather_nat,
    Hom.tens_comp_tens, Hom.id_comp, Hom.assoc]

private theorem gather_both (m : XY ⟶ₒ X ⊗ₒ Y) (l : L ⟶ₒ XY ⊗ₒ Z)
    (n : YZ ⟶ₒ Y ⊗ₒ Z) (r : R ⟶ₒ X ⊗ₒ YZ) (a : L ⟶ₒ R)
    (h : X.id ⊗ₕ n ∘ₒ r ∘ₒ a = (X.assoc Y Z).hom ∘ₒ m ⊗ₕ Z.id ∘ₒ l) :
    (b ⊗ₒ X).id ⊗ₕ n ∘ₒ rp b r ∘ₒ b.id ⊗ₕ a =
      ((b ⊗ₒ X).assoc Y Z).hom ∘ₒ rp b m ⊗ₕ Z.id ∘ₒ rp b l := by
  apply (Hom.cancel_left (b.assoc X (Y ⊗ₒ Z)).bijective.1).mp
  rw [gather_left, gather_right, h]

end Pentagon

-- Assoc coherence for the composite plain monoidal model.
private theorem plain_assoc (x y z : S.Obj) :
    (A.plain.obj x).id ⊗ₕ (A.plainIso y z).hom ∘ₒ (A.plainIso x (y ⊗ₚ z)).hom ∘ₒ
      A.plain.map (S.associator x y z).hom =
      (assoc (A.plain.obj x) (A.plain.obj y) (A.plain.obj z)).hom ∘ₒ
        (A.plainIso x y).hom ⊗ₕ (A.plain.obj z).id ∘ₒ (A.plainIso (x ⊗ₚ y) z).hom := by
  have hs : Sq ((M.tensIso x y).hom ⊗ₕ (M.obj z).id ∘ₒ (M.tensIso (x ⊗ₚ y) z).hom)
      ((M.obj x).id ⊗ₕ (M.tensIso y z).hom ∘ₒ (M.tensIso x (y ⊗ₚ z)).hom)
      (M.map (S.associator x y z).hom) (assoc (M.obj x) (M.obj y) (M.obj z)).hom :=
    ⟨AddSeed.Model.Monoidal.assoc x y z⟩
  have h := (hs.map A.F).vert (A.F.tensIso_assoc _ _ _)
  simp only [A.F.map_comp, Hom.assoc, AddFun.tensIso_nat_assoc, A.F.map_id,
    Hom.tens_comp_tens_assoc, Hom.comp_id] at h
  exact h.w

theorem rightIso_assoc (x y z : S.Obj) :
    (A.obj x).id ⊗ₕ (A.plainIso y z).hom ∘ₒ (A.rightIso x (y ⊗ₚ z)).hom ∘ₒ
      A.model.map (S.associator x y z).hom =
      (assoc (A.obj x) (A.plain.obj y) (A.plain.obj z)).hom ∘ₒ
      (A.rightIso x y).hom ⊗ₕ (A.plain.obj z).id ∘ₒ (A.rightIso (x ⊗ₚ y) z).hom :=
  gather_both A.b _ _ _ _ _ (A.plain_assoc x y z)

theorem right_assoc (y z : S.Obj) (U : (A.obj x).Cut) :
    (A.model.map (S.associator x y z).hom).map (A.right z (A.right y U)) =
      A.right (y ⊗ₚ z) U := by
  apply (A.rightIso _ _).hom_map_injective
  apply ((Iso.refl _).tens (A.plainIso y z)).hom_map_injective
  rw [Iso.tens_hom, Iso.refl_hom, ← Hom.comp_map (A.rightIso _ _).hom,
    ← Hom.comp_map, rightIso_assoc]
  simp only [Hom.comp_map, map_rightIso_right_tens, Hom.map_tens,
    Hom.id_map, Iso.hom_map_top, map_assoc_tens, Cut.top_tens_top]

omit [M.Monoidal] in
private theorem hex (x y z : S.Obj) (U : (A.obj ((x ⊗ₚ y) ⊗ₚ z)).Cut) :
    (A.model.map (S.associator y z x).hom).map
      ((A.model.map (S.braid x (y ⊗ₚ z)).hom).map
        ((A.model.map (S.associator x y z).hom).map U)) =
      (A.model.map (S.id y ⊗ₘₚ (S.braid x z).hom)).map
        ((A.model.map (S.associator y x z).hom).map
          ((A.model.map ((S.braid x y).hom ⊗ₘₚ S.id z)).map U)) := by
  have h := congrArg (fun f => (A.model.map f).map U) (AddSeed.Tensor.hexagon x y z)
  simp only [A.model.map_comp, Hom.comp_map] at h
  exact h

omit [S.Tensor] [M.Monoidal] in
private theorem cancel {U V : (A.obj x).Cut} (e : x ≅ₚ y)
    (h : (A.model.map e.hom).map U = (A.model.map e.hom).map V) : U = V :=
  (A.model.mapIso e).hom_map_injective h

theorem middle_assoc (x z : S.Obj) (V : (A.obj y).Cut) :
    (A.model.map (S.associator x y z).hom).map (A.right z (A.left x V)) =
      A.left x (A.right z V) := by
  apply A.cancel (S.braid x (y ⊗ₚ z))
  apply A.cancel (S.associator y z x)
  rw [hex, braid_left, right_assoc,
    ← right_map_model, braid_left, right_assoc, model_map_right]

theorem left_assoc (x y : S.Obj) (W : (A.obj z).Cut) :
    (A.model.map (S.associator x y z).hom).map (A.left (x ⊗ₚ y) W) =
      A.left x (A.left y W) := by
  have h := A.hex z x y (A.right y (A.right x W))
  rw [right_assoc, braid_right, ← right_map_model, braid_right,
    middle_assoc, ← left_map_model, braid_right] at h
  exact h

/-! ### Units -/

private theorem right_unit_inj : Function.Injective (A.right S.unit (x := x)) := by
  let e : A.plain.obj S.unit ≅ₒ A.H.unit := (A.F.mapIso M.unitIso).trans A.F.unitIso
  intro U U' h
  have h' := congrArg (fun T => (A.obj x).unitRight.hom.map
    (((A.obj x).id ⊗ₕ e.hom).map ((A.rightIso x S.unit).hom.map T))) h
  simpa only [map_rightIso_right_tens, Hom.map_tens, Hom.id_map,
    e.hom_map_top, map_unitRight_tens] using h'

private theorem left_unit_inj : Function.Injective (A.left S.unit (y := y)) :=
  (A.model.mapIso (S.braid y S.unit)).hom_map_injective.comp A.right_unit_inj

omit [M.Monoidal] in
private theorem tri (x y : S.Obj) (U : (A.obj ((x ⊗ₚ S.unit) ⊗ₚ y)).Cut) :
    (A.model.map (S.id x ⊗ₘₚ (S.unitLeft y).hom)).map
      ((A.model.map (S.associator x S.unit y).hom).map U) =
      (A.model.map ((S.unitRight x).hom ⊗ₘₚ S.id y)).map U := by
  rw [← Hom.comp_map, ← A.model.map_comp]
  exact congrArg (fun f => (A.model.map f).map U) (AddSeed.Tensor.triangle x y)

theorem right_unit (U : (A.obj x).Cut) :
    (A.model.map (S.unitRight x).hom).map (A.right S.unit U) = U := by
  apply A.right_unit_inj
  rw [right_map_model, ← tri, right_assoc, model_map_right]

theorem left_unit (V : (A.obj y).Cut) :
    (A.model.map (S.unitLeft y).hom).map (A.left S.unit V) = V := by
  apply A.left_unit_inj
  rw [left_map_model, ← left_assoc, tri, model_map_left]

/-! ## Cylinder rank and continuity -/

theorem len_right (y : S.Obj) (U : (A.obj x).Cut) :
    len (A.right y U) = len U * (M.obj y).vol := by
  rw [← (A.rightIso x y).hom_len_map, map_rightIso_right_tens,
    Cut.len_tens_top, vol_plain]

theorem len_left (x : S.Obj) (V : (A.obj y).Cut) :
    len (A.left x V) = (M.obj x).vol * len V := by
  calc
    _ = len (A.right x V) := (A.model.mapIso (S.braid y x)).hom_len_map _
    _ = _ := by rw [len_right, mul_comm]

theorem gap_right (y : S.Obj) (U U' : (A.obj x).Cut) :
    gap (A.right y U) (A.right y U') = gap U U' * (M.obj y).vol := by
  rw [gap_eq, ← right_inf, len_right, len_right, gap_eq, sub_mul]

theorem gap_left (x : S.Obj) (V V' : (A.obj y).Cut) :
    gap (A.left x V) (A.left x V') = (M.obj x).vol * gap V V' := by
  rw [gap_eq, ← left_inf, len_left, len_left, gap_eq, mul_sub]

theorem dist_right (y : S.Obj) (U U' : (A.obj x).Cut) :
    dist (A.right y U) (A.right y U') = dist U U' * (M.obj y).vol := by
  rw [dist_eq_d1, d1, gap_right, gap_right, dist_eq_d1, d1, add_mul]

theorem dist_left (x : S.Obj) (V V' : (A.obj y).Cut) :
    dist (A.left x V) (A.left x V') = (M.obj x).vol * dist V V' := by
  rw [dist_eq_d1, d1, gap_left, gap_left, dist_eq_d1, d1, mul_add]

@[fun_prop] theorem continuous_right (y : S.Obj) : Continuous (A.right y (x := x)) :=
  LipschitzWith.continuous (K := ⟨(M.obj y).vol, (M.obj y).vol_nonneg⟩)
    (LipschitzWith.of_dist_le_mul fun U U' => ((A.dist_right y U U').trans (mul_comm ..)).le)

@[fun_prop] theorem continuous_left (x : S.Obj) : Continuous (A.left x (y := y)) :=
  LipschitzWith.continuous (K := ⟨(M.obj x).vol, (M.obj x).vol_nonneg⟩)
    (LipschitzWith.of_dist_le_mul fun V V' => (A.dist_left x V V').le)

end OAI.NumberTheory.BSD.Cat.Ambient
