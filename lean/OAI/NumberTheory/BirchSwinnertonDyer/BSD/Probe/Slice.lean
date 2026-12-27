module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.SliceR
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.Algebra.Category.Grp.AB

/-!
# The abelian category on a slice

We need the group-valued sheaves on the over-site, and restriction of
our reduced sheaves to the slice. We use the entire abelian category
of sheaves there; we won't need a notion of reduced on the slice.

The elementary `SliceR` category of slice maps maps fully faithfully
to this category. Restriction from reduced sheaves preserves all
limits and colimits; so does further restriction of the slice.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory Limits Opposite

namespace BSD.Probe

universe u v w
variable {P : Probe.{u}} {U V W : P.C}

/-- Abelian sheaves on the slice. -/
def SliceAb (U : P.C) := Sheaf (P.top.over U) AddCommGrpCat.{u}

namespace SliceAb

instance : Category.{u} (SliceAb U) := by unfold SliceAb; infer_instance
instance : Abelian (SliceAb U) :=
  inferInstanceAs (Abelian (Sheaf (P.top.over U) AddCommGrpCat.{u}))

instance : HasFiniteBiproducts (SliceAb U) := Abelian.hasFiniteBiproducts

private abbrev Sh (U : P.C) := Sheaf (P.top.over U) AddCommGrpCat.{u}

instance [UnivLE.{v,u}] [UnivLE.{w,u}] : HasLimitsOfSize.{v,w} (SliceAb U) :=
  hasLimitsOfSizeOfUnivLE.{u,u,v,w} (Sh U)

private theorem colimits : HasColimits (SliceAb U) := by
  have : HasColimits (Sh U) := Sheaf.instHasColimitsOfSize
  exact this

instance [UnivLE.{v,u}] [UnivLE.{w,u}] : HasColimitsOfSize.{v,w} (SliceAb U) := by
  have : HasColimits (SliceAb U) := colimits
  exact hasColimitsOfSizeOfUnivLE.{u,u,v,w} _

private theorem ab5 : AB5 (SliceAb U) := by
  have hh : AB5 (Sh U) := by infer_instance
  exact hh

instance [UnivLE.{v,u}] [UnivLE.{w,u}] : AB5OfSize.{v,w} (SliceAb U) := by
  have : AB5 (SliceAb U) := ab5
  exact AB5OfSize_of_univLE.{v,w,u,u} _

instance [UnivLE.{v,u}] : AB4OfSize.{v} (SliceAb U) := AB4.of_AB5 _

/-- Evaluate at a probe over the slice. -/
def eval (a : V ⟶ U) : SliceAb U ⥤ AddCommGrpCat.{u} :=
  sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op (Over.mk a))

instance (a : V ⟶ U) : (eval a).Additive where
  map_add := rfl

instance [UnivLE.{v,u}] [UnivLE.{w,u}] (a : V ⟶ U) :
    PreservesLimitsOfSize.{v,w} (eval a) := by
  exact preservesLimitsOfSize_of_univLE.{u,u,v,w}
    (sheafToPresheaf (P.top.over U) _ ⋙ (evaluation _ _).obj (op (Over.mk a)))

theorem eval_ext {X Y : SliceAb U} (f g : X ⟶ Y)
    (h : ∀ ⦃V⦄ (a : V ⟶ U), (eval a).map f = (eval a).map g) : f = g := by
  apply Sheaf.homEquiv.injective
  apply NatTrans.ext
  funext b
  exact h b.unop.hom

end SliceAb

open SliceAb

/-- Inclusion of the raw slice category into the abelian category. -/
def SliceR.toAb (U : P.C) : SliceR U ⥤ SliceAb U where
  obj X := (P.toSheaf.obj X.obj).over U
  map f :=
    { hom :=
      { app := fun b => AddCommGrpCat.ofHom (f.appAdd b.unop.hom)
        naturality := by
          intro b c g
          ext x
          simpa only [Over.w] using! (f.natural b.unop.hom g.unop.left x).symm } }
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (SliceR.toAb U).Additive where
  map_add := by intros; rfl

open SliceR

def SliceR.toAbFullyFaithful (U : P.C) : (toAb U).FullyFaithful where
  preimage f :=
    { app := fun a => (eval a).map f
      natural := by
        intro V W a b x
        let t : Over.mk (b ≫ a) ⟶ Over.mk a := Over.homMk b rfl
        exact (f.hom.naturality_apply t.op x).symm
      app_add := fun a => ((eval a).map f).hom.map_add }
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (toAb U).Faithful := (SliceR.toAbFullyFaithful U).faithful
instance : (toAb U).Full := (SliceR.toAbFullyFaithful U).full

/-- Restrict a reduced sheaf to an abelian sheaf on the slice. -/
@[instance_reducible]
def slice (P : Probe.{u}) (U : P.C) : P.RAb ⥤ SliceAb U := P.over U ⋙ toAb U

instance : (P.slice U).Additive := by unfold slice; infer_instance
instance : (P.slice U).Faithful := by unfold slice; infer_instance
instance : (P.slice P.k.term).Full := by unfold slice; infer_instance

theorem over_comp_toAb : P.over U ⋙ toAb U = P.slice U := rfl
theorem slice_obj (X : P.RAb) :
    (P.slice U).obj X = (toAb U).obj (X.over U) := rfl
theorem slice_map {X Y : P.RAb} (f : X ⟶ Y) :
    (P.slice U).map f = (toAb U).map ((P.over U).map f) := rfl

theorem slice_eval (a : V ⟶ U) :
    P.slice U ⋙ eval a = RAb.eval V := rfl
theorem toAb_eval_map {X Y : SliceR U} (f : X ⟶ Y) (a : V ⟶ U) :
    (eval a).map ((toAb U).map f) = AddCommGrpCat.ofHom (f.appAdd a) := rfl

section
variable {C D : Type u} [SmallCategory C] [SmallCategory D]
  (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K]

private theorem push_lim :
    PreservesLimitsOfSize.{v,w} (F.sheafPushforwardContinuous AddCommGrpCat.{u} J K) := by
  infer_instance

private theorem push_colim [F.IsCocontinuous J K] :
    PreservesColimitsOfSize.{v,w} (F.sheafPushforwardContinuous AddCommGrpCat.{u} J K) :=
  (F.sheafAdjunctionCocontinuous _ J K).leftAdjoint_preservesColimits
end

section
variable [UnivLE.{v,u}] [UnivLE.{w,u}]

instance : PreservesLimitsOfSize.{v,w} (P.slice U) := by
  have : PreservesLimitsOfSize.{v,w} (P.top.overPullback AddCommGrpCat.{u} U) :=
    push_lim (Over.forget U) (P.top.over U) P.top
  change PreservesLimitsOfSize.{v,w} (P.toSheaf ⋙ P.top.overPullback _ U)
  infer_instance

instance : PreservesLimitsOfSize.{v,w} (P.over U) := by
  have : PreservesLimitsOfSize.{v,w} (P.over U ⋙ toAb U) := by
    rw [over_comp_toAb]
    infer_instance
  exact preservesLimits_of_reflects_of_preserves _ (toAb U)

instance : PreservesColimitsOfSize.{v,w} (P.slice U) := by
  have : PreservesColimitsOfSize.{v,w} (P.top.overPullback AddCommGrpCat.{u} U) :=
    push_colim (Over.forget U) (P.top.over U) P.top
  change PreservesColimitsOfSize.{v,w} (P.toSheaf ⋙ P.top.overPullback _ U)
  infer_instance

instance : PreservesColimitsOfSize.{v,w} (P.over U) := by
  have : PreservesColimitsOfSize.{v,w} (P.over U ⋙ toAb U) := by
    rw [over_comp_toAb]
    infer_instance
  exact preservesColimits_of_reflects_of_preserves _ (toAb U)
end

instance : (P.over U).ReflectsIsomorphisms where
  reflects f hf := by
    have : Mono f := (P.over U).mono_of_mono_map inferInstance
    have : Epi f := (P.over U).epi_of_epi_map inferInstance
    exact isIso_of_mono_of_epi _

instance : (P.slice U).ReflectsIsomorphisms := by
  unfold slice
  infer_instance

/-- Further restriction along a probe map. -/
def sliceMap (a : V ⟶ U) : SliceAb U ⥤ SliceAb V :=
  P.top.overMapPullback AddCommGrpCat.{u} a

instance (a : V ⟶ U) : (sliceMap a).Additive where
  map_add := by intros; rfl

instance (a : V ⟶ U) : PreservesLimitsOfSize.{v,w} (sliceMap a) :=
  push_lim (Over.map a) (P.top.over V) (P.top.over U)
instance (a : V ⟶ U) : PreservesColimitsOfSize.{v,w} (sliceMap a) :=
  push_colim (Over.map a) (P.top.over V) (P.top.over U)

theorem sliceMap_eval (a : V ⟶ U) (b : W ⟶ V) :
    sliceMap a ⋙ eval b = eval (b ≫ a) := rfl

theorem toAb_sliceMap (a : V ⟶ U) :
    toAb U ⋙ sliceMap a = overMap a ⋙ toAb V := rfl
theorem slice_sliceMap (a : V ⟶ U) :
    P.slice U ⋙ sliceMap a = P.slice V := rfl

def sliceMapId (U : P.C) : sliceMap (𝟙 U) ≅ 𝟭 _ :=
  P.top.overMapPullbackId AddCommGrpCat.{u} U
def sliceMapComp (b : W ⟶ V) (a : V ⟶ U) :
    sliceMap a ⋙ sliceMap b ≅ sliceMap (b ≫ a) :=
  P.top.overMapPullbackComp AddCommGrpCat.{u} b a

namespace SliceAb
variable {X Y : SliceAb U}

/-- A local family of evaluations suffices if equality is known
persistently. -/
theorem eq_of_loc_eval (f g : X ⟶ Y)
    (h : Loc (fun a => (eval a).map f = (eval a).map g)) : f = g := by
  apply eval_ext
  intro V a
  let p : {W : P.C} → (W ⟶ V) → Prop :=
    fun b => (eval (b ≫ a)).map f = (eval (b ≫ a)).map g
  let S : Sieve V := ⟨fun _ b => Persistent p b, fun h b => h.res b⟩
  have hS : S ∈ P.top V := (h.res a).persistent
  let Sv : (P.top.over U).Cover (Over.mk a) :=
    ⟨_, P.top.overEquiv_symm_mem_over (Over.mk a) S hS⟩
  refine Presheaf.IsSheaf.hom_ext Y.property Sv
    (f.hom.app (op (Over.mk a))) (g.hom.app (op (Over.mk a))) ?_
  rintro ⟨W,b,hb⟩
  have e : f.hom.app (op W) = g.hom.app (op W) := by
    have hb' : Persistent p b.left := hb
    change (eval W.hom).map f = (eval W.hom).map g
    rw [← Over.w b]
    exact hb'.now
  rw [← f.hom.naturality, ← g.hom.naturality, e]

/-- Further restrictions along a covering sieve are jointly faithful. -/
theorem eq_of_loc (f g : X ⟶ Y)
    (h : Loc (fun a => (sliceMap a).map f = (sliceMap a).map g)) : f = g := by
  refine eq_of_loc_eval _ _ (h.mono fun a ha => ?_)
  rw [← Category.id_comp a, ← sliceMap_eval, Functor.comp_map, Functor.comp_map, ha]

theorem mono_of_loc (f : X ⟶ Y)
    (h : Loc (fun a => Mono ((sliceMap a).map f))) : Mono f where
  right_cancellation g g' e := eq_of_loc _ _ (h.mono fun a ha =>
    (cancel_mono ((sliceMap a).map f)).mp (by rw [← Functor.map_comp, ← Functor.map_comp, e]))

theorem epi_of_loc (f : X ⟶ Y)
    (h : Loc (fun a => Epi ((sliceMap a).map f))) : Epi f where
  left_cancellation g g' e := eq_of_loc _ _ (h.mono fun a ha =>
    (cancel_epi ((sliceMap a).map f)).mp (by rw [← Functor.map_comp, ← Functor.map_comp, e]))

theorem isIso_of_loc (f : X ⟶ Y)
    (h : Loc (fun a => IsIso ((sliceMap a).map f))) : IsIso f :=
  have : Mono f := mono_of_loc f (h.mono fun _ _ => inferInstance)
  have : Epi f := epi_of_loc f (h.mono fun _ _ => inferInstance)
  isIso_of_mono_of_epi _

end SliceAb

instance : (P.over U).EssSurj where
  mem_essImage X := ⟨X.obj, ⟨Iso.refl X⟩⟩

instance : HasFiniteProducts (SliceR U) :=
  (P.over U).hasFiniteProducts_of_additive_of_essSurj

instance : HasFiniteBiproducts (SliceR U) := HasFiniteBiproducts.of_hasFiniteProducts

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
