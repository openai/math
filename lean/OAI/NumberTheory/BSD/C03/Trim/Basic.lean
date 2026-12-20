module

public import OAI.NumberTheory.BSD.C03.Trim.Visible
public import OAI.NumberTheory.BSD.C03.Strong.Monoidal
public import OAI.NumberTheory.BSD.Cat.FiberTensor
import OAI.NumberTheory.BSD.Cat.Retain.Tensor
import OAI.NumberTheory.BSD.Cat.Grid.CutBasic
import OAI.NumberTheory.BSD.Cat.LinkCut
import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Interval

noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

/-! ## Helper to work with functors into a marked stage -/

@[expose] public section
namespace OAI.NumberTheory.ShaFiniteness.Stage.FiberKit

variable {G H : Stage}

/-- Mark the outputs of a functor, lifting it through a fiber-kit forgetful functor. -/
structure Cover (K : FiberKit H) (F : AddFun G H) where
  point (X : G.Obj) : K.Mark (F.obj X)
  wire {X Y : G.Obj} (f : X ⟶ₒ Y) : F.map f ∈ K.wire (point X) (point Y)

namespace Cover

variable {K : FiberKit H} {F : AddFun G H} (c : K.Cover F)

@[implicit_reducible] def lift : AddFun G K.stage where
  obj X := K.obj (c.point X)
  map f := K.liftHom _ _ (F.map f) (c.wire f)
  map_id X := by
    apply K.forget.injective_map
    exact F.map_id X
  map_comp f g := by
    apply K.forget.injective_map
    exact F.map_comp f g
  map_add f g := by
    apply K.forget.injective_map
    exact F.map_add f g

theorem forget_lift : K.forget.comp c.lift = F := rfl

instance [F.Exact] : c.lift.Exact where
  map_lexact h :=
    ⟨(F.map_lexact h).1, K.forget.reflect_exact (F.map_lexact h).2⟩
  map_rexact h :=
    ⟨K.forget.reflect_exact (F.map_rexact h).1, (F.map_rexact h).2⟩

variable [G.Tensor] [H.Tensor] [K.Tensor] [F.Monoidal]

structure IsMonoidal : Prop where
  unit : F.unitIso.hom ∈ K.wire (c.point _) (K.mark K.stage.unit)
  tens (X Y : G.Obj) : (F.tensIso X Y).hom ∈
    K.wire (c.point _) (K.mark (c.lift.obj X ⊗ₒ c.lift.obj Y))

@[implicit_reducible] def monoidal (h : c.IsMonoidal) : c.lift.Monoidal where
  unit := K.liftIso _ _ F.unitIso h.unit
  tens X Y := K.liftIso _ _ (F.tensIso X Y) (h.tens X Y)
  naturality f g := by
    apply K.forget.injective_map
    exact F.tensIso_nat f g
  assoc X Y Z := by
    apply K.forget.injective_map
    exact AddFun.Monoidal.assoc (F := F) X Y Z
  braid X Y := by
    apply K.forget.injective_map
    exact AddFun.Monoidal.braid (F := F) X Y
  unitLeft X := by
    apply K.forget.injective_map
    exact AddFun.Monoidal.unitLeft (F := F) X
  unitRight X := by
    apply K.forget.injective_map
    exact AddFun.Monoidal.unitRight (F := F) X

end Cover
end OAI.NumberTheory.ShaFiniteness.Stage.FiberKit
end

namespace OAI.NumberTheory.BSD.AC

variable (A : AC)

/-! ## Retaining visible cuts

This is the only place we work with the explicit subcategory construction.
The actual marks are not exposed outside this file.
-/

private def retained : A.η.toModel.Retain where
  ok X := A.FiberVisible (A.η.root X)
  top _ := .top _
  bot _ := .bot _
  inf := FiberVisible.inf
  map f := FiberVisible.map (A.η.root_rel_map f)
  comap f := FiberVisible.comap (A.η.root_rel_map f)

private instance [A.Tensor] : (retained A).Tensor where
  right Y {X U} h := by
    have t := FiberVisible.tens (show A.FiberVisible (A.η.root X) U from h)
      (FiberVisible.top (A.η.root Y))
    rw [FiberVisible.iff_root] at t
    rw [AddSeed.Model.rightCut, Obj.tensRight_cut]
    -- link.tens.iso differs tensIso by id ⊗ id
    have ei : ((A.η.root X).tens (A.η.root Y)).iso = A.η.tensIso X Y := by
      apply Iso.ext_hom
      change (A.η.obj X).id ⊗ₕ (A.η.obj Y).id ∘ₒ _ = _
      rw [Obj.id_tens_id, Hom.id_comp]
    rw [ei] at t
    exact t

/-- The fiber kit used in trimming. -/
public def trimKit : FiberKit A.G := (retained A).kit

public instance : A.trimKit.stage.Full :=
  (retained A).full fun _ => FiberVisible.closed _

public instance : A.trimKit.stage.Bounded :=
  (retained A).bounded A.C.toAddSeed_essSmall

public def trimCover : A.trimKit.Cover A.η where
  point X := A.trimKit.mark ((retained A).model.obj X)
  wire f := A.trimKit.wire_map ((retained A).model.map f)

/-- The kit inherits tensor. -/
@[implicit_reducible] public def trimKitTensor [A.Tensor] : A.trimKit.Tensor :=
  show (retained A).kit.Tensor from inferInstance

attribute [instance] trimKitTensor

public theorem trimCover_monoidal [A.Tensor] : A.trimCover.IsMonoidal where
  unit := A.trimKit.wire_map (retained A).model.unitIso.hom
  tens X Y := A.trimKit.wire_map ((retained A).model.tensIso X Y).hom

private theorem ok_trimCover (X) (u) :
    A.trimKit.ok (A.trimCover.point X) u ↔ A.FiberVisible (A.η.root X) u :=
  (retained A).kit_ok_seed u

private theorem generated (z : A.trimKit.stage.Obj) :
    ∃ (X : A.C.Obj) (U V : (A.trimCover.lift.obj X).Cut),
      U ≤ V ∧ Nonempty (U.interval V ≅ₒ z) :=
  (retained A).generates z

@[expose] public section

/-! ## New AC and inclusion -/

@[implicit_reducible] def trim : AC :=
  { A with
    G := A.trimKit.stage
    η := A.trimCover.lift
    fullG := inferInstance
    boundedG := inferInstance
    exactη := inferInstance
    vol_η := A.vol_η
    degree_closed := by
      intro X h c
      have inj := A.trimKit.cut_injective (P := A.trimCover.lift.obj X)
      simp only [← inj.eq_iff]
      exact (A.degree_closed h c).preimage
        (A.trimKit.isometry_cut (P := A.trimCover.lift.obj X)).continuous }

instance [A.Tensor] : A.trim.Tensor where
  tensorG := show A.trimKit.stage.Tensor from inferInstance
  tensorC := show A.C.Tensor from inferInstance
  volG := show A.trimKit.stage.TensorVol from inferInstance
  flatG := show A.trimKit.stage.TensorFlat from inferInstance
  monoidal := A.trimCover.monoidal A.trimCover_monoidal
  tf_unit := Tensor.tf_unit (A := A)
  tf_tens := Tensor.tf_tens (A := A)
  flat := Tensor.flat (A := A)
  degree_tens := Tensor.degree_tens (A := A)
  unit_injective n := by
    let K := A.trimKit
    change Function.Injective ((n+1) • K.stage.unit.id)
    apply K.forget.reflect_injective
    have e : K.forget.map ((n+1) • K.stage.unit.id) =
        (n+1) • K.forget.map K.stage.unit.id :=
      map_nsmul (K.forget.mapAdd ..) _ _
    rw [e]
    exact Tensor.unit_injective (A := A) n

instance [A.TorsionComplete] : A.trim.TorsionComplete :=
  ⟨fun h U => TorsionComplete.complete (A := A) h U⟩

/-- Inclusion of the trimmed category; identity on the arithmetic stage. -/
@[implicit_reducible] def trimMap : Map A.trim A where
  G := A.trimKit.forget
  C := AddFun.id A.C
  exactC := show (AddFun.id A.C).Exact from inferInstance
  sq := ⟨show A.η.NatIso A.η from .refl A.η⟩
  free h := h

instance : A.trimMap.C.Faithful := ⟨fun h => h⟩

instance : A.trimMap.C.Full := ⟨Function.surjective_id⟩

instance : A.trimMap.C.EssSurj := ⟨fun X => ⟨X, ⟨.refl _⟩⟩⟩

instance : A.trimMap.G.Faithful :=
  show A.trimKit.forget.Faithful from inferInstance

instance : A.trimMap.G.Vol where
  vol_obj _ := rfl

instance : A.trimMap.PresDegree := ⟨fun _ => rfl⟩

instance [A.Tensor] : A.trimMap.Monoidal where
  monoidalG := show A.trimKit.forget.Monoidal from inferInstance
  monoidalC := show (AddFun.id A.C).Monoidal from inferInstance
  monoidalSq := by
    change @AddFun.TCompatible _ _ _ _ A.η A.η
      (AddFun.compMonoidal (AddFun.id A.C) A.η)
      (show A.η.Monoidal from inferInstance)
      (fun X => (A.η.obj X).id)
    rw [AddFun.comp_idMonoidal]
    exact .refl _

/-! ## Marks versus visibility -/

@[implicit_reducible] def untrimLink {X} {x : A.trim.G.Obj} (l : A.trim.η.Link X x) :
    A.η.Link X (A.trimMap.G.obj x) :=
  ⟨A.trimMap.G.mapIso l.iso⟩

theorem ok_untrimLink {X} {x : A.trim.G.Obj} (l : A.trim.η.Link X x) (u) :
    A.trimKit.ok (A.trimKit.mark x) u ↔ A.FiberVisible (A.untrimLink l) u := by
  rw [FiberVisible.iff_root, ← ok_trimCover]
  constructor
  · exact A.trimKit.ok_map (A.trimKit.wire_map l.iso.symm.hom)
  · intro h
    rw [← (A.untrimLink l).iso.hom_symm_map u]
    exact A.trimKit.ok_map (A.trimKit.wire_map l.iso.hom) h

/-! ## Bundle operations -/

variable {A}

namespace Bundle

/-- Include the bundle. -/
@[implicit_reducible] def untrim (B : A.trim.Bundle) : A.Bundle :=
  A.trimMap.bundle B

/-- Mark the fiber, realizing any bundle as the inclusion of a trimmed bundle. -/
@[implicit_reducible] def trim (B : A.Bundle) : A.trim.Bundle where
  obj := B.obj
  fiber := A.trimKit.obj (A.trimKit.mt (A.trimCover.point _) B.link.iso)
  link := ⟨A.trimKit.liftIso _ _ B.link.iso (A.trimKit.wtrans _ _)⟩
  free := B.free

theorem trim_untrim_rfl (B : A.Bundle) : B.trim.untrim = B := rfl

variable (B D : A.trim.Bundle)

theorem untrim_prod :
    (B ×ᵦ D).untrim = (B.untrim ×ᵦ D.untrim) := rfl

theorem untrim_tens [A.Tensor] :
    (B ⊗ᵦ D).untrim = (B.untrim ⊗ᵦ D.untrim) := rfl

theorem ok_untrim (u) :
    A.trimKit.ok (A.trimKit.mark B.fiber) u ↔ B.untrim.Visible u :=
  (A.ok_untrimLink B.link u).trans (B.untrim.visible_iff u).symm

@[implicit_reducible] def untrimCut (u : B.Cut) : B.untrim.Cut :=
  A.trimKit.cut u

theorem visible_untrimCut (u : B.Cut) : B.untrim.Visible (B.untrimCut u) :=
  (B.ok_untrim _).mp (A.trimKit.ok_cut u)

@[implicit_reducible] def trimCut (u : B.untrim.Cut) (h : B.untrim.Visible u) : B.Cut :=
  A.trimKit.liftCut B.fiber u ((B.ok_untrim u).mpr h)

theorem untrim_trimCut (u : B.untrim.Cut) (h : B.untrim.Visible u) :
    B.untrimCut (B.trimCut u h) = u := rfl

theorem isometry_untrimCut : Isometry B.untrimCut :=
  A.trimKit.isometry_cut

theorem trimMap_cut (u : B.Cut) : A.trimMap.G.cut u = B.untrimCut u :=
  A.trimKit.forget_cut u

theorem root_untrimCut (u : B.Cut) :
    (A.trimMap.root B).fiber.cut u = B.untrimCut u :=
  (A.trimMap.G.root_cut u).trans (B.trimMap_cut u)

theorem good_untrimCut (u : B.Cut) : B.untrim.Good (B.untrimCut u) ↔ B.Good u := by
  constructor
  · rintro ⟨U,h,e⟩
    exact ⟨U,h,B.isometry_untrimCut.injective e⟩
  · rintro ⟨U,h,rfl⟩
    exact ⟨U,h,rfl⟩

/-- Lift a fiber arrow with visible graph. -/
@[implicit_reducible] def trimArrow (g : B.untrim.fiber ⟶ₒ D.untrim.fiber)
    (h : (B.untrim ×ᵦ D.untrim).Visible g.graph) :
    B.fiber ⟶ₒ D.fiber :=
  A.trimKit.liftHom _ _ g
    (A.trimKit.wire_of_graph (((B ×ᵦ D).ok_untrim _).mpr h))

theorem visible_untrim_graph (g : B.fiber ⟶ₒ D.fiber) :
    (B.untrim ×ᵦ D.untrim).Visible (A.trimMap.G.map g).graph :=
  (B ×ᵦ D).visible_untrimCut g.graph

variable {B D}

@[implicit_reducible] def Hom.untrim (f : B ⟶ᵦ D) : B.untrim ⟶ᵦ D.untrim where
  obj := f.obj
  fiber := A.trimMap.G.map f.fiber
  comm := congrArg A.trimMap.G.map f.comm.eq

@[implicit_reducible] def Iso.untrim (e : B ≅ᵦ D) : B.untrim ≅ᵦ D.untrim where
  obj := e.obj
  fiber := A.trimMap.G.mapIso e.fiber
  comm := e.hom.untrim.comm

variable (B D)

/-- Lift any bundle arrow. -/
@[implicit_reducible] def trimHom (f : B.untrim ⟶ᵦ D.untrim) : B ⟶ᵦ D where
  obj := f.obj
  fiber := A.trimKit.liftHom _ _ f.fiber (by
    rw [← f.comm.eq]
    exact A.trimKit.wire_map (B.link.map D.link f.obj))
  comm := by
    apply A.trimKit.forget.injective_map
    exact f.comm

@[implicit_reducible] def trimIso (e : B.untrim ≅ᵦ D.untrim) : B ≅ᵦ D where
  obj := e.obj
  fiber := ⟨(B.trimHom D e.hom).fiber, e.fiber.bijective⟩
  comm := (B.trimHom D e.hom).comm

end Bundle

variable (A)

instance : A.trim.Dense where
  dense B u := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨v,hv,ev⟩ := Metric.mem_closure_iff.mp (B.visible_untrimCut u) ε hε
    let w := B.trimCut v (Bundle.Good.visible hv)
    exact ⟨w, (B.good_untrimCut w).mp hv, ev⟩

private theorem cover_interval {C : Stage} {X Y : C.Obj} (p : X ⟶ₒ Y)
    (hp : Function.Surjective p) (U V : Y.Cut) :
    Nonempty ((p.comap U).interval (p.comap V) ≅ₒ U.interval V) := by
  have h (W) := Hom.map_comap_of_surjective hp W
  refine ⟨⟨p.intervalMap _ _ _ _ (h U).le (h V).le, ?_, ?_⟩⟩
  · apply Hom.ker_eq_bot.mp
    apply Cut.pre_injective
    rw [Cut.pre_bot, Hom.pre_ker]
  · apply Hom.range_eq_top.mp
    apply Cut.pre_injective
    rw [Cut.pre_top, Hom.pre_range, h, sup_eq_right.mpr inf_le_left]

instance : A.trim.Trimmed where
  subquot z := by
    obtain ⟨X,U,V,h,⟨i⟩⟩ := generated A z
    obtain ⟨Y,hy,q,hq⟩ := A.trim.exists_cover X
    let p := A.trim.η.map q
    obtain ⟨e⟩ := cover_interval p (A.trim.η.map_surjective hq) U V
    exact ⟨Bundle.mkObj A.trim Y hy, p.comap U, p.comap V, p.comap_mono h, ⟨e.trans i⟩⟩

theorem Map.Link.visible_iff_exists {A : AC} {B : A.trim.Bundle} {D : A.Bundle}
    (l : A.trimMap.Link B D) (u : D.Cut) :
    D.Visible u ↔ ∃ v, l.fiber.cut v = u := by
  constructor
  · intro h
    refine ⟨B.trimCut _ (h.map l.iso.symm.hom), ?_⟩
    rw [AddFun.Link.cut, B.trimMap_cut]
    exact l.fiber.iso.hom_symm_map u
  · rintro ⟨v,rfl⟩
    exact l.visible_cut (B.visible v)

end
end OAI.NumberTheory.BSD.AC
