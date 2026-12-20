module
public import OAI.NumberTheory.BSD.C06.Lex.Defs
import OAI.NumberTheory.BSD.Cat.Exact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.LexMod

open ShaFiniteness ShaFiniteness.Stage HeckeWeil.AR
open AG

variable {S : LexChart} {C : Stage} {F G H : LexMod S C}

/-- Compatible cut of a left exact functor. -/
structure Cut (F : LexMod S C) where
  obj (U : S.Obj) : (F.obj U).Cut
  le_comap (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    obj U ≤ (F.map U V f).comap (obj V)
  comap_eq_ses (U V : S.Obj) {W : VB S.X} {f : U.vb ⟶ᵥ V.vb} {g : V.vb ⟶ᵥ W} :
    VB.SES f g → (F.map U V f).comap (obj V) = obj U

namespace Cut

@[ext] theorem ext {X Y : F.Cut} (h : ∀ U, X.obj U = Y.obj U) : X = Y := by
  cases X; cases Y; cases funext h; rfl

section

variable (X : F.Cut)

abbrev «on» (A : VB S.X) : (F.on A).Cut := X.obj (.ofVB A)
abbrev sec (L : Line S.X) : (F.sec L).Cut := X.on L.vb
abbrev base : F.base.Cut := X.sec 0

theorem map_mem (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) {x : F.obj U} (hx : x ∈ X.obj U) :
    F.map U V f x ∈ X.obj V := X.le_comap U V f hx

theorem map_le (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (F.map U V f).map (X.obj U) ≤ X.obj V := (Obj.Hom.gc _ _ _).mpr (X.le_comap U V f)

/-- The cut itself as a left exact functor. Strict on objects. -/
@[implicit_reducible] def sub : LexMod S C where
  obj U := (X.obj U).sub
  map U V f := (F.map U V f).subMap _ _ (X.map_le U V f)
  map_id U := Obj.Hom.ext fun x => Subtype.ext (DFunLike.congr_fun (F.map_id U) x.1)
  map_comp U V W g f := Obj.Hom.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (F.map_comp U V W g f) x.1)
  map_add U V f g := Obj.Hom.ext fun x =>
    Subtype.ext (DFunLike.congr_fun (F.map_add U V f g) x.1)
  map_ses U V W f g h := by
    have s := F.map_ses U V W h
    refine ⟨fun x x' e => Subtype.ext (s.injective (congrArg (X.obj V).incl e)),
      Obj.Hom.exact_iff.mpr fun y => ?_⟩
    constructor
    · rintro ⟨x, rfl⟩; exact Subtype.ext (s.exact.apply_eq_zero x.1)
    · intro e
      have hy : F.map V W g y.1 = 0 := congrArg (X.obj W).incl e
      obtain ⟨x, hx⟩ := s.exact.exists_eq hy
      refine ⟨⟨x, ?_⟩, Subtype.ext hx⟩
      change x ∈ X.obj U
      rw [← X.comap_eq_ses U V h, Obj.Hom.mem_comap, hx]; exact y.2

theorem sub_obj (U : S.Obj) : X.sub.obj U = (X.obj U).sub := rfl

theorem sub_map (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    X.sub.map U V f = (F.map U V f).subMap _ _ (X.map_le U V f) := rfl

@[simp] theorem sub_vol (U : S.Obj) : (X.sub.obj U).vol = len (X.obj U) := (X.obj U).vol_sub

abbrev Acyclic (A : VB S.X) := X.sub.Acyclic A
abbrev Exact := X.sub.Exact

/-- Inclusion. -/
def incl : X.sub.Hom F where
  app U := (X.obj U).incl
  naturality _ _ _ := rfl

theorem incl_app (U : S.Obj) : X.incl.app U = (X.obj U).incl := rfl

theorem incl_injective (U : S.Obj) : Function.Injective (X.incl.app U) :=
  (X.obj U).incl_injective

end

instance : PartialOrder F.Cut :=
  PartialOrder.lift obj (fun _ _ e => ext (congrFun e))

theorem le_def {X Y : F.Cut} : X ≤ Y ↔ ∀ U, X.obj U ≤ Y.obj U := Iff.rfl

instance : BoundedOrder F.Cut where
  top := ⟨fun _ => ⊤, by intros; simp, by intros; simp⟩
  bot := ⟨fun _ => ⊥, fun _ _ _ => bot_le,
    fun U V {W} {_} {_} h => Obj.Hom.ker_eq_bot.mpr (F.map_ses U V (.ofVB W) h).1⟩
  le_top _ _ := le_top
  bot_le _ _ := bot_le

instance : Inhabited F.Cut := ⟨⊥⟩

instance : SemilatticeInf F.Cut where
  inf X Y := ⟨fun U => X.obj U ⊓ Y.obj U,
    fun U V f => inf_le_inf (X.le_comap U V f) (Y.le_comap U V f),
    by intro U V W f g h; rw [Obj.Hom.comap_inf, X.comap_eq_ses U V h, Y.comap_eq_ses U V h]⟩
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k U := le_inf (h U) (k U)

@[simp] theorem top_obj (U : S.Obj) : (⊤ : F.Cut).obj U = ⊤ := rfl
@[simp] theorem bot_obj (U : S.Obj) : (⊥ : F.Cut).obj U = ⊥ := rfl
@[simp] theorem inf_obj (X Y : F.Cut) (U : S.Obj) :
    (X ⊓ Y).obj U = X.obj U ⊓ Y.obj U := rfl

section Complete

variable [C.Full]

instance : InfSet F.Cut where
  sInf s := {
    obj U := ⨅ X : s, X.val.obj U
    le_comap U V f := by
      rw [(F.map U V f).gc.u_iInf]
      exact iInf_mono (fun X => X.val.le_comap U V f)
    comap_eq_ses U V _ f _ h := by
      rw [(F.map U V f).gc.u_iInf]
      exact iInf_congr (fun X => X.val.comap_eq_ses U V h)
  }

theorem sInf_obj (s : Set F.Cut) (U : S.Obj) :
    (sInf s).obj U = ⨅ X : s, X.val.obj U := rfl

instance : CompleteLattice F.Cut where
  __ := (inferInstance : SemilatticeInf F.Cut)
  __ := (inferInstance : BoundedOrder F.Cut)
  __ := completeLatticeOfInf F.Cut (fun s => by
    constructor
    · intro X hX U
      rw [sInf_obj]
      exact iInf_le _ (⟨X,hX⟩ : s)
    · intro X hX U
      rw [sInf_obj]
      exact le_iInf (fun Y => hX Y.2 U))

@[simp] theorem iInf_obj {ι : Sort*} (f : ι → F.Cut) (U : S.Obj) :
    (⨅ i, f i).obj U = ⨅ i, (f i).obj U := by
  change (sInf (Set.range f)).obj U = _
  rw [sInf_obj]
  apply le_antisymm
  · exact le_iInf (fun i => iInf_le _ (⟨f i, i, rfl⟩ : Set.range f))
  · apply le_iInf; rintro ⟨_, i, rfl⟩; exact iInf_le _ i

end Complete
end Cut

namespace Hom

/-- Preimage of a cut. -/
def comap (p : F.Hom G) (Y : G.Cut) : F.Cut where
  obj U := (p.app U).comap (Y.obj U)
  le_comap U V f := by
    rw [← Obj.Hom.comp_comap, p.naturality, Obj.Hom.comp_comap]
    exact (p.app U).comap_mono (Y.le_comap U V f)
  comap_eq_ses U V _ _ _ h := by
    rw [← Obj.Hom.comp_comap, p.naturality, Obj.Hom.comp_comap, Y.comap_eq_ses U V h]

@[simp] theorem comap_obj (p : F.Hom G) (Y : G.Cut) (U : S.Obj) :
    (p.comap Y).obj U = (p.app U).comap (Y.obj U) := rfl

theorem comp_comap (q : G.Hom H) (p : F.Hom G) (Z : H.Cut) :
    (q.comp p).comap Z = p.comap (q.comap Z) := rfl

@[gcongr] theorem comap_mono (p : F.Hom G) : Monotone p.comap :=
  fun _ _ h U => (p.app U).comap_mono (h U)

def ker (p : F.Hom G) : F.Cut := p.comap ⊥

@[simp] theorem ker_obj (p : F.Hom G) (U : S.Obj) : p.ker.obj U = (p.app U).ker := rfl

@[simp] theorem comap_bot (p : F.Hom G) : p.comap ⊥ = p.ker := rfl

theorem le_comap_range (p : F.Hom G) (U V : S.Obj) (f : U.vb ⟶ᵥ V.vb) :
    (p.app U).range ≤ (G.map U V f).comap (p.app V).range := by
  intro y hy
  obtain ⟨x, rfl⟩ := Obj.Hom.mem_range.mp hy
  exact Obj.Hom.mem_range.mpr ⟨_, p.naturality_apply U V f x⟩

/-- Pointwise range (compatible for a mono). -/
def range (p : F.Hom G) (hp : ∀ U, Function.Injective (p.app U)) : G.Cut where
  obj U := (p.app U).range
  le_comap := le_comap_range p
  comap_eq_ses U V W f g h := by
    apply le_antisymm _ (le_comap_range p U V f)
    let T : S.Obj := .ofVB W
    have Fh := F.map_ses U V T h
    have Gh := G.map_ses U V T h
    intro y hy
    rw [Obj.Hom.mem_comap] at hy
    obtain ⟨x, hx⟩ := Obj.Hom.mem_range.mp hy
    have hx' : F.map V T g x = 0 := by
      apply hp T
      rw [p.naturality_apply, hx, Gh.exact.apply_eq_zero, map_zero]
    obtain ⟨z, rfl⟩ := Fh.exact.exists_eq hx'
    refine Obj.Hom.mem_range.mpr ⟨z, Gh.injective ?_⟩
    rw [← p.naturality_apply, hx]

@[simp] theorem range_obj (p : F.Hom G) (hp) (U : S.Obj) :
    (p.range hp).obj U = (p.app U).range := rfl

section image

variable [C.Full]

/-- The cut generated by the pointwise image. -/
def map (p : F.Hom G) (X : F.Cut) : G.Cut :=
  ⨅ Y : {Y // X ≤ p.comap Y}, Y.val

theorem gc (p : F.Hom G) : GaloisConnection p.map p.comap := by
  intro X Y
  constructor
  · intro h
    refine le_trans ?_ (p.comap_mono h)
    intro U
    rw [comap_obj, map, Cut.iInf_obj, (p.app U).gc.u_iInf]
    exact le_iInf (fun Y => Y.2 U)
  · intro h; exact iInf_le _ (⟨Y,h⟩ : {Y // X ≤ p.comap Y})

@[gcongr] theorem map_mono (p : F.Hom G) : Monotone p.map := p.gc.monotone_l

theorem le_map_obj (p : F.Hom G) (X : F.Cut) (U : S.Obj) :
    (p.app U).map (X.obj U) ≤ (p.map X).obj U :=
  (Obj.Hom.gc _ _ _).mpr (p.gc.le_u_l X U)

/-- The cut generated by the pointwise range. -/
def image (p : F.Hom G) : G.Cut := p.map ⊤

@[simp] theorem map_top (p : F.Hom G) : p.map ⊤ = p.image := rfl

theorem le_image_obj (p : F.Hom G) (U : S.Obj) : (p.app U).range ≤ p.image.obj U :=
  p.le_map_obj ⊤ U

theorem image_eq_range (p : F.Hom G) (hp) : p.image = p.range hp :=
  le_antisymm ((p.gc _ _).mpr (fun _ => (Obj.Hom.gc _ _ _).mp le_rfl)) p.le_image_obj

end image
end Hom
end OAI.NumberTheory.BSD.LexMod
