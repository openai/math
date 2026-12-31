module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.AG.GD.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
import OAI.NumberTheory.Langlands.AG.QC.Sec.FunctionLocus
public import OAI.NumberTheory.Langlands.AG.NormalDefs
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.AG.NormalP.NormalBasic

/-!
# Families preserving normality after charted base change
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open _root_.CategoryTheory Space
variable {k : Type} [Field k] {X Y Z : Space k}

/-- Conclusions about a family. -/
structure Floats (f : X ⟶ Y) : Prop where
  charted : Charted X
  isOpenMap : IsOpenMap (ptMap f)
  fiber (y) : IsPreirreducible (ptMap f ⁻¹' {y})
  normal : NormalP Y → NormalP X

def Buoyant (f : X ⟶ Y) : Prop :=
  ∀ ⦃U V : Space k⦄ ⦃a : U ⟶ X⦄ ⦃g : U ⟶ V⦄ ⦃b : V ⟶ Y⦄,
    IsPullback a g f b → Charted V → Floats g

variable {f : X ⟶ Y} {g : Y ⟶ Z}

lemma Floats.comp (hf : Floats f) (hg : Floats g) : Floats (f ≫ g) where
  charted := hf.charted
  isOpenMap := by rw [ptMap_comp']; exact hg.isOpenMap.comp hf.isOpenMap
  fiber y := by
    rw [ptMap_comp', Set.preimage_comp]
    exact (hg.fiber y).preimage_of_isPreirreducible_fiber _ hf.isOpenMap hf.fiber
  normal h := hf.normal (hg.normal h)

lemma Buoyant.floats (hf : Buoyant f) : Charted Y → Floats f :=
  hf .of_id_fst

lemma Buoyant.base (hf : Buoyant f)
    {U : Space k} {a : U ⟶ X} {g : U ⟶ Z} {b : Z ⟶ Y} (sq : IsPullback a g f b) :
    Buoyant g := fun _ _ _ _ _ s => hf (s.paste_horiz sq)

lemma Buoyant.comp (hf : Buoyant f) (hg : Buoyant g) :
    Buoyant (f ≫ g) := by
  intro U V a q b sq hV
  have w : (a ≫ f) ≫ g = q ≫ b := by rw [Category.assoc, sq.w]
  have t : IsPullback a (pb.lift _ _ w) f (pb.fst g b) :=
    .of_bot (by exact sq) rfl (pb.isPullback ..)
  have H := hg (pb.isPullback g b) hV
  exact (hf t H.charted).comp H

lemma Buoyant.fresh {G : GD X} (h : Buoyant G.src) : G.Fresh where
  base sq hc := ⟨(h sq hc).charted, (h sq hc).isOpenMap⟩
  fiber sq hc := (h sq hc).fiber

variable [ChartedAPI k]

lemma OpenImm.floats (hf : OpenImm f) (hc : Charted Y) : Floats f where
  charted := hc.openImm hf
  isOpenMap := hf.isOpenMap
  fiber _ := isPreirreducible_singleton.preimage hf.pt
  normal h := h.openImm hf

lemma OpenImm.buoyant (hf : OpenImm f) : Buoyant f :=
  fun _ _ _ _ _ sq => (hf.base sq).floats

lemma Buoyant.of_isIso (f : X ⟶ Y) [IsIso f] : Buoyant f :=
  (OpenImm.of_isIso _).buoyant

lemma Buoyant.of_cart
    (hf : ∀ (V : Space k) (b : V ⟶ Y), Charted V →
      ∃ (U : Space k) (a : U ⟶ X) (g : U ⟶ V), IsPullback a g f b ∧ Floats g) :
    Buoyant f := by
  intro U V a g b sq hc
  obtain ⟨W, a', g', sq', h'⟩ := hf V b hc
  let e := IsPullback.isoIsPullback _ _ sq sq'
  rw [← IsPullback.isoIsPullback_hom_snd _ _ sq sq']
  exact ((Buoyant.of_isIso e.hom).floats h'.charted).comp h'

lemma Buoyant.toPt (hf : ∀ (V : Space k), Charted V →
    Floats (prod.fst (X := V) (Y := X))) :
    Buoyant X.toPt :=
  .of_cart fun V _ hc => ⟨_, _, _, (prod.isPullback V X).flip, hf V hc⟩

omit [ChartedAPI k] in
lemma Buoyant.prod_fst (h : Buoyant X.toPt) (V : Space k) :
    Buoyant (prod.fst (X := V) (Y := X)) :=
  h.base (prod.isPullback ..).flip

end OAI.NumberTheory.Langlands.AG

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space

lemma Ground.openImm_of_unit {G : Ground} {X Y : Space G.k} (f : X ⟶ Y)
    (inj : ∀ {A}, Function.Injective (f.app (A := A)))
    (w : Y ⟶ G.line)
    (h : ∀ {A} (y : Y A), (∃ x, f.app x = y) ↔ @IsUnit (G.Coord A) _ (w.app y)) :
    OpenImm f := by
  have : Mono f := (mono_iff_injective f).mpr (fun _ => inj)
  let s : (QC.unit Y).Sec :=
    { eval := fun y => core.proj G.p _ (w.app y)
      naturality := by
        rintro A B x _ φ rfl
        rw [w.naturality]
        exact (ConcreteCategory.congr_hom (core.map_proj G.p φ) _).symm }
  apply OpenImm.of_open f (s.isOpen_nonvanishing (QC.unit_isLine Y).isBundle)
  intro A y
  rw [h]
  change _ ↔ s.away.mem y
  rw [s.away_mem_function]
  exact ⟨fun h => h.map _, core.isUnit_of_proj _⟩

class FloatAPI (G : Ground) : Prop where
  meadow (ι : Type) [Finite ι] : Buoyant (G.meadow ι).toPt

namespace Ground

variable (G : Ground) [FloatAPI G]

lemma meadow_buoyant (ι : Type) [Finite ι] : Buoyant (G.meadow ι).toPt :=
  FloatAPI.meadow _

lemma line_buoyant [ChartedAPI G.k] : Buoyant G.line.toPt := by
  let i : G.line ⟶ G.meadow Unit :=
    { app := fun x _ => x
      naturality := fun _ _ => rfl }
  have : IsIso i := (isIso_iff_bijective i).mpr (fun _ =>
    ⟨fun _ _ h => congrFun h (), fun x => ⟨x (), funext (fun | () => rfl)⟩⟩)
  exact (Buoyant.of_isIso i).comp (meadow_buoyant _ _)

end Ground

lemma Shape.inputs_buoyant {R : Roster} [FloatAPI R.toGround] (S : Shape R) :
    Buoyant S.inputs.toPt :=
  R.meadow_buoyant S.Panel

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
