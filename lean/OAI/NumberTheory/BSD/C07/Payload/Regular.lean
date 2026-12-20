module

public import OAI.NumberTheory.BSD.C06.LexCut.RedWidth
public import OAI.NumberTheory.BSD.Central.Point.Regular
public import OAI.NumberTheory.BSD.C06.Lex.Cogen
public import OAI.NumberTheory.BSD.C07.Payload.Idem
import OAI.NumberTheory.BSD.Central.Point.RegularOps

/-!
# Regular generic morphisms of section functors

* `BLex.HomRegular F G P f`: generic morphism regular pointwise.
* `BLex.redOfGen F G P f`: induced morphism on reduction.
* Regularity tested on cogenerators.
* Specialization of cut preimages under regular idempotents.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 2

namespace OAI.NumberTheory.BSD

open ShaFiniteness ShaFiniteness.Stage Obj HeckeWeil.AR
open scoped AG

namespace AC.Point

variable {A : AC} [A.Tensor] (P : A.Point)

variable {B D : A.Bundle} {f : B.fiber ⟶ₒ D.fiber}

private theorem Sync.respect' {P : A.Point} {g : P.obj B ⟶ₒ P.obj D}
    (h : P.Sync B D f g) {X : B.Cut} {Y : D.Cut} (hf : X ≤ f.comap Y) :
    P.spec B X ≤ g.comap (P.spec D Y) :=
  (g.gc ..).mp (h.respect ((f.gc ..).mpr hf))

/-- Regularity by testing after enough postcompositions. -/
theorem regular_of_joint
    (h : ∀ y : P.obj D, (∀ {C : A.Bundle} (g : D ⟶ᵦ C),
      P.Regular B C (g.fiber ∘ₒ f) → P.map g y = 0) → y = 0) : P.Regular B D f := by
  rw [regular_iff_rigid, P.rigid_iff_inf]
  refine le_antisymm (fun z hz => ?_) (P.spec_inf_le ..)
  have hx : P.map (B.fst D) z = 0 := P.spec_ker_le (B.fst D) hz.2
  have hy : P.map (B.snd D) z = 0 := by
    apply h
    rintro C g ⟨k, hk⟩
    have test := (hk.comp (P.sync_map (B.fst D))).sub
      ((P.sync_map g).comp (P.sync_map (B.snd D)))
    have ht := test.respect' (X := f.graph) (Y := ⊥) (fun p hp =>
      sub_eq_zero.mpr (congrArg g.fiber hp)) hz.1
    rw [P.spec_bot] at ht
    exact (sub_eq_zero.mp ht).symm.trans ((congrArg k hx).trans (_root_.map_zero k))
  have hz0 : z = 0 := by
    apply (P.prodIso B D).injective
    rw [_root_.map_zero]
    rw [← P.fst_prodIso] at hx
    rw [← P.snd_prodIso] at hy
    exact Prod.ext hx hy
  rw [hz0]
  exact Cut.zero_mem _

/-- Specialization commutes with preimage under a regular idempotent,
for cuts it preserves. -/
theorem Sync.spec_comap_idem {P : A.Point} {e : B.fiber ⟶ₒ B.fiber}
    {d : P.obj B ⟶ₒ P.obj B} (h : P.Sync B B e d) (he : e ∘ₒ e = e)
    {X : B.Cut} (hx : X ≤ e.comap X) :
    P.spec B (e.comap X) = d.comap (P.spec B X) := by
  refine le_antisymm (h.respect' le_rfl) ?_
  have hk : (⊤ : B.Cut) ≤ (B.fiber.id - e).comap (e.comap X) := by
    rw [← Hom.comp_comap, Hom.comp_sub, Hom.comp_id, he, sub_self]
    exact fun _ _ => X.zero_mem
  have ht := ((P.sync_id B).sub h).respect' hk
  rw [P.spec_top] at ht
  intro z hz
  rw [← sub_add_cancel z (d z)]
  exact Cut.add_mem _ (@ht z trivial) (P.spec_mono B hx hz)

end AC.Point

namespace BLex

variable {S : LexChart} {A : AC} [A.Tensor]

/-- Regularity of a generic morphism at a point. -/
def HomRegular (F G : BLex S A) (P : A.Point) (f : F.gen.Hom G.gen) : Prop :=
  ∀ U, P.Regular (F.obj U) (G.obj U) (f.app U)

namespace HomRegular

variable {F G : BLex S A} {P : A.Point} {f : F.gen.Hom G.gen}

theorem of_cogen [LexCogenAPI] (hg : G.CanRed P) {I : Type*}
    (V : I → S.Obj) (hc : LexMod.Cogen V)
    (h : ∀ i, P.Regular (F.obj (V i)) (G.obj (V i)) (f.app (V i))) :
    F.HomRegular G P f := by
  intro U
  apply P.regular_of_joint
  intro y hy
  apply hg.injective U
  apply (G.red P).cogen_ext V hc
  intro i g
  have hz : P.map (G.map U (V i) g) y = 0 := by
    apply hy
    have eqn : (G.map U (V i) g).fiber ∘ₒ f.app U =
        f.app (V i) ∘ₒ (F.map U (V i) g).fiber :=
      (f.naturality U (V i) g).symm
    rw [eqn]
    exact (h i).comp (P.regular_fiber _)
  rw [← Hom.comp_apply, ← G.compare_map, Hom.comp_apply, hz,
    _root_.map_zero, _root_.map_zero, _root_.map_zero]

end HomRegular

/-- Induced morphism on reduction (junk if no compatible one exists). -/
def redOfGen (F G : BLex S A) (P : A.Point) (f : F.gen.Hom G.gen) :
    (F.red P).Hom (G.red P) :=
  Classical.epsilon fun r => ∀ U, r.app U ∘ₒ F.compare P U =
    G.compare P U ∘ₒ P.rhom (F.obj U) (G.obj U) (f.app U)

namespace HomRegular

variable {F G : BLex S A} {P : A.Point} {f : F.gen.Hom G.gen}

theorem compare (h : F.HomRegular G P f) (hf : F.CanRed P) (U : S.Obj) :
    (F.redOfGen G P f).app U ∘ₒ F.compare P U =
      G.compare P U ∘ₒ P.rhom (F.obj U) (G.obj U) (f.app U) := by
  refine Classical.epsilon_spec (redLift_exists hf.lexifies _ (fun U V g => ?_)) U
  rw [Hom.assoc, ← Hom.assoc ((G.red P).map U V g), ← G.compare_map, Hom.assoc]
  congr 1
  apply ((h V).sync.comp (P.sync_map _)).unique
  have eqn : f.app V ∘ₒ (F.map U V g).fiber = (G.map U V g).fiber ∘ₒ f.app U :=
    f.naturality U V g
  rw [eqn]
  exact (P.sync_map _).comp (h U).sync

theorem compare_of_sync (h : F.HomRegular G P f) (hf : F.CanRed P) {U : S.Obj}
    {g : P.obj (F.obj U) ⟶ₒ P.obj (G.obj U)}
    (hg : P.Sync (F.obj U) (G.obj U) (f.app U) g) :
    (F.redOfGen G P f).app U ∘ₒ F.compare P U = G.compare P U ∘ₒ g := by
  rw [h.compare hf, hg.rhom_eq]

theorem specCut_respect (h : F.HomRegular G P f) (hf : F.CanRed P)
    {X : F.gen.Cut} {Y : G.gen.Cut} (hx : X ≤ f.comap Y) :
    F.specCut P X ≤ (F.redOfGen G P f).comap (G.specCut P Y) := by
  rw [specCut_le]
  intro U
  rw [atSpec, LexMod.Hom.comap_obj, Hom.gc, ← Hom.comp_comap, h.compare hf, Hom.comp_comap]
  refine ((h U).sync.respect' (hx U)).trans (Hom.comap_mono _ ?_)
  exact (Hom.gc _ _ _).mp (G.le_specCut P Y U)

variable {e : F.gen.Hom F.gen}

theorem red_idem (h : F.HomRegular F P e) (hf : F.CanRed P) (he : e.Idem) :
    (F.redOfGen F P e).Idem := by
  refine red_ext (fun U => ?_)
  rw [LexMod.Hom.comp_app, Hom.assoc, h.compare hf, ← Hom.assoc, h.compare hf, Hom.assoc]
  congr 1
  apply ((h U).sync.comp (h U).sync).unique
  rw [he.app]
  exact (h U).sync

theorem atSpec_comap (h : F.HomRegular F P e) (hf : F.CanRed P) (he : e.Idem)
    {X : F.gen.Cut} (hx : X ≤ e.comap X) (U : S.Obj) (hu : F.Acyclic U.vb) :
    F.atSpec P (e.comap X) U = ((F.redOfGen F P e).app U).comap (F.atSpec P X U) := by
  rw [atSpec, atSpec, LexMod.Hom.comap_obj, (h U).sync.spec_comap_idem (he.app U) (hx U)]
  obtain ⟨inj, surj⟩ := hf.bijective U hu
  rw [← Hom.map_comap_of_surjective surj (((F.redOfGen F P e).app U).comap _),
    ← Hom.comp_comap, h.compare hf, Hom.comp_comap, Hom.comap_map_of_injective inj]

end HomRegular

namespace Specializes

variable [LexRedAPI]
variable {E : RankCircuits.EC.Geo} {J : Scope} {F : BLex (widthChart E J) A}
variable {P : A.Point} {e : F.gen.Hom F.gen} {X : F.gen.Cut} {Y : (F.red P).Cut} {W : Width}

theorem red_respect (h : F.Specializes P X Y W)
    (hr : F.HomRegular F P e) (hx : X ≤ e.comap X) :
    Y ≤ (F.redOfGen F P e).comap Y := by
  rw [← h.specCut_eq]
  exact hr.specCut_respect h.canRed hx

theorem comap (h : F.Specializes P X Y W)
    (hr : F.HomRegular F P e) (he : e.Idem) (hx : X ≤ e.comap X) :
    F.Specializes P (e.comap X) ((F.redOfGen F P e).comap Y) W := by
  refine F.specializes_of_red P h.good ?_ ?_
  · exact (hr.red_idem h.canRed he).good_comap (F.good_red P h.good) h.good_red
      (h.red_respect hr hx)
  · intro D d
    rw [LexMod.Hom.comap_eval, ← h.diag d]
    exact hr.atSpec_comap h.canRed he hx _ (h.good.acyclic_add d)

end Specializes

end BLex
end OAI.NumberTheory.BSD
