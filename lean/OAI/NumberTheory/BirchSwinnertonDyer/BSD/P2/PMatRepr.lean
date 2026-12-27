module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatOps
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Bump
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.RayData.LocalHigh
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PMatReflect

/-!
# Projectivity for matrix sheaves

* At a concentrated twist the sections are represented.
* At any twist we have an embedding into a representative, indeed
  presentation as a kernel between representatives. Any embedding
  *from* a representative splits.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped Cut

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
variable {F G H : C ⥤ D}

namespace Sh
set_option backward.isDefEq.respectTransparency false

variable {I T : Type*} [Finite I] [Category* T]

def pushNat (f : F ⟶ G) : push (I := I) (T := T) F ⟶ push G :=
  (Functor.whiskeringRight _ _ _).map ((Functor.whiskeringRight _ _ _).map f)

omit [Abelian C] [Abelian D] in
@[simp] lemma pushNat_app [Abelian C] [Abelian D] {F G : C ⥤ D}
    {I T : Type*} [Finite I] [Category* T] (f : F ⟶ G) (X : Sh I T C) (d c) :
    (((pushNat f).app X).app d).app c = f.app ((X.obj d).obj c) := rfl

variable [PreservesFiniteLimits F] [PreservesFiniteLimits G]

@[reassoc] lemma Γpush_nat (f : F ⟶ G) (X : Sh I T C) (d) :
    f.app ((Γ X).obj d) ≫ (Γpush G X).hom.app d =
      (Γpush F X).hom.app d ≫ (Γmap ((pushNat f).app X)).app d := by
  apply Γ_hom_ext
  intro c
  rw [Category.assoc,Γpush_hom_π, Category.assoc,Γmap_app_π,
    Γpush_hom_π_assoc]
  exact (f.naturality _).symm

@[reassoc] lemma Γpush_nat_inv (f : F ⟶ G) (X : Sh I T C) (d) :
    (Γmap ((pushNat f).app X)).app d ≫ (Γpush G X).inv.app d =
      (Γpush F X).inv.app d ≫ f.app ((Γ X).obj d) := by
  rw [← cancel_epi ((Γpush F X).hom.app d), ← Γpush_nat_assoc]
  rw [Iso.hom_inv_id_app, Iso.hom_inv_id_app_assoc]
  exact Category.comp_id (f.app _)

variable [PreservesFiniteLimits H]

lemma ses_Γpush_iff (f : F ⟶ G) (g : G ⟶ H) (X : Sh I T C) (d) :
    IsSES (f.app ((Γ X).obj d)) (g.app ((Γ X).obj d)) ↔
      IsSES ((Γmap ((pushNat f).app X)).app d) ((Γmap ((pushNat g).app X)).app d) :=
  ⟨fun h => h.of_iso ((Γpush F X).app d) ((Γpush G X).app d) ((Γpush H X).app d)
    (Γpush_nat ..).symm (Γpush_nat ..).symm,
   fun h => h.of_iso ((Γpush F X).symm.app d) ((Γpush G X).symm.app d) ((Γpush H X).symm.app d)
    (Γpush_nat_inv ..).symm (Γpush_nat_inv ..).symm⟩
end Sh

variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
variable [HasColimitsOfShape (Cut W) C] [HasColimitsOfShape (Cut W) D]
variable [HasExactColimitsOfShape (Cut W) D]
variable [PreservesFiniteLimits F] [PreservesFiniteLimits G] [PreservesFiniteLimits H]
variable [PreservesColimitsOfShape (Cut W) F]
variable [PreservesColimitsOfShape (Cut W) G]
variable [PreservesColimitsOfShape (Cut W) H]

lemma RayData.IsSheaf.ses_push {X : Sh I T C} (h : r.IsSheaf X)
    {f : F ⟶ G} {g : G ⟶ H}
    (hs : ∀ᶠ d in r.high, IsSES (f.app ((Γ X).obj d)) (g.app ((Γ X).obj d))) :
    IsSES ((Sh.pushNat f).app X) ((Sh.pushNat g).app X) :=
  (h.push F).ses_of_high (h.push G) (h.push H) (hs.mono (fun _ => (Sh.ses_Γpush_iff ..).mp))

end
variable {P : Type*} [Category* P] [Preadditive P]

namespace Obj

variable {X Y Z : TestAb P}

def evalNat (f : X ⟶ Y) : eval X ⟶ eval Y :=
  Functor.whiskerLeft _ ((evaluation _ _).map f)

@[simp] lemma evalNat_app (f : X ⟶ Y) (K) :
    (evalNat f).app K = K.obj.map f := rfl

lemma repr_ses {f : X ⟶ Y} {g : Y ⟶ Z} (h : IsSES f g)
    {K : Obj P} (hr : (reps P).essImage K) :
    IsSES (K.obj.map f) (K.obj.map g) := by
  obtain ⟨A,⟨e⟩⟩ := hr
  let k := (AdditiveFunctor.forget _ _).mapIso e
  exact ((h.map (AdditiveFunctor.forget _ _)).app A).of_iso
    (k.app X) (k.app Y) (k.app Z) (k.hom.naturality f).symm (k.hom.naturality g).symm

end Obj
namespace IsPMat

variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
variable [LinearOrder I] {X : Sh I T (Obj P)} (h : IsPMat r X) {d : T}
include h

variable {U V Z : TestAb P} {f : U ⟶ V} {g : V ⟶ Z}

lemma ses_eval (t : IsSES f g) :
    IsSES ((Sh.pushNat (Obj.evalNat f)).app X) ((Sh.pushNat (Obj.evalNat g)).app X) :=
  h.toIsSheaf.ses_push (h.repr_high.mono (fun _ => Obj.repr_ses t))

lemma ses_chart (t : IsSES f g) (d : T) (c : Chart I) :
    let K := (X.obj d).obj c
    IsSES (K.obj.map f) (K.obj.map g) :=
  ((h.ses_eval t).app d).app c

lemma ses_sections_one (t : IsSES f g) (hz : IsZero (((RΓ X).obj d).homology 1)) :
    let K := (Γ X).obj d
    IsSES (K.obj.map f) (K.obj.map g) :=
  (Sh.ses_Γpush_iff (Obj.evalNat f) (Obj.evalNat g) X d).mpr
    ((h.ses_eval t).ses_Γ_of_one
      (((Sh.cohomPush _ X 1).app d).isZero_iff.mp ((Obj.eval _).map_isZero hz)))

lemma exact_chart (d : T) (c : Chart I) :
    PreservesFiniteLimits ((X.obj d).obj c).obj ∧ PreservesFiniteColimits ((X.obj d).obj c).obj :=
  by
    apply ((Functor.exact_tfae ((X.obj d).obj c).obj).out 1 4).mp
    intro S t
    exact (h.ses_chart t.ses d c).shortExact

variable [HasFiniteBiproducts P]

lemma embed (d : T) :
    ∃ (A : P) (f : (Γ X).obj d ⟶ (reps P).obj A), Mono f := by
  obtain ⟨α,_,b,g,hb,hm⟩ := h.toIsWeak.pullbacks.exists_mono h.repr_high d
  obtain ⟨A,⟨e⟩⟩ := Obj.repr_biproduct hb
  exact ⟨A, biproduct.lift (fun i => (Γ X).map (g i)) ≫ e.inv,inferInstance⟩

lemma splitMono {K : Obj P} (hk : (reps P).essImage K)
    (f : K ⟶ (Γ X).obj d) [Mono f] : IsSplitMono f := by
  obtain ⟨A,g,_⟩ := h.embed d
  obtain ⟨⟨⟨e,he⟩⟩⟩ := Obj.splitMono hk (Functor.obj_mem_essImage _ _) (f ≫ g)
  exact .mk' ⟨g ≫ e, by rwa [← Category.assoc]⟩

end IsPMat

namespace Obj

/-- Presentation as a kernel between representatives. -/
def Copresented (K : Obj P) : Prop :=
  ∃ (U V : Obj P), (reps P).essImage U ∧ (reps P).essImage V ∧
    ∃ (f : K ⟶ U) (g : U ⟶ V), Mono f ∧ ExactPair f g

lemma Copresented.repr [IsIdempotentComplete P]
    {K : Obj P} (h : Copresented K) [K.obj.PreservesEpimorphisms] :
    (reps P).essImage K :=
  let ⟨_,_,hU,hV,_,_,_,e⟩ := h
  repr_kernel hU hV e

variable [HasFiniteBiproducts P]

lemma repr_product {ι : Type*} [Finite ι] {X : ι → Obj P}
    (h : ∀ i, (reps P).essImage (X i)) : (reps P).essImage (∏ᶜ X) :=
  (repr_biproduct h).ofIso (biproduct.isoProduct X)

lemma repr_cochain {ι : Type*} [Finite ι] [Preorder ι] {X : ι ⥤ Obj P} (c : Cell ι)
    (h : ∀ i, (reps P).essImage (X.obj i)) (n) :
    (reps P).essImage ((c.cochain X).X n) :=
  repr_product (fun i : {i // c.deg i = n} => h i.val)

lemma copresented_chart {I : Type*} [Finite I] [LinearOrder I]
    {X : Chart I ⥤ Obj P} {s : Cone X} (hs : IsLimit s)
    (h : ∀ i, (reps P).essImage (X.obj i)) :
    Copresented s.pt := by
  let K := (cech I).cochain X
  let iso : s.pt ≅ K.homology 0 := hs.conePointUniqueUpToIso (Cech.sectionIsLimit X)
  refine ⟨_,_,repr_cochain (cech I) h 0,repr_cochain (cech I) h 1,
    iso.hom ≫ K.lowerι 0,K.d 0 1,inferInstance,?_⟩
  rw [exactPair_epi_comp_iff, ← exactPair_epi_comp_iff (K.homologyπ 0), K.π_lowerι]
  exact .of_isKernel _ (K.cyclesIsKernel _ _ (by simp))

end Obj

namespace IsPMat

variable {I : Type*} [Finite I] {W : Type} [AddCommGroup W] [PartialOrder W]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [IsOrderedAddMonoid W] [IsDirectedOrder W] {r : RayData I W T}
variable [LinearOrder I] {X : Sh I T (Obj P)} (h : IsPMat r X) {d : T}
variable [HasFiniteBiproducts P]
include h

lemma copresented (d : T) : Obj.Copresented ((Γ X).obj d) :=
  let ⟨w,hw⟩ := (r.bump_eventually h.repr_high d).exists
  Obj.copresented_chart (s := r.bumpCone (Γ X) d w) (h.toIsWeak.pullbacks.isLimit_bump d w) hw

variable [IsIdempotentComplete P]

lemma repr_of_one (hz : IsZero (((RΓ X).obj d).homology 1)) :
    (reps P).essImage ((Γ X).obj d) :=
  have : ((Γ X).obj d).obj.PreservesEpimorphisms :=
    ⟨fun f => (h.ses_sections_one (.kernel f) hz).epi⟩
  (h.copresented d).repr

/-- Representability by peeling a finite model at a concentrated twist.
Compare `repr_of_one` for a strengthening. -/
lemma repr (hc : Concentrated X d) : (reps P).essImage ((Γ X).obj d) :=
  (h.matSound.repr_at hc).ofIso ((ΓzeroIso X).app d)

lemma projective (hc : Concentrated X d) : Projective ((Γ X).obj d) :=
  Obj.projective (h.repr hc)

lemma splitEpi {ps : List (Cut T)} (hp : QSlot.Regular X ps)
    (hc : Corners ps d (Concentrated X)) :
    IsSplitEpi ((Γmap (QSlot.π X ps)).app d) := by
  have := (hp.isProjection hc).epi
  exact Obj.splitEpi ((h.qslot hp).repr (hp.concentrated hc)) _

end IsPMat
end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
