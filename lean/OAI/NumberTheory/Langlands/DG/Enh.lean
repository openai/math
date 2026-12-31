module

public import OAI.NumberTheory.Langlands.DG.Bar

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

universe u v
open CategoryTheory

/-- Enhanced functors. -/
abbrev DGCat.enh (C : DGCat.{0}) (D : DGCat.{u}) : DGCat.{u} := C.bar ⤇ D

-- Expand to the same diagram category used by restriction and evaluation.
-- Comparing functor laws can then avoid unfolding projections of iterated diagrams.
scoped notation:25 C:26 " ⇉ " D:25 => Shape.diag (DGCat.bar C) D

abbrev Enh (C : DGCat.{0}) (D : DGCat.{u}) := (C ⇉ D).Obj

variable {K L : Shape} {A C : DGCat.{0}} {D : DGCat.{u}} {E : DGCat.{v}}

namespace DGCat.Obj

/-- Precompose with a diagram. -/
@[instance_reducible]
def pre (f : Diag K C) (D : DGCat) : Strict (C ⇉ D) (K ⤇ D) :=
  f.barMap.pull D

/-- Compose an enhanced functor after a diagram (e.g., after another enhanced functor). -/
@[instance_reducible]
def comp (G : Enh C D) (f : Diag K C) : Diag K D :=
  (f.pre D).obj G

theorem comp_ob (G : Enh C D) (f : Diag K C) (i) :
    (G.comp f).ob i = G.ob (f.ob i) := rfl

theorem comp_on (G : Enh C D) (f : Diag K C) {i j} (a : K.edge i j) :
    (G.comp f).on a = G.on (f.barMap.map a) :=
  f.barMap.pull_on G a

theorem comp_barMap (G : Enh A C) (f : Diag K A) :
    (G.comp f).barMap = G.barMap.comp f.barMap :=
  f.barMap.pull_barMap G

theorem eta_comp (f : Diag K C) : C.eta.comp f = f := f.pull_eta

theorem eta_pre (C : DGCat.{0}) (D : DGCat) :
    C.eta.pre D = .id _ := by
  rw [pre,DGCat.eta_barMap_id,Shape.Hom.id_pull]

theorem comp_eta (G : Enh C D) : G.comp C.eta = G := by rw [comp,eta_pre,Strict.id_obj]

theorem pull_pre (r : L.Hom K) (f : Diag K C) (D : DGCat) :
    ((r.pull C).obj f).pre D = (r.pull D).comp (f.pre D) := by
  rw [pre,pre,Shape.Hom.pull_barMap,Shape.Hom.comp_pull]

theorem comp_pre (G : Enh A C) (f : Diag K A) (D : DGCat) :
    (G.comp f).pre D = (f.pre D).comp (G.pre D) :=
  pull_pre f.barMap G D

theorem pull_comp (r : L.Hom K) (G : Enh C D) (f : Diag K C) :
    (r.pull D).obj (G.comp f) = G.comp ((r.pull C).obj f) := by
  rw [comp,comp,pull_pre,Strict.comp_obj]

theorem comp_assoc (H : Enh C D) (G : Enh A C) (f : Diag K A) :
    (H.comp G).comp f = H.comp (G.comp f) :=
  pull_comp f.barMap H G

end DGCat.Obj

namespace Strict

/-- Regard a strict functor as enhanced. -/
@[instance_reducible]
def enh (F : Strict C D) : Enh C D :=
  (F.post C.bar).obj C.eta

theorem enh_ob (F : Strict C D) : F.enh.ob = F.obj := rfl

theorem enh_on (F : Strict C D) {X Y} (a : C.bar.edge X Y) :
    F.enh.on a = F.map (C.eta.on a) :=
  F.post_on C.eta a

@[instance_reducible]
def bar (F : Strict A C) : A.bar.Hom C.bar :=
  F.enh.barMap

theorem id_enh (C : DGCat.{0}) : (id C).enh = C.eta := by rw [enh,id_post,id_obj]

theorem id_bar (C : DGCat.{0}) : (id C).bar = .id C.bar := by
  rw [bar,id_enh,DGCat.eta_barMap_id]

theorem post_comp (G : Strict D E) (F : Enh C D) (f : Diag K C) :
    (G.post K).obj (F.comp f) = ((G.post C.bar).obj F).comp f :=
  congrArg (fun x => Strict.obj x F) (G.post_pull f.barMap)

theorem enh_comp (F : Strict C D) (f : Diag K C) :
    F.enh.comp f = (F.post K).obj f := by
  rw [enh, ← post_comp,DGCat.Obj.eta_comp]

theorem comp_enh (G : Strict C D) (F : Strict A C) :
    (G.comp F).enh = G.enh.comp F.enh := by
  rw [enh_comp, enh, comp_post, comp_obj]
  rfl

theorem comp_bar {B : DGCat.{0}} (G : Strict C B) (F : Strict A C) :
    (G.comp F).bar = G.bar.comp F.bar := by
  rw [bar,comp_enh,DGCat.Obj.comp_barMap]
  rfl

end Strict
end OAI.NumberTheory.Langlands.DG
