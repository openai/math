module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch.Snap
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.ArchBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.VPBatch
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.Batch.BatchCompat

/-!
Batch compatibility of gauged realization, exact and at precision.

We compare batch adjunctions by comparisons of functors (for
repetition and total) carrying the universal batch input and output
arrows to their counterparts. Thus compatibility for the derived
operations (desc, lift, sum etc.) is already provided by the
BatchAdj API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
open CategoryTheory Log

variable {C : Type*} [Category C] [Preadditive C] [CostCat C] {W : C} {I : Type}
variable (A : Arch W I) (β : I → Type)

/-- Repeated family. -/
abbrev index : Arch W (Σ i, β i) :=
  A.pull Sigma.fst

theorem passBatch : A.Pass Sigma.fst (A.index β) :=
  pass_pull A _

variable [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

abbrev Fits := A.budget.Batch β

variable {A β} (h : A.Fits β)

namespace Fits

include h

/-- Batch structure at precision. -/
theorem batch : Batch β A.ctrl (A.index β).ctrl :=
  A.batch β h

/-- Exact batch. -/
theorem exactBatch : Batch β A.exact.ctrl (A.index β).exact.ctrl :=
  A.exact.batch β h

abbrev v : (A.index β).Virtual ⥤ A.Virtual := VP.total h
abbrev e : (A.index β).exact.Cat ⥤ A.exact.Cat := h.exactBatch.total
abbrev p : (A.index β).Cat ⥤ A.Cat := h.batch.total

abbrev vAdj : BatchAdj (A.passBatch β).v h.v := VP.adj h
abbrev eAdj : BatchAdj (A.passBatch β).e h.e := h.exactBatch.adj
abbrev pAdj : BatchAdj (A.passBatch β).p h.p := h.batch.adj

def toPrecHom : h.eAdj.Hom h.pAdj A.toPrec (A.index β).toPrec :=
  h.exactBatch.reindexHom h.batch A.fromExact (A.index β).fromExact

end Fits

variable {X Y : (A.index β).Virtual} {P Q : (A.index β).exact.Cat}

namespace Fits

def forgetIso (P : (A.index β).exact.Cat) :
    h.v.obj ((A.index β).forget.obj P) ≅ A.forget.obj (h.e.obj P) :=
  (A.concrete (VP.IsConcrete.total h ((A.index β).concrete_forget P))).iso

lemma forgetIso_hom_raw (P : (A.index β).exact.Cat) (i : I) :
    (h.forgetIso P).hom.raw i = 𝟙 ((A.forget.obj (h.e.obj P)).raw i) := rfl

lemma forgetIso_naturality (f : P ⟶ Q) :
    h.v.map ((A.index β).forget.map f) ≫ (h.forgetIso Q).hom =
      (h.forgetIso P).hom ≫ A.forget.map (h.e.map f) := by
  apply VP.Hom.ext
  intro i
  rw [VP.Hom.raw_comp, VP.Hom.raw_comp, forgetIso_hom_raw, forgetIso_hom_raw]
  erw [Category.comp_id, Category.id_comp]
  rfl

lemma forgetIso_incl (P : (A.index β).exact.Cat) :
    h.vAdj.incl ((A.index β).forget.obj P) ≫
        (A.passBatch β).v.map (h.forgetIso P).hom =
      (A.index β).forget.map (h.eAdj.incl P) := by
  apply VP.Hom.ext
  intro i
  rw [VP.Hom.raw_comp]
  change _ ≫ (h.forgetIso P).hom.raw i.1 = _
  rw [forgetIso_hom_raw]
  erw [Category.comp_id]
  rfl

lemma forgetIso_proj (P : (A.index β).exact.Cat) :
    h.vAdj.proj ((A.index β).forget.obj P) =
      (A.passBatch β).v.map (h.forgetIso P).hom ≫
        (A.index β).forget.map (h.eAdj.proj P) := by
  apply VP.Hom.ext
  intro i
  rw [VP.Hom.raw_comp]
  change _ = (h.forgetIso P).hom.raw i.1 ≫ _
  rw [forgetIso_hom_raw]
  erw [Category.id_comp]
  rfl

end Fits

namespace Snap

variable (x : (A.index β).Snap X P) (y : (A.index β).Snap Y Q)

/-- Total gauge. -/
def total : A.Snap (h.v.obj X) (h.e.obj P) :=
  ⟨h.v.mapIso x.iso ≪≫ h.forgetIso P⟩

lemma total_hom :
    (x.total h).iso.hom = h.v.map x.iso.hom ≫ (h.forgetIso P).hom := rfl

lemma total_send (f : X ⟶ Y) :
    h.e.map (x.send y f) = (x.total h).send (y.total h) (h.v.map f) := by
  symm
  rw [send_eq, total_hom, total_hom, Category.assoc, ← h.forgetIso_naturality,
    ← Functor.map_comp_assoc, sq_send, Functor.map_comp, Category.assoc]

lemma total_rep (f : X ⟶ Y) :
    h.p.map (x.rep y f) = (x.total h).rep (y.total h) (h.v.map f) := by
  rw [rep, rep, ← total_send]
  exact (h.exactBatch.reindex_total h.batch A.fromExact (A.index β).fromExact _).symm

lemma send_incl :
    x.send ((x.total h).pull (A.passBatch β)) (h.vAdj.incl X) = h.eAdj.incl P := by
  rw [send_eq, pull_hom, total_hom, Functor.map_comp,
    ← h.forgetIso_incl]
  exact h.vAdj.incl_nat_assoc _ _

lemma send_proj :
    ((x.total h).pull (A.passBatch β)).send x (h.vAdj.proj X) = h.eAdj.proj P := by
  rw [send_eq, pull_hom, total_hom, Functor.map_comp]
  erw [Category.assoc, ← h.forgetIso_proj, h.vAdj.proj_nat]

lemma rep_incl :
    x.rep ((x.total h).pull (A.passBatch β)) (h.vAdj.incl X) =
      h.pAdj.incl ((A.index β).toPrec.obj P) := by
  rw [rep, send_incl]
  exact h.exactBatch.reindex_incl h.batch (A.index β).fromExact _

lemma rep_proj :
    ((x.total h).pull (A.passBatch β)).rep x (h.vAdj.proj X) =
      h.pAdj.proj ((A.index β).toPrec.obj P) := by
  rw [rep, send_proj]
  exact h.exactBatch.reindex_proj h.batch (A.index β).fromExact _

end Snap

namespace Fits

def totalIso (X : (A.index β).Virtual) :
    A.realize.obj (h.v.obj X) ≅ h.e.obj ((A.index β).realize.obj X) :=
  (A.snap _).cmp (((A.index β).snap X).total h)

lemma totalIso_nat (f : X ⟶ Y) :
    A.realize.map (h.v.map f) ≫ (h.totalIso Y).hom =
      (h.totalIso X).hom ≫ h.e.map ((A.index β).realize.map f) := by
  rw [← Snap.snap_send, ← Snap.snap_send, Snap.total_send]
  exact Snap.cmp_naturality ..

lemma square (X : (A.index β).Virtual) :
    (A.passBatch β).realizeIso.inv.app (h.v.obj X) ≫
        (A.passBatch β).e.map (h.totalIso X).hom =
      ((A.index β).snap _).send ((((A.index β).snap X).total h).pull (A.passBatch β)) (𝟙 _) := by
  rw [Pass.realizeIso_inv, totalIso, Snap.cmp_hom, Snap.pull_send]
  erw [← Snap.send_comp, (A.passBatch β).v.map_id, Category.id_comp]

def realizeHom :
    h.vAdj.Hom h.eAdj A.realize (A.index β).realize where
  pull X := (A.passBatch β).realizeIso.symm.app X
  total := h.totalIso
  pull_nat f := (A.passBatch β).realizeIso.inv.naturality f
  total_nat f := h.totalIso_nat f
  incl X := by
    erw [h.square X,
      ← Snap.snap_send, ← Snap.send_comp, Category.comp_id, Snap.send_incl]
  proj X := by
    erw [← Category.assoc, h.square X,
      ← Snap.send_proj h ((A.index β).snap X), ← Snap.send_comp, Category.id_comp, Snap.snap_send]

/-- Build preserves the batch adjunctions. -/
def buildHom : h.vAdj.Hom h.pAdj A.build (A.index β).build :=
  h.realizeHom.trans h.toPrecHom

theorem buildHom_pull (X : A.Virtual) :
    h.buildHom.pull X = (A.passBatch β).buildIso.symm.app X := by
  change (A.index β).toPrec.mapIso _ ≪≫ Iso.refl _ = _
  rw [Iso.trans_refl]
  rfl

theorem buildHom_total (X : (A.index β).Virtual) :
    h.buildHom.total X =
      (A.snap _).cmpP (((A.index β).snap X).total h) := by
  change A.toPrec.mapIso _ ≪≫ Iso.refl _ = _
  rw [Iso.trans_refl]
  rfl

end Fits

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Arch
