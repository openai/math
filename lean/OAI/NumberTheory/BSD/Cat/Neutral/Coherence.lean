module

public import OAI.NumberTheory.BSD.Cat.Neutral.Transport
public import OAI.NumberTheory.BSD.Cat.Neutral.Strong
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
public import OAI.NumberTheory.BSD.C03.Strong.Accompanies
public import OAI.NumberTheory.BSD.Central.Arith.TransportLinear

/-!
# Compatibility for neutral transport

* Diagonal through a transport.
* Linearity.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.ShaFiniteness Stage Obj

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B E : AC}
variable [∀ i, (A i).Tensor] [B.Tensor] [E.Tensor]
variable {P : Transport u A B}

namespace Accompanies

variable {F : Strong E B} {f : ∀ i, Strong E (A i)}
variable (d : P.Accompanies F f)

@[implicit_reducible] def N : P.N.Accompanies F.N (fun i => (f i).N) where
  app X := (d.app (E.nb X)).N (fun i => (f i).N.obj X) (F.N.obj X)
  rel_map g := P.nbLink_fiber_relHom_iff.mp (d.G.rel_map (E.nG.map g))

theorem monoidalN [∀ i, (A i).Ntensor] [B.Ntensor] [E.Ntensor] :
    d.N.IsMonoidal where
  rel_unit := P.nbLink_fiber_relHom_iff.mp d.monoidalG.rel_unit.hom
  rel_tens X Y := P.nbLink_fiber_relHom_iff.mp
    (d.monoidalG.rel_tens (E.nG.obj X) (E.nG.obj Y)).hom

theorem nbLink_app (X : E.N.Obj) :
    P.nbLink (d.N.app X) = d.app (E.nb X) :=
  nbLink_N (X := fun i => (f i).N.obj X) (x := F.N.obj X) (d.app (E.nb X))

theorem nFitsG :
    P.nSqG.Fits d.N d.G (fun i => (f i).nSqG) F.nSqG where
  rel X := by
    have h := P.compat_nbLink_fiber (d.N.app X)
    rw [d.nbLink_app] at h
    rw [(P.nSqG.compat_post d.N X).bottom_unique h]
    exact (d.G.app (E.nG.obj X)).rel_refl

theorem nFitsC :
    P.nSqC.Fits d.N d.C (fun i => (f i).nSqC) F.nSqC where
  rel X := by
    have h := P.compat_nbLink_obj (d.N.app X)
    rw [d.nbLink_app] at h
    rw [(P.nSqC.compat_post d.N X).bottom_unique h]
    exact (d.C.app (E.nC.obj X)).rel_refl

variable {X : E.N.Obj} {Y : ∀ i, (A i).N.Obj} {x : B.N.Obj}
variable {l : ∀ i, (f i).N.Link X (Y i)} {r : F.N.Link X x} {b : P.N.Link Y x}

theorem nCompat_iff :
    d.N.Compat l r b ↔
      d.Compat (fun i => (f i).nbLink (l i)) (F.nbLink r) (P.nbLink b) := by
  change (d.N.app X).relHom b (fun i => (l i).iso.hom) r.iso.hom ↔ _
  rw [← P.nbLink_fiber_relHom_iff, d.nbLink_app]
  exact ⟨fun h => .of_fiber h, fun h => h.fiber⟩

variable (l r b)

theorem nbLink_link :
    P.nbLink (d.N.link l r) = d.link (fun i => (f i).nbLink (l i)) (F.nbLink r) :=
  (d.nCompat_iff.mp (d.N.compat_link l r)).link_eq.symm

theorem nbLink_right :
    F.nbLink (d.N.right l b) = d.right (fun i => (f i).nbLink (l i)) (P.nbLink b) :=
  (d.nCompat_iff.mp (d.N.compat_right l b)).right_eq.symm

end Accompanies

variable {K : Type*} [Semiring K] {k : ∀ i, (A i).KLin K} {k' : B.KLin K}

theorem Linear.NScalars (h : P.Linear k k') :
    P.N.Linear (fun i => (k i).NScalars) k'.NScalars :=
  ⟨fun l r => P.nbLink_fiber_relHom_iff.mp (h.G.rel_scalar (P.nbLink l).fiber r)⟩

variable [∀ i, (A i).Ntensor] [B.Ntensor]

theorem Linear.N (h : P.Linear k k') :
    P.N.Linear (fun i => (k i).N.toScalars) k'.N.toScalars :=
  h.NScalars

theorem pushKLin_N (P : Transport u A B) (k : ∀ i, (A i).KLin K) :
    (P.pushKLin k).N = P.N.pushKLin (fun i => (k i).N) :=
  (P.N.pushKLin_eq _ _ (P.linear_pushKLin k).N).symm

end OAI.NumberTheory.BSD.AC.Transport
