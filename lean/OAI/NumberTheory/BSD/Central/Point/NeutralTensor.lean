module

public import OAI.NumberTheory.BSD.Central.Point.Neutral
public import OAI.NumberTheory.BSD.Central.Point.KLin
public import OAI.NumberTheory.BSD.Cat.Neutral.Linear
import OAI.NumberTheory.BSD.Central.Point.TensorMaps

/-!
# Monoidal specialization of neutral objects

Use `letI := P.nMonoidal`, not a global instance due to a potential
diamond with `A.nG` at the generic point (the unit isomorphism, unlike
the binary comparison, is not *definitionally* the identity then).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.AC.Point

open ShaFiniteness Stage Obj

variable {A : AC} [A.Tensor] (P : A.Point)
variable {K : Type*} [Semiring K] (k : A.KLin K)

theorem genPoint_unitIso (A : AC) [A.Tensor] :
    A.genPoint.unitIso = .refl _ :=
  A.genPoint.rel_unitIso.unique (A.genPoint.link A.unit).rel_refl

theorem n_linear' :
    P.n.Linear k.NScalars (P.pushKLin k).toScalars := by
  intro X r
  exact (P.n_map_ofNbMap (k.map (A.nb X) r)).trans (P.map_scalar k (A.nb X) r)

variable [A.Ntensor]

theorem n_linear :
    P.n.Linear k.N.toScalars (P.pushKLin k).toScalars :=
  P.n_linear' k

omit [A.Ntensor] in
private theorem nb_hom {X Y : A.N.Obj} (e : X ≅ₒ Y) :
    P.n.map e.hom = P.map (A.nbIso e).hom := rfl

@[implicit_reducible] def nMonoidal : P.n.Monoidal where
  tens X Y := P.tensIso (A.nb X) (A.nb Y)
  unit := P.unitIso
  naturality f g := by
    rw [P.n_map, A.nbMap_tens]
    exact P.tensIso_nat (A.nbMap f) (A.nbMap g)
  assoc X Y Z := by
    rw [nb_hom, A.nbIso_assoc]
    exact (P.tensIso_assoc (A.nb X) (A.nb Y) (A.nb Z)).w
  braid X Y := by
    rw [nb_hom, A.nbIso_braid]
    exact (P.tensIso_braid (A.nb X) (A.nb Y)).w
  unitLeft X := by
    rw [nb_hom, A.nbIso_unitLeft]
    exact P.tensIso_unitLeft (A.nb X)
  unitRight X := by
    rw [nb_hom, A.nbIso_unitRight]
    exact P.tensIso_unitRight (A.nb X)

private theorem monoidal_ext {C D : Stage} [C.Tensor] [D.Tensor]
    {F : AddFun C D} (m n : F.Monoidal) (h : m.tens = n.tens) (h' : m.unit = n.unit) :
    m = n := by
  cases m; cases n
  congr

theorem genPoint_nMonoidal (A : AC) [A.Tensor] [A.Ntensor] :
    A.genPoint.nMonoidal = (inferInstance : A.nG.Monoidal) :=
  monoidal_ext _ _ rfl (genPoint_unitIso A)

attribute [local instance] nMonoidal

theorem nIso_monoidal : P.nIso.IsMonoidal where
  tens X Y := by
    constructor
    rw [AddFun.comp_tensIso_hom, A.nC_tensIso, Iso.refl_hom, P.F.map_id]
    exact congrArg Iso.hom (P.tensIso_link (A.nb X) (A.nb Y)).symm
  unit := by
    constructor
    rw [AddFun.comp_unitIso_hom, A.nC_unitIso, Iso.refl_hom, P.F.map_id]
    have h := P.rel_unitIso.hom.comm
    rw [Iso.refl_hom, P.F.map_id] at h
    exact h

end OAI.NumberTheory.BSD.AC.Point
