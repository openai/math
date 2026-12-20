module

public import OAI.NumberTheory.BSD.Central.Arith.KLin
public import OAI.NumberTheory.BSD.C03.Strong.Monoidal
import OAI.NumberTheory.BSD.C03.Faithful

/-! # Linearity of maps of arithmetic categories -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Stage.AddFun

theorem linear_of_unit_link {K : Type*} [Semiring K] {C D : Stage} [C.Tensor] [D.Tensor]
    (F : AddFun C D) [F.Monoidal] (k : C.KLin K) (k' : D.KLin K) {x : D.Obj}
    (l : F.Link C.unit x)
    (h : ∀ r, l.relHom l (k.map C.unit r) (k'.map x r)) :
    F.Linear k.toScalars k'.toScalars := by
  apply F.linear_of_unit
  intro r
  ext a
  apply l.iso.injective
  exact ((h r).apply a).trans (k'.comm_apply l.iso.hom r a).symm

end OAI.NumberTheory.ShaFiniteness.Stage.AddFun

namespace OAI.NumberTheory.BSD.AC.Map

open ShaFiniteness Stage

variable {A A' A'' : AC} [A.Tensor] [A'.Tensor] [A''.Tensor]
    {K : Type*} [Semiring K]

structure Linear (F : Map A A') (k : A.KLin K) (k' : A'.KLin K) : Prop where
  C : F.C.Linear k.C.toScalars k'.C.toScalars
  G : F.G.Linear k.G.toScalars k'.G.toScalars

variable {F : Map A A'} {k : A.KLin K} {k' : A'.KLin K} {k'' : A''.KLin K}

namespace Linear

theorem id : (Map.id A).Linear k k := ⟨.id, .id⟩

theorem comp {F' : Map A' A''} (h' : F'.Linear k' k'') (h : F.Linear k k') :
    (F'.comp F).Linear k k'' :=
  ⟨h'.C.comp h.C, h'.G.comp h.G⟩

theorem restrict {K' : Type*} [Semiring K'] (h : F.Linear k k') (φ : K' →+* K) :
    F.Linear (k.restrict φ) (k'.restrict φ) :=
  ⟨h.C.restrict φ, h.G.restrict φ⟩

variable {B D : A.Bundle} {B' D' : A'.Bundle}

theorem rel_scalar (h : F.Linear k k') (l : F.Link B B') (r : K) :
    l.relHom l (k.map B r) (k'.map B' r) :=
  h.C.rel_scalar l.obj r

theorem map_scalar (h : F.Linear k k') (l : F.Link B B') (r : K) :
    l.map l (k.map B r) = k'.map B' r := (h.rel_scalar l r).eq

theorem rel_act (h : F.Linear k k') {l : F.Link B B'} {m : F.Link D D'} (r : K)
    {f f'} (hf : l.relHom m f f') :
    l.relHom m (k.act r f) (k'.act r f') :=
  (h.rel_scalar m r).obj.comp hf.obj

theorem map_act (h : F.Linear k k') (l : F.Link B B') (m : F.Link D D') (r : K)
    (f : B ⟶ᵦ D) :
    l.map m (k.act r f) = k'.act r (l.map m f) :=
  (h.rel_act r (l.rel_map m f)).eq

variable [F.Monoidal]

theorem of_unit (l : F.Link A.unit B')
    (h : ∀ r, l.relHom l (k.map A.unit r) (k'.map B' r)) :
    F.Linear k k' :=
  ⟨F.C.linear_of_unit_link k.C k'.C l.obj fun r => (h r).obj,
   F.G.linear_of_unit_link k.G k'.G l.fiber fun r => (h r).fiber⟩

theorem of_C (h : F.C.Linear k.C.toScalars k'.C.toScalars) : F.Linear k k' :=
  of_unit (F.root A.unit) fun r => h.rel_scalar (F.root A.unit).obj r

theorem of_G (h : F.G.Linear k.G.toScalars k'.G.toScalars) : F.Linear k k' := by
  apply of_unit (F.root A.unit)
  intro r
  have e : (F.root A.unit).map (F.root A.unit) (k.map A.unit r) =
      k'.map (F.bundle A.unit) r :=
    Bundle.Hom.ext_fiber (h.rel_scalar (F.root A.unit).fiber r)
  rw [← e]
  exact (F.root A.unit).rel_map _ _

end Linear

variable (F) [F.Monoidal] (k k')

def pushKLin : A'.KLin K :=
  KLin.ofC (F.C.pushKLin k.C)

theorem linear_pushKLin : F.Linear k (F.pushKLin k) :=
  .of_C (F.C.linear_pushKLin k.C)

theorem pushKLin_eq (h : F.Linear k k') : F.pushKLin k = k' :=
  KLin.ext (F.C.pushKLin_eq k.C k'.C h.C)

end OAI.NumberTheory.BSD.AC.Map
