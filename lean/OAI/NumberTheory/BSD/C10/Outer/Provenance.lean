module

public import OAI.NumberTheory.BSD.C10.Outer.Laws
public import OAI.NumberTheory.BSD.C10.Outer.Index
public import OAI.NumberTheory.BSD.C10.Outer.Spool
public import OAI.NumberTheory.BSD.C10.Outer.Snapshot
public import OAI.NumberTheory.BSD.C10.Sec.Ranks
public import OAI.NumberTheory.BSD.Cat.Ultra.Square.Monoidal

set_option autoImplicit false

@[expose] public section
noncomputable section

open OAI.NumberTheory.ShaFiniteness Stage Transport
open scoped OAI.NumberTheory.ShaFiniteness.Stage.Transport.External

namespace OAI.NumberTheory.BSD.C10

variable {e : Engine} {Ω : Sample}

/-- A chosen extension for each selection. -/
structure XSystem.Rig (X : XSystem e Ω) where
  aug : X.Sel → XStage .unit Ω
  emb (s : X.Sel) : (X.stage s).Emb (aug s)

variable {X : XSystem e Ω}

/-- Lift and transport to the augmented stage at a larger selection. -/
def XSystem.Rig.advance (R : X.Rig) {s r : X.Sel} (h : s ≤ r)
    {I : Idx} {E : e.P.External} (t : X.Tpl s I E) :
    Formula e ((R.aug r).pow I).cfg (X.total r I E) :=
  (X.lift h t).tr ((R.emb r).pow I).hom

section
variable {M : Stage} [M.Tensor] {P : Carrier e.L M}
  {U : Transport (fun _ : X.Index => e.C) M}

/-- Choices of snapshots and direct sum decompositions. -/
structure Provenance (R : X.Rig) (S : Spool X.forget e.P P U) where
  snap (s : X.Sel) (n : ℕ) : Snapshot e (R.aug s) (X.amp s) (Ω.quad n)
  direct (s : X.Sel) (n : ℕ) (k : Ind) :
    (snap s n).Split k (S.piece (s, n, k))

namespace Provenance
variable {R : X.Rig} {S : Spool X.forget e.P P U} (v : Provenance R S)

/-- Representative of a template. -/
def repr (s : X.Sel) {I : Idx} {E : e.P.External} (t : X.Tpl s I E)
    (i : X.Index) : (S.raw I E i).Cut := by
  classical
  exact if h : s ≤ i.1 then
    (v.snap i.1 i.2.1).render I E i.2.2 (v.direct i.1 i.2.1 i.2.2) (R.advance h t)
  else ⊥

set_option backward.isDefEq.respectTransparency false in
theorem repr_apply {s r : X.Sel} (h : s ≤ r) {I : Idx} {E : e.P.External}
    (t : X.Tpl s I E) (n : ℕ) (k : Ind) :
    v.repr s t (r,n,k) =
      (v.snap r n).render I E k (v.direct r n k) (R.advance h t) := by
  rw [repr, dite_eq_left (show s ≤ (r,n,k).1 from h)]

/-- These are representatives of the realized cuts. -/
def Renders [U.Exact] [U.Monoidal] (O : Outer X P) : Prop :=
  ∀ (s : X.Sel) {I : Idx} {E : e.P.External} (t : X.Tpl s I E),
    (S.linkRaw I E).relCut (v.repr s t) (O.embed s t)

end Provenance
end

namespace Outer

class Existence : Prop where
  exists_overRig {e : Engine} [e.Good] [e.N.CenterBasic] [e.N.SpreadBase]
      {Ω : Sample} {X : XSystem e Ω} (R : X.Rig)
      {M : Stage} [M.Full] [M.Bounded] [M.Tensor] [M.TensorVol] [M.TensorFlat]
      {U : Transport (fun _ : X.Index => e.C) M} [U.Exact] [U.Monoidal] (hu : U.Ultra X.ultra)
      {F : AddFun e.L M} [F.Exact] [F.Vol] [F.Monoidal]
      {sq : Square X.forget (fun _ => .id e.C) F e.P U} (hm : sq.IsMonoidal) :
    ∃ (piece : M.Obj) (S : Spool X.forget e.P (Carrier.of F piece) U)
      (O : Outer X (Carrier.of F piece)),
      (Carrier.of F piece).Good ∧ S.Compatible sq ∧ O.Good ∧
      ∃ v : Provenance R S, v.Renders O

export Existence (exists_overRig)

end Outer
end OAI.NumberTheory.BSD.C10
