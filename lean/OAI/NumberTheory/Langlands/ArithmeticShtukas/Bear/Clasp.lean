module

import OAI.NumberTheory.Langlands.ULPlan.Eventually

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.ULPlan.Sub
import OAI.NumberTheory.Langlands.AFExact

/-! Subobject tracing via a clasp. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear

open LatticeModifications
open scoped Ac

variable {I : Type} {U : UFrame I} {H : I → Heart} [Serre.Available.{0}]
  {G : Ac.{0}} [Abel G] {E : AF G (Heart.step U H).C}
  {X Y : G} {X' Y' : ∀ i, (H i).C}

def Tint (x : Heart.Clasp E X X') (p : Sb X) (p' : ∀ i, Sb (X' i)) :=
  x.iso.hom.push (E.sub p) = (Heart.plan U H).sub x.obj p'

variable {x : Heart.Clasp E X X'} {y : Heart.Clasp E Y Y'}

theorem tint_range (exactE : E.Exact)
    {f : Mor X Y} {f' : ∀ i, Mor (X' i) (Y' i)} (r : x.Rel y f f') :
    Tint y f.range (fun i => (f' i).range) := by
  unfold Tint
  rw [exactE.sub_range, ← Mor.range_seq,(x.rel_iff ..).mp r]
  rw [x.iso.hom_isIso.epic.range_seq]
  exact ((Heart.plan U H).sub_range x.obj y.obj f').symm

theorem Tint.quotient (exactE : E.Exact)
    {p : Sb X} {p' : ∀ i, Sb (X' i)} (t : Tint x p p') :
    ∃ c : Heart.Clasp E p.quot (fun i => (p' i).quot),
      x.Rel c p.proj (fun i => (p' i).proj) := by
  let P := Heart.plan U H
  have ok := P.ok_epic (fun i => (p' i).proj) (fun i => (p' i).proj_epic) x.ok
  let g := P.map x.obj (P.obj _ ok) (fun i => (p' i).proj)
  have ge : g.Epic := P.map_epic _ _ (.of_forall fun i => (p' i).proj_epic)
  have ker : g.ker = P.sub x.obj p' :=
    (P.sub_ker _ _ _).symm.trans (P.sub_congr _ (fun i => (p' i).ker_proj))
  have eq : (E.map p.proj).ker = (x.iso.hom ≫ₐ g).ker := by
    rw [← exactE.sub_ker,p.ker_proj,Mor.ker_seq,ker]
    erw [← t]
    exact (x.iso.hom_isIso.monic.pull_push _).symm
  have e := (exactE p.short).epic
  have e' := x.iso.hom_isIso.epic.seq ge
  exact ⟨⟨ok,e.iso e' eq⟩,(x.rel_iff ..).mpr (e.iso_hom e' eq)⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear
