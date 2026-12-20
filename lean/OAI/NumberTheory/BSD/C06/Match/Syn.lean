module

public import OAI.NumberTheory.BSD.Cat.Ultra.Accompanies
import OAI.NumberTheory.BSD.Cat.Ultra.Compose
import OAI.NumberTheory.BSD.Cat.AddEquivalence

@[expose] public section

namespace OAI.NumberTheory.BSD.C06.Match

open ShaFiniteness Stage Filter

variable {ι : Type*} {C : ι → Stage} {S D E : Stage}
  [∀ i, (C i).Tensor] [S.Tensor] [D.Tensor] [E.Tensor]

variable (u : Ultrafilter ι) (f : ∀ i, AddFun S (C i)) [∀ i, (f i).Monoidal]
  (g : AddFun S D) [g.Monoidal]

/-- Monoidal diagonal transport, admitting families of bounded volume.
No lifting (of cuts or objects) required. -/
structure Syn where
  P : Transport C D
  [exactP : P.Exact]
  [tensorP : P.Monoidal]
  limit : P.Limit u
  adm {X} : (∃ r, ∀ᶠ i in (u : Filter ι), (X i).vol ≤ r) → P.adm X
  diag : P.Accompanies g f
  mono : diag.IsMonoidal

namespace Syn
attribute [instance] exactP tensorP

variable {u f g}

noncomputable def move (h : Syn u f g)
    {f' : ∀ i, AddFun S (C i)} [∀ i, (f' i).Monoidal] {g' : AddFun S D} [g'.Monoidal]
    {a : ∀ i, (f i).NatIso (f' i)} {b : g.NatIso g'}
    (ha : ∀ i, (a i).IsMonoidal) (hb : b.IsMonoidal) :
    Syn u f' g' where
  P := h.P
  limit := h.limit
  adm := h.adm
  diag := h.diag.move a b
  mono := h.mono.move ha hb

private noncomputable def post (h : Syn u f g) (j : AddFun D E)
    [j.Monoidal] [j.Exact] [j.Vol] : Syn u f (j.comp g) where
  P := h.P.post j
  limit := h.limit.post j
  adm := h.adm
  diag := h.diag.post j
  mono := h.mono.post j

/-- Pull the diagonal back through an equivalence. -/
theorem desc (j : AddFun D E) [j.Monoidal] [j.Vol]
    [j.Full] [j.Faithful] [j.EssSurj] (h : Syn u f (j.comp g)) :
    Nonempty (Syn u f g) := by
  let e : g.NatIso (j.inverse.comp (j.comp g)) :=
    { app := fun X => j.unitInv.app (g.obj X)
      naturality := fun f => j.unitInv.naturality (g.map f) }
  have he : e.IsMonoidal := by
    have k := j.unitInv_monoidal.pre g (fun _ _ f => j.unitInv.sq f)
    rw [AddFun.compMonoidal_assoc, AddFun.id_compMonoidal] at k
    exact k
  exact ⟨(h.post j.inverse).move (a := fun i => .refl (f i)) (b := e.symm)
    (fun i => AddFun.TCompatible.refl (f i)) he.symm⟩

end Syn
end OAI.NumberTheory.BSD.C06.Match
