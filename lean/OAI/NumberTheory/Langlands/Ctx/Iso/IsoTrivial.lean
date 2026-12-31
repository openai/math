module

public import OAI.NumberTheory.Langlands.Ctx.Coherence

/-!
# Position isomorphisms that do not move anything

When shapes match definitionally but labels only propositionally (e.g. relabelling
a pair vs pairing relabelled children), we often still have *evaluations* matching
definitionally. Rather than transport across equality of contexts, use a position
isomorphism with trivial underlying permutation. Its coherence iso is the identity.
Use `eq_of_heq` to discharge the heterogenous equality.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Ctx

variable {α β : Type*} {G : SG} {C : Ac} [Tensor C]
variable {s : Shape} {x y : s.pos → α}

def Iso.same (h : ∀ i, y i = x i) : Iso ⟨s, x⟩ ⟨s, y⟩ :=
  ⟨Equiv.refl _, h⟩

namespace Iso

theorem gcoh_trivial (e : Iso ⟨s, x⟩ ⟨s, y⟩) (h : ∀ i, e i = i) (L : α → G) :
    HEq (e.gcoh L) (GA.id (geval ⟨s, x⟩ L)) := by
  have hl : y = x := funext fun i => (congrArg y (h i)).symm.trans (e.lab i)
  subst y
  have he : e = refl _ := Iso.ext h
  rw [he, gcoh_refl]

theorem coh_trivial (e : Iso ⟨s, x⟩ ⟨s, y⟩) (h : ∀ i, e i = i) (L : α → C) :
    HEq (e.coh L) (IsoA.refl (eval ⟨s, x⟩ L)) :=
  gcoh_trivial (G := C.core) e h L

def relabelPair (X Y : Ctx α) (f : α → β) :
    Iso ((X.relabel f).pair (Y.relabel f)) ((X.pair Y).relabel f) :=
  same (by rintro (_ | _) <;> rfl)

theorem coh_relabelPair (X Y : Ctx α) (f : α → β) (L : β → C) :
    (relabelPair X Y f).coh L = IsoA.refl _ :=
  eq_of_heq (coh_trivial _ (fun _ => rfl) L)

end Iso
end OAI.NumberTheory.Langlands.Ctx
