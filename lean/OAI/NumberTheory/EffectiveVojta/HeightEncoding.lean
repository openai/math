module

public import OAI.NumberTheory.EffectiveVojta.ProjectiveHeights
public import OAI.NumberTheory.EffectiveVojta.HeightGraphEquations
import OAI.NumberTheory.EffectiveVojta.UniqueLift

/-!
# Encoding heights from graph equations and local sections

Each of the two line bundles is presented by a pair of generating
systems. For each system, `Via.Valid` uses a cover of the preimage of
the source patch, graph equations for the lift, and tuples presenting
the projective map. `ViaHeight` combines the data for a pair. Conversion
to the height code is primitive recursive.

These presentations exist for each source patch. For the identity
modification one may give the tuples directly on that patch.
`Routes.Valid.realizes` also allows local recipes for the lift.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.EffectiveVojta

variable {X Y : Scheme.{0}} {K : Type} [Field K] {π : X ⟶ Sp K}
variable {f : Y ⟶ X} {a : Patch π} {α : K} {G : Generator Y}

theorem Routes.Valid.realizes {ρ : Y ⟶ Sp K} {R}
    (h : Routes.Valid f a α (fun b : Patch ρ => LocalLaws b α G.map (Equiv.refl _)) R)
    (hf : f ≫ π = ρ) :
    G.Realizes f a α (Routes.compile a.n R) := by
  intro F _ _ y hπ hx
  have hv := h.rep hf y hx
  rw [hπ, Sp.toRingHom_pt] at hv
  refine ⟨hv.1, fun v h => ?_⟩
  obtain ⟨u, hu, rfl⟩ := hv.2 h
  exact (G.defines y u).mp hu

theorem Via.Valid.realizes {v}
    (h : Via.Valid (f ≫ π) f a α G.map (Equiv.refl _) v)
    (hi : IsIso (f ∣_ a.U)) :
    G.Realizes f a α (Via.compile a.n v) :=
  (h.routes fun y _ hy he => (existsUnique_lift hi (f.pt y) hy).unique rfl he.symm).realizes rfl

abbrev ViaHeight := Via × Via

namespace ViaHeight

variable {L : Y.Modules}

def Valid (P : Presentation L) (f : Y ⟶ X) (a : Patch π) (α : K) (v : ViaHeight) : Prop :=
  Via.Valid (f ≫ π) f a α P.pos.map (Equiv.refl _) v.1 ∧
  Via.Valid (f ≫ π) f a α P.neg.map (Equiv.refl _) v.2

def compile (n : ℕ) (v : ViaHeight) : HeightCode :=
  (Via.compile n v.1, Via.compile n v.2)

-- Large product
set_option synthInstance.maxSize 512 in
open Primrec in
theorem primrec_compile : Primrec₂ compile :=
  .mk (pair (Via.primrec_compile.comp fst (fst.comp snd))
    (Via.primrec_compile.comp fst (snd.comp snd)))

theorem Valid.realizes {P : Presentation L} {v}
    (h : Valid P f a α v) (hi : IsIso (f ∣_ a.U)) :
    P.Realizes f a α (compile a.n v) :=
  ⟨h.1.realizes hi, h.2.realizes hi⟩

theorem exists_valid [NumberField K] (P : Presentation L) (f : Y ⟶ X) (a : Patch π)
    [IsSeparated π] [LocallyOfFiniteType (f ≫ π)] [QuasiCompact (f ≫ π)]
    {q : Coeff} (hα : q.Represents α) :
    ∃ v, Valid P f a α v := by
  obtain ⟨v, hv⟩ := Via.exists_valid _ f a rfl hα P.pos.map (Equiv.refl _)
  obtain ⟨w, hw⟩ := Via.exists_valid _ f a rfl hα P.neg.map (Equiv.refl _)
  exact ⟨(v, w), hv, hw⟩

end ViaHeight

end OAI.NumberTheory.EffectiveVojta
