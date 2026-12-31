module

public import OAI.GroupTheory.Langlands.GC.Visit.ArithCore
public import OAI.NumberTheory.Langlands.Duality.GlobalEuler.GlobalAPI
import OAI.NumberTheory.Langlands.NormModulus

/-!
# Global Euler discrepancy
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

open NumberTheory.Langlands

open Topology Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    {E : Type} [Field E] [NumberField E]
    {p : ℕ} {S : Finset (Place K)} {f : Layer K L}
open Transport

namespace Visit

private theorem acts (f : Layer K L) (S : Finset (Place K)) :
    ∃ σ : f.Δ → Additive (sun (above f.r S)) → Additive (sun (above f.r S)),
      ∀ g x, ((σ g x).toMul.val : L) = g x.toMul.val := by
  let T : Set (Place L) := above f.r S
  have ex (g : f.Δ) (x : Additive (sUnits T)) :
      ∃ y : Additive (sUnits T), (y.toMul.val : L) = g x.toMul.val := by
    let j := g.toRingEquiv.toRingHom
    have e : j.comp f.r.base = f.r.base := letI := f.base.toAlgebra; DFunLike.ext _ _ (g.commutes)
    have t : ((fun w : Place L ↦ w.restrict j) ⁻¹' T) = T := Set.ext fun w ↦ by
      change w.restrict j ∈ above f.r S ↔ w ∈ above f.r S
      rw [mem,mem,← Place.restrict_comp,e]
    have hx := (map_mem_sUnits j _).mpr x.toMul.prop
    rw [t] at hx
    exact ⟨.ofMul ⟨_,hx⟩,rfl⟩
  choose σ hs using ex
  exact ⟨σ,hs⟩

variable [Fact p.Prime] {a : Stage p f S}

omit [NumberField L] in
private theorem tail_sum (a : Stage p f S) (V : FRep (ZMod p) f.Δ) :
    ∑ v, (V.comp (a.c.q.comp ((GS.locs S).r v).toMonoidHom)).h0 =
    ∑ v ∈ S, ((V.comp f.q).comp v.loc.galMap.toMonoidHom).h0 := by
  refine Eq.trans ?_ (Finset.sum_attach S _)
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [FRep.comp_comp]
  exact congrArg (fun j ↦ (V.comp j).h0) (DFunLike.ext _ _ (fun x ↦ a.q _))

theorem euler [CFT.LocalFormation] [CFT.BrauerInjection]
    [Duality.ProjectiveDevissage] [Duality.GlobalEuler]
    (w : Visit a f.r ⊥) (b : a.F.T.Core a.c) :
    a.F.T.Euler a.c 0 := by
  obtain ⟨l⟩ := w.line IsPGroup.of_bot
  have := a.F.dual.discrete
  have := a.F.dual.finite_tor
  have : Finite (w.M.H 1) := Nat.finite_of_card_ne_zero (by rw [w.count l]; exact NeZero.ne _)
  have := a.F.nonempty.to_subtype
  refine b.compact_euler w.o a.s _ _ a.F.dual (fun V pr ↦ ?_) (fun V pr ↦ ?_)
  · obtain ⟨u⟩ := routes _ _ w.sq
    let X := dualRep a.F.dual a.c V
    exact u.loc_retract X (X.flip.kills (a.c.kills_infRep V))
      (w.o.triv (a.c.split_infRep V)) (w.o.triv a.s)
      (w.detected IsPGroup.of_bot).one (w.o.retract pr)
  · obtain ⟨σ,hs⟩ := acts f S
    have g : Grid f a.c w.j (GS.pi S) (GS.pi (above f.r S)) := ⟨a.q,w.sq,w.o⟩
    let seq := g.modSeq a.s (a.F.D.kills_tor p)
      (k := Trace.tor a.F.d) (w.mark.toRich.base w.seq) (σ := σ) hs
    rw [tail_sum a]
    exact Duality.GlobalEuler.formula f.base f.gal f.emb f.emb_base f.q f.emb_q
      S a.mark.arch _ (fun _ ↦ mem _) hs seq pr

end Visit

variable [CFT.LocalFormation] [CFT.BrauerSum]
    [Duality.LocalEuler] [Duality.ProjectiveDevissage]
    [Duality.GlobalEuler] [CFT.BrauerInjection] [Sampling]

theorem eventually_theory (p : ℕ) [Fact p.Prime]
    (N : OpenNormalSubgroup (AbsGal K)) :
    ∀ᶠ S in atTop, Nonempty (GlobalTheory p N S) := by
  obtain ⟨L,_,_,E,_,_,f,r,P,le,h⟩ := setup p N
  filter_upwards [h] with S ⟨a,⟨u⟩,⟨w⟩⟩
  exact a.F.theory a.align le u.core (w.euler u.core)

end OAI.GroupTheory.Langlands.GC
