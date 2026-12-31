module

public import OAI.GroupTheory.Langlands.GC.Stage
public import OAI.GroupTheory.Langlands.GC.Frame.Mass

/-!
# Global duality on residual simple modules
-/

public section
noncomputable section

namespace OAI.GroupTheory.Langlands.GC

namespace Visit

open NumberTheory.Langlands

open Topology Filter Function

variable {K L : Type} [Field K] [NumberField K] [Field L]
    {E : Type} [Field E] [NumberField E]
    {p : ℕ} {S : Finset (Place K)} {f : Layer K L}
open Transport


variable [Fact p.Prime] {a : Stage p f S} {r : ClosureHom K E}
    {P : Subgroup f.Δ} (w : Visit a r P)

abbrev M := a.F.μ.res w.j.r

abbrev seq : KSeq p (Out.abs w.M) :=
  (Trace.tor a.F.d).restrict r w.j.r w.sq

theorem line (pg : IsPGroup p P) : Nonempty (Line p w.M) := by
  have := a.F.dual.discrete
  exact (w.o.split a.s).line pg (a.F.D.kills_tor p) a.F.dual.card_tor

theorem count (l : Line p w.M) :
    Nat.card (w.M.H 1) = p ^ (above r S).card :=
  w.mark.toRich.count l w.seq

theorem bound (pg : IsPGroup p P) :
    Nat.card ((GS.locs S).P (a.F.base w.j) 1) ≤ Nat.card ((a.F.base w.j).H 1) ^ 2 := by
  obtain ⟨l⟩ := w.line pg
  obtain ⟨u⟩ := routes r w.j w.sq
  let X := induced a.F.dual w.j l
  have := l.finiteP.finite
  have k : Nat.card ((GS.locs S).P X.A 0) ≤ p ^ (above r S).card := by
    refine (u.card_zero (M := w.M)).trans ?_
    rw [l.card,show Nat.card (GS.locs (above r S)).I = (above r S).card from
      Nat.card_eq_fintype_card.trans (Fintype.card_coe _)]
  have c : Nat.card (X.A.H 1) = p ^ (above r S).card :=
    (Nat.card_congr (Equiv.ofBijective _ (w.j.shapiro _ _))).trans (w.count l)
  change Nat.card ((GS.locs S).P X.A 1) ≤ Nat.card (X.A.H 1) ^ 2
  rw [a.F.mass a.mark.toAmple X,c,pow_two]
  exact Nat.mul_le_mul k k

variable [CFT.LocalFormation] [CFT.BrauerInjection]

theorem detected (pg : IsPGroup p P) : Detected (GS.locs (above r S)) w.M :=
  (w.line pg).elim fun l ↦ w.mark.detect l w.seq

theorem detect_base (pg : IsPGroup p P) : Detected (GS.locs S) (a.F.base w.j) :=
  (routes r w.j w.sq).elim fun u ↦ u.detected (w.detected pg)

theorem core {P : Sylow p f.Δ} (w : Visit a r P) : a.F.T.Core a.c :=
  a.F.core w.o a.s (w.detect_base P.2) (w.bound P.2)

end Visit
end OAI.GroupTheory.Langlands.GC
