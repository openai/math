module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Tides
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur.Stage
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Comparator.Kato.Rig

/-!
Shared interface: between the study of the concrete log (giving the Survey)
and applications of reciprocity and duality (consuming the Survey).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
open BSDSpec.Kato BSDSpec.Mazur
open Nat (Primes)
open Common Comparator.Kato
open Comparator.Kato.Compass (tide)
open scoped Classical LocalNorm

/-- Single local orbit on nonzero p-torsion. -/
def Global.Transitive (E : EC ℚ) (p : Primes) : Prop :=
  ∀ x y : E.pts (AlgebraicClosure ℚ_[p]), x ≠ 0 → y ≠ 0 →
    p.val • x = 0 → p.val • y = 0 →
    ∃ g : GalAbs ℚ_[p], E.mapPts (g.toAlgHom.restrictScalars ℚ) x = y

structure Survey (E : EC ℚ) (W : WeierstrassCurve ℤ) (p : Primes) where
  r : Rig E W p
  π (L : Type) [Field L] [CharZero L] [DecidableEq L] : Points (W.baseChange ℚ) L ≃+ E.pts L
  natural {L L' : Type} [Field L] [Field L'] [CharZero L] [CharZero L']
    [DecidableEq L] [DecidableEq L'] (i : L →ₐ[ℚ] L') (x) :
    π L' (mapPoint i.toRingHom x) = E.mapPts i (π L x)
  t : Basin p
  log : E.pts (Sky p) →+ Sky p
  gal (a x) : log (E.mapPts ((spin p a).toAlgHom.restrictScalars ℚ) x) = spin p a (log x)
  floor (y) : y ∈ t.floor ↔ ∃ x, log x = y
  orbit : Strong W p → Global.Transitive E p
  fin : Finite log.ker
  step (n) (x : E.pts (tide p n)) :
    log (E.mapPts ((emb p n).restrictScalars ℚ) x) = emb p n (stageLog E r.F.speed x)

variable {E : EC ℚ} {W : WeierstrassCurve ℤ} {p : Primes}

namespace Survey

variable (s : Survey E W p)

def logPoints : Log (W.baseChange ℚ) p :=
  s.log.comp (s.π (Sky p)).toAddMonoidHom

theorem floor_points (y) : y ∈ s.t.floor ↔ ∃ x, s.logPoints x = y := by
  exact (s.floor y).trans (s.π (Sky p)).surjective.exists

theorem absorb (n) (y : tide p n) :
    ∃ x, ∃ r : ℕ, s.log (E.mapPts ((emb p n).restrictScalars ℚ) x) = p.val^r • emb p n y := by
  obtain ⟨r,x,hx⟩ := stageLog_absorb E _ p s.r.F.speed_ne y
  exact ⟨x,r,by rw [s.step,hx,map_nsmul]⟩

end Survey
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Mazur
