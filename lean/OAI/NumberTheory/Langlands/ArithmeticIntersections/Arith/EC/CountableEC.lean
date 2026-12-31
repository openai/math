module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HullAPI

/-!
# Looping a countable ultrapower at an EC arithmetic

Returns here are global honest functors, not just germs.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open Cardinal Filter

variable {R : Arith} {Λ : Cardinal.{0}}

theorem EC.exists_loop [LimitsAPI] [DiagonalAPI] (h : EC R Λ)
    {I : Type} [Countable I] [Infinite I] (U : UFrame I) [U.CI] :
    ∃ (T L : Arith) (s : Map T L) (l : ALim U (fun _ => R) s)
        (m : Map R T) (_ : Diagonal l.pass m)
        (b : ReturnFilter m Λ.ord.cof),
        Full T ∧ Trimmed T ∧ Compatible L ∧ Complete L ∧ CountableInterFilter b.l := by
  let := h.full
  let := h.trimmed
  obtain ⟨T,L,s,l,Ft,Tt,Cl,Hl,hT,_⟩ := LimitsAPI.trim U (fun _ => R)
  obtain ⟨m,⟨d⟩⟩ := DiagonalAPI.diag l.pass
  have st := hT Λ (aleph0_lt_continuum.trans h.large.continuum_lt).le (fun _ => h.size)
  rw [mk_eq_aleph0 I, h.large.power_aleph0] at st
  obtain ⟨b⟩ := h.returns m d.strong Tt st
  exact ⟨T,L,s,l,m,d,b,Ft,Tt,Cl,Hl,
    CardinalInterFilter.toCountableInterFilter _ (aleph0_lt_continuum.trans h.large.cof_gt)⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
