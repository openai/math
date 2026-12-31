module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Offering
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Noon
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.NoonLaunch
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.NoonBase
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Public
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Estate.Plays.Unveil
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Exterior
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Early
import OAI.NumberTheory.Langlands.ArithmeticShtukas.HalfDay.Encore

/-! Determinant theorem -/

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications _root_.Filter HalfDay
open scoped AG.Concrete Concrete

variable [Zenith]

/-- Relative version, enabling additional certifications secured in initializing
the workshop (e.g., by using not merely an arbitrary Palace). -/
public theorem keystone_rel (x : Set HalfDay)
    (h : ∀ w : Workshop.{0}, Approved {t | t ∈ x → w.WorksAt t.g t.W.T} → w.Initiated)
    (s) (hs : Approved s) : DeterminantCharge (builtOn (s ∩ x)) := by
  apply determinantCharge_iff.mpr
  apply Workshop.Initiated.prize
  obtain ⟨P,hP,hs⟩ := hs
  apply h
  refine ⟨@P,hP,?_⟩
  filter_upwards [hs, townhall, eventually_public, eventually_audible] with t ht p pub aud u ht'
  apply launch (s := s ∩ x) t ⟨ht u, ht'⟩ p t.total
  intro b e
  have := t.hasDonors
  have := t.placement
  exact (pub p b e).plays.unveil (aud p b e) (e.lifts)

public theorem keystone : Keystone := by
  intro s hs
  have init (w : Workshop.{0})
      (h : Approved {t | t ∈ Set.univ → w.WorksAt t.g t.W.T}) : w.Initiated := by
    apply noon
    obtain ⟨P,hP,h⟩ := h
    exact ⟨@P,hP,h.mono fun _ h' a => h' a trivial⟩
  rw [← Set.inter_univ s]
  exact @keystone_rel _ Set.univ @init s hs

end OAI.NumberTheory.Langlands.ArithmeticShtukas
