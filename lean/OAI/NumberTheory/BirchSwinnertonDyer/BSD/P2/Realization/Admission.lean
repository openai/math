module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Global
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.PGuard
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Marker.CostsBasic

/-! Off-p fees for p-integral rewrite. -/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization

open _root_.CategoryTheory CategoryTheory Limits
open P3 Marker SharedCat Common.Hodge

variable (R : Realization) [R.World] (x : ℝ)

/-- Off-p fee for a p-integral rewrite; also localized. -/
theorem admits_repl_on {p : Nat.Primes} {U : Set (PhasePlace p)} {u : Ori} {I a}
    (h : I ≤ u.span) (ha : ∀ w ∈ U, w.val.abs a ≤ 1)
    (hg : I.fst = 0 ∨ a ≠ 0 ∧ ∀ w ∈ U, w.val.abs a = 1) :
    ∃ d : Pole, 0 ≤ d ∧ (∀ w ∈ U, d (.inl w.val) = 0) ∧
      ((R.ops x).repl u a I).Admits d := by
  classical
  have na (w : PhasePlace p) : ¬w.val.IsArch := by rw [AbsPlace.IsArch, w.property]; simp
  rcases hg with h0|⟨hn,hu⟩
  · refine ⟨_, u.basic_nonneg a, ?_, ?_⟩
    · intro w hw
      have hle := Real.log_nonpos (w.val.abs.nonneg a) (ha w hw)
      rw [u.basic_inl, _root_.ite_eq_right (na w), posPart_eq_zero.mpr hle]
      simp
    · have he : u.head I.snd = I := by
        ext
        · exact h0.symm
        · exact u.clip_eq (h0 ▸ I.fst_le_snd) h.2
      rw [← he]
      exact (R.costs x).tay_admits u a I.snd
  · refine ⟨(u.sharp a u.span I)⁺, posPart_nonneg _, ?_, ?_⟩
    · intro w hw
      simp [Ori.sharp, Pole.H_inl, na w, Pole.growth_inl, hu w hw]
    · have hs := (R.costs x).sharp_admits le_rfl h hn (u.le_sharp a u.span I)
      rw [(R.costs x).laws.proj_span, mul_one] at hs
      exact hs.mono (le_posPart _)

theorem admits_pRepl {p u a I} (h : PRepl p u a I) :
    ∃ d : Pole, 0 ≤ d ∧ (∀ w : PhasePlace p, d (.inl w.val) = 0) ∧
      ((R.ops x).repl u a I).Admits d := by
  simpa using R.admits_repl_on x (U := Set.univ) h.le_span (fun w _ => h.int w)
    (h.good.imp_right (fun hu => ⟨hu.ne_zero, fun w _ => hu w⟩))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
