module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Coords
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Log.ShowsColumns
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AQSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtFinite
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.AtReal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.Fraction
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool.JetPack

/-!
# Joint support and tameness across pools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
open Log _root_.CategoryTheory CategoryTheory Module Common
open Filter P3.Vol

variable (C : Context)
variable {Y : GS ℚ} [Y.IsSplitSemiAV] {a : Shape} (M : OneMotive Y a)

private theorem row_fin (p : Nat.Primes) (u : Dual ℚ Y.Lie) :
    ∃ l, ∀ P : Pool C, ((P.lie M).row u).toFinite p = (P.jetJ M.primary p).row l := by
  let b := Module.finBasis ℚ Y.Lie
  refine ⟨(M.tangentBasis p b).constr ℚ_[p] (fun i => u (b i)), fun P => ?_⟩
  change ((P.lie M).push (Raw.baseChange (C.R.af p))).row u = _
  rw [lie_toFinite]
  apply (P.finLie M p).col_basis_ext b
  intro i
  rw [Columns.col_row, finLie_col_basis, Columns.col_row]
  erw [Basis.constr_basis]
  exact (Rat.cast_smul_eq_qsmul ℚ_[p] (u (b i)) _).symm

theorem shows_lie :
    C.R.W.plotAQ.ShowsColumns (.basic 0) (fun P => C.R.paletteAQ.live P.supp)
      (fun P : Pool C => P.lie M) := by
  constructor
  · intro v
    apply adelic
    · simp only [lie_col_toReal]
      exact shows_archLie_col C M v
    · intro p
      simp only [lie_col_toFinite]
      exact (shows_jetJ C M.primary p).col _
    · filter_upwards [integral_jetJ C M.primary] with p hp P Q d
      obtain ⟨b,hb⟩ := hp (M.tangentBasis p (Module.finBasis ..))
      rw [lie_col_toFinite,lie_col_toFinite]
      intro h
      have t := h.comp (over_map (hb P) (hb Q))
      rw [Preadditive.nsmul_comp,Columns.col_map] at t
      exact t
  · intro u
    apply adelic
    · simp only [lie_row_toReal]
      exact shows_archLie_row C M u
    · intro p
      obtain ⟨l,e⟩ := row_fin C M p u
      simp only [e]
      exact (shows_jetJ C M.primary p).row _
    · filter_upwards [integral_jetJ C M.primary] with p hp P Q d
      obtain ⟨b,hb⟩ := hp (M.tangentBasis p (Module.finBasis ..))
      obtain ⟨l,e⟩ := row_fin C M p u
      rw [e,e]
      intro h
      have t := (over_map (hb Q) (hb P)).comp h
      rw [Preadditive.comp_nsmul,Columns.map_row] at t
      exact t

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Pool
