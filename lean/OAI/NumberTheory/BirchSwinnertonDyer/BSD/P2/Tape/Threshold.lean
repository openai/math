module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.DegreeWide
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Sections
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Cut
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Core
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Profile.Lower
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Tape.Cutoff
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Seam.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Mass
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Energy


public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open MeasureTheory

namespace BSD.P2.Tape
open SharedCat H

variable {A : Arith} [Shifts A] [H.Good A] {T : Tape A} [T.Good]
    {X : A.C} [Neutral X] {s : Cut X} {F : Level} {p q : Profile} {w : ℝ}

local notation "σ[" s "]" => sigma (sat s : A.C)

lemma Core.atom_length (hs : T.Core F s) (rs : Rational s)
    (g : Inc F w p q) (pos : p.mu < q.mu)
    (full : liftCut (T.supply w p q s) = T.induced w p q s) :
    subdeg (sat (T.induced w p q s)) - subdeg (T.supply w p q s) =
      σ[s].real {q.mu-w} * q.energy := by
  have h := inducedOK_impl hs rs g.reg g.hi.reg g.le g.hi.lt
  have hi := (hs.full_rank rs g).mp full pos
  rw [subdeg_sat, h.degree, sub_eq_iff_eq_add.mp
    (hs.supply_degree rs g (hi.mono fun _ hx =>
      (sub_lt_sub_right pos _).trans_le hx) hi), wall]
  ring

lemma Core.atom_criterion (hs : T.Core F s) (rs : Rational s)
    (g : Inc F w p q) (pos : p.mu < q.mu) :
    T.supply w p q s = sat (T.induced w p q s) ↔
      ∀ᵐ x ∂σ[s], q.mu-w < x := by
  refine ⟨fun e => ?_, fun he => (hs.wideStart rs g he).2.2⟩
  have h := inducedOK_impl hs rs g.reg g.hi.reg g.le g.hi.lt
  have full := (congrArg liftCut e).trans h.rational.liftCut_sat
  have d := hs.atom_length rs g pos full
  rw [e, sub_self, eq_comm, mul_eq_zero, measureReal_eq_zero_iff] at d
  have en := g.hi.reg.bv.energy_pos g.hi.reg.compact ((Profile.mu_nonneg g.reg.nonneg).trans_lt pos)
  have hn : ∀ᵐ x ∂σ[s], x ∉ ({q.mu-w} : Set ℝ) := by
    simpa only [ae_iff, not_not, _root_.Set.ofPred_mem_eq] using d.resolve_right en.ne'
  filter_upwards [(hs.full_rank rs g).mp full pos,hn] with x hx hn
  exact lt_of_le_of_ne hx (fun eq => hn eq.symm)

/-- Rank-one code attaining full rank with exact loss energy. -/
lemma unit_atom (T : Tape A) [T.Good] (g : Inc F w p q) (pos : p.mu < q.mu) :
    ∃ (v : ℝ) (s : Cut (T.obj v)), T.Core F s ∧ Rational s ∧ size s = 1 ∧
      Semistable (sat s : A.C) (q.mu-w) ∧
      liftCut (T.supply w p q s) = T.induced w p q s ∧
      subdeg (sat (T.induced w p q s)) - subdeg (T.supply w p q s) = q.energy := by
  obtain ⟨r,hr,lr,e,fr⟩ :
      ∃ r : Seam, 0 ≤ r ∧ r.AtLevel F ∧ r.nu = -(q.mu-w) ∧ r.energy = 0 := by
    obtain ⟨u,hu,fu,lu,on,_⟩ := Seam.exists_null_plateau 0
    have hp := Seam.nu_pos (lt_of_le_of_ne hu fun he => by
      subst u
      simpa using on ⟨0,1⟩ (by simp))
    have : 0 ≤ -(q.mu-w) := neg_nonneg.mpr (sub_nonpos.mpr g.hi.lt.le)
    refine ⟨(-(q.mu-w)/u.nu) • u, smul_nonneg (div_nonneg this hp.le) hu,
      (lu F).smul _, ?_, Seam.energy_eq_zero.mpr (Seam.smul_mem_nulls _ fu)⟩
    rw [Seam.toProfile_smul, Profile.nu_smul, div_mul_cancel₀ _ hp.ne']
  let v := 1+r.mu
  let s := T.kernel v r.toProfile
  have hs : T.Core F s := T.core_kernel _ hr lr
  have rs : Rational s := T.rational_kernel_seam hr v
  have m : size s = 1 := by simp [s,T.size_kernel v hr,v]
  have h : Semistable (sat s : A.C) (q.mu-w) := by
    constructor
    · rw [SlopesLE, ← e, rs.H0_sat]
      exact T.Hcut_kernel_seam hr _
    · exact T.null_H1 hr fr (lt_add_of_pos_left _ zero_lt_one) e.le
  have he := (semistable_iff_ae _ _).mp h
  have full := (hs.full_rank rs g).mpr (fun _ => he.mono fun _ hx => hx.ge)
  refine ⟨v,s,hs,rs,m,h,full,?_⟩
  have ha : ({q.mu-w} : Set ℝ) =ᵐ[σ[s]] Set.univ :=
    ae_eq_univ.mpr (ae_iff.mp he)
  rw [hs.atom_length rs g pos full, measureReal_congr ha, sigma_univ, rs.mass_sat, m, one_mul]

end BSD.P2.Tape

end OAI.NumberTheory.BirchSwinnertonDyer
