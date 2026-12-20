module

public import OAI.NumberTheory.RankCircuits.Sharp.Target

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Sharp

variable {K : Type} [Field K] [NumberField K] {S : Scene} {P : Setup K S} {c d : ℝ}

theorem toll_log (b : Band) (r : b.b ≤ 2 * b.a) : 0 ≤ Real.log (2 / b.ell) := by
  apply Real.log_nonneg
  rw [le_div_iff₀ b.ell_pos,one_mul]
  exact (Real.log_le_self (div_pos b.pos' b.pos).le).trans ((div_le_iff₀ b.pos).mpr r)

theorem toll (p : Packets P c) (h : c ≤ d) : Packets P d where
  branch i b r m pm w pw B n s g pg := by
    obtain ⟨x,u,v,t,k⟩ := p.branch i b r m pm w pw B n s g pg
    refine ⟨x,u,v,t,k.trans ?_⟩
    have := b.mu_pos; have := b.ell_pos
    gcongr; exact toll_log b r
  allColors b r m pm _ _ base w pw B n s g pg := by
    obtain ⟨x,u,v,t,k⟩ := p.allColors b r m pm base w pw B n s g pg
    refine ⟨x,u,v,t,k.trans ?_⟩
    have := b.mu_pos; have := b.ell_pos
    gcongr; exact toll_log b r

end OAI.NumberTheory.EllipticRank.Casting
