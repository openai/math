module

public import OAI.AlgebraicGeometry.ZilberPink.Boundary.Region
public import OAI.AlgebraicGeometry.ZilberPink.Boundary.BoundaryConditions

/-!
# Assembling the group and domain parts of the boundary table
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
open OAI.NumberTheory.Transcendence Groups
open Pink Matrix Set
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
variable (S : Seed n)
open Filter Topology Analytic
open scoped PointedDomain
variable [Needs] [DomainLaws]

variable (k : ℕ+)

/-- Cell of a seed, for any positive step size. -/
abbrev cell : Cell S.jac S.pure S.big.pure where
  I := S.i
  p := S.p
  lev := S.lev
  m := S.mj
  w := S.w
  n := S.step k
  opp := S.opp k
  D := S.D
  j := S.L.comp S.incl
  r := S.r
  zero := S.zero
  tube := S.tube k
  arc := S.arc k

lemma groupsOk : (S.cell k).GroupsOk where
  I_inj := S.i_inj
  w_reg := S.w_regular
  w_gal := S.w_gal
  m_reg := S.mj_regular
  m_gal := S.mj_gal
  m_w := S.mj_w
  lev_lev := S.lev_lev
  p_lev := S.p_lev
  m_lev := S.mj_lev
  lev_w := S.lev_w
  p_w := S.p_w
  commute_w _ _ := (S.commute_w ..).symm
  ker_lev := S.lev_W
  shrink := S.shrink
  D_conn := S.D_conn
  D_red := S.D_red
  D_center := S.center_finite
  j_inj := S.L_inj.comp S.incl_inj
  range_j g := by
    constructor
    · rintro ⟨d,rfl⟩
      exact ⟨S.lev_L _,(S.mj_L _).trans ((S.range_incl _).mp ⟨_,rfl⟩)⟩
    · rintro ⟨hl,hm⟩
      obtain ⟨d,hd⟩ := (S.range_incl _).mpr ((S.m_P _).trans hm)
      exact ⟨d,(congrArg S.L.hom hd).trans hl⟩
  pj_adj := by
    change (S.p.comp (S.L.comp S.incl)).Adjoint
    rw [show S.p.comp (S.L.comp S.incl) = S.q.comp S.incl from
      QGrp.Hom.ext_fun fun _ => S.p_L _]
    exact S.adj_incl S.adj
  n_reg := S.step_regular k
  n_gal := S.step_gal k
  n_inj := S.step_inj k
  n_zero := S.step_zero k
  n_add := S.step_add k
  conj_n := S.conj_step k
  range_n g := by
    change g ∈ range (S.step k) ↔ _
    rw [S.range_step]
    exact (S.mem_U _).symm
  lev_n := S.lev_step k
  normalizer _ a h := S.i_normalizer
    (mul_ne_zero (knz k) (mul_ne_zero a.ne_zero one_ne_zero)) (h 1)
  normal H hH hn _ := S.normal H hH hn _
  opp_reg := S.opp_regular k
  opp_zero := S.opp_zero k
  opp_add := S.opp_add k
  conj_opp := S.conj_opp k
  cell := S.relation k

open scoped Plot

lemma domOk : (S.cell k).DomOk where
  r_hol := S.r_hol
  r_act := S.r_act
  p_moves := S.p_moves
  p_h := S.p_h
  zero_hol := S.zero_hol
  r_zero := S.r_zero
  lev_h := S.lev_h
  lev_moves := S.lev_moves
  zero_act := S.zero_act
  zero_real := S.zero_real
  h_zero := S.zero_diag
  m_h := S.mj_h
  n_moves := S.step_moves k
  W_moves := S.W_moves
  IW_moves := S.iW_moves
  w_moves := S.w_moves
  Iw_moves := S.iw_moves
  split x := ⟨_,S.split_point k x⟩
  mover x := by
    obtain ⟨a,ha,he⟩ := S.mover x
    exact ⟨a,QGrp.regAt_iff.mp ha,he⟩
  tube_open := S.tube_open k
  arc_hol := S.arc_hol k
  tube_zero y _ hz := (S.at_zero k y hz).1
  tube_high := S.tube_high k
  arc_flag := S.arc_flag k
  shift := S.shift k
  arc_act := S.arc_act k
  arc_inj := S.arc_inj k

end OAI.AlgebraicGeometry.ZilberPink.Boundary.Seed
