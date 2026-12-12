module

public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.Atoms.BoundaryInput
public import OAI.AlgebraicGeometry.ZilberPink.Jacobi.FourierJacobi.Arc

/-!
# Jacobi table gives a song
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Jacobi
open OAI.NumberTheory.Transcendence Analytic Groups Pink AG PurePeriod Matrix Set Filter _root_.Topology
open scoped Plot PointedDomain Matrix.Norms.Operator
variable {s : System} {J S B : PointedDomain} {KJ : J.Level} {KS : S.Level} {KB : B.Level}
  (c : Boundary.Table s J S B KJ KS KB)

lemma n_ne : c.n ≠ 1 :=
  fun e => one_ne_zero (c.grp.n_inj (by rw [e]; rfl))

abbrev mixedScore : Score J S B where
  I := c.I
  p := c.p
  inj := c.grp.I_inj
  centerless := c.crispJ.centerless
  w := c.w
  w_reg := c.grp.w_reg
  w_gal := c.grp.w_gal
  realize := ⟨c.zero S.pt,fun _ => (c.dom.h_zero ..).symm⟩
  m := c.m
  m_reg := c.grp.m_reg
  m_gal := c.grp.m_gal
  n := c.n
  n_reg := c.grp.n_reg
  n_gal := c.grp.n_gal
  n_zero := c.grp.n_zero
  n_add := c.grp.n_add
  conj_n := c.grp.conj_n
  m_h := fun _ => c.dom.m_h
  n_inj := fun _ => c.grp.n_inj
  normalizer := c.grp.normalizer
  normal := c.grp.normal
  opp := c.opp
  opp_reg := c.grp.opp_reg
  opp_zero := c.grp.opp_zero
  opp_add := c.grp.opp_add
  conj_opp := c.grp.conj_opp
  cell := c.grp.cell
  D := c.D
  j := c.j
  red := c.grp.D_red
  finite := by
    have h := c.grp.pj_adj
    exact c.grp.D_center.subset (fun a e => (h.2 _).mp e)
  split g z e := by
    obtain ⟨d,hd⟩ := (c.grp.range_j ((c.w z)⁻¹ * c.lev g)).mpr
      ⟨by rw [map_mul,map_inv,c.grp.lev_w,c.grp.lev_lev],
       by rw [map_mul,map_inv,c.grp.m_w,c.grp.m_lev,e (n_ne c),inv_mul_cancel]⟩
    exact ⟨d,by rw [hd,map_mul,map_inv,c.grp.p_w,c.grp.p_lev,inv_one,one_mul],
      by rw [hd,mul_inv_cancel_left]; exact c.grp.shrink g⟩

variable [DomainLaws] [PureDomainLaws] (a : Dress s S KS) (b : Dress s B KB) (blueS : KS = blue S)

abbrev mixedSong : JacobiPresentation s J a.flank b.flank where
  toScore := mixedScore c
  K := KJ
  crisp := c.crispJ
  r := ⟨c.r,continuous_iff_continuousAt.mpr fun x => (c.dom.r_hol x).continuousAt⟩
  p_mem := c.level.p_mem
  small := blueS
  central := c.level.p_centralizer
  r_move h := c.dom.r_act (J.Gamma_moves KJ h)
  arc := Function.uncurry c.arc
  tube := c.tube
  through x := by
    obtain ⟨t,h⟩ := c.dom.tube_high x
    exact ((tendsto_fst.eventually h).and (tendsto_snd.eventually (high_gt t))).mono
      fun _ k => k.1 _ k.2
  arc_open := c.dom.tube_open
  arc_cont := fun _ h => (c.arc_hol h).continuousAt.continuousWithinAt
  flag := c.dom.arc_flag
  insert := c.level.I_mem c.level.n_mem
  turn h := (c.arc_add c.level.n_mem h).2
  I_mem := c.level.I_mem
  move := c.level.m_eq
  arc_move g _ _ h := (c.arc_gamma g h).2

end OAI.AlgebraicGeometry.ZilberPink.Jacobi
