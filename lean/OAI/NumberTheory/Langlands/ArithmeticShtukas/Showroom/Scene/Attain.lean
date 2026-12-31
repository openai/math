module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Theater
public import OAI.NumberTheory.Langlands.Low.Door.Spec
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Erase
import OAI.NumberTheory.Langlands.Porthole.TagMetric
import OAI.NumberTheory.Langlands.Low.Door.Ready
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.WireSys.Spec.SpecLocus

/-! # Attain-closedness in the theater -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Scene

open scoped Ac
open Low Display

private lemma approx_one {N : Ac} [Tensor N] {W : WireSys N} {S : W.Sub}
    (r : ∀ k : ℝ, 0 < k → ∃ Z, W.mass Z = k) {X : N} {x : W.pred X}
    (h : S.Approx x) {ε : ℝ} (he : 0 < ε) :
    ∃ Y, W.mass Y = 1 ∧ ∃ p, S.mem p ∧ dist (W.ten.cyl Y x) p < ε := by
  obtain ⟨Y,p,hy,hp,d⟩ := h ε he
  obtain ⟨Z,hz⟩ := r _ (inv_pos.mpr hy)
  refine ⟨Y ⊗ₒ Z, by rw [WireSys.mass_tensor,hz,mul_inv_cancel₀ hy.ne'],_,
    S.map (tAssoc X Y Z).hom (S.cyl Z hp),?_⟩
  rw [← W.ten.cyl_assoc,W.dist_map_hom,W.dist_cyl,hz,← div_eq_mul_inv]
  exact (div_lt_iff₀ hy).mpr d

variable [Wires.ExtensionKit.{0,0}]
  [Serre.Available.{0}] [Brew] [Blend]
  {I M : Type} {B : Cloud} [B.Central] {D : DiskChart}
  {V : UFrame M} {S : Slots B D V} {a : Band D} {U : UFrame I}
  {Dpy : Rig S a U} {R : Stage B}
  (T : Scene Dpy R) (br : R.Full) [LengthComplete Dpy.actor.C]

include br

lemma attainClosed {d} (hd : 0 < d) : (T.act.door.sub hd).AttainClosed := by
  intro X x h
  let P := port T.act.F hd
  have m Y : P.sys.mass Y = Low.rank T.act.F Y :=
    (P.mass_eq Y).trans (port_rank _ _ _)
  refine T.erase br hd x (fun ε he => ?_)
  obtain ⟨Y,hy,p,hp,hk⟩ := approx_one (fun k hk => by
    obtain ⟨Z,hZ⟩ := T.act.door.ranks k hk
    exact ⟨Z,(m Z).trans hZ⟩) h (div_pos he hd)
  refine ⟨Y,(m Y).symm.trans hy,p,hp,?_⟩
  change T.act.Cut _ _ at p
  change dist (P.tag _) (P.tag p) < _ at hk
  rw [dist_comm,P.dist_tag] at hk
  exact ((div_lt_div_iff_of_pos_right hd).mp hk).le

lemma gen_attainClosed [GenericKit.{0}] : T.act.door.genSub.AttainClosed := by
  intro X x h d hd
  refine T.attainClosed br hd (x := (genSpec T.act.F hd).sp x) ?_
  let s : (genPort T.act.F).sys.Spec (port T.act.F hd).sys := genSpec T.act.F hd
  intro ε he
  obtain ⟨Y,p,hy,hp,hk⟩ := h ε he
  have m : (port T.act.F hd).sys.mass Y = (genPort T.act.F).sys.mass Y := by
    rw [Porthole.mass_eq,Porthole.mass_eq,port_rank,genPort_rank]
  refine ⟨Y,s.sp p,?_,hp d hd,?_⟩
  · rwa [m]
  · change dist ((port T.act.F hd).sys.ten.cyl Y (s.sp x)) _ < _
    rw [← s.sp_cyl,m]
    exact (s.dist_sp_le ..).trans_lt hk

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Showroom.Scene
