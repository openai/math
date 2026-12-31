module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build.Align
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-! # Exact realization: recover height from either side -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build

open Filter

open Topology

/-- Realize convergence already on the first index. -/
private theorem select {I J Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z]
    {U : UFrame I} [U.CI] {V : UFrame J} {f : I × J → Z} {z : Z}
    (h : Tendsto f (U.prod V).f (𝓝 z)) :
    ∃ g : I → J, Tendsto (fun i => f (i,g i)) U.f (𝓝 z) := by
  obtain ⟨s,hs⟩ := (𝓝 z).exists_antitone_basis
  have := V.nonempty
  obtain ⟨g,hg⟩ := U.saturation_nat (P := fun i n j => f (i,j) ∈ s n) (by
    intro n
    apply (U.eventually_prod.mp (hs.tendsto_right_iff.mp h n trivial)).mono
    intro i hi
    obtain ⟨j,hj⟩ := hi.exists
    exact ⟨j, fun k hk => hs.antitone hk.le hj⟩)
  exact ⟨g, hs.tendsto_right_iff.mpr (fun n _ => hg n)⟩

variable {R S : Arith} {W : Wires R} {I : Type} {U : UFrame I}
variable {a : Mat} {O : Outcome W}
variable {T : Space}
variable (Q : Space.UL U (fun _ => O.space) T)
variable (hw : ∀ t, (W.bundle t).rank = 1)
variable {B : S.Bundle}
  (L : Arith.Bundle.ArrayUL (frame U) (obj W) B)

include hw

private theorem height_read (O : Outcome W) (k : Idx I) (x : (obj W k).arrayPP.pred a) :
    O.gauge (read O k x) = ((obj W k).array a).height x := by
  rw [read, O.gauge_put, W.rank_obj hw, ENNReal.ofReal_one, div_one]

private theorem dist_read (O : Outcome W) (k : Idx I) (x y : (obj W k).arrayPP.pred a) :
    O.space.len.dist (read O k x) (read O k y) = (obj W k).arrayRank.dist x y := by
  rw [RawPP.Length.dist, ← RawPP.Hom.app_sup, ← RawPP.Hom.app_inf, len_read hw, len_read hw]
  rfl

variable [U.CI]

/-- Exact preservation of the variational height. -/
theorem height_rep (hL : Arith.Bundle.Relaxes L) (p : T.pred a) :
    (B.array a).height (rep O Q hw L p) = Q.gauge (fun _ => O.gauge) p := by
  apply le_antisymm
  · refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
    obtain ⟨c,rfl,hc⟩ := exists_cheap O Q p t
    obtain ⟨y,hy⟩ := exists_bears U c
    have ha := hy.align O
    rw [ha.rep_eq Q hw L]
    let f k := ((obj W k).array a).height (y k)
    have hlim : Tendsto f (frame U).f (𝓝 ((frame U).ultra.map f).lim) :=
      Ultrafilter.le_nhds_lim _
    refine le_trans (hL.le y hlim) (le_of_tendsto hlim ?_)
    filter_upwards [ha, (U.prodFst secondary).tendsto.eventually (hc ht)] with k hk hk'
    dsimp only [f]
    rw [← height_read hw O, hk]
    exact hk'.le
  · obtain ⟨x,y,rfl,ha⟩ := exists_align O Q p
    rw [ha.rep_eq Q hw L]
    obtain ⟨y',hy,hlim⟩ := hL.recovers (L.cls y)
    let r k := read O k (y' k)
    have hd : Tendsto (fun k => O.space.len.dist (r k) (x k.1)) (frame U).f (𝓝 0) := by
      apply (L.eq_iff.mp hy).congr'
      filter_upwards [ha] with k hk
      rw [← hk]
      exact (dist_read hw O k _ _).symm
    have hh : Tendsto (fun k => O.gauge (r k)) (frame U).f
        (𝓝 ((B.array a).height (L.cls y))) :=
      hlim.congr (fun k => (height_read hw O k _).symm)
    obtain ⟨g,hg⟩ := select (hd.prodMk_nhds hh)
    have he : Q.cls (fun i => r (i,g i)) = Q.cls x :=
      Q.eq_iff.mpr hg.fst_nhds
    rw [← he]
    exact (Q.gauge_ul _).le _ hg.snd_nhds

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Mega.Build
