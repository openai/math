module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
public import OAI.NumberTheory.Langlands.Price.RankDef
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.DG.Exact

/-! # Continuity of path ranks at ordinary bounded ultraproducts -/

public section

namespace OAI.NumberTheory.Langlands.BUP.Matches

open DG CategoryTheory Filter Topology

variable {I : Type} {U : UFrame I} {C : I → DGCat.{0}} [∀ i, Stable (C i)]
  {K : BUP U C} {P : Prices C} [Law] [U.CI] (m : K.MatchesNow P)

lemma tendsto_D (p) (x : K.pre.Obj) :
    Tendsto (fun i => (P i).D p (x.1 i)) U.f (𝓝 ((K.nowPrice P m.priced).D p (K.ob x))) := by
  let Q := K.nowPrice P m.priced
  have tr (p) : Tendsto (fun i => (P i).r p (x.1 i)) U.f (𝓝 (Q.r p (K.ob x))) := by
    unfold Q nowPrice
    rw [m.r]
    exact (m.bulk.mp x.2).tendsto_r p
  obtain ⟨_,b,h⟩ := (m.bulk.mp x.2).band
  obtain ⟨_,d,g⟩ := Q.bounded (K.ob x)
  obtain ⟨n,hn⟩ := exists_nat_gt (max b d - p)
  induction n generalizing p with
  | zero =>
    push_cast at hn
    have l : Q.Low p (K.ob x) := Q.low_mono g.2 (by grind)
    have bp : b ≤ p := by grind
    rw [Q.D_low l]
    exact tendsto_const_nhds.congr' (h.mono fun i hi => ((P i).D_low ((P i).low_mono hi.2 bp)).symm)

  | succ n ih =>
    push_cast at hn
    simpa only [Q,Price.r_eq, add_sub_cancel_right] using (tr p).sub (ih (p+1) (by linarith))

lemma tendsto_rk (p) {X Y : K.pre.Obj} (f : X ⟶ Y) :
    Tendsto (fun i => (P i).rk p ((K.eval i).h.map f)) U.f
      (𝓝 ((K.nowPrice P m.priced).rk p (K.q.h.map f))) := by
  let := m.valid.pre_stable
  obtain ⟨Z,_,t⟩ := K.pre.triCat.cone f
  rw [Price.rk_cone _ _ (K.q.exact t)]
  refine (((m.tendsto_D p X).add (m.tendsto_D _ Y)).sub (m.tendsto_D _ Z)).congr ?_
  intro i
  exact ((P i).rk_cone _ ((K.eval i).exact t)).symm

end OAI.NumberTheory.Langlands.BUP.Matches
