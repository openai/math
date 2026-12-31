module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Gate.Dock
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Prepare
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Ports

/-!
# Gate dock assembly establishes inundation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open ArithmeticGeometry.Langlands

open Arith Filter First Gate OrdFrame

theorem inundated_of_berth [HaveSun] {B : Base} [B.Valid] {P : Pool B} {T : PlaceTower}
    [BoxBranchAPI] [HighAPI] [StairAPI]
    (h : ∀ k (n : ℕ), Berth P T k (n+1)) : P.Inundated T := by
  intro k
  choose z i u hz hw hi hu mem live using h k
  refine ⟨⟨fun n => (z n).hub, i, u⟩,
    fun n => hw n ▸ (hz n).hub, hi, hu, mem, ?_⟩
  intro p F ι r w le hr hl a t ht
  filter_upwards [prepare hr hl a ht] with S hs
  obtain ⟨b, hb⟩ := hs
  let q : Task p F := ⟨r, ι, S, t, a, b⟩
  obtain ⟨C, stair⟩ := StairAPI.stair q.plan hb.plan
  have tw : Tendsto (fun n => (z n).W.w) atTop atTop := by
    simp_rw [hw]
    exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [tw.eventually (eventually_ge_atTop C),
    tw.eventually (eventually_ge_atTop (t+w))] with n hC hw'
  let V := (z n).o.ppow p (z n).W.w
  have hp : V.Pure p := ppow_pure p _
  have e : V.w = (z n).W.w := ppow_w p (hz n).width.le
  obtain ⟨key⟩ := (hz n).dock.switches p V hp e
  obtain ⟨stairs⟩ := stair le (z n).m V hp (e.symm ▸ hC)
  exact live n (p := p) ⟨q, le, V, stairs, key⟩ ⟨hz n, hb.mono hw', e, hp⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
