module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Arithmetic.Schedule
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Strata.Backed.BackedDense
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Outcome
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Placement

/-!
# Layer corroboration for outcomes via density
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

namespace Strata.Arithmetic

open Arith
open scoped Ac NNReal

variable {R : Arith} {ι : Type} {D : Stations R ι} (f : D.Schedule)
open Filter Topology

variable {B : Wires R} (O : Outcome B)

def emb {X : Word} (e : X.Placement) :
    ((B.obj X).unitPP (B.pos_obj X)).Emb O.space where
  toHom := O.put e
  len_app := O.len_put e

theorem band_word [RankQuotients.{0}] [EvalRank] {X : Word} (e : X.Placement) :
    Backed (fun d => (O.band f d).restr (emb O e).toHom (emb O e).len_app) := by
  refine ⟨(schedule f (B.obj X) (B.pos_obj X)).layer, fun d => ⟨?_, ?_⟩⟩
  · exact (O.scale_band f d).symm
  · intro a p q
    exact (f.gap_paneWindow d (B.pos_obj X) p q).trans (O.gap_put f d e p q).symm

private theorem select {I : Type} {F : I → Type} (z : ∀ i, F i) {M : Type} [PseudoMetricSpace M]
    {u : Filter I} {g : ∀ i, F i → M} {x : M} {r : I → ℝ}
    (h : ∀ᶠ i in u, ∃ p, dist (g i p) x < r i) (t : Tendsto r u (𝓝 0)) :
    ∃ p : ∀ i, F i, Tendsto (fun i => dist (g i (p i)) x) u (𝓝 0) := by
  classical
  let p i := if h : ∃ p, dist (g i p) x < r i then h.choose else z i
  refine ⟨p, squeeze_zero' (.of_forall fun _ => dist_nonneg) (h.mono fun i hi => ?_) t⟩
  dsimp only [p]
  rw [dite_eq_left hi]
  exact hi.choose_spec.le


private theorem often {X : Finset Wire → Word} (e : ∀ s, (X s).Placement)
    (he : ∀ s : Finset Wire, (s : Set Wire) ⊆ (e s).range)
    {a} (x : O.space.pred a) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ s in atTop, ∃ p, dist ((emb O (e s)).app p) x < r := by
  obtain ⟨Y, d, q, hq⟩ := O.dense x r hr
  filter_upwards [eventually_ge_atTop d.finite_range.toFinset] with s hs
  obtain ⟨u, hu⟩ := d.exists_pull (e s) (fun _ hw =>
    he s (hs (d.finite_range.mem_toFinset.mpr hw)))
  refine ⟨(B.port u).arrayPP q, ?_⟩
  change dist (O.put (e s) _) x < r
  rw [O.put_port, hu, dist_comm]
  exact hq

private theorem of_dense_filter [RankQuotients.{0}]
    {I : Type} {S : RankPP Mat} {P : I → RankPP Mat}
    {W : ℝ≥0 → S.Window} (l : Filter I) [l.NeBot] (f : ∀ i, (P i).Emb S)
    (dense : ∀ {a} (x : S.pred a) (r : ℝ), 0 < r → ∀ᶠ i in l, ∃ p, dist (f i p) x < r)
    (h : ∀ i, Backed (fun d => (W d).restr (f i).toHom (f i).len_app)) :
    Backed W := by
  let U : UFrame ℝ := ⟨Ultrafilter.of (𝓝[>] 0)⟩
  let V : UFrame I := ⟨Ultrafilter.of l⟩
  let Z := U.bind (fun _ => V)
  refine Backed.of_dense Z (fun i => f i.2) ?_ (fun i => h i.2)
  intro a x
  simp only [← S.dist_eq]
  refine select (fun _ => ⊥) (r := Sigma.fst) ?_ ?_
  · refine U.eventually_bind.mpr (Ultrafilter.of_le _ ?_)
    filter_upwards [eventually_mem_nhdsWithin] with r hr
    exact Ultrafilter.of_le _ (dense x r hr)
  · exact (U.bindFst (fun _ => V)).tendsto.mono_right
      ((Ultrafilter.of_le _).trans nhdsWithin_le_nhds)

theorem backed_band [RankQuotients.{0}] [EvalRank] :
    Backed (fun d => O.band f d) := by
  classical
  choose X e he using fun s : Finset Wire => Word.Placement.exists_cover _ s.finite_toSet
  exact of_dense_filter atTop (fun s => emb O (e s)) (often O e he)
    (fun _ => band_word f O _)

end Strata.Arithmetic
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet
