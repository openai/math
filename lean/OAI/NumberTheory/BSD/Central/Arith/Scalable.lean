module

public import OAI.NumberTheory.BSD.C03.Transport.Defs
public import OAI.NumberTheory.BSD.C03.Strong.Scalable
import OAI.NumberTheory.BSD.C03.Transport.Link
import OAI.NumberTheory.BSD.C03.Slope.Law
import OAI.NumberTheory.BSD.Prob.Law.Limits

/-! # Preservation of scalability by transport -/

noncomputable section

open Filter OAI.NumberTheory.ShaFiniteness Stage
open scoped Topology

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι}
  {A : ι → AC} {B : AC} [∀ i, (A i).Tensor] [B.Tensor]
  (P : Transport u A B)

include P

private theorem key {X : ∀ i, (A i).Bundle} (hn : ∀ i, (X i).Neutral)
    {r : ℝ} (hr : ∀ i, (X i).rank = r)
    (hb : ∀ i, (X i).obj.braid (X i).obj = .refl _) :
    ∃ x : B.Bundle, Nonempty (P.Link X x) ∧ x.rank = r ∧ x.Neutral ∧
      x.obj.braid x.obj = .refl _ := by
  have law : Tendsto (fun i => (X i).law) u (𝓝 ((1 : Law).amp r)) :=
    tendsto_const_nhds.congr fun i => by
      rw [← hr i]
      exact ((X i).neutral_iff_law.mp (hn i)).symm
  have ui : UI u X := law.law_ui
  let x := P.bundle ui
  let l : P.Link X x := P.root ui
  have e : x.rank = r := tendsto_nhds_unique l.tendsto_rank
    (tendsto_const_nhds.congr fun i => (hr i).symm)
  refine ⟨x, ⟨l⟩, e, ?_, (l.obj.rel_braid l.obj).congr_eq (l.obj.tens l.obj).rel_refl hb⟩
  rw [x.neutral_iff_law, e]
  exact tendsto_nhds_unique l.tendsto_law law

public theorem scalable [∀ i, (A i).Scalable] : B.Scalable where
  has r h := by
    let s i := (A i).scaler r h
    obtain ⟨x, ⟨l⟩, hx, nx, bx⟩ := key P (fun i => (s i).neutral_U) (fun i => (s i).rank_U)
      (fun i => (s i).braid_U)
    obtain ⟨y, ⟨m⟩, hy, ny, by'⟩ := key P (fun i => (s i).neutral_V) (fun i => (s i).rank_V)
      (fun i => (s i).braid_V)
    exact ⟨⟨x, y, hx, hy, nx, ny, bx, by', (l.tens m).mapIso P.unit (fun i => (s i).iso)⟩⟩

end OAI.NumberTheory.BSD.AC.Transport
