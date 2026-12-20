module

public import OAI.NumberTheory.BSD.C04.D.Finish.Raw
public import OAI.NumberTheory.BSD.C04.D.Finish.DCut
public import OAI.NumberTheory.BSD.C03.Transport.Place

/-! # Dual overlap under transport -/

open OAI.NumberTheory.ShaFiniteness Stage Obj OAI.NumberTheory.HeckeWeil.AR Filter
open scoped OAI.NumberTheory.HeckeWeil.AR.DualLen Topology

namespace OAI.NumberTheory.BSD.AC.Transport

variable {ι : Type*} {u : Ultrafilter ι} {A : ι → AC} {B : AC}
  [∀ i, (A i).Tensor] [B.Tensor] {P : Transport u A B}
  {v : ∀ i, (A i).Place} {w : B.Place}
  {X : ∀ i, (A i).Bundle} {x : B.Bundle}
  {U V : ∀ i, (X i).DCut} {a b : x.DCut}

public theorem PlaceLink.tendsto_dualOverlap
    (hv : P.PlaceLink v w) (l : P.Link X x) (t : ℝ)
    (ha : l.fiber.relDCut U a) (hb : l.fiber.relDCut V b) :
    Tendsto (fun i => (v i).dualOverlap t (X i) (U i) (V i)) u
      (𝓝 (w.dualOverlap t x a b)) := by
  have h := (hv.spec t l ha.undual).sup (hv.spec t l hb.undual)
  unfold Place.dualOverlap
  rw [← h.eq]
  exact ((P.tendsto_degree (P.up (l.red hv.bare t))).sub (P.tendsto_dlen _ _)).div
    hv.tendsto_n w.n_pos.ne'

end OAI.NumberTheory.BSD.AC.Transport
