module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Laurent.Pointed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Pointed.Pointed
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Spec.BaseSite

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec

open BSDSpec.Laurent Filter Topology Probe

public theorem pointedSites : PointedSites := by
  intro C _ _ _ _ δ h i p l u hu
  let v : Pointed.Value C := ⟨δ,h,i _ _,p,l _ _⟩
  have := v.saturated u hu
  let B : (v.tests u).Stone :=
    { X := fun _ => Unit
      fwd := fun _ => .id _
      fwd_id := fun _ => rfl
      fwd_comp := fun _ _ => rfl }
  refine ⟨P3.Spec.site B, ⟨{
    seq := ⟨Up.val, @Up.mkObj v.realDim.probe u 1, fun _ => rfl, fun _ => rfl⟩
    join := Up.arrow
    onto := fun _ _ f => ⟨_, Up.arrow_run f⟩
    join_eq := fun _ _ => Up.arrow_eq
    id := fun _ => rfl
    comp := Up.arrow_comp
    silent := Up.silent_arrow
    loss := ?_
  }⟩⟩
  intro X Y a
  change Tendsto _ (u : Filter ℕ) (𝓝 ((v.tests u).loss (Up.arrow a)))
  rw [Up.loss_arrow]
  apply (Up.tendsto_scale _ _ _).congr
  intro n
  simp
  rfl

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec
