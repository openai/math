module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Skylark.Arise
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Spec.Shelf
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark.Flight
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.SAC.Reverse

/-!
# Assemble with Ports
-/

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
open BSDSpec Skylark SAC
open P3.Spec P4.Spec

set_option smartUnfolding false
attribute [local instance 2000] Preorder.smallCategory

theorem subordinate {u} {J : P2.Joint u} {j} (h : Mirrors J j) :
    Subordinate J.W J.j j where
  sensor d x := (h.sensor _ d x).mp
  jet s x := by
    obtain ⟨y, hy⟩ := h.jet s x
    refine ⟨y, fun d i t => ?_⟩
    simp only [cylinder, probe, hy]
    rfl

public theorem applies_arise {w : Ports.Word} (h : Applies w) : Arise w := by
  refine ⟨jointTheorem, menu.j, fun _ A ha hc b hb => ?_⟩
  obtain rfl := ha.weights_eq
  obtain ⟨J, hf, j, m, rfl⟩ := ha.reverse hc ⟨_, Ultrafilter.of_le _⟩
  have hj := subordinate m
  let G : P2.SensorAtlas := ⟨_, J, b, hb⟩
  have aligned : Aligned G j := fun d x => m.sensor _ d x
  obtain ⟨_, good⟩ := G.exists_best
  refine ⟨_, mechanics aligned, ⟨_, (best aligned).mpr good⟩, fun d hd => ?_⟩
  have best' := (best aligned).mp hd
  refine ⟨_, stamped_ear _, echoes _ best'.toLaw, allAxes hf hj best', fun hb₀ r => ?_⟩
  obtain ⟨B, hr, hy⟩ := perch hf hj best' hb₀ r
  refine ⟨_, _, _, _, _, rfl, h B _ ⟨ha.toSolution, hy, ?_⟩, rfl, hr⟩
  intro b' hb'
  let F : P2.SensorAtlas := ⟨_, J, b', hb'⟩
  obtain ⟨_, hg⟩ := F.exists_best
  obtain ⟨_, -, delivers, -⟩ := allAxes hf hj hg
  exact ⟨_, delivers⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Skylark
