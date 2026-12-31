module

public import OAI.Analysis.AsymptoticField.AnalyticDisc.RestrictedRegularity

/-!
# Building boxes from closed disk conditions

Common device for trial sets in Paper II's nested fixed-point schemes.
`IsTest p` means that `p` describes a closed disk (module over the
valuation ring). Combine tests using `.and`, `.all`, and preimages
`.map` under continuous linear transformations. Then `.box` asks for
a separate uniform bound on the trial set.

For example `(hp.prod hq).iff ...` to describe the trial set using
independent conditions on the components. Sometimes `apply` / anonymous
dot notation needs help seeing that a condition depends only on a
component; write e.g. `hp.fst` rather than `.fst hp`.
-/

open OAI.Analysis.AsymptoticField.AnalyticDisc
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public section

namespace HarmonicTransfer
open Analysis.AsymptoticField Set

variable [Scale]
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace 𝓡 X]
variable [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]

/-- The solution set is a closed disk. -/
structure IsTest (p : X → Prop) : Prop where
  disk : IsDisk {x | p x}
  closed : IsClosed {x | p x}

namespace IsTest

variable {p q : X → Prop} {r : Y → Prop}

theorem box (hp : IsTest p) (C : ℝ) (h : ∀ x, p x → ‖x‖ ≤ C) :
    IsBox {x | p x} :=
  ⟨hp.disk, hp.closed, isBounded_iff_forall_norm_le.mpr ⟨C, h⟩⟩

theorem iff (hp : IsTest p) (h : ∀ x, q x ↔ p x) : IsTest q :=
  (funext fun x => propext (h x)) ▸ hp

theorem and (hp : IsTest p) (hq : IsTest q) : IsTest fun x => p x ∧ q x :=
  ⟨hp.disk.inter hq.disk, hp.closed.inter hq.closed⟩

theorem all {ι : Sort*} {P : ι → X → Prop} (h : ∀ i, IsTest (P i)) :
    IsTest fun x => ∀ i, P i x where
  disk := by
    rw [ofPred_forall]
    exact IsDisk.iInter fun i => (h i).disk
  closed := by
    rw [ofPred_forall]
    exact isClosed_iInter fun i => (h i).closed

theorem norm_le [IsUltrametricDist X] {a : ℝ} (h : 0 ≤ a) :
    IsTest (fun x : X => ‖x‖ ≤ a) := by
  have : IsTest (fun x : X => x ∈ Metric.closedBall 0 a) :=
    ⟨.closedBall h, Metric.isClosed_closedBall⟩
  exact this.iff fun _ => mem_closedBall_zero_iff.symm

theorem eq (L M : X →L[𝓡] Y) : IsTest (fun x => L x = M x) where
  closed := isClosed_eq L.continuous M.continuous
  disk :=
    let S := L.toLinearMap.eqLocus M.toLinearMap
    ⟨S.zero_mem, fun _ _ => S.add_mem, fun _ _ _ => S.smul_mem _⟩

theorem eq_zero : IsTest (fun x : X => x = 0) :=
  .eq (.id _ _) 0

theorem star [StarRing 𝓡] [TrivialStar 𝓡]
    [StarAddMonoid X] [ContinuousStar X] [StarModule 𝓡 X] :
    IsTest (fun x : X => star x = x) :=
  .eq (starL' 𝓡).toContinuousLinearMap (.id _ _)

theorem map (hr : IsTest r) (f : X →L[𝓡] Y) : IsTest fun x => r (f x) :=
  ⟨hr.disk.preimage f, hr.closed.preimage f.continuous⟩

theorem prod (hp : IsTest p) (hr : IsTest r) :
    IsTest (fun x : X × Y => p x.1 ∧ r x.2) :=
  ⟨hp.disk.prod hr.disk, hp.closed.prod hr.closed⟩

theorem fst (hp : IsTest p) : IsTest (fun x : X × Y => p x.1) :=
  hp.map (ContinuousLinearMap.fst 𝓡 X Y)

theorem snd (hr : IsTest r) : IsTest (fun x : X × Y => r x.2) :=
  hr.map (ContinuousLinearMap.snd 𝓡 X Y)

theorem cmap [NormedSpace 𝓒 X] [NormedSpace 𝓒 Y]
    [IsScalarTower 𝓡 𝓒 X] [IsScalarTower 𝓡 𝓒 Y]
    (hr : IsTest r) (f : X →L[𝓒] Y) : IsTest fun x => r (f x) :=
  hr.map (f.restrictScalars 𝓡)

theorem apply {ι : Type*} [Fintype ι] (hp : IsTest p) (i : ι) :
    IsTest (fun x : ι → X => p (x i)) :=
  hp.map (ContinuousLinearMap.proj i : (ι → X) →L[𝓡] X)

end IsTest
end HarmonicTransfer

end

end OAI.MathematicalPhysics.NavierStokes
