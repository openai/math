module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep.Basic

/-!
# State encoding

Gauge tools relating PEC (the Sweep system) to the unsplit CEFE.
Here the conversions between spatial initial fields and PEC
data are normalized at c = 1.

* `spatialOf` extracts the spatial CEFE fields from a state.
* `stateOf` encodes spatial CEFE fields, inverting the extraction
  (assuming spacelike slicing, and taking ψ = 0).
* `StateAPI`, `DecodeAPI`: recovery error and residual formulas, also useful for
  approximate or formal solutions.

There's also the simpler `encode` of a *full* Raw field (see Basic).
On solutions of the algebraic vacuum constraints these agree; when
there's matter, for initializing from a vacuum-constraint slice it's
important to use only the spatial fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open CEFE Set Filter
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

/-- Spatial fields, independent of time gauge. -/
def spatialOf (s : State) : RawSp :=
  (s.I, s.tr.2, (s.raw 1 0).r.2)

/-- Construct the state with ψ = 0 and the prescribed spatial fields.
This prescription is possible and unique in spacelike slicing. -/
def stateOf (b : RawSp) : State :=
  let tr : Tr := (b.I, b.A)
  let v : Sp3 LorAlg := Classical.epsilon fun v => (spatialOf (tr, join 0 v)).r = b.r
  (tr, join 0 v)

theorem stateOf_I (b : RawSp) : (stateOf b).I = b.I := rfl
theorem stateOf_A (b : RawSp) (a : TAlg) : (stateOf b).A a = join a b.A := rfl
theorem stateOf_ψ (b : RawSp) : (stateOf b).ψ = 0 := rfl

theorem stateOf_spatial_A (u : Raw) : (stateOf u.spatial).A (u.A 0) = u.A := by
  funext i; fin_cases i <;> rfl

theorem stateOf_spatial_cof (u : Raw) : (stateOf u.spatial).cof (u.A 0) = u.cof := by
  unfold State.cof Raw.cof
  rw [stateOf_spatial_A]

/-- Recover the full fields after encoding via spatial fields only. -/
def recode (u : Raw) : Raw := (stateOf u.spatial).raw 1 (u.A 0)

theorem recode_I (u : Raw) : (recode u).I = u.I := rfl
theorem recode_A (u : Raw) : (recode u).A = u.A := stateOf_spatial_A u

class StateAPI : Prop where
  raw_spatial (s : State) (a : TAlg) :
    (s.raw 1 a).spatial = spatialOf s

  spatialOf_stateOf {b : RawSp} {a : TAlg} (h : TimeFrame ((stateOf b).cof a)) :
    spatialOf (stateOf b) = b

  stateOf_spatialOf {s : State} {a : TAlg} (h : TimeFrame (s.cof a)) (hψ : s.ψ = 0) :
    stateOf (spatialOf s) = s

  stateOf_eq_encode {u : Raw} (h : TimeFrame u.cof) (hH : hWedge (legs u.A) u.r = 0) :
    stateOf u.spatial = encode u

  recode_eq_self {u : Raw} (h : TimeFrame u.cof) (hH : hWedge (legs u.A) u.r = 0) :
    recode u = u

  cd_stateOf (k : ℕ∞ω) {b : RawSp} {a : TAlg} (h : TimeFrame ((stateOf b).cof a)) :
    ContDiffAt ℝ k stateOf b

  cd_spatialOf (k : ℕ∞ω) :
    ContDiff ℝ k spatialOf

  /-- Error entirely due to the algebraic H residual. -/
  recode_error :
    ∃ e : Raw × Tri HP → Raw,
      ∀ u : Raw, TimeFrame u.cof →
        (∀ k h, ContDiffAt ℝ k e (u, h)) ∧ e (u, 0) = 0 ∧
          recode u - u = e (u, hWedge (legs u.A) u.r)

export StateAPI (raw_spatial spatialOf_stateOf stateOf_spatialOf stateOf_eq_encode
  recode_eq_self cd_stateOf cd_spatialOf recode_error)

/-- The PEC residual is controlled by the CEFE residual and its derivative. -/
class DecodeAPI : Prop where
  decoded_residual :
    ∃ f : (Raw × Frm Raw) × (Res × Frm Res) → State,
      (∀ s : Raw × Frm Raw, TimeFrame s.1.cof →
        (∀ k b, ContDiffAt ℝ k f (s, b)) ∧ f (s, 0) = 0) ∧
      ∀ (u : V 4 → Raw) (p : V 4), ContDiffAt ℝ 2 u p → TimeFrame (u p).cof →
        let R := fun q => unsplitAt u q 0
        let P : Problem := { a := fun q => (u q).A 0 }
        P.resid (fun q => stateOf (u q).spatial) p =
          f ((u p, parts u p), (R p, parts R p))

export DecodeAPI (decoded_residual)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Sweep
