module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LaunchNews

/-!
# Reading the same shear mark in different gauges

Calculus for passing between the straight past cone, the AP scri chart,
and variations of conformal factor and physical scale.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News

set_option autoImplicit false
noncomputable section

open Set Filter NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

/-- The round and shear tables, with the auxiliary fields allowed to be
chosen separately at each point (e.g. by explicit formulas for their
values and then taking *constant* functions). -/
def Insignia (g : V 4 → Mat 4 4) (Ω : V 4 → ℝ) (z : V 4 → V 4)
    (σ : News) (p : V 4) : Prop :=
  ∃ w v, RoundAt g Ω z w v p ∧ ShearAt g z w v σ p

namespace Insignia

/-- Map of the reading cylinder induced by multiplying physical
lengths by `L`. Takes labels *after* scaling to labels *before*. -/
def old (L : ℝ) (p : V 4) : V 4 := tx (p 0 / L) (sp p)

variable {g g' : V 4 → Mat 4 4} {Ω Ω' : V 4 → ℝ}
  {z z' : V 4 → V 4} {σ σ' : News} {w w' : V 4 → ℝ} {v v' : V 4 → V 4}
  {p : V 4}

class API : Prop where
  /-- Conformal gauge/coordinate change, simultaneously allowing a
  constant change of physical length unit. Metric and factor match
  on the physical side; no vacuum required. -/
  gauge {g g' : V 4 → Mat 4 4} {Ω Ω' : V 4 → ℝ} {z z' : V 4 → V 4}
      {σ σ' : News} {p : V 4}
      {L : ℝ} (hL : 0 < L) (hp : p ∈ cyl)
      {F : V 4 → V 4} {a : V 4 → ℝ}
      (hg : Coord.IsMetricAt 1 g (z p))
      (hg' : Coord.IsMetricAt 1 g' (z' (old L p)))
      (cdΩ : ContDiffAt ℝ 1 Ω (z p)) (cdΩ' : ContDiffAt ℝ 1 Ω' (z' (old L p)))
      (hz : ContDiffAt ℝ 2 z p) (hz' : ContDiffAt ℝ 2 z' (old L p))
      (hF : ContDiffAt ℝ 2 F (z p)) (hd : (jacmat F (z p)).det ≠ 0)
      (ha : ContDiffAt ℝ 1 a (z p)) (hpos : 0 < a (z p)) (h0 : Ω (z p) = 0)
      (pull : z p ∈ closure (interior {x |
        Coord.pullback F g' x = a x ^ 2 • g x ∧ Ω' (F x) = L * a x * Ω x}))
      (face : ∀ᶠ q in 𝓝[cyl] p, F (z q) = z' (old L q))
      (hs : AngularAt σ p) (hs' : AngularAt σ' (old L p))
      (shear : σ p = L • σ' (old L p)) :
    Insignia g Ω z σ p ↔ Insignia g' Ω' z' σ' (old L p)
  /-- Uniqueness of the auxiliary round data at a point. -/
  unique {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z : V 4 → V 4} {p : V 4}
      {w w' : V 4 → ℝ} {v v' : V 4 → V 4}
      (hp : p ∈ cyl) (hs : (g (z p)).IsSymm)
      (hz : DifferentiableAt ℝ z p) (hΩ : DifferentiableAt ℝ Ω (z p))
      (zero : ∀ᶠ q in 𝓝[cyl] p, Ω (z q) = 0)
      (h : RoundAt g Ω z w v p)
      (h' : RoundAt g Ω z w' v' p) :
    w p = w' p ∧ v p = v' p

  /-- Assemble the pointwise marks to a global table. -/
  table {g : V 4 → Mat 4 4} {Ω : V 4 → ℝ} {z : V 4 → V 4} {σ : News}
      (cg : ∀ p ∈ cyl, ContDiffAt ℝ ∞ g (z p))
      (hs : ∀ p ∈ cyl, (g (z p)).IsSymm)
      (hz : ∀ p ∈ cyl, ContDiffAt ℝ ∞ z p)
      (hΩ : ∀ p ∈ cyl, DifferentiableAt ℝ Ω (z p))
      (zero : ∀ p ∈ cyl, Ω (z p) = 0)
      (h : ∀ p ∈ cyl, Insignia g Ω z σ p) :
    ∃ w v, Round g Ω z w v ∧ Shear g z w v σ

export API (gauge unique table)

lemma shearAt [API] (h : Insignia g Ω z σ p)
    (hp : p ∈ cyl) (hs : (g (z p)).IsSymm)
    (hz : DifferentiableAt ℝ z p) (hΩ : DifferentiableAt ℝ Ω (z p))
    (zero : ∀ᶠ q in 𝓝[cyl] p, Ω (z q) = 0)
    (r : RoundAt g Ω z w v p) :
    ShearAt g z w v σ p := by
  obtain ⟨w', v', r', h'⟩ := h
  obtain ⟨hw, hv⟩ := unique hp hs hz hΩ zero r r'
  unfold ShearAt
  rw [hw, hv]
  exact h'

lemma value (h : Insignia g Ω z σ p) (ha : AngularAt σ' p) (e : σ p = σ' p) :
    Insignia g Ω z σ' p := by
  obtain ⟨w, v, r, -, a, he⟩ := h
  exact ⟨w, v, r, ha, a, fun i j => e ▸ he i j⟩

@[simp] lemma old_one (p : V 4) : old 1 p = p := by simp [old]

/-- Version of `gauge` with no length rescaling. -/
lemma gauge₁ [API] (hp : p ∈ cyl) {F : V 4 → V 4} {a : V 4 → ℝ}
    (hg : Coord.IsMetricAt 1 g (z p)) (hg' : Coord.IsMetricAt 1 g' (z' p))
    (cdΩ : ContDiffAt ℝ 1 Ω (z p)) (cdΩ' : ContDiffAt ℝ 1 Ω' (z' p))
    (hz : ContDiffAt ℝ 2 z p) (hz' : ContDiffAt ℝ 2 z' p)
    (hF : ContDiffAt ℝ 2 F (z p)) (hd : (jacmat F (z p)).det ≠ 0)
    (ha : ContDiffAt ℝ 1 a (z p)) (hpos : 0 < a (z p)) (h0 : Ω (z p) = 0)
    (pull : z p ∈ closure (interior {x |
      Coord.pullback F g' x = a x ^ 2 • g x ∧ Ω' (F x) = a x * Ω x}))
    (face : ∀ᶠ q in 𝓝[cyl] p, F (z q) = z' q)
    (hs : AngularAt σ p) :
    Insignia g Ω z σ p ↔ Insignia g' Ω' z' σ p := by
  have h := gauge (z' := z') (Ω := Ω) (Ω' := Ω') (σ := σ) (σ' := σ) (g' := g')
    (F := F) (a := a) zero_lt_one hp hg
  simp only [old_one, one_mul, one_smul] at h
  exact h hg' cdΩ cdΩ' hz hz' hF hd ha hpos h0 pull face hs hs trivial

end Insignia

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.News
