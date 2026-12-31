module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.NP.Rig
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old.Collar.Collar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorLorentz

/-!
# Past fields (in old units)

A filling lives on the same straight-cone rig as the reference solution.
It has conformal-solution data through to null infinity, divided curvature
away from the vertex, and an exact incoming prescription in the early-normalized
Bondi marking of the reference (same zeroth-order metric on the cone).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open SmoothBranching

open Set Filter SmoothBranching.NP
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise

structure Filling extends Cartan.Cap where
  shear : News
  f : News

namespace Filling

variable (b : Filling)

def collar (z : V 4 → V 4) (U : Set (V 4)) : News.Collar :=
  ⟨U, b.g, b.Ω, z⟩

def lor : Lor (SmoothBranching.flat 4) := .ofSlice b.physical

def data (r : Rig) : Data := b.lor.data r.σ

/-- Normalized centered filling. -/
def Center (r : Rig) : Prop := b.g = r.g0 ∧ b.Ω = r.Ω0

/-- The marking `z` stays fixed as we perturb fillings. -/
structure Good (r : Rig) (z : V 4 → V 4) : Prop where
  chart : ∃ U, (b.collar z U).Valid b.f ∧ interior r.K ⊆ (b.collar z U).body
  temporal (p) : p ∈ r.K → r.F p ≤ 0 →
    (Cone.ofSlice (b.g p)).temporal (fun i => -pd i r.F p)
  face {p} : p ∈ scri → b.g p = r.g0 p ∧ fderiv ℝ b.Ω p = fderiv ℝ r.Ω0 p
  cd_d {p} : p ∈ r.K → p ≠ 0 → ∀ᶠ y in 𝓝 p, ContDiffAt ℝ ∞ b.d y
  divided {p} : p ∈ r.K → p ≠ 0 → Coord.weyl b.g p = b.Ω p • b.d p
  frame : ∃ w v, News.Round b.g b.Ω z w v ∧ News.Shear b.g z w v b.shear
  smooth_shear : b.shear.Smooth
  smooth_news : b.f.Smooth
  primitive : News.Primitive b.shear b.f
  data_vac : (b.data r).SmoothVac

namespace Good

variable {b} {r : Rig} {z : V 4 → V 4} (h : b.Good r z)

/-- Past neighborhood suitable for the collar properties. -/
def U := h.chart.choose

lemma valid : (b.collar z h.U).Valid b.f :=
  h.chart.choose_spec.1

lemma in_body : interior r.K ⊆ (b.collar z h.U).body :=
  h.chart.choose_spec.2

lemma regular {p} (hp : p ∈ h.U) :
    Coord.IsMetricAt ∞ b.g p ∧ ContDiffAt ℝ ∞ b.Ω p := by
  have hu := h.valid.isOpen.mem_nhds hp
  exact ⟨⟨h.valid.cdG.contDiffAt hu,
    mem_of_superset hu (fun _ hy => (h.valid.sliced _ hy).isSymm),
    (h.valid.sliced _ hp).det_ne⟩, h.valid.cdΩ.contDiffAt hu⟩

end Good

/-- Boundary-target jet convergence after a high even ramification of the
one-sided coordinate. Not needed at the cone vertex itself. -/
def ram (m : ℕ) (x : V 4) : V 4 := tx (rad (sp x) + x 0 ^ m) (sp x)

structure Conv (r : Rig) {ι : Type} (l : Filter ι) (u : ι → Filling)
    (b : Filling) : Prop where
  bulk (z) : z ∈ interior r.K →
    TendsCAt ∞ l (fun i => (u i).g) b.g z ∧
    TendsCAt ∞ l (fun i => (u i).Ω) b.Ω z ∧
    TendsCAt ∞ l (fun i => (u i).d) b.d z
  face (k m : ℕ) : 4*k+4 ≤ m → Even m →
    ∀ x : V 4, x 0 = 0 → sp x ≠ 0 → ram m x ∈ scri →
    TendsCAt k l (fun i => Collar.pack (u i).toCap ∘ ram m) (Collar.pack b.toCap ∘ ram m) x

variable {b} {r : Rig}

lemma Conv.reindex {ι ι' : Type} {l : Filter ι} {l' : Filter ι'}
    {u : ι → Filling} {a : ι' → ι}
    (h : Conv r l u b) (ha : Tendsto a l' l) :
    Conv r l' (fun i => u (a i)) b where
  bulk z hz :=
    let ⟨hg, hΩ, hd⟩ := h.bulk z hz
    ⟨hg.reindex ha, hΩ.reindex ha, hd.reindex ha⟩
  face k m hm he x ht hs hx :=
    (h.face k m hm he x ht hs hx).reindex ha

end Filling

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Old
