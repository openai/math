module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse.Transport
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Rig.Pulse.Cell
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse

/-!
# Synthetic operator estimates: interface

Through all standard orders in an auxiliary parameter (jointly with
spatial variables), at a single point `(p,z)`. See `Cell` and
`Transport` (and `Coeff` for coefficient formulas).

-/

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Rig SmoothBranching.Rig.Pulse

open SmoothBranching.Ultra Matrix Filter Set SmoothBranching.EAlg SmoothBranching.Render SmoothBranching.Cyl
open scoped Topology ContDiff Matrix.Norms.Elementwise SmoothBranching.FastInstances SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.FastInstances.Normed

sb_fix_matrix

local notation "H" => Ten ℝ
local notation "X" => V 4

local notation "N" => V 3

section

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- A coframe of scale α, regular at spatial scale l. -/
structure Sturdy (b : Budget) (l α : Hy ℝ) (S : Hy (P → Co)) (p : Hy P) (z : Hy X) : Prop where
  size : Ev (0 < α)
  width : Ev (0 < l)
  cell : Cell b l α S p z
  det : Ev ((S p z).det ≠ 0)
  inv : ‖(S p z)⁻¹‖ ≲[b] α⁻¹

/-- Operator estimates for a sturdy coframe. -/
structure Rates (b : Budget) (l α : Hy ℝ) (S : Hy (P → Co)) (p : Hy P) (z : Hy X) : Prop where
  principal' (i j : Ix) :
    Cell b l (α^2)⁻¹ (fun q x => Pulse.principal (S q x) i j) p z
  one (i : Ix) :
    Cell b l (α^2 * l)⁻¹ (fun q => lowerOne (S q) i) p z
  zero :
    Cell b l (α^2 * l^2)⁻¹ (fun q => lowerZero (S q)) p z
  lin {A : Hy ℝ} {f : Hy (P → Fabric)} (hf : Cell b l A f p z) :
    Cell b l (A / (α^2 * l^2)) (fun q => Lin (S q) (f q)) p z
  top {A B : Hy ℝ} {f : Hy (P → Fabric)} {s : Hy (P → X → ℝ)}
      (hs : Cell b l B s p z) (hf : Cell b l A f p z) :
    Cell b l (A * B / (α^2 * l^2)) (fun q => TOp (S q) (s q) (f q)) p z
  lead' {A : Hy ℝ} {ξ : Hy (P → X → X)} (hξ : Cell b l A ξ p z) :
    Cell b l (A^2 / α^2) (fun q x => lead (S q x) (ξ q x)) p z
  flux' {A : Hy ℝ} {ξ : Hy (P → X → X)} (hξ : Cell b l A ξ p z) (i : Ix) :
    Cell b l (A / α^2) (fun q x => flux (S q x) (ξ q x) i) p z
  side {w : Hy (P → X → N)} (hw : Cell b l 1 w p z)
      (ha : Ev (TracksRay (S p z) (w p z))) :
    Cell b l (α^2) (fun q x => sidecar (S q x) (w q x)) p z

variable {I : Type} [TopologicalSpace I]

/-- Parametric continuity rules, same operators. -/
structure Sails (K : Hy (Set I)) (S : Hy (I → P → Co)) (t : Hy I)
    (p : Hy P) (z : Hy X) : Prop where
  principal' (i j : Ix) : Both K (fun u q x => Pulse.principal (S u q x) i j) t p z
  one (i : Ix) : Both K (fun u q => lowerOne (S u q) i) t p z
  zero : Both K (fun u q => lowerZero (S u q)) t p z
  lin {f : Hy (I → P → Fabric)} (hf : Both K f t p z) :
    Both K (fun u q => Lin (S u q) (f u q)) t p z
  top {f : Hy (I → P → Fabric)} {s : Hy (I → P → X → ℝ)}
      (hs : Both K s t p z) (hf : Both K f t p z) :
    Both K (fun u q => TOp (S u q) (s u q) (f u q)) t p z
  lead' {ξ : Hy (I → P → X → X)} (hξ : Both K ξ t p z) :
    Both K (fun u q x => lead (S u q x) (ξ u q x)) t p z
  flux' {ξ : Hy (I → P → X → X)} (hξ : Both K ξ t p z) (i : Ix) :
    Both K (fun u q x => flux (S u q x) (ξ u q x) i) t p z
  side {w : Hy (I → P → X → N)} (hw : Both K w t p z)
      (ha : Ev (TracksRay (S t p z) (w t p z))) :
    Both K (fun u q x => sidecar (S u q x) (w u q x)) t p z

end

class Calibrated : Prop where
  rates {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
      {b l α} {S : Hy (P → Co)} {p z}
      (hs : Sturdy b l α S p z) : Rates b l α S p z
  sails {I P : Type} [TopologicalSpace I] [NormedAddCommGroup P] [NormedSpace ℝ P]
      {K : Hy (Set I)} {S : Hy (I → P → Co)} {t : Hy I} {p : Hy P} {z : Hy X}
      (hs : Both K S t p z) (ht : Ev (t ∈ K)) (hd : Ev ((S t p z).det ≠ 0)) :
      Sails K S t p z

namespace Sturdy
open scoped SmoothBranching.Ultra.Grow

export Calibrated (rates)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {b : Budget} {l α : Hy ℝ} {S : Hy (P → Co)} {p : Hy P} {z : Hy X}
  (hs : Sturdy b l α S p z)
include hs

lemma sound : Ev (Sound (S p) z) :=
  ((hs.cell.fix.cd hs.width 3).and hs.det).mono fun h => ⟨h.1,h.2⟩

lemma shrink {c : Hy ℝ} (hc : Ev (0 < c)) (h : c ≲[b] l) : Sturdy b c α S p z :=
  ⟨hs.size,hc,hs.cell.shrink hs.width h,hs.det,hs.inv⟩

lemma changeSize {a : Hy ℝ} (ha : Ev (0 < a)) (h : α ≐[b] a) : Sturdy b l a S p z :=
  ⟨ha, hs.width, hs.cell.mono h.1, hs.det, by ugrow [h, hs.inv]⟩

lemma mono_budget {c : Budget} (hb : b ≤ c) : Sturdy c l α S p z :=
  ⟨hs.size,hs.width,hs.cell.mono_budget hb,hs.det,hs.inv.mono hb⟩

end Sturdy

namespace Both
open SmoothBranching.Rig.Pulse.Both
export Calibrated (sails)
end Both

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Rig.Pulse
