module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World.BoxMatch
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorPathAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSpaceIso
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManScalar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced

/-!
# Causality in a coordinate box

Convenience lemmas at chamber interfaces. Pointwise `BoxMatch` suffices
to transfer paths, including paths staying inside a chamber.
-/

@[expose] public section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World

set_option autoImplicit false

open Set
open scoped Matrix

variable {M : Mfd 4} {g : Lor M} {e : OpenPartialHomeomorph M (V 4)}
  {C : Set (V 4)} {S : Set M} {a : V 4 → Mat 4 4}

theorem IsBox.chart_one (h : IsBox S C e) : IsChart M 1 e :=
  h.chart.of_le (by simp)

namespace BoxMatch

variable (k : BoxMatch g e C a) (h : IsBox S C e) {x y : M} {p q v : V 4}
include k h

theorem causal_iff (hx : x ∈ S) :
    (Lor.ofSlice a).causal (e x) (jac M (flat 4) e x *ᵥ v) ↔ g.causal x v := by
  rw [Lor.causal, ← k (h.mapsTo hx)]
  exact (g.isoEmb_chart₁ h.chart_one).causal_iff (h.source hx)

theorem causal_symm_iff (hp : p ∈ C) :
    g.causal (e.symm p) (jac (flat 4) M e.symm p *ᵥ v) ↔ (Lor.ofSlice a).causal p v := by
  unfold Lor.causal
  rw [← k hp]
  exact (g.isoEmb_chart_symm₁ h.chart_one).causal_iff (h.target hp)

theorem time_iff (hx : x ∈ S) :
    (Lor.ofSlice a).time (e x) (jac M (flat 4) e x *ᵥ v) ↔ g.time x v := by
  rw [Lor.time, ← k (h.mapsTo hx)]
  exact (g.isoEmb_chart₁ h.chart_one).time_iff (h.source hx)

theorem time_symm_iff (hp : p ∈ C) :
    g.time (e.symm p) (jac (flat 4) M e.symm p *ᵥ v) ↔ (Lor.ofSlice a).time p v := by
  unfold Lor.time
  rw [← k hp]
  exact (g.isoEmb_chart_symm₁ h.chart_one).time_iff (h.target hp)

theorem sliced (hp : p ∈ C)
    (hg : (g.cone (e.symm p)).Good)
    (ht : g.TemporalAt (fun x => e x 0) (e.symm p)) : Sliced (a p) := by
  rw [← k.mat hp]
  refine ((g.isoEmb_chart_symm₁ h.chart_one).good (h.target hp) hg).sliced ?_
  have hx := e.map_target (h.target hp)
  have hc := (g.isoEmb_chart₁ h.chart_one).temporal_iff hx (p := Pi.single 0 1)
  rw [e.right_inv (h.target hp), Matrix.mulVec_transpose, Matrix.single_one_vecMul] at hc
  refine hc.mp ?_
  have hj := hasJacAt_pi.mp ((h.chart_one.cdAt hx).hasJacAt le_rfl) 0
  intro v hv he
  have hh := ht.pos v hv he
  rw [hj.jac] at hh
  exact hh

variable [Lor.PathTheory] {I : Set ℝ} {c : ℝ → M} {d : ℝ → V 4}

theorem causal (hxy : g.Causal S x y) :
    (Lor.ofSlice a).Causal C (e x) (e y) :=
  hxy.map h.mapsTo
    (fun _ hx => h.chart_one.cdAt (h.source hx))
    (fun _ hx _ => (k.causal_iff h hx).mpr)

theorem causal_symm (hpq : (Lor.ofSlice a).Causal C p q) :
    g.Causal S (e.symm p) (e.symm q) :=
  hpq.map h.mapsTo_symm
    (fun _ hp => h.chart_one.symm_cdAt (h.target hp))
    (fun _ hp _ => (k.causal_symm_iff h hp).mpr)

theorem chron (hxy : g.Chron S x y) :
    (Lor.ofSlice a).Chron C (e x) (e y) :=
  hxy.map h.mapsTo
    (fun _ hx => h.chart_one.cdAt (h.source hx))
    (fun _ hx _ => (k.time_iff h hx).mpr)

theorem chron_symm (hpq : (Lor.ofSlice a).Chron C p q) :
    g.Chron S (e.symm p) (e.symm q) :=
  hpq.map h.mapsTo_symm
    (fun _ hp => h.chart_one.symm_cdAt (h.target hp))
    (fun _ hp _ => (k.time_symm_iff h hp).mpr)

theorem causalOn (hc : g.CausalOn c I) (hS : MapsTo c I S) :
    (Lor.ofSlice a).CausalOn (e ∘ c) I :=
  hc.map
    (fun _ ht => h.chart_one.cdAt (h.source (hS ht)))
    (fun _ ht _ => (k.causal_iff h (hS ht)).mpr)

theorem causalOn_symm (hd : (Lor.ofSlice a).CausalOn d I) (hC : MapsTo d I C) :
    g.CausalOn (e.symm ∘ d) I :=
  hd.map
    (fun _ ht => h.chart_one.symm_cdAt (h.target (hC ht)))
    (fun _ ht _ => (k.causal_symm_iff h (hC ht)).mpr)

end BoxMatch

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.World
