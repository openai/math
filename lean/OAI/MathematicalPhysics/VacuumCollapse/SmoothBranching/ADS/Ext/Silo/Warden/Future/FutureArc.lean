module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future.Future
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary

/-!
# Analyticity and representatives of the root
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future

set_option autoImplicit false

public section

noncomputable section

open ZoomCalc

open scoped Matrix
open Ultra
open OpticK (root rootR)

variable [Zoom]

theorem arc [ArcTheory] [ElemTheory] {g : K → KMat 4 4} {p : K → KV 3}
    (hi : Arc (fun t => (g t)⁻¹)) (hp : Arc p)
    (h : ∀ t ∈ delta, Healthy (g t)) (e : ∀ t ∈ delta, ExactPrice 0 (p t)) :
    Arc (fun t => root (g t) (p t)) := by
  have ha : Arc (fun t => A (g t)) := hi.entry 0 0
  have hx : Arc (fun t => ktx 0 (p t)) := (Arc.const _).ktx hp
  have hv (i) : Arc (fun t => ((g t)⁻¹ *ᵥ ktx 0 (p t)) i) :=
    Arc.sum (s := Finset.univ) fun j _ => (hi.entry i j).mul (hx.apply j)
  have hb : Arc (fun t => B (g t) (p t)) := hv 0
  have hc : Arc (fun t => C (g t) (p t)) :=
    Arc.sum (s := Finset.univ) fun j _ => (hx.apply j).mul (hv j)
  have hd : Arc (fun t => D (g t) (p t)) := (hb.pow 2).sub (ha.mul hc)
  have d t ht := D_exact (h t ht) (e t ht)
  have d0 := d 0 zero_mem_delta
  have s := hd.sqrt d0.low (fun t ht => (d t ht).price.sub d0.price)
  exact (hb.sub s).div ha (fun t ht => (A_exact (h t ht)).price) (A_exact (h 0 zero_mem_delta)).low

theorem reads {g : KMat 4 4} {p : KV 3} {g' : Hy (Mat 4 4)} {p' : Hy (V 3)}
    (h : Healthy g) (hi : Reads g⁻¹ g'⁻¹) (hp : Reads p p') :
    Reads (root g p) (rootR g' p') := by
  have hx := Reads.zero.ktx hp
  have hv := hi.mulVec hx
  have ha := hi.entry 0 0
  have hb := hv.apply 0
  have hc : Reads (C g p) (tx 0 p' ⬝ᵥ (g'⁻¹ *ᵥ tx 0 p')) := by
    unfold C quadForm dotProduct
    exact Reads.sum fun i _ => (hx.apply i).mul (hv.apply i)
  exact (hb.sub (((hb.pow 2).sub (ha.mul hc)).sqrt)).div ha h.time_neg.ne

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Silo.Warden.Future
