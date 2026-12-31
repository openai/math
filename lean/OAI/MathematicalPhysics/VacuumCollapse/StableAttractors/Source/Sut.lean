module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Run
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Local ODE and seam tools

* linearization of a family of trajectories
* integration of linearized germs to such a family via the flow
* stitching a trajectory across a period seam
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Sut

set_option autoImplicit false
open scoped Accelerate FastAdditive

@[expose] public section
noncomputable section

open scoped Est

open Ode Set Topology Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞} {t : ℝ} {x : E}

/-- Coordinates parameter × time × state. -/
def field (v : ℝ × ℝ × E → E) (a t : ℝ) (x : E) := v (a, t, x)

lemma linearize {v : ℝ × ℝ × E → E} {S : ℝ → ℝ → E}
    (hS : CAt 2 (Function.uncurry S) (0, t))
    (hv : CAt 1 v (0, t, S 0 t))
    (ho : ∀ᶠ a in 𝓝 0, HasDerivAt (S a) (v (a, t, S a t)) t) :
    let d u := deriv (fun a => S a u) 0
    HasDerivAt d (fderiv ℝ v (0, t, S 0 t) (1, 0, d t)) t := by
  intro d
  have hd : Run 0 (fun a => S a t) (S 0 t) (d t) :=
    Run.here (hS.left.diff (by decide)).hasDerivAt
  have hc : CAt 1 d t :=
    (hS.pd_fst () (by decide)).right
  suffices deriv d t = fderiv ℝ v (0, t, S 0 t) (1, 0, d t) by
    rw [← this]; exact hc.diff1.hasDerivAt
  calc
    _ = deriv (fun a => deriv (S a) t) 0 := (fderiv_interchange S hS 1 1).symm
    _ = deriv (fun a => v (a, t, S a t)) 0 :=
      EventuallyEq.deriv_eq (ho.mono fun _ h => h.deriv)
    _ = _ :=
      (((Run.here (hasDerivAt_id' 0)).pair ((Run.const t).pair hd)).map hv.diff1).der.deriv

lemma unique_germ {v : ℝ → E → E} {y z : ℝ → E}
    (hy : ∀ᶠ u in 𝓝 t, HasDerivAt y (v u (y u)) u)
    (hz : ∀ᶠ u in 𝓝 t, HasDerivAt z (v u (z u)) u)
    (he : y t = z t)
    (hr : Regular v t (y t)) :
    y =ᶠ[𝓝 t] z := by
  have hc := hy.self_of_nhds.continuousAt
  have hae := (continuousAt_id.prodMk hc).eventually hr.eventually
  obtain ⟨a, b, ht, h⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hae.and (hy.and hz))
  have hy' : Sol v y (Ioo a b) := by
    intro u hu
    exact ⟨(h hu).1, (h hu).2.1.hasDerivWithinAt⟩
  exact (hy'.unique' (fun _ hu => (h hu).2.2.hasDerivWithinAt)
    ordConnected_Ioo ht he).eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)

lemma integrate [CompleteSpace E] {v : ℝ × ℝ × E → E} {y d : ℝ → E}
    (hv : CAt k v (0, t, y t)) (hk : 2 ≤ k)
    (hy : ∀ᶠ u in 𝓝 t, HasDerivAt y (v (0, u, y u)) u)
    (hd : ∀ᶠ u in 𝓝 t, HasDerivAt d (deriv (fun a => v (a, u, y u + a • d u)) 0) u) :
    let S a u := flow (field v a) t u (y t + a • d t)
    CAt k (Function.uncurry S) (0, t) ∧
    (∀ᶠ q in 𝓝 (0, t), HasDerivAt (S q.1) (v (q.1, q.2, S q.1 q.2)) q.2) ∧
    (∀ᶠ u in 𝓝 t, S 0 u = y u ∧ HasDerivAt (fun a => S a u) (d u) 0) := by
  intro S
  have hv₂ := hv.lower hk
  have hv₁ := hv₂.lower (by decide : 1 ≤ (2 : ℕ∞))
  have h0 : Flows (field v 0) t t (y t) :=
    (regular_of_contDiffAt hv₁.right (by decide)).flows
  obtain ⟨hsol, he⟩ := contDiffAt_flow_param (le_trans (by decide) hk) h0 (by
    intro u hu
    simp only [uIcc_self, mem_singleton_iff] at hu
    rw [hu, flow_self]; exact hv)
  let I (p : ℝ × ℝ) := (p.1, t, p.2, y t+p.1 • d t)
  have hi : CAt k I (0, t) := by unfold I; est
  have hi₀ : I (0, t) = (0, t, t, y t) := by simp [I]
  rw [← hi₀] at hsol he
  have hs : CAt k (Function.uncurry S) (0, t) := hi.thenPost hsol
  have ho : ∀ᶠ q in 𝓝 (0, t), HasDerivAt (S q.1) (v (q.1, q.2, S q.1 q.2)) q.2 :=
    (hi.continuousAt.eventually he).mono fun _ h => h.hasDerivAt
  refine ⟨hs, ho, ?_⟩
  -- The given pair (y,d) and the base/variation pair of S both solve the prolonged ODE W.
  have init : Run 0 (fun a => S a t) (y t) (d t) :=
    (Run.line ..).cong (Eventually.of_forall fun _ => flow_self.symm)
  let d' u := deriv (fun a => S a u) 0
  let W (u : ℝ) (p : E × E) := (v (0, u, p.1), fderiv ℝ v (0, u, p.1) (1, 0, p.2))
  have wr : CAt 1 (Function.uncurry W) (t, y t, d t) := by
    unfold W Function.uncurry
    have := hv₂.fderiv_c (by decide : 1+1 ≤ (2 : ℕ∞))
    est
  have ht : Tendsto (fun u => (0, u)) (𝓝 t) (𝓝 ((0 : ℝ), t)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he := ht.eventually ((hs.lower hk).ev (by decide))
  suffices (fun u => (y u, d u)) =ᶠ[𝓝 t] (fun u => (S 0 u, d' u)) by
    filter_upwards [this.symm, he] with u hu hc
    rcases Prod.mk.inj hu with ⟨e, e'⟩
    exact ⟨e, e' ▸ (hc.left.diff (by decide)).hasDerivAt⟩
  refine unique_germ (v := W) ?_ ?_ (Prod.ext init.eq.symm init.der.deriv.symm)
    (regular_of_contDiffAt wr (by decide))
  · have hc : ContinuousAt (fun u => ((0 : ℝ), u, y u)) t :=
      continuousAt_const.prodMk (continuousAt_id.prodMk hy.self_of_nhds.continuousAt)
    filter_upwards [hy, hd, hc.eventually (hv₁.ev (by decide))] with u hyu hdu hcu
    have path := (Run.here (hasDerivAt_id' 0)).pair ((Run.const u).pair (Run.line (y u) (d u)))
    rw [(path.map hcu.diff1).der.deriv] at hdu
    exact hyu.prodMk hdu
  · have hc : Tendsto (fun u => (0, u, S 0 u)) (𝓝 t) (𝓝 ((0 : ℝ), t, y t)) := by
      rw [← init.eq]
      exact tendsto_const_nhds.prodMk_nhds <| tendsto_id.prodMk_nhds hs.right.continuousAt
    filter_upwards [ht.eventually ho.eventually_nhds, he,
      hc.eventually (hv₁.ev (by decide))] with u huo hue hcu
    exact huo.self_of_nhds.prodMk (linearize hue hcu
      ((continuousAt_id.prodMk continuousAt_const).eventually huo))

variable {v : ℝ → E → E} {L : ℝ}

lemma stitch (hv : Function.Periodic v L) (hl : 0 < L)
    (hf : Flows v 0 L x) (he : flow v 0 L x = x) :
    (∀ t, Flows v 0 t x) ∧ Function.Periodic (fun t => flow v 0 t x) L := by
  have e (u) : Flows v 0 u x ↔ Flows v L u x := by
    conv => rhs; rw [← he]
    exact ⟨hf.change, hf.trans⟩
  have pe : Function.Periodic (fun u => Flows v 0 u x) L := by
    intro u
    exact propext ((e _).trans (by simpa using flows_shift (x := x) (s := 0) (t := u) hv))
  have all (u) : Flows v 0 u x := by
    obtain ⟨y, hy, eq⟩ := pe.exists_mem_Ico hl u 0
    rw [zero_add] at hy
    exact eq.mpr (hf.mono (mem_uIcc_of_le hy.1 hy.2.le))
  refine ⟨all, fun u => ?_⟩
  dsimp only
  rw [← hf.flow_change (all (u+L)), he]
  simpa using congrFun (flow_shift (s := 0) (t := u) hv) x

/-- Global trajectory with C¹ field along it. -/
structure Orbit (v : ℝ → E → E) (y : ℝ → E) : Prop where
  der (t : ℝ) : HasDerivAt y (v t (y t)) t
  reg (t : ℝ) : CAt 1 (Function.uncurry v) (t, y t)

namespace Orbit

variable {y : ℝ → E} (h : Orbit v y)

include h

lemma sol (I) : Sol v y I := fun t _ =>
  ⟨regular_of_contDiffAt (h.reg t) (by decide), (h.der t).hasDerivWithinAt⟩

lemma flows (t) : Flows v 0 t (y 0) := (h.sol _).flows

lemma eq (t) : flow v 0 t (y 0) = y t := (h.sol _).flow_eq

lemma joint (t) : Joint 1 v t (flow v 0 t (y 0)) := by
  rw [h.eq]; exact joint_of_contDiffAt (h.reg _)

variable [CompleteSpace E]

lemma smooth (t) : CAt 1 (flow v 0 t) (y 0) :=
  (h.flows t).contDiffAt_x fun r _ => h.joint r

lemma tangent_der (dx : E) (t : ℝ) :
    let u t := fderiv ℝ (flow v 0 t) (y 0) dx
    HasDerivAt u (fderiv ℝ (v t) (y t) (u t)) t := by
  have d := (h.flows t).hasDerivAt_fderiv fun r _ => h.joint r
  rw [h.eq] at d
  exact (ContinuousLinearMap.apply ℝ E dx).hasFDerivAt.comp_hasDerivAt _ d

lemma tangent_per (hv : Function.Periodic v L) (he : y L = y 0)
    (dx : E) (hd : fderiv ℝ (flow v 0 L) (y 0) dx = dx) :
    Function.Periodic (fun t => fderiv ℝ (flow v 0 t) (y 0) dx) L := by
  have hf (t) : ∀ᶠ z in 𝓝 (y 0), Flows v 0 t z :=
    (show ContinuousAt (fun z => ((0 : ℝ), t, z)) (y 0) by fun_prop).eventually
      (h.flows t).eventually
  intro t
  have e : flow v 0 (t+L) =ᶠ[𝓝 (y 0)] flow v 0 t ∘ flow v 0 L := by
    filter_upwards [hf L, hf (t+L)] with z hL ht
    rw [Function.comp_apply, ← hL.flow_change ht, ← flow_shift (s := 0) (t := t) hv, zero_add]
  dsimp only
  rw [e.fderiv_eq, fderiv_comp, ContinuousLinearMap.comp_apply, hd, h.eq, he]
  · rw [h.eq, he]; exact (h.smooth t).diff1
  · exact (h.smooth L).diff1

end Orbit

lemma tangent_zero (v : ℝ → E → E) (x dx : E) :
    fderiv ℝ (flow v 0 0) x dx = dx := by
  rw [show flow v 0 0 = id by funext; exact flow_self, fderiv_id]; rfl

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Source.Sut
