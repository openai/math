module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdTuneEasyFlight
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens.ThirdTuneEasyFlight -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.BoundedProp -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcXSym -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.CalcImplicit -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.GeoTensorSymBounds -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology

-- internal

/-!
# Symbol estimates on clear flights

Null flow and parallel transport over O(1) intervals with ordinary low
geometry constants. Higher derivatives measured at a (possibly lossy)
scale in a possibly weaker gauge. This applies on the stems and the slow
part of a leg.

The main estimate is `Safe.flight`: if the cap holds along a
short safe ray, get the flight estimates. We
apply the linear equation estimate to
parallel transport; in particular we have ordinary bounds for
the propagator of that equation.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens

set_option autoImplicit false

@[expose] public section
noncomputable section

open Set Ray
open Ep (K)
open scoped Accelerate

/-- Higher derivative metric hypothesis at one point.
Here `k` counts derivatives to output on the flow; we spend one
extra on the metric to use the ray equation. Safe gives ordinary
regularity through order two; Cap controls *higher* derivatives. -/
structure FlightCap (G : Gauge) (k : ℕ∞) (c : ℋ ℝ)
    (g : ℋ Field) (x : ℋ (X 4)) : Prop where
  metric : G.Drift k g x (fun _ => c) c⁻¹
  deriv : G.Drift k (fderiv ℝ g) x (fun _ => c) c⁻¹

/-- Label-free estimates on the ray map:
pose derivatives at cost c from the second derivative on;
parallel transport at cost c from the first. -/
structure Flight (G : Gauge) (k : ℕ∞) (c : ℋ ℝ) (g : ℋ Field)
    (s t : ℋ ℝ) (z : ℋ Pose) : Prop where
  pose : G.Drift k
    (fun q : ℝ × ℝ × Pose => flow g 0 q.1 q.2.1 q.2.2)
    (s, t, z) (fun _ => c) c⁻¹
  par : G.Sym k
    (fun q : ℝ × ℝ × Pose => transport g 0 q.1 q.2.1 q.2.2)
    (s, t, z) (fun _ => c) 1

variable {g : ℋ Field} {s t : ℋ ℝ} {z : ℋ Pose}

namespace Safe
open scoped Dominance

variable (h : Safe g s t z)
include h
variable {G : Gauge} {k : ℕ∞} {c : ℋ ℝ}

-- begin internal

open Gauge Function

private theorem adm : G.Adm (g (Shot.pt g s (t, z))) :=
  (dom_of_size h.temp h.size.of_ordinary).1

private theorem first : G.Dom (fderiv ℝ g (Shot.pt g s (t, z))) 1 :=
  (dom_of_size h.temp h.size.of_ordinary).2.1

private theorem cap_rhs (hc : G.Dom (1 : ℋ ℝ) c)
    (hcap : FlightCap G k c g (Shot.pt g s (t, z))) :
    G.Drift k (uncurry (rhs g 0)) (t, flow g 0 s t z) (fun _ => c) c⁻¹ := by
  have ht : Ev (TemporalAt 1 g (Shot.pt g s (t, z))) :=
    h.temp.mono fun {_} h => h.of_le (by decide)
  have cap := drift_rhs (k := k) (t := t) (z := flow g 0 s t z) (d := c⁻¹)
    (by dominance only [hc]) (by dominance only [hc]) ht (h.adm (G := G))
  simp only [inv_inv] at cap
  exact (cap hcap.metric h.first hcap.deriv
    h.tune.snd.of_ordinary h.tune.hi.of_ordinary).2

/- Pass to the linear equation for parallel transport. -/

omit h in
private theorem idc {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Axes E ι]
    (hc : G.Dom (1 : ℋ ℝ) c) (x : ℋ E) :
    G.Drift k (fun y => y) x (fun _ => c) c⁻¹ :=
  .of_linear (.id ℝ E) (by intro; dominance only [hc])

private theorem gcap (hc : G.Dom (1 : ℋ ℝ) c)
    (hcap : FlightCap G k c g (Shot.pt g s (t, z))) :
    G.Sym k g (Shot.pt g s (t, z)) (fun _ => c) 1 :=
  (hcap.metric.mono (by dominance only [hc])).sym h.adm.bd

private theorem op_sym (hc : G.Dom (1 : ℋ ℝ) c)
    (cap : FlightCap G k c g (Shot.pt g s (t, z))) :
    G.Sym k (transportOp g 0) (t, flow g 0 s t z) (fun _ => c) 1 := by
  have d : G.Dom c⁻¹ 1 := by dominance only [hc]
  have i := (h.gcap hc cap).mat_inv
    ((h.adm (G := G)).temporal.mono fun p => p.lorentz.det) h.adm.inv
  have p a j l : G.Sym k (fun y => pd a g y j l) (Shot.pt g s (t, z)) (fun _ => c) 1 :=
    ((((cap.deriv.mono d).sym h.first).clm
      (ContinuousLinearMap.apply ℝ _ (axis _ a))).apply j).apply l
  have q : G.Sym k (christ g) (Shot.pt g s (t, z)) (fun _ => c) 1 := by
    unfold christ
    simp only [div_eq_mul_inv]
    refine .pi fun a => .pi fun j => .pi fun l => .sum _ fun b _ => ?_
    exact ((((i.apply a).apply b).mul (((p j l b).add (p l j b)).sub (p b j l))).mul
      (.fixed _)).mono (by dominance only)
  have P := idc (k := k) hc (t, flow g 0 s t z)
  have Γ := (P.fst.xcons P.snd.fst).fits_inv.postSym q
  have v := (Sym.fixed (1 : ℝ)).xcons
    (((h.cap_rhs hc cap).mono d).sym h.rhs_one.val.of_ordinary).fst
  unfold transportOp conn
  refine .neg (.clm ?_ Mat.mmCLM)
  refine .pi fun j => .pi fun l => .sum _ fun a _ => ?_
  exact ((((Γ.apply j).apply a).apply l).mul (v.apply a)).mono (by dominance only)

private theorem sys_ord : ordinary.Dom (transportSys g 0 (s, z) t) 1 := by
  have r := h.temp.mono fun a => a.smooth
  exact (h.op_sym (k := 0) .refl
    ⟨.build0 ((UCAt.of_ev r).lower bot_le),
      .build0 (UCAt.of_ev (r.mono fun a => a.fderiv_right (by simp)))⟩).val

-- end internal

/-- General symbol estimate. -/
theorem flight (hk : 1 ≤ k) (hc : G.Dom (1 : ℋ ℝ) c)
    (hcap : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → FlightCap G k c g (Shot.pt g s (u, z))) :
    Flight G k c g s t z := /-impl-/ by
  -- Pose symbol at all prefixes.
  have pose (r : ℋ ℝ) (hr : Ev (r ∈ uIcc s t)) :=
    (h.mono hr).pose_of_rhs hk hc fun u hu =>
      have m := Ode.mem_of_prefix hr hu
      (h.mono m).cap_rhs hc (hcap u m)
  refine ⟨pose t (.all right_mem_uIcc), ?_⟩
  -- Transport propagator, with parameters (launch time and pose).
  have pr := Ode.sym_prop_one (A := transportSys g 0) (p := (s, z))
    (c := fun _ => c) (k := k) h.time.of_ordinary hc
  simp only [Sum.elim_lam_const_lam_const] at pr
  have pr := pr
    (fun r hr =>
      have P := idc (k := k) hc ((s, z), r)
      have Q := P.fst.fst.prodMk (P.snd.prodMk P.fst.snd)
      have W := P.snd.prodMk (Q.fits_inv.postDrift (pose r hr))
      W.fits_inv.postSym ((h.mono hr).op_sym hc (hcap r hr)))
    ((Ode.Mass.one h.time).propSmall (h.flows.mono fun f => f.transportSys_reg)
      (fun _ hr => (h.mono hr).sys_ord))
  -- Reassemble and apply to the identity matrix.
  have P := idc (k := k) hc (s, t, z)
  have ha := ((P.fst.prodMk P.snd.snd).prodMk (P.fst.prodMk P.snd.fst)).fits_inv.postSym pr
  apply (ha.clm (ContinuousLinearMap.apply ℝ _ (Mat.one _))).congr
  exact h.flows.mono fun {_} hf => hf.eventually.mono fun _ h => h.transport_prop

/-- Low derivative special case. -/
theorem low (hk : 1 ≤ k)
    (hlow : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) →
      ordinary.Sym (k+1) g (Shot.pt g s (u, z)) (fun _ => 1) 1) :
    Flight ordinary k 1 g s t z := /-impl-/ by
  apply h.flight hk (.const _)
  intro u hu
  have ha := (hlow u hu).drift
  constructor
  · simpa only [inv_one] using ha.lower (show k ≤ k+1 from le_self_add)
  · simpa only [inv_one] using (ha.fderiv_one le_rfl).drift

/-- Specialize to K and all orders for transmission optics. -/
theorem clear (hc : K.g.Dom (1 : ℋ ℝ) c)
    (hcap : ∀ u : ℋ ℝ, Ev (u ∈ uIcc s t) → FlightCap K.g ⊤ c g (Shot.pt g s (u, z))) :
    ClearFlight g s t z c := /-impl-/ by
  have ha := h.flight le_top hc hcap
  have P := ((Drift.const s).prodMk (idc (k := ⊤) hc (t, z))).fits_inv
  refine ⟨⟨h.flows, ?_, ?_⟩, P.postDrift ha.pose, P.postSym ha.par,
    h.gcap hc (hcap t (Ev.all fun {_} => right_mem_uIcc))⟩
  · dominance only [(h.adm (G := K.g)).size]
  · change K.Mag 0 (freq (flow g 0 s t z))
    dominance only [h.tune.bd, h.tune.lo]

end Safe

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Lens
