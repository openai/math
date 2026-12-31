module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Lift
public import Mathlib.Algebra.Ring.Periodic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Flow -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Coord.GeoGeodesicCoordNull -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordBasic -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoGeodesicCoordCalc -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorCore -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flows -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoRayTransport -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoHomothetyCoord -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# Covariance under translations, conformal changes, and metric extension

Translations (with metric and mass translated as well) intertwine flows exactly.
Conformal changes don't affect the paths at all in this parametrization, if squared mass
is rescaled inversely; in particular null rays are unchanged, and we also trace the effect
on parallel transport. There is also local agreement under changing the fields off the path.

Note the distinction between covariance of the `Flows` relation and total identities for
`flow`, which is defined by ODE flow even without the extra validity conditions in `Flows`.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Function Set Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

variable {G' : X (n+1) → Mat (n+1)} {μ' : X (n+1) → ℝ}

/-! ## Translations -/

-- begin internal

open Mat hiding inv_inv
open Coord

private lemma event_add (t d : ℝ) (z : Phase n) (e : X n) :
    event (t+d) (z+(e, 0)) = event t z + X.cons d e := X.cons_add ..

private lemma translate_rev {d : ℝ} {e : X n} {E : Type} {f g : X (n+1) → E}
    (h : ∀ x, g (x + X.cons d e) = f x) (x) :
    f (x + X.cons (-d) (-e)) = g x := by rw [← h, X.cons_neg, neg_add_cancel_right]

-- end internal

section Translate
open scoped Est

variable {d : ℝ} {e : X n}
variable (hG : ∀ x, G' (x + X.cons d e) = G x)
variable (hm : ∀ x, μ' (x + X.cons d e) = μ x)
include hG hm

lemma H_translate (t : ℝ) (z : Phase n) :
    H G' μ' (t+d) (z + (e, 0)) = H G μ t z := /-impl-/ by
  simp [H, event_add, hG, hm]

lemma rhs_translate (t : ℝ) (z : Phase n) :
    rhs G' μ' (t+d) (z + (e, 0)) = rhs G μ t z := /-impl-/ by
  unfold rhs hamil pd
  rw [← fderiv_comp_add_right, funext (H_translate hG hm t)]

-- begin internal

private lemma good_untranslate (h : Good G' μ' (t+d) (z + (e, 0))) : Good G μ t z := by
  rcases h with ⟨hg, hj, hr⟩
  rw [event_add] at hg hj hr
  rw [← funext hG, ← funext hm]
  have c : CAt 2 (· + X.cons d e) (event t z) := by est
  refine ⟨⟨hg.smooth.chain (f := (· + X.cons d e)) c,
      c.continuousAt.eventually hg.eventually_temporal⟩,
    hj.chain (f := (· + X.cons d e)) c, ?_⟩
  simpa using hr

-- end internal

lemma good_translate : Good G' μ' (t+d) (z + (e, 0)) ↔ Good G μ t z := /-impl-/ by
  refine ⟨good_untranslate hG hm,
    fun a => good_untranslate (translate_rev hG) (translate_rev hm) ?_⟩
  simpa only [show (-e, 0) = -((e, 0) : Phase n) by simp, add_neg_cancel_right]

lemma Sol.translate {y : ℝ → Phase n} {I : Set ℝ} (h : Sol G μ y I) :
    Sol G' μ' (fun t => y (t-d) + (e, 0)) ((· + d) '' I) := /-impl-/ by
  let J := (· + d) '' I
  have a : MapsTo (· - d) J I := by rintro _ ⟨t, ht, rfl⟩; simpa
  constructor
  · rintro _ ⟨t, ht, rfl⟩
    simpa [good_translate hG hm] using h.good t ht
  rintro _ ⟨t, ht, rfl⟩
  rw [rhs_translate hG hm, add_sub_cancel_right]
  have c := (h.deriv _ ht).scomp_of_eq (t+d) ((hasDerivWithinAt_id _ J).sub_const d) a (by simp)
  rw [one_smul] at c
  exact c.add_const (e, 0)

-- begin internal

private lemma flows_translate' (h : Flows G μ s t z) : Flows G' μ' (s+d) (t+d) (z+(e, 0)) := by
  obtain ⟨y, hy, rfl⟩ := h
  have a := hy.translate hG hm
  rw [image_add_const_uIcc] at a
  exact ⟨_, a, by simp⟩

-- end internal

lemma flows_translate : Flows G' μ' (s+d) (t+d) (z + (e, 0)) ↔ Flows G μ s t z := /-impl-/ by
  refine ⟨fun h => ?_, flows_translate' hG hm⟩
  have a := flows_translate' (translate_rev hG) (translate_rev hm) h
  simpa only [show (-e, 0) = -((e, 0) : Phase n) by simp, add_neg_cancel_right] using a

-- begin internal

section
omit hG hm
variable {E : Type} [NormedAddCommGroup E] {v w : ℝ → E → E} {x b : E}

private lemma regular_add (hc : ∀ t y, w t (y+b) = v t y)
    (h : Ode.Regular v t x) : Ode.Regular w t (x+b) := by
  have a : Continuous (fun q : ℝ × E => (q.1, q.2-b)) := by fun_prop
  have r : Continuous (fun q : ℝ × E × E => (q.1, q.2.1-b, q.2.2-b)) := by fun_prop
  rw [show w = fun t y => v t (y-b) by funext t y; rw [← hc, sub_add_cancel]]
  rw [← add_sub_cancel_right x b] at h
  obtain ⟨p, L, q⟩ := h
  refine ⟨?_, L, ?_⟩
  · filter_upwards [(a.tendsto (t, x+b)).eventually p] with y hy
    exact hy.comp (f := fun q : ℝ × E => (q.1, q.2-b)) a.continuousAt
  filter_upwards [(r.tendsto (t, x+b, x+b)).eventually q] with y hy
  simpa using hy

variable [NormedSpace ℝ E]

private lemma sol_add (hc : ∀ t y, w t (y+b) = v t y)
    (h : Ode.Flows v s t x) :
    Ode.Flows w s t (x+b) ∧ Ode.flow w s t (x+b) = Ode.flow v s t x + b := by
  have a : Ode.Sol w (fun r => Ode.flow v s r x + b) (uIcc s t) := by
    intro r hr
    obtain ⟨g, d⟩ := h.sol r hr
    rw [hc]
    exact ⟨regular_add hc g, d.add_const b⟩
  simpa using And.intro a.flows a.flow_eq

private lemma ode_add (s t : ℝ) (x : E) (hc : ∀ t y, w (t+d) (y+b) = v t y) :
    Ode.flow w (s+d) (t+d) (x+b) = Ode.flow v s t x + b := by
  let w' t := w (t+d)
  rw [Ode.flow_shift (v := w') (fun _ => rfl)]
  change ∀ t y, w' t (y+b) = v t y at hc
  by_cases h : Ode.Flows v s t x
  · exact (sol_add hc h).2
  have k : ¬Ode.Flows w' s t (x+b) := by
    intro a
    have e (t y) : v t (y + -b) = w' t y := by rw [← hc, neg_add_cancel_right]
    exact h (by simpa using (sol_add e a).1)
  rw [Ode.flow, dite_eq_right k, Ode.flow, dite_eq_right h]

end

-- end internal

lemma flow_translate (s t : ℝ) (z : Phase n) :
    flow G' μ' (s+d) (t+d) (z + (e, 0)) = flow G μ s t z + (e, 0) := /-impl-/
  ode_add s t z (rhs_translate hG hm)

lemma transport_translate (s t : ℝ) (z : Phase n) :
    transport G' μ' (s+d) (t+d) (z + (e, 0)) = transport G μ s t z := /-impl-/ by
  have c (x) : conn G' (x+X.cons d e) = conn G x := by
    unfold conn christ pd
    rw [hG, ← fderiv_comp_add_right, funext hG]
  let V (G : X (n+1) → Mat (n+1)) μ u (y : Phase n × Mat (n+1)) :=
    (rhs G μ u y.1, - (conn G (event u y.1) (event 1 (rhs G μ u y.1))).mm y.2)
  have a (u y) : V G' μ' (u+d) (y+((e, 0), 0)) = V G μ u y := by
    simp only [V, Prod.fst_add, Prod.snd_add, add_zero, rhs_translate hG hm, event_add, c]
  simpa using! congrArg Prod.snd (ode_add s t (z, Mat.one _) a)

end Translate

/-! ## Periodicity in time -/

section Periodic

variable {d : ℝ} (hp : Function.Periodic G (X.cons d 0))
include hp

attribute [local simp] Prod.mk_zero_zero

lemma rhs_periodic (t : ℝ) (z : Phase n) : rhs G 0 (t+d) z = rhs G 0 t z := /-impl-/ by
  simpa using rhs_translate (μ := 0) (μ' := 0) hp (fun _ => rfl) t z

lemma flows_periodic : Flows G 0 (s+d) (t+d) z ↔ Flows G 0 s t z := /-impl-/ by
  simpa using flows_translate (s := s) (t := t) (z := z) (μ := 0) (μ' := 0) hp (fun _ => rfl)

lemma flow_periodic (s t : ℝ) : flow G 0 (s+d) (t+d) = flow G 0 s t := /-impl-/ by
  funext z
  simpa using flow_translate (μ := 0) (μ' := 0) hp (fun _ => rfl) s t z

lemma dflow_periodic (s t : ℝ) : dflow G (s+d) (t+d) = dflow G s t := /-impl-/ by
  unfold dflow
  rw [flow_periodic hp]

lemma factor_periodic (s t : ℝ) : factor G (s+d) (t+d) = factor G s t := /-impl-/ by
  unfold factor
  rw [flow_periodic hp]

lemma transport_periodic (s t : ℝ) : transport G 0 (s+d) (t+d) = transport G 0 s t := /-impl-/ by
  funext z
  simpa using transport_translate (μ := 0) (μ' := 0) hp (fun _ => rfl) s t z

lemma Segment.periodic {D : Set (X (n+1))} (hD : MapsTo (· + X.cons d 0) D D)
    (h : Segment G s t z D) : Segment G (s+d) (t+d) z D := /-impl-/ by
  refine ⟨(flows_periodic hp).mpr h.flows, ?_⟩
  rw [← image_add_const_uIcc]
  rintro _ ⟨u, hu, rfl⟩
  simpa [← event_add, flow_periodic hp] using hD (h.stays u hu)

end Periodic

/-! ## Conformal invariance -/

lemma rhs_conf {a : X (n+1) → ℝ} (ha : ∀ᶠ x in 𝓝 (event t z), 0 < a x) :
    rhs (fun x => a x • G x) μ t z = rhs G (a * μ) t z := /-impl-/ by
  have e : H (fun x => a x • G x) μ t =ᶠ[𝓝 z] H G (a * μ) t :=
    (((tendsto_event tendsto_const_nhds tendsto_id).eventually ha)).mono
      fun y hy => ham_conf (G _) (μ _) hy _
  unfold rhs hamil pd
  rw [e.fderiv_eq]

lemma good_conf {a : X (n+1) → ℝ} (ha : CAt 2 a (event t z)) (hp : 0 < a (event t z)) :
    Good (fun x => a x • G x) μ t z ↔ Good G (a * μ) t z := /-impl-/ by
  have e := ha.continuousAt.eventually_ne hp.ne'
  have c : CAt 2 (fun x => (a x)⁻¹) (event t z) := ha.inv hp.ne'
  constructor
  · rintro ⟨g, m, r⟩
    rw [radicand_conf _ _ hp, mul_pos_iff_of_pos_left (inv_pos.mpr hp)] at r
    refine ⟨(g.smul c (inv_pos.mpr hp)).congr ?_, ha.mul m, r⟩
    exact e.mono fun _ h => (inv_smul_smul₀ h _).symm
  · rintro ⟨g, m, r⟩
    refine ⟨g.smul ha hp, (c.mul m).congr_of_eventuallyEq ?_, ?_⟩
    · exact e.mono fun _ h => (inv_mul_cancel_left₀ h _).symm
    rw [radicand_conf _ _ hp]
    exact mul_pos (inv_pos.mpr hp) r

lemma sol_conf {a : X (n+1) → ℝ} {y : ℝ → Phase n} {I : Set ℝ}
    (ha : ∀ t ∈ I, CAt 2 a (event t (y t)) ∧ 0 < a (event t (y t))) :
    Sol (fun x => a x • G x) μ y I ↔ Sol G (a * μ) y I := /-impl-/ by
  have b (t) (ht : t ∈ I) := rhs_conf (G := G) (μ := μ)
    ((ha t ht).1.continuousAt.eventually (lt_mem_nhds (ha t ht).2))
  have c (t) (ht : t ∈ I) := good_conf (G := G) (μ := μ) (ha t ht).1 (ha t ht).2
  constructor
  · exact fun h => ⟨fun t ht => (c t ht).mp (h.good t ht),
      fun t ht => by rw [← b t ht]; exact h.deriv t ht⟩
  · exact fun h => ⟨fun t ht => (c t ht).mpr (h.good t ht),
      fun t ht => by rw [b t ht]; exact h.deriv t ht⟩

variable {a : X (n+1) → ℝ}

lemma Flows.conf (h : Flows G (a * μ) s t z)
    (ha : ∀ u ∈ uIcc s t,
      let x := event u (flow G (a * μ) s u z)
      CAt 2 a x ∧ 0 < a x) :
    Flows (fun x => a x • G x) μ s t z ∧
      flow (fun x => a x • G x) μ s t z = flow G (a * μ) s t z := /-impl-/ by
  have r := (sol_conf ha).mpr h.sol
  simpa using And.intro r.flows r.flow_eq

lemma Flows.conf_null (h : Flows G 0 s t z)
    (ha : ∀ u ∈ uIcc s t,
      let x := event u (flow G 0 s u z)
      CAt 2 a x ∧ 0 < a x) :
    Flows (fun x => a x • G x) 0 s t z ∧
      flow (fun x => a x • G x) 0 s t z = flow G 0 s t z := /-impl-/ by
  have r := Flows.conf (G := G) (a := a) (μ := 0) (s := s) (t := t) (z := z)
  rw [mul_zero] at r
  exact r h ha

lemma flows_conf (ha : ∀ x, CAt 2 a x ∧ 0 < a x) :
    Flows (fun x => a x • G x) μ s t z ↔ Flows G (a * μ) s t z := /-impl-/ by
  unfold Flows
  exact exists_congr fun _ => and_congr (sol_conf (fun _ _ => ha _)) .rfl

lemma flow_conf (ha : ∀ x, 0 < a x) (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ) :
    flow (fun x => a x • G x) μ = flow G (a * μ) := /-impl-/ by
  exact congrArg Ode.flow (funext fun _ => funext fun _ => rhs_conf (.of_forall ha))

lemma flow_conf_null (ha : ∀ x, 0 < a x) (G : X (n+1) → Mat (n+1)) :
    flow (fun x => a x • G x) 0 = flow G 0 := /-impl-/ by
  simpa using flow_conf ha G 0

-- begin internal

private lemma Flows.transport_orth (h : Flows G 0 s t z)
    {v : X (n+1)} (hv : momentum G 0 s z ⬝ᵥ v = 0) :
    (G (event t (flow G 0 s t z))).bil (event 1 (rhs G 0 t (flow G 0 s t z)))
      ((transport G 0 s t z).mv v) = 0 := by
  rw [h.good.base, bil_smul_left, ← h.transport_velocity_null, ← pull_bil, h.transport_iso,
    h.start.metric.temporal.lorentz.symm.bil, bil_eq_dot, h.start.mv_velocity,
    dotProduct_comm, hv, smul_zero]

-- end internal

/-- Transport in the screen is conformally invariant up to rescaling. -/
lemma Flows.transport_conf (h : Flows G 0 s t z)
    (ha : ∀ u ∈ uIcc s t,
      let x := event u (flow G 0 s u z)
      CAt 2 a x ∧ 0 < a x)
    {v : X (n+1)} (hv : momentum G 0 s z ⬝ᵥ v = 0) :
    ∃ b : ℝ,
      Real.sqrt (a (event t (flow G 0 s t z))) •
        (transport (fun x => a x • G x) 0 s t z).mv v =
      Real.sqrt (a (event s z)) • (transport G 0 s t z).mv v +
        b • velocity G 0 t (flow G 0 s t z) := /-impl-/ by
  -- Compare the transported vectors modulo the generator. The (weighted)
  -- difference C remains orthogonal and has covariant derivative parallel
  -- to the generator. So its squared length remains zero.
  let x u := event u (flow G 0 s u z)
  let k u := event 1 (rhs G 0 u (flow G 0 s u z))
  let g p := a p • G p
  let r u := Real.sqrt (a (x u))
  let A u := (transport G 0 s u z).mv v
  let B u := (transport g 0 s u z).mv v
  let C u := B u - r s • ((r u)⁻¹ • A u)
  let I := uIcc s t
  have rp {u} (hu : u ∈ I) : r u ≠ 0 := (Real.sqrt_pos.mpr (ha u hu).2).ne'
  have cs : C s = 0 := by
    unfold C
    rw [smul_inv_smul₀ (rp left_mem_uIcc)]
    simp [B, A]
  have hv' : momentum g 0 s z ⬝ᵥ v = 0 := by
    have p := (ha s left_mem_uIcc).2
    rw [flow_self] at p
    simpa [momentum, g, cov_conf _ _ p] using hv
  have step (u) (hu : u ∈ I) :
      (g (x u)).bil (k u) (C u) = 0 ∧
      HasDerivWithinAt (fun u => (g (x u)).bil (C u) (C u)) 0 I u := by
    obtain ⟨d, p⟩ := ha u hu
    have f := h.mono hu
    obtain ⟨ff, e⟩ := f.conf_null (fun w hw => ha w (uIcc_subset_uIcc_left hu hw))
    have l := rhs_conf (G := G) (μ := 0)
      (d.continuousAt.eventually (lt_mem_nhds p))
    rw [mul_zero] at l
    have hb := ff.transport_cov v I
    have bo := ff.transport_orth hv'
    rw [e, l] at hb bo
    change (g (x u)).bil (k u) (B u) = 0 at bo
    have ao : (G (x u)).bil (k u) (A u) = 0 := f.transport_orth hv
    have co : (g (x u)).bil (k u) (C u) = 0 := by
      unfold C
      rw [bil_sub_right, bo, bil_smul_right, bil_smul_right]
      simp [g, ao]
    refine ⟨co, ?_⟩
    have dx : HasDerivWithinAt x (k u) I u := f.event_deriv.hasDerivWithinAt
    have m := f.good.metric
    have mg : TemporalAt 2 g (x u) := m.smul d p
    have q := hb.sub ((screen_conf (x := x)
      f.good.metricAt_one (d.lower (by decide)) p dx
      (f.transport_cov v I) ao).const_smul (r s))
    obtain ⟨c, hc⟩ : ∃ c : ℝ, CovAt g (x u) (k u) C (c • k u) I u := by
      rw [zero_sub, smul_smul, ← neg_smul] at q
      exact ⟨_, q⟩
    have d := hc.bil hc (mg.of_le (by decide)).metricAt dx
    rw [bil_smul_left, bil_smul_right, mg.temporal.lorentz.symm.bil (C u), co,
      smul_zero, add_zero] at d
    exact d
  have ht : t ∈ I := right_mem_uIcc
  have null := PathInt.const (fun u => (g (x u)).bil (C u) (C u)) ordConnected_uIcc
    left_mem_uIcc ht (fun u hu => (step u hu).2)
  rw [cs, bil_zero_left] at null
  have p := (ha t ht).2
  have m : Temporal (g (x t)) := h.good.metric.temporal.smul p
  have l : Lightlike (g (x t)) dtCov (k t) := (lightlike_smul p).mpr h.good.lightlike
  obtain ⟨b, e⟩ := m.lorentz.ortho_causal l.1.le null.le l.ne (step t ht).1
  unfold C k at e
  rw [h.good.base] at e
  have d := congrArg (r t • ·) e
  rw [smul_sub, smul_comm (r t) (r s), smul_inv_smul₀ (rp ht),
    show r s = Real.sqrt (a (event s z)) by simp [r, x],
    smul_smul, smul_smul] at d
  exact ⟨_, sub_eq_iff_eq_add'.mp d⟩

lemma transport_smul {c : ℝ} (hc : 0 < c) (G : X (n+1) → Mat (n+1)) (μ : X (n+1) → ℝ) :
    transport (c • G) μ = transport G (c • μ) := /-impl-/ by
  have e : rhs (c • G) μ = rhs G (c • μ) :=
    funext fun _ => funext fun _ => rhs_conf (a := fun _ => c) (.of_forall fun _ => hc)
  unfold transport conn
  rw [e, christ_smul hc.ne']

variable {D : Set (X (n+1))}

-- begin internal

private lemma segment_sol :
    Segment G s t z D ↔ ∃ y, (∀ u ∈ uIcc s t, event u (y u) ∈ D) ∧
      Sol G 0 y (uIcc s t) ∧ y s = z := by
  constructor
  · intro h
    exact ⟨_, h.stays, h.flows.sol, flow_self⟩
  · rintro ⟨y, g, h, rfl⟩
    exact ⟨h.flows, fun u hu => (h.mono (uIcc_subset_uIcc_left hu)).flow_eq.symm ▸ g u hu⟩

-- end internal

lemma segment_conf (ha : ∀ x ∈ D, CAt 2 a x ∧ 0 < a x) :
    Segment (fun x => a x • G x) s t z D ↔ Segment G s t z D := /-impl-/ by
  rw [segment_sol, segment_sol]
  refine exists_congr fun y => and_congr_right fun b => and_congr ?_ .rfl
  rw [sol_conf (fun u hu => ha _ (b u hu)), mul_zero]

/-! ## Congruence -/

lemma Flows.congr (h : Flows G μ s t z)
    (hc : ∀ u ∈ uIcc s t,
      let x := event u (flow G μ s u z)
      TemporalAt 2 G' x ∧ CAt 2 μ' x ∧ G x = G' x ∧ μ x = μ' x ∧
      fderiv ℝ G x = fderiv ℝ G' x ∧ fderiv ℝ μ x = fderiv ℝ μ' x) :
    Flows G' μ' s t z ∧ flow G μ s t z = flow G' μ' s t z ∧
      transport G μ s t z = transport G' μ' s t z := /-impl-/ by
  have c (u) (hu : u ∈ uIcc s t) :
      let y := flow G μ s u z
      Good G' μ' u y ∧ rhs G μ u y = rhs G' μ' u y ∧
      conn G (event u y) = conn G' (event u y) := by
    obtain ⟨a, b, r, v, p, q⟩ := hc u hu
    have d := (h.mono hu).good
    have d' : Good G' μ' u (flow G μ s u z) :=
      ⟨a, b, by rw [← r, ← v]; exact d.rad⟩
    dsimp only
    refine ⟨d', ?_, ?_⟩
    · rw [d.rhs_eq, d'.rhs_eq, r, v, p, q]
    unfold conn christ pd
    rw [r, p]
  have a : Sol G' μ' (fun u => flow G μ s u z) (uIcc s t) :=
    ⟨fun u hu => (c u hu).1,
      fun u hu => by rw [← (c u hu).2.1]; exact h.sol.deriv u hu⟩
  have e (u) (hu : u ∈ uIcc s t) : flow G' μ' s u z = flow G μ s u z := by
    simpa using (a.mono (uIcc_subset_uIcc_left hu)).flow_eq
  have d : Flows G' μ' s t z := by simpa using a.flows
  refine ⟨d, (e t right_mem_uIcc).symm, ext_mv (fun v => ?_)⟩
  have j := d.transport_mv (V := fun u => (transport G μ s u z).mv v) (by
    intro u hu
    dsimp only [CovAt]
    rw [e u hu, ← (c u hu).2.1, ← (c u hu).2.2]
    exact h.parallel v u hu)
  simpa using j.symm

lemma Flows.eventually_congr (h : Flows G μ s t z)
    (hc : ∀ u ∈ uIcc s t,
      let x := event u (flow G μ s u z)
      G =ᶠ[𝓝 x] G' ∧ μ =ᶠ[𝓝 x] μ') :
    ∀ᶠ q : ℝ × ℝ × Phase n in 𝓝 (s, t, z),
      Flows G' μ' q.1 q.2.1 q.2.2 ∧
      flow G μ q.1 q.2.1 q.2.2 = flow G' μ' q.1 q.2.1 q.2.2 ∧
      transport G μ q.1 q.2.1 q.2.2 = transport G' μ' q.1 q.2.1 q.2.2 := /-impl-/ by
  have c : ∀ᶠ q in 𝓝 (s, t, z), ∀ u ∈ uIcc q.1 q.2.1,
      let x := event u (flow G μ q.1 u q.2.2)
      G =ᶠ[𝓝 x] G' ∧ μ =ᶠ[𝓝 x] μ' := by
    refine eventually_uIcc continuousAt_fst continuousAt_snd.fst ?_
    intro u hu
    have a : Tendsto (fun q => (q.1.1, q.2, q.1.2.2)) (𝓝 ((s, t, z), u)) (𝓝 (s, u, z)) :=
      continuousAt_fst.fst.prodMk_nhds (continuousAt_snd.prodMk_nhds continuousAt_fst.snd.snd)
    have d := (h.mono hu).reg.continuousAt.tendsto.comp a
    exact (tendsto_event continuousAt_snd d).eventually
      ((hc u hu).1.eventually_nhds.and (hc u hu).2.eventually_nhds)
  filter_upwards [h.eventually, c] with q a b
  apply a.congr
  intro u hu
  obtain ⟨g, m⟩ := b u hu
  have d := (a.mono hu).good
  exact ⟨d.metric.congr g.symm, d.mass.congr_of_eventuallyEq m.symm,
    g.self_of_nhds, m.self_of_nhds, g.fderiv_eq, m.fderiv_eq⟩

lemma Segment.congr (h : Segment G s t z D) (hD : UniqueDiffOn ℝ D)
    (hg : ∀ x ∈ D, TemporalAt 2 G' x) (he : EqOn G G' D) :
    Segment G' s t z D ∧ flow G 0 s t z = flow G' 0 s t z ∧
      transport G 0 s t z = transport G' 0 s t z := /-impl-/ by
  have a (u) (hu : u ∈ uIcc s t) :=
    (h.flows.mono hu).congr (G' := G') (μ' := 0) (by
      intro r hr
      have ht := uIcc_subset_uIcc_left hu hr
      have hx := h.stays r ht
      have g := (h.flows.mono ht).good.metric
      have g' := hg _ hx
      refine ⟨g', contDiffAt_const, he hx, rfl, ?_, rfl⟩
      exact (hD _ hx).eq
        (g.smooth.diff (by decide)).hasFDerivAt.hasFDerivWithinAt
        ((g'.smooth.diff (by decide)).hasFDerivAt.hasFDerivWithinAt.congr' he hx))
  obtain ⟨g, e⟩ := a _ right_mem_uIcc
  exact ⟨⟨g, fun u hu => by rw [← (a u hu).2.1]; exact h.stays u hu⟩, e⟩

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
