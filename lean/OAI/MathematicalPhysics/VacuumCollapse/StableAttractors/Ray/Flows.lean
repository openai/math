module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Flow
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Algebra -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEJoint -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray.Infinitesimal -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Smooth -- internal
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFirstZero -- internal
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcParts

-- internal

/-!
# Local ray flow and its smoothness

The flow in the two time variables has an explicit derivative (`Flows.fderiv_all`).
We handle smooth dependence also with an external topological parameter and/or a smooth
parameter varying the metric. The predicate `Joint` tracks joint continuity through
all required derivatives. We get not just `Joint` regularity of ray flow (the ambient
ODE flow), but continuation on nearby segments also maintaining the extra conditions
of `Good`. Nearby symmetry of metrics is needed for continuation but *not* the regularity,
thanks to how we write and differentiate the Hamiltonian.
-/

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray

set_option autoImplicit false
open scoped Accelerate FastAdditive

open Extensions

open _root_.Function Set _root_.Filter Topology

variable {n : ℕ} {G : X (n+1) → Mat (n+1)} {μ : X (n+1) → ℝ}
variable {s t u : ℝ} {z : Phase n}

variable {y w : ℝ → Phase n} {I J : Set ℝ}

/-! ## Solution and flow identities -/

namespace Sol

lemma ode (h : Sol G μ y I) : Ode.Sol (rhs G μ) y I := /-impl-/
  fun u hu => ⟨(h.good u hu).regular, h.deriv u hu⟩

lemma mono (h : Sol G μ y I) (hJI : J ⊆ I) : Sol G μ y J := /-impl-/
  ⟨fun u hu => h.good u (hJI hu), fun u hu => (h.deriv u (hJI hu)).mono hJI⟩

lemma congr (h : Sol G μ y I) (he : EqOn y w I) : Sol G μ w I := /-impl-/
  ⟨fun u hu => he hu ▸ h.good u hu, fun u hu => (h.ode.congr he u hu).2⟩

lemma continuousOn (h : Sol G μ y I) : ContinuousOn y I := /-impl-/
  h.ode.continuousOn

lemma unique (h : Sol G μ y I) (hw : Sol G μ w I) (hI : OrdConnected I)
    (hs : s ∈ I) (he : y s = w s) : EqOn y w I := /-impl-/
  h.ode.unique hw.ode hI hs he

lemma flows (h : Sol G μ y (uIcc s t)) : Flows G μ s t (y s) := /-impl-/
  ⟨y, h, rfl⟩

lemma flow_eq (h : Sol G μ y (uIcc s t)) : flow G μ s t (y s) = y t := /-impl-/
  h.ode.flow_eq

end Sol

@[simp] lemma flow_self : flow G μ s s z = z := /-impl-/
  Ode.flow_self

-- begin internal

private theorem flows_of_ode (f : Ode.Flows (rhs G μ) s t z)
    (h : ∀ u ∈ uIcc s t, Good G μ u (flow G μ s u z)) : Flows G μ s t z :=
  ⟨_, ⟨h, fun u hu => (f.sol u hu).2⟩, flow_self⟩

-- end internal

lemma Good.flows (h : Good G μ s z) : Flows G μ s s z := /-impl-/ by
  apply flows_of_ode h.regular.flows
  simpa

namespace Flows

lemma ode (h : Flows G μ s t z) : Ode.Flows (rhs G μ) s t z := /-impl-/ by
  obtain ⟨y, hy, rfl⟩ := h
  exact hy.ode.flows

lemma mono (h : Flows G μ s t z) (hu : u ∈ uIcc s t) : Flows G μ s u z := /-impl-/ by
  obtain ⟨y, hy, rfl⟩ := h
  exact (hy.mono (uIcc_subset_uIcc left_mem_uIcc hu)).flows

lemma sol (h : Flows G μ s t z) : Sol G μ (fun u => flow G μ s u z) (uIcc s t) := /-impl-/ by
  obtain ⟨y, hy, rfl⟩ := h
  exact hy.congr fun u hu => (hy.mono (uIcc_subset_uIcc left_mem_uIcc hu)).flow_eq.symm

lemma start (h : Flows G μ s t z) : Good G μ s z := /-impl-/ by
  simpa using h.sol.good s left_mem_uIcc

lemma good (h : Flows G μ s t z) : Good G μ t (flow G μ s t z) := /-impl-/
  h.sol.good t right_mem_uIcc

lemma symm (h : Flows G μ s t z) : Flows G μ t s (flow G μ s t z) := /-impl-/ by
  have d := h.sol
  rw [uIcc_comm] at d
  exact d.flows

lemma flow_symm (h : Flows G μ s t z) : flow G μ t s (flow G μ s t z) = z := /-impl-/
  h.ode.flow_symm

lemma flow_trans (h : Flows G μ s t z) (g : Flows G μ t u (flow G μ s t z)) :
    flow G μ t u (flow G μ s t z) = flow G μ s u z := /-impl-/
  h.ode.flow_trans g.ode

lemma trans (h : Flows G μ s t z) (g : Flows G μ t u (flow G μ s t z)) :
    Flows G μ s u z := /-impl-/ by
  apply flows_of_ode (h.ode.trans g.ode)
  intro r hr
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hr with hr | hr
  · exact (h.mono hr).good
  · rw [← h.flow_trans (g.mono hr)]
    exact (g.mono hr).good

lemma change (h : Flows G μ s t z) (g : Flows G μ s u z) :
    Flows G μ t u (flow G μ s t z) := /-impl-/ by
  exact h.symm.trans (by rwa [h.flow_symm])

lemma flow_change (h : Flows G μ s t z) (g : Flows G μ s u z) :
    flow G μ t u (flow G μ s t z) = flow G μ s u z := /-impl-/
  h.ode.flow_change g.ode

end Flows

lemma eventually_uIcc {P : Type*} [TopologicalSpace P] {p : P} {s t : P → ℝ}
    (hs : ContinuousAt s p) (ht : ContinuousAt t p) {R : P → ℝ → Prop}
    (h : ∀ u ∈ uIcc (s p) (t p), ∀ᶠ q in 𝓝 (p, u), R q.1 q.2) :
    ∀ᶠ a in 𝓝 p, ∀ u ∈ uIcc (s a) (t a), R a u := /-impl-/
  eventually_all_uIcc hs ht h

namespace Flows

lemma hasDerivAt (h : Flows G μ s t z) :
    HasDerivAt (fun r => flow G μ s r z) (rhs G μ t (flow G μ s t z)) t := /-impl-/
  h.ode.hasDerivAt

end Flows

lemma flow_injOn : InjOn (flow G μ s t) {z | Flows G μ s t z} := /-impl-/ by
  intro x hx y hy he
  rw [← Flows.flow_symm hx, he, Flows.flow_symm hy]

lemma ordConnected_flows : OrdConnected {t | Flows G μ s t z} := /-impl-/ by
  constructor
  intro a ha b hb c hc
  rcases uIcc_subset_uIcc_union_uIcc (b := s) (Icc_subset_uIcc hc) with h | h
  · rw [uIcc_comm] at h; exact Flows.mono ha h
  · exact Flows.mono hb h

lemma sol_flow : Sol G μ (fun u => flow G μ s u z) {t | Flows G μ s t z} := /-impl-/
  ⟨fun _ h => Flows.good h, fun _ h => (Flows.hasDerivAt h).hasDerivWithinAt⟩

/-! ## Joint-in-times regularity and derivative -/

variable {k : ℕ∞}

namespace Flows

lemma reg (h : Flows G μ s t z) :
    CAt 1 (fun q => flow G μ q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/
  h.ode.contDiffAt fun _ hu => (h.mono hu).good.reg_rhs

lemma reg_of (h : Flows G μ s t z)
    (hG : ∀ u ∈ uIcc s t, CAt (k+1) G (event u (flow G μ s u z)))
    (hm : ∀ u ∈ uIcc s t, CAt (k+1) μ (event u (flow G μ s u z))) :
    CAt k (fun q => flow G μ q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/
  h.ode.contDiffAt fun u hu =>
    rhs_reg (h.mono hu).good.metric.temporal (h.mono hu).good.rad (hG u hu) (hm u hu)

lemma differentiableAt (h : Flows G μ s t z) :
    DifferentiableAt ℝ (flow G μ s t) z := /-impl-/
  h.reg.right.right.diff1

lemma fderiv_all (h : Flows G μ s t z) (ds dt : ℝ) (w : Phase n) :
    fderiv ℝ (fun q => flow G μ q.1 q.2.1 q.2.2) (s, t, z) (ds, dt, w) =
      dt • rhs G μ t (flow G μ s t z) +
      fderiv ℝ (flow G μ s t) z (w - ds • rhs G μ s z) := /-impl-/ by
  have hs : HasDerivAt (fun r => flow G μ r t z)
      (-fderiv ℝ (flow G μ s t) z (rhs G μ s z)) s :=
    h.ode.hasDerivAt_left fun _ hu => joint_of_contDiffAt (h.mono hu).good.reg_rhs
  rw [fderiv_split h.reg.diff1, fderiv_split h.reg.right.diff1,
    hs.hasFDerivAt.fderiv_apply, h.hasDerivAt.hasFDerivAt.fderiv_apply,
    map_sub, map_smul]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_neg]
  abel

end Flows

/-! ## Parameter dependence and openness of the flow domain -/

section Param
open scoped Est

variable {P : Type*} {A : Type} [TopologicalSpace P]
variable [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]

lemma postJoint {E F B : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {x : E} {f : P → E → F} {g : P → F → B} {p : P}
    (hf : Joint k f p x) (hg : Joint k g p (f p x)) :
    Joint k (fun p x => g p (f p x)) p x := /-impl-/
  hg.comp hf

omit [CompleteSpace A] in
lemma joint_rhs_param {G : P → A → X (n+1) → Mat (n+1)} {μ : P → A → X (n+1) → ℝ}
    {p : P} {a : A} (h : Good (G p a) (μ p a) t z)
    (hG : Joint (k+1) (fun p => uncurry (G p)) p (a, event t z))
    (hm : Joint (k+1) (fun p => uncurry (μ p)) p (a, event t z)) :
    Joint k (fun p q => rhs (G p q.1) (μ p q.1) q.2.1 q.2.2) p (a, t, z) := /-impl-/ by
  let f := fun p (a : A) => H (G p a) (μ p a)
  have j : Joint (k+1) (fun p q => f p q.1 q.2.1 q.2.2) p (a, t, z) := by
    have d : Joint (k+1) (fun _ q => (q.1, event q.2.1 q.2.2)) p (a, t, z) := by
      apply joint_const_param
      change CAt (k+1) _ _
      unfold event; est
    have e := ((postJoint d hG).prodMk ((postJoint d hm).prodMk joint_id.snd.snd.snd)).post
      ((ham_reg h.metric.temporal h.rad).lower le_top)
    exact e
  have jp (i : Fin n ⊕ Fin n) :
      Joint k (fun p q => pd i (f p q.1 q.2.1) q.2.2) p (a, t, z) := by
    let w := axis (Phase n) i
    apply ((j.fderiv le_rfl).clm_apply (joint_const (y := (0, 0, w)))).congr
    filter_upwards [(joint_succ_iff.mp j).2.1]
    rintro ⟨q, b, u, y⟩ dj
    have ins := (hasFDerivAt_const (𝕜 := ℝ) b y).prodMk
      ((hasFDerivAt_const u y).prodMk (hasFDerivAt_id y))
    have e := (dj.hasFDerivAt.comp y ins).fderiv_apply w
    exact e
  unfold rhs hamil
  exact (joint_pi.mpr (fun i => jp (.inr i))).prodMk (joint_pi.mpr fun i => (jp (.inl i)).neg)

lemma joint_flow_param {G : P → A → X (n+1) → Mat (n+1)} {μ : P → A → X (n+1) → ℝ}
    {p : P} {a : A} (hk : 1 ≤ k) (h : Flows (G p a) (μ p a) s t z)
    (hG : ∀ u ∈ uIcc s t, Joint (k+1) (fun p => uncurry (G p))
      p (a, event u (flow (G p a) (μ p a) s u z)))
    (hm : ∀ u ∈ uIcc s t, Joint (k+1) (fun p => uncurry (μ p))
      p (a, event u (flow (G p a) (μ p a) s u z))) :
    Joint k (fun p q => flow (G p q.1) (μ p q.1) q.2.1 q.2.2.1 q.2.2.2) p (a, s, t, z) := /-impl-/
  (Ode.joint_flow_param (v := fun p a => rhs (G p a) (μ p a)) hk h.ode
    (fun u hu => joint_rhs_param (G := G) (μ := μ)
      (h.mono hu).good (hG u hu) (hm u hu))).1

lemma flow_reg_param {G : A → X (n+1) → Mat (n+1)} {μ : A → X (n+1) → ℝ}
    {a : A} (hk : 1 ≤ k) (h : Flows (G a) (μ a) s t z)
    (hG : ∀ u ∈ uIcc s t,
      CAt (k+1) (uncurry G) (a, event u (flow (G a) (μ a) s u z)))
    (hm : ∀ u ∈ uIcc s t,
      CAt (k+1) (uncurry μ) (a, event u (flow (G a) (μ a) s u z))) :
    CAt k (fun q => flow (G q.1) (μ q.1) q.2.1 q.2.2.1 q.2.2.2) (a, s, t, z) := /-impl-/
  (joint_flow_param (G := fun _ => G) (μ := fun _ => μ) (p := ()) hk h
    (fun u hu => joint_const_param (hG u hu)) (fun u hu => joint_const_param (hm u hu))).contDiffAt

variable {G' : P → X (n+1) → Mat (n+1)} {μ' : P → X (n+1) → ℝ} {p : P}

-- begin internal

private lemma joint_rhs (h : Good (G' p) (μ' p) t z)
    (hG : Joint (k+1) G' p (event t z))
    (hm : Joint (k+1) μ' p (event t z)) :
    Joint k (fun p => uncurry (rhs (G' p) (μ' p))) p (t, z) := by
  have D : Joint (k+1) (fun _ q => q.2) p ((0 : ℝ), event t z) := joint_id.snd
  have a := postJoint D hG
  have b := postJoint D hm
  have i := joint_rhs_param (G := fun p _ => G' p) (μ := fun p _ => μ' p) (a := (0 : ℝ))
    h a b
  have d : Joint k (fun _ q => ((0 : ℝ), q)) p (t, z) := joint_const.prodMk joint_id
  have e := postJoint d i
  exact e

-- end internal

lemma joint_flow (hk : 1 ≤ k) (h : Flows (G' p) (μ' p) s t z)
    (hG : ∀ u ∈ uIcc s t, Joint (k+1) G' p (event u (flow (G' p) (μ' p) s u z)))
    (hm : ∀ u ∈ uIcc s t, Joint (k+1) μ' p (event u (flow (G' p) (μ' p) s u z))) :
    Joint k (fun p q => flow (G' p) (μ' p) q.1 q.2.1 q.2.2) p (s, t, z) := /-impl-/
  (Ode.joint_flow (v := fun p => rhs (G' p) (μ' p)) hk h.ode
    (fun u hu => joint_rhs (h.mono hu).good (hG u hu) (hm u hu))).1

lemma tendsto_event {Q : Type*} {l : Filter Q} {u : Q → ℝ} {y : Q → Phase n}
    (hu : Tendsto u l (𝓝 t)) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun q => event (u q) (y q)) l (𝓝 (event t z)) := /-impl-/ by
  have e := (event_reg _ _).continuousAt.tendsto.comp (hu.prodMk_nhds hy)
  exact e

-- begin internal

private lemma eventually_good {Q : Type*} {l : Filter Q} {u : Q → ℝ} {y : Q → Phase n}
    {a : Q → P} (h : Good (G' p) (μ' p) t z)
    (hG : Joint 2 G' p (event t z))
    (hm : Joint 2 μ' p (event t z))
    (hs : ∀ᶠ q in 𝓝 (p, event t z), (G' q.1 q.2).Symm)
    (ha : Tendsto a l (𝓝 p))
    (hu : Tendsto u l (𝓝 t)) (hy : Tendsto y l (𝓝 z)) :
    ∀ᶠ q in l, Good (G' (a q)) (μ' (a q)) (u q) (y q) := by
  have e := ha.prodMk_nhds (tendsto_event hu hy)
  have ht := hs.mp (hG.continuousAt.eventually h.metric.temporal.eventually)
  have hr := ((hG.continuousAt.tendsto.comp e).prodMk_nhds
    ((hm.continuousAt.tendsto.comp e).prodMk_nhds (continuousAt_snd.tendsto.comp hy))).eventually
      ((radicand_reg h.metric.temporal _ _).continuousAt.eventually (lt_mem_nhds h.rad))
  filter_upwards [e.eventually (hG.eventually (by decide)), e.eventually (hm.eventually (by decide)),
    e.eventually ht.eventually_nhds, hr] with q g m tq rq
  refine ⟨⟨g.contDiffAt, ?_⟩, m.contDiffAt, rq⟩
  exact (continuousAt_const.prodMk continuousAt_id).eventually tq

-- end internal

lemma eventually_flows (h : Flows (G' p) (μ' p) s t z)
    (hG : ∀ u ∈ uIcc s t, Joint 2 G' p (event u (flow (G' p) (μ' p) s u z)))
    (hm : ∀ u ∈ uIcc s t, Joint 2 μ' p (event u (flow (G' p) (μ' p) s u z)))
    (hs : ∀ u ∈ uIcc s t, ∀ᶠ q in 𝓝 (p, event u (flow (G' p) (μ' p) s u z)), (G' q.1 q.2).Symm) :
    ∀ᶠ q in 𝓝 (p, s, t, z), Flows (G' q.1) (μ' q.1) q.2.1 q.2.2.1 q.2.2.2 := /-impl-/ by
  refine (Ode.joint_flow (v := fun p => rhs (G' p) (μ' p)) le_rfl h.ode
    (fun u hu => joint_rhs (h.mono hu).good (hG u hu) (hm u hu))).2.mp ?_
  suffices ∀ᶠ q in 𝓝 (p, s, t, z), ∀ u ∈ uIcc q.2.1 q.2.2.1,
      Good (G' q.1) (μ' q.1) u (flow (G' q.1) (μ' q.1) q.2.1 u q.2.2.2)
    from this.mono fun _ g f => flows_of_ode f g
  apply eventually_uIcc continuousAt_snd.fst continuousAt_snd.snd.fst
  intro u hu
  have sub := uIcc_subset_uIcc (left_mem_uIcc (a := s)) hu
  apply eventually_good (h.mono hu).good (hG u hu) (hm u hu) (hs u hu)
  · exact continuousAt_fst.fst
  · exact continuousAt_snd
  · have j := joint_flow le_rfl (h.mono hu)
      (fun v hv => hG v (sub hv)) (fun v hv => hm v (sub hv))
    have d : ContinuousAt (fun q => (q.1.1, q.1.2.1, q.2, q.1.2.2.2)) ((p, s, t, z), u) := by fun_prop
    have e := j.continuousAt.tendsto.comp d
    exact e

end Param

lemma Flows.eventually (h : Flows G μ s t z) :
    ∀ᶠ q in 𝓝 (s, t, z), Flows G μ q.1 q.2.1 q.2.2 := /-impl-/ by
  have e := eventually_flows (p := ()) (G' := fun _ => G) (μ' := fun _ => μ) h
    (fun _ hu => joint_const_param (h.mono hu).good.metric.smooth)
    (fun _ hu => joint_const_param (h.mono hu).good.mass)
    (fun _ hu => continuousAt_snd.eventually (p := fun x => (G x).Symm)
      (h.mono hu).good.metric.metricAt.symm)
  exact (continuousAt_const.prodMk continuousAt_id).eventually e

lemma isOpen_flows : IsOpen {t | Flows G μ s t z} := /-impl-/ by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  exact (continuousAt_const.prodMk (continuousAt_id.prodMk continuousAt_const)).eventually
    (Flows.eventually hu)

/-! ## Null segments -/

namespace Segment

variable {D D' : Set (X (n+1))}

lemma self (hg : Good G 0 s z) (hx : event s z ∈ D) : Segment G s s z D := /-impl-/
  ⟨hg.flows, by simpa⟩

lemma start (h : Segment G s t z D) : event s z ∈ D := /-impl-/ by
  simpa using h.stays s left_mem_uIcc

lemma mem (h : Segment G s t z D) : event t (flow G 0 s t z) ∈ D := /-impl-/
  h.stays t right_mem_uIcc

lemma subset (h : Segment G s t z D) (hD : D ⊆ D') : Segment G s t z D' := /-impl-/
  ⟨h.flows, fun r hr => hD (h.stays r hr)⟩

lemma mono (h : Segment G s t z D) (hu : u ∈ uIcc s t) : Segment G s u z D := /-impl-/
  ⟨h.flows.mono hu, fun r hr => h.stays r (uIcc_subset_uIcc left_mem_uIcc hu hr)⟩

lemma symm (h : Segment G s t z D) : Segment G t s (flow G 0 s t z) D := /-impl-/ by
  refine ⟨h.flows.symm, fun r hr => ?_⟩
  rw [uIcc_comm] at hr
  rw [h.flows.flow_change (h.flows.mono hr)]
  exact h.stays r hr

lemma trans (h : Segment G s t z D) (g : Segment G t u (flow G 0 s t z) D) :
    Segment G s u z D := /-impl-/ by
  refine ⟨h.flows.trans g.flows, fun r hr => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := t) hr with hr | hr
  · exact h.stays r hr
  · rw [← h.flows.flow_trans (g.flows.mono hr)]
    exact g.stays r hr

lemma change (h : Segment G s t z D) (g : Segment G s u z D) :
    Segment G t u (flow G 0 s t z) D := /-impl-/ by
  exact h.symm.trans (by rwa [h.flows.flow_symm])

lemma eventually (h : Segment G s t z D) (hD : IsOpen D) :
    ∀ᶠ q in 𝓝 (s, t, z), Segment G q.1 q.2.1 q.2.2 D := /-impl-/ by
  suffices ∀ᶠ q in 𝓝 (s, t, z), ∀ u ∈ uIcc q.1 q.2.1, event u (flow G 0 q.1 u q.2.2) ∈ D
    from (h.flows.eventually.and this).mono fun _ k => ⟨k.1, k.2⟩
  apply eventually_uIcc continuousAt_fst continuousAt_snd.fst
  intro u hu
  have d : ContinuousAt (fun q => (q.1.1, q.2, q.1.2.2)) ((s, t, z), u) := by fun_prop
  have e := tendsto_event continuousAt_snd ((h.flows.mono hu).reg.continuousAt.tendsto.comp d)
  exact e.eventually (hD.mem_nhds (h.stays u hu))

lemma reg_of (h : Segment G s t z D) (hG : COn (k+1) G D) :
    CAt k (fun q => flow G 0 q.1 q.2.1 q.2.2) (s, t, z) := /-impl-/
  h.flows.reg_of (fun u hu => hG _ (h.stays u hu)) (fun _ _ => contDiffAt_const)

end Segment

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ray
