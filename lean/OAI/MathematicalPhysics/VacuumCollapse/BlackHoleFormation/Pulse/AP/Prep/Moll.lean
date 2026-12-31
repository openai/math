module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SolveSpin
public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.SpinRep
import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.APSpinRep
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Periodize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.Mollify

/-!
# Equivariant projection and smoothing

Operate on raw fields first (cutoffs, mollification etc.), then enforce
equivariance by a fixed projection. On each angle it samples the field
only at unit spinors.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep

set_option autoImplicit false

public section
noncomputable section

open SmoothBranching

open Set Filter
open scoped ContDiff Topology SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

@[expose] section

def rep : SpinRep State where
  act := State.turnL
  one := State.turn_one
  mul := State.spinAction.mul _ _
  cd := State.spinAction.cd

def project (f : Pt → State) (p : Pt) : State :=
  rep.proj (fun u => f (p.1, u)) p.u

def SmoothField (f : Pt → State) : Prop :=
  ∀ p : Pt, p.u ≠ 0 → ContDiffAt ℝ ∞ f p

end

lemma project_equiv (f) : IsEquiv (project f) :=
  fun p hp _ hc => rep.proj_smul hc hp (fun u => f (p.1, u))

variable {f g : Pt → State} {p : Pt}

lemma project_cd {n : ℕ∞ω} (hn : n ≤ ∞) (hp : p.u ≠ 0)
    (hf : ∀ c : ℂ, c ≠ 0 → ContDiffAt ℝ n f (p.turn c)) :
    ContDiffAt ℝ n (project f) p :=
  rep.contDiffAt_proj (x := p.1) (f := fun x u => f (x, u)) hp hn (fun c hc _ => hf c hc)

lemma SmoothField.project (hf : SmoothField f) : SmoothField (project f) :=
  fun _ hp => project_cd le_rfl hp (fun _ hc => hf _ (Pt.turn_ne hp hc))

lemma project_germ (hp : p.u ≠ 0) (hg : IsEquiv g)
    (hf : ∀ u, qsq u = 1 → f =ᶠ[𝓝 (p.1, u)] g) :
    project f =ᶠ[𝓝 p] g := by
  have e : ∀ᶠ x in 𝓝 p.1, ∀ u ∈ {u | qsq u = 1}, f (x, u) = g (x, u) :=
    isCompact_qsq.eventually_forall_of_forall_eventually hf
  filter_upwards [continuousAt_fst.eventually e, continuousAt_snd.eventually_ne hp]
    with q e hq
  exact rep.proj_eq hq (fun _ hc h => (e _ h).trans (hg q hq _ hc))

variable {B : Box} {n : ℕ}

lemma project_strong {ι : Type} {z : Filter ι} {s : ι → Pt → State}
    (c : TendsCOn n z s f univ)
    (h : ∀ p ∈ B.set, project f =ᶠ[𝓝 p] g) :
    StrongNear n z (fun i => project (s i)) g B.set := by
  intro p hp
  filter_upwards [(h p hp).eventuallyEq_nhds,
    continuousAt_snd.eventually_ne hp.2.2] with q e hq
  have hn : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  exact (rep.tendsCAt_proj (x := q.1) (f := fun i => Function.curry (s i))
    (g := Function.curry f) hq hn (fun _ _ _ => c _ trivial)).congr
      (.of_forall fun _ => rfl) e

/-- Trim a field: cut it down to a given neighborhood of the box,
obtaining global regularity, preserving box germs after projection. -/
lemma trim (b : B.Tidy) (h : IsEquiv f) (cf : ∀ p ∈ B.set, ContDiffAt ℝ n f p)
    {U : Set Pt} (near : ∀ p ∈ B.set, U ∈ 𝓝 p) :
    ∃ χ : Pt → ℝ, ContDiff ℝ n χ ∧
      ContDiff ℝ n (fun p => χ p • f p) ∧
      (∀ p ∈ B.set, project (fun q => χ q • f q) =ᶠ[𝓝 p] f) ∧
      (∀ p ∉ U, ∀ᶠ q in 𝓝 p, χ q • f q = 0) := by
  let D := U ∩ {p | ContDiffAt ℝ n f p}
  have sub : B.footprint ×ˢ {u | qsq u = 1} ⊆ interior D := by
    intro p hp
    have m : p ∈ B.set := B.set_eq.symm ▸ ⟨hp.1, ne_zero_of_qsq hp.2⟩
    exact mem_interior_iff_mem_nhds.mpr (inter_mem (near p m) ((cf p m).eventually (by simp)))
  obtain ⟨χ, c, -, one, zero⟩ := PDE.exists_contDiff_cutoff_of_isClosed
    (b.compact.prod isCompact_qsq).isClosed isOpen_interior.isClosed_compl
      (disjoint_compl_right.mono_left sub)
  have cn : ContDiff ℝ n χ := c.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [eventually_nhdsSet_iff_forall] at one zero
  have z {p} (hp : p ∉ D) : ∀ᶠ q in 𝓝 p, χ q • f q = 0 :=
    (zero p (fun m => hp (interior_subset m))).mono fun q e => by rw [e, zero_smul]
  refine ⟨χ, cn, contDiff_iff_contDiffAt.mpr ?_, ?_, fun _ hp => z (fun hd => hp hd.1)⟩
  · intro p
    by_cases hp : p ∈ D
    · exact cn.contDiffAt.smul hp.2
    · exact contDiffAt_const.congr_of_eventuallyEq (z hp)
  · rw [Box.set_eq]
    intro p hp
    refine project_germ hp.2 h fun u hu => ?_
    filter_upwards [one (p.1, u) ⟨hp.1, hu⟩] with q e
    rw [e, one_smul]

/-- Smooth approximation of an equivariant field on a box. -/
theorem smoothApprox (b : B.Tidy) (h : IsEquiv f) (cf : ∀ p ∈ B.set, ContDiffAt ℝ n f p) :
    ∃ s : ℕ → Pt → State, (∀ i, IsEquiv (s i)) ∧ (∀ i, SmoothField (s i)) ∧
      StrongNear n atTop s f B.set := by
  obtain ⟨χ, -, c, e, -⟩ := trim b h cf (fun _ _ => univ_mem)
  obtain ⟨g, sm, v, -⟩ := PDE.smoothApprox (n := n) c
  exact ⟨_, fun _ => project_equiv _, fun i => SmoothField.project
    (fun _ _ => (sm i).contDiffAt), project_strong v e⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.AP.Prep
