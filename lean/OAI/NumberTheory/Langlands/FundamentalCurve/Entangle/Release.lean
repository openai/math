module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Port
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Compact

@[expose] public section

open Set Filter Matrix Topology
open scoped Matrix.Norms.Elementwise BigOperators
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Entangle


variable {ι j : Type} [Fintype ι] [Fintype j]

/-- Test substitution acting on states, contravariant. -/
def via (C : Fin 2 → Matrix ι j ℝ) :
    State (Test ι) →ₗ[ℝ] State (Test j) :=
  State.pullLin (tests _) (substitute C)

lemma via_def (C : Fin 2 → Matrix ι j ℝ) (s : State (Test ι)) :
    via C s = s.pull (tests _) (substitute C) := rfl

/-- Output pattern on terminal probes. -/
structure Released (a : ℝ) (s : State (Test ι)) : Prop where
  flat b x : s.r (probe b x) = 0
  b_in b x y : s.b (probe b x) (probe b y) = 0
  bAB x y : s.b (probe 0 x) (probe 1 y) = -(a * (x ⬝ᵥ y)^2)
  gAA x y : s.g (probe 0 x) (probe 0 y) = (x ⬝ᵥ y)^2
  gAB x y : s.g (probe 0 x) (probe 1 y) = a * (x ⬝ᵥ y)^2

variable {k : Type} [Fintype k]

lemma via_via (C : Fin 2 → Matrix ι j ℝ) (D : Fin 2 → Matrix j k ℝ)
    (s : State (Test ι)) :
    via D (via C s) = via (fun b => C b * D b) s := by
  rw [via_def, via_def, via_def, State.pull_comp _ _ _ (fun _ h => substitute_mem D h)]
  congr 1
  exact LinearMap.ext (substitute_comp C D)

lemma Legal.via {s : State (Test ι)} (h : Legal (tests _) s)
    (C : Fin 2 → Matrix ι j ℝ) :
    Legal (tests _) (via C s) :=
  h.pull (tests_cone _) (fun _ hi => substitute_mem C hi)

lemma continuous_via (C : Fin 2 → Matrix ι j ℝ) :
    Continuous (via C) := by
  have cf : Continuous (fun f : Form (Test ι) => f.pull (substitute C)) := by
    rw [continuous_iff_continuousAt]
    exact fun _ => Form.tendsto_iff.mpr fun _ _ => (Form.cont ..).continuousAt
  refine Continuous.prodMk ?_ ((cf.comp State.e_cont).prodMk
    ((cf.comp State.g_cont).prodMk (cf.comp State.h_cont)))
  apply continuous_pi
  intro X
  change Continuous (fun s => (via C s).w X)
  simp only [via_def,State.w_pull_formula]
  split
  · exact State.w_cont _
  · exact continuous_const

lemma tendsto_via {I : Type*} {l : Filter I}
    {C : Fin 2 → Matrix ι j ℝ} {c : I → Fin 2 → Matrix ι j ℝ}
    {s : State (Test ι)} {f : I → State (Test ι)}
    (hc : Tendsto c l (𝓝 C)) (hs : Tendsto f l (𝓝 s))
    (hf : ∀ᶠ i in l, Legal (tests _) (f i)) :
    Tendsto (fun i => via (c i) (f i)) l (𝓝 (via C s)) := by
  have ts X : Tendsto (fun i => substitute (c i) X) l (𝓝 (substitute C X)) := by
    refine tendsto_pi_nhds.mpr fun b => ?_
    have t := tendsto_pi_nhds.mp hc b
    have q : Continuous (fun p : Matrix ι j ℝ => p * X b * pᵀ) := by fun_prop
    exact (q.tendsto _).comp t
  have tf {p : Form (Test ι)} {g : I → Form (Test ι)} (h : Tendsto g l (𝓝 p)) :
      Tendsto (fun i => (g i).pull (substitute (c i))) l (𝓝 (p.pull (substitute C))) :=
    Form.tendsto_iff.mpr fun X Y => Form.tendsto h (ts X) (ts Y)
  refine Tendsto.prodMk_nhds ?_ ((tf ((State.e_cont.tendsto _).comp hs)).prodMk_nhds
    ((tf ((State.g_cont.tendsto _).comp hs)).prodMk_nhds (tf ((State.h_cont.tendsto _).comp hs))))
  refine tendsto_pi_nhds.mpr fun X => ?_
  change Tendsto (fun i => (via (c i) (f i)).w X) l (𝓝 ((via C s).w X))
  simp only [via_def,State.w_pull_formula]
  split
  · exact state_w_limit (tests_cone _) hf hs (ts X)
      (substitute_mem _ ‹_›) (Eventually.of_forall fun _ => substitute_mem _ ‹_›)
  · exact tendsto_const_nhds

lemma Legal.continuous_via {s : State (Test ι)} (h : Legal (tests _) s) :
    Continuous (fun C : Fin 2 → Matrix ι j ℝ => Entangle.via C s) :=
  continuous_iff_continuousAt.mpr fun _ =>
    tendsto_via tendsto_id tendsto_const_nhds (Eventually.of_forall fun _ => h)

end OAI.NumberTheory.Langlands.FundamentalCurve.Entangle
