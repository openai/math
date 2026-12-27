module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Hub
public import Mathlib.RingTheory.FreeRing
import Mathlib.Topology.Algebra.UniformRing

/-! # Extension principle

A hub gives a single convergence test. Consider nets of finite expressions
in marker generators tending to zero in that ring. To extend the hub actions
to a new window, show that such nets also tend to zero there.

We only use this implication, not any hard-to-compute exact topology on
the hub: in applications, a baseline family of windows suffices to test
convergence on all windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Topology Filter

namespace BSD.P3
open Marker

namespace Marker.Ops

variable {K R S : Type*} [Ring R] [Ring S]

abbrev Expr (K : Type*) := FreeRing (Ori × K × NonemptyInterval ℝ)

variable (O : Ops K R)

def eval : Expr K →+* R := FreeRing.lift fun (u,a,I) => O.repl u a I

@[simp] lemma eval_of (u a I) : O.eval (FreeRing.of (u,a,I)) = O.repl u a I :=
  FreeRing.lift_of ..

lemma eval_map (φ : R →+* S) : (O.map φ).eval = φ.comp O.eval := by
  apply FreeRing.hom_ext
  rintro ⟨u,a,I⟩
  simp [map]


lemma eval_pair (O' : Ops K S) (T : Subring (R × S))
    (h : ∀ u a I, (O.repl u a I, O'.repl u a I) ∈ T) (x) :
    (O.eval x, O'.eval x) ∈ T := by
  induction x using FreeRing.induction_on with
  | neg_one => simp; exact T.neg_mem T.one_mem
  | of b => obtain ⟨u,a,I⟩ := b; simpa using h u a I
  | add _ _ hx hy => simp; exact T.add_mem hx hy
  | mul _ _ hx hy => simp; exact T.mul_mem hx hy

end Marker.Ops


namespace WindowHub

variable {p : Nat.Primes} (H : WindowHub p)

/-- Convergence-to-zero filter on expressions. -/
def vanishing : Filter (Ops.Expr P2.Qbar) :=
  comap H.acts.marker.eval (𝓝 0)

variable {S : Type*} [Ring S]

def Detects [TopologicalSpace S] (O : Ops P2.Qbar S) : Prop :=
  Tendsto O.eval H.vanishing (𝓝 0)

lemma detects : H.Detects H.acts.marker := tendsto_comap

variable {H}

lemma Detects.map [TopologicalSpace S] {R : Type*} [Ring R] [TopologicalSpace R]
    {O : Ops P2.Qbar R} (h : H.Detects O) (φ : R →+* S) (hc : Continuous φ) :
    H.Detects (O.map φ) := by
  rw [Detects,Ops.eval_map]
  simpa only [map_zero] using! (hc.tendsto 0).comp h

lemma Rep.detects [TopologicalSpace S] {A : WindowActions p S} (h : H.Rep A) :
    H.Detects A.marker := by
  obtain ⟨φ,hφ,rfl⟩ := h
  exact H.detects.map φ hφ


variable [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S] [T2Space S] [CompleteSpace S]

lemma Detects.exists_extend {O : Ops P2.Qbar S} (h : H.Detects O) :
    ∃ φ : H.ring →+* S, Continuous φ ∧ ∀ u a I, φ (H.acts.marker.repl u a I) = O.repl u a I := by
  let := IsTopologicalAddGroup.rightUniformSpace H.ring
  have : IsUniformAddGroup H.ring := isUniformAddGroup_of_addCommGroup
  let F := H.acts.marker.eval
  let : UniformSpace (Ops.Expr P2.Qbar) := UniformSpace.comap F inferInstance
  have ui : IsUniformInducing F := ⟨rfl⟩
  have := ui.isUniformAddGroup F
  have hd : DenseRange F := by
    intro x
    exact H.all (S := F.range.topologicalClosure) isClosed_closure (fun u a I =>
      subset_closure (show _ ∈ F.range from ⟨FreeRing.of (u,a,I),Ops.eval_of ..⟩)) x
  have hc : UniformContinuous O.eval := by
    apply uniformContinuous_of_continuousAt_zero
    rw [ContinuousAt,ui.isInducing.nhds_eq_comap,map_zero,map_zero]
    exact h
  refine ⟨IsDenseInducing.extendRingHom ui hd hc,
    (uniformContinuous_uniformly_extend ui hd hc).continuous,fun u a I => ?_⟩
  rw [← Ops.eval_of,← Ops.eval_of]
  exact (ui.isDenseInducing hd).extend_eq hc.continuous _


lemma Detects.exists_rep {O : Ops P2.Qbar S} (h : H.Detects O) (l : O.Laws (PUnitAt p)) :
    ∃ A, H.Rep A ∧ A.marker = O := by
  obtain ⟨φ,hφ,e⟩ := h.exists_extend
  refine ⟨_,H.rep.map φ hφ,Ops.ext ?_ (funext fun u => funext fun a => funext fun I => e u a I)⟩
  funext u I
  rw [WindowActions.map_proj,H.laws.marker.proj_eq,l.proj_eq,map_sub]
  exact congrArg₂ _ (e ..) (e ..)

end WindowHub
end BSD.P3

end OAI.NumberTheory.BirchSwinnertonDyer
