module

public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.HyperfiniteJoining.Scene
public import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.Vortex.Foundation
import OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer.TFast
import OAI.Analysis.AsymptoticField.DirectionalJets
import OAI.Analysis.AsymptoticField.Flow.RoomAPI

/-!
# Joining two ambient stages

Use price and local uniqueness to agree in the tiny collar. Then
global regularity / NI follow from the open witnesses of the intervals.
Stability pastes with multiplied cost.
-/

open OAI.Analysis.AsymptoticField.Flow OAI.Analysis.AsymptoticField.SeparatedParameters
open OAI.Analysis.AsymptoticField.SmoothRepresentative OAI.Analysis.AsymptoticField.Stress
open OAI.Analysis.PotentialTheory.BiotSavart
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

noncomputable section

namespace HarmonicTransfer.HyperfiniteJoining

open Analysis.AsymptoticField Set Metric Filter
open scoped Topology FastCol

/-- Splice at one time. -/
@[expose] public def splice [Scale] (m : 𝓡) (L M : Vortex) : Vortex := fun p =>
  if p.1 ≤ m then L p else M p

variable [Scale] [Params]

public theorem openRep_stage (a b) : OpenRep (stage a b) :=
  openRep_thicken_Icc (Real.exp_pos _) _ _

public theorem openScope {I} (ho : OpenRep I) : OpenRep (scope I) := ho.prod (.ball ..)

-- Pointwise consequences to transfer to larger/smaller intervals and
-- across congruence. Global regularity will follow from `Evolving`.
structure AtTime (t : 𝓡) (H : 𝓡 → AsymptoticVector3 → AsymptoticVector3)
    (C A : ℝ) (L : Vortex) : Prop where
  div : ∀ x, cdiv univ (H t) x = 0
  curl : ∀ x, ccurl univ (H t) x = 0
  price : ∀ σ, ‖σ‖ < Slot.tiny → L.Price C 1 (t, σ)
  confined : ∀ σ, ‖σ‖ < Slot.tiny → Function.support (L (t, σ)) ⊆ closedBall 0 1
  far : ∀ x, 1 < ‖x‖ → JetBound (closedBall 0 sight ×ˢ closedBall 0 ‖x‖)
    (fun q => L.b (q.1, 0) q.2) (t, x) A
  far1 : ∀ x, 1 < ‖x‖ → JetBound (closedBall 0 sight ×ˢ closedBall 0 ‖x‖)
    (Function.uncurry L.b1) (t, x) variationCost

variable {I H γ C A r L}

theorem Ambient.atTime (h : Ambient I H γ C A r L) {t} (ht : t ∈ I) :
    AtTime t H C A L :=
  ⟨h.command.div _ ht, h.command.curl _ ht,
   fun _ hσ => h.price _ (mem_scope.mpr ⟨ht, hσ⟩),
   fun _ hσ => h.confined _ (mem_scope.mpr ⟨ht, hσ⟩),
   h.far.jet _ ht, h.far1.jet _ ht⟩

variable [NearlyInternal.ColKernelTheory]

/-- Layers coinciding at the knot coincide throughout its tiny collar. -/
public theorem overlap [FarApart] {m H} {U M : Vortex}
    (l : U.Evolving (scope (stage m m)) H (fun p => p.2 * γ p.1))
    (r : M.Evolving (scope (stage m m)) H (fun p => p.2 * γ p.1))
    (lp : ∀ p ∈ scope (stage m m), U.Price deep 1 p)
    (rp : ∀ p ∈ scope (stage m m), M.Price deep 1 p)
    (hγ : NearlyInternalOn γ (stage m m))
    (seam : ∀ σ, ‖σ‖ < Slot.tiny → U (m, σ) = M (m, σ)) :
    EqOn U M (scope (stage m m)) := by
  rintro ⟨t, σ⟩ hp
  have ht := mem_stage_self.mp hp.1
  refine l.local_unique r (NearlyInternalOn.id.snd.mul
    (hγ.comp NearlyInternalOn.id.fst fun _ h => h.1)) lp rp
    ?_ (ht.trans_le (by tfast)) (seam σ (mem_scope.mp hp).2)
  intro u hu
  exact ⟨(ordConnected_thicken ordConnected_Icc).uIcc_subset
    (left_mem_stage le_rfl) hp.1 hu, hp.2⟩

-- Avoid costly defeq unfolding through the kernel bodies.
attribute [local irreducible] NearlyInternal.cBs

theorem Ambient.form (hi : IsOpen I)
    (ev : (L : Vortex).Evolving (scope I) (fun p => H p.1) (fun p => p.2 * γ p.1))
    (room : Room (L.current H) H I workspace r C)
    (hh : ∀ t ∈ I, AtTime t H C A L) :
    Ambient I H γ C A r L := by
  have cf : ∀ p ∈ scope I, Function.support (L p) ⊆ closedBall 0 1 :=
    fun _ h => (hh _ h.1).confined _ (mem_ball_zero_iff.mp h.2)
  exact {
    isOpen := hi
    command := {
      reg := ev.ambient.comp ((RegularOn.id.fst.prod (RegularOn.const 0)).prod RegularOn.id.snd)
        (fun _ h => ⟨zero_mem_scope h.1, trivial⟩)
      div t ht := (hh t ht).div
      curl t ht := (hh t ht).curl
    }
    evolving := ev
    price _ h := (hh _ h.1).price _ (mem_ball_zero_iff.mp h.2)
    confined := cf
    far := {
      reg := ev.reg_b.comp ((RegularOn.id.fst.prod (RegularOn.const 0)).prod RegularOn.id.snd)
        (fun _ h => ⟨zero_mem_scope h.1, trivial⟩)
      jet t ht := (hh t ht).far
    }
    far1 := {
      reg := ev.reg_b1.mono (fun _ h => ⟨zero_mem_scope h.1, trivial⟩)
      jet t ht := (hh t ht).far1
    }
    room := room
  }

namespace Ambient
variable (h : Ambient I H γ C A r L)
include h

public theorem restrict {U} (hu : IsOpen U) (s : U ⊆ I) :
    Ambient U H γ C A r L :=
  form hu (h.evolving.mono (isOpen_scope hu) (scope_mono s))
    (h.room.mono s) (fun _ ht => h.atTime (s ht))

public theorem weaken {C' A'} (hc : C ≤ C') (ha : A ≤ A') :
    Ambient I H γ C' A' r L :=
  form h.isOpen h.evolving (h.room.weaken hc) (fun _ ht => { h.atTime ht with
    price σ hs := ((h.atTime ht).price σ hs).weaken hc le_rfl zero_le_one
    far x hx := ((h.atTime ht).far x hx).mono ha
  })

public theorem congr {H' γ' M} (hH : EqOn H H' I) (hγ : EqOn γ γ' I) (e : EqOn L M (scope I)) :
    Ambient I H' γ' C A r M := by
  refine form h.isOpen (h.evolving.congr (fun _ hp => hH hp.1)
    (fun p hp => congrArg (p.2 * ·) (hγ hp.1)) e)
    (h.room.congr ?_ hH.symm) (fun t ht => ?_)
  · intro t ht
    rw [Vortex.current, Vortex.current, Vortex.base, Vortex.base, hH ht,
      e (zero_mem_scope ht)]
  have g := h.atTime ht
  have b {s} (hs : s ∈ I) : LocalAgreement L M s :=
    mem_of_superset (ball_mem_nhds 0 (Real.exp_pos _))
      (fun σ hσ => e (show (s, σ) ∈ scope I from ⟨hs, hσ⟩))
  exact {
    div := by rw [← hH ht]; exact g.div
    curl := by rw [← hH ht]; exact g.curl
    price σ hs := (g.price σ hs).price_congr (e.eventuallyEq_of_mem
      (h.evolving.isOpen.mem_nhds (mem_scope.mpr ⟨ht, hs⟩)))
    confined σ hs := by rw [← e (mem_scope.mpr ⟨ht, hs⟩)]; exact g.confined σ hs
    far x hx := (g.far x hx).congr
      ((continuous_fst.continuousAt.eventually (h.isOpen.eventually_mem ht)).mono
        (fun _ hs => congrFun (congrArg Raw.b (b hs).base.symm) _))
    far1 x hx := (g.far1 x hx).congr
      ((continuous_fst.continuousAt.eventually (h.isOpen.eventually_mem ht)).mono
        (fun _ hs => congrFun (b hs).b1.symm _))
  }

end Ambient

namespace Ambient

public theorem union {a m b} (l : Ambient (stage a m) H γ C A r L)
    (r' : Ambient (stage m b) H γ C A r L)
    (am : a ≤ m) (mb : m ≤ b)
    (room : Room (L.current H) H (stage a b) workspace r C) :
    Ambient (stage a b) H γ C A r L := by
  refine form isOpen_stage ?_ room (fun t ht => ?_)
  · rw [scope, ← stage_union am mb, union_prod]
    exact l.evolving.union r'.evolving (openScope (openRep_stage _ _)) (openScope (openRep_stage _ _))
  rw [← stage_union am mb] at ht
  exact ht.elim l.atTime r'.atTime

public theorem agree [FarApart] {m M}
    (l : Ambient (stage m m) H γ C A r L) (r' : Ambient (stage m m) H γ C A r M)
    (c : C ≤ deep)
    (hγ : NearlyInternalOn γ (stage m m))
    (seam : ∀ σ, ‖σ‖ < Slot.tiny → L (m, σ) = M (m, σ)) :
    EqOn L M (scope (stage m m)) :=
  overlap l.evolving r'.evolving (l.weaken c le_rfl).price (r'.weaken c le_rfl).price hγ seam

public theorem splice [FarApart] {a m b D M}
    (l : Ambient (stage a m) H γ C A r L) (r' : Ambient (stage m b) H γ D A r M)
    (am : a ≤ m) (mb : m ≤ b)
    (c : C ≤ deep) (d : D ≤ deep)
    (hr : r ≤ workspace)
    (hγ : NearlyInternalOn γ (stage m m))
    (seam : ∀ σ, ‖σ‖ < Slot.tiny → L (m, σ) = M (m, σ)) :
    Ambient (stage a b) H γ (C * D) A r (HyperfiniteJoining.splice m L M) ∧
      EqOn (HyperfiniteJoining.splice m L M) L (scope (stage a m)) ∧
      EqOn (HyperfiniteJoining.splice m L M) M (scope (stage m b)) := by
  have e := agree
    ((l.restrict isOpen_stage (stage_subset am le_rfl)).weaken c le_rfl)
    ((r'.restrict isOpen_stage (stage_subset le_rfl mb)).weaken d le_rfl)
    le_rfl hγ seam
  have el : EqOn (HyperfiniteJoining.splice m L M) L (scope (stage a m)) := by
    intro p hp
    rw [HyperfiniteJoining.splice]
    split
    · rfl
    · exact (e ⟨stage_right (m := m) le_rfl hp.1 (le_of_not_ge ‹_›), hp.2⟩).symm
  have er : EqOn (HyperfiniteJoining.splice m L M) M (scope (stage m b)) := by
    intro p hp
    rw [HyperfiniteJoining.splice]
    split
    · exact e ⟨stage_left le_rfl hp.1 ‹_›, hp.2⟩
    · rfl
  have hl := l.congr (eqOn_refl ..) (eqOn_refl ..) el.symm
  have hr' := r'.congr (eqOn_refl ..) (eqOn_refl ..) er.symm
  have hC := (l.price _ (zero_mem_scope (right_mem_stage am))).large
  have hD := (r'.price _ (zero_mem_scope (left_mem_stage mb))).large
  exact ⟨union
    (hl.weaken (le_mul_of_one_le_right (zero_le_one.trans hC) hD) le_rfl)
    (hr'.weaken (le_mul_of_one_le_left (zero_le_one.trans hD) hC) le_rfl)
    am mb (hl.room.cut hr'.room hr hC hD (b := m)
      (fun _ h => stage_left am h.1 h.2) (fun _ h => stage_right mb h.1 h.2)), el, er⟩

end Ambient

omit [NearlyInternal.ColKernelTheory] in
public theorem Glow.splice {a m b U M}
    (l : Glow (stage a m) U) (r : Glow (stage m b) M)
    (am : a ≤ m) (mb : m ≤ b) :
    Glow (stage a b) (fun z => HyperfiniteJoining.splice m (U z) (M z)) := by
  constructor <;> intro t ht <;> by_cases h : t ≤ m <;>
    simp only [Vortex.b1, Vortex.b, HyperfiniteJoining.splice, h, ↓reduceIte]
  · exact l.base _ (stage_left am ht h)
  · exact r.base _ (stage_right mb ht (le_of_not_ge h))
  · exact l.variation _ (stage_left am ht h)
  · exact r.variation _ (stage_right mb ht (le_of_not_ge h))

end HarmonicTransfer.HyperfiniteJoining

end

end OAI.MathematicalPhysics.NavierStokes
