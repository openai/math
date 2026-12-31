module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.SimultaneousTransfer
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimNeutral
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.StepBound
import OAI.NumberTheory.Langlands.Profile.StepApprox

/-!
# Hub transfer: uniform control of all slot cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open Arith Price Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}

theorem tight_slot {F : GField} {r w : ℝ}
    {X : ∀ i, (R i).Bundle} {P : ∀ i, Profile F.G → (X i).Cut}
    (h : ∀ᶠ i in U.f, IsSlots (X i) r w (P i) ∧ Cheap F (X i) r w (P i))
    (f : Profile F.G) : Tight U X (fun i => P i f) := by
  have hr := h.exists.choose_spec.1.mult_nonneg
  refine (tight_iff _).mpr fun ε he => ?_
  have hr' : 0 < r+1 := by positivity
  obtain ⟨g,hg,hd⟩ := Profile.dense_step.exists_dist_lt f (div_pos he hr')
  have hrd : r * dist f g < ε :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      dist_nonneg) ((lt_div_iff₀' hr').mp hd)
  obtain ⟨c,hc⟩ := step_bound r w (rate F) (show g.Step from hg)
  refine ⟨c, fun i => P i g, h.mono fun i hi => ?_⟩
  exact ⟨hc hi.1 hi.2, (hi.1.rdist_le_mul f g).trans_lt hrd⟩

variable {p : Passage U R S} {A K B L} (e : Palettes.Reaches p A K B L)
  {r w : ℝ} {x : ∀ i, Hub (R i)}
  (h : ∀ᶠ i in U.f, (x i).Works (A i) (K i) r w)

include e h

theorem hub_controlled :
    UI U (fun i => (x i).X) ∧
    (∀ j, 0 ≤ j → Tight U (fun i => (x i).X) (fun i => (x i).L j)) ∧
    (∀ F ∈ L, ∀ f, Tight U (fun i => (x i).X) (fun i => (x i).slot F f)) :=
  ⟨.of_neutral ⟨_, h.mono fun _ hi => hi.rank.le⟩ (h.mono fun _ hi => hi.neutral),
   fun _ hj => tight_of_bdd _ 0 (h.mono fun _ hi => ge_of_eq (by rw [hi.clear hj]; simp)),
   fun F hF => tight_slot ((h.and (e.fields hF)).mono fun _ hi =>
     ⟨(hi.1.active hi.2).toIsSlots, (hi.1.active hi.2).cheap⟩)⟩

theorem hub_traced (ui) : Hub.Trace p x (Hub.lim p x) L (p.toTotal ui) where
  L hj := p.totalCut_spec _ ui ((p.toTotal ui).exists_Cut_of_tight
    ((hub_controlled e h).2.1 _ hj))
  slot hF f := p.totalCut_spec _ ui ((p.toTotal ui).exists_Cut_of_tight
    ((hub_controlled e h).2.2 _ hF f))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
