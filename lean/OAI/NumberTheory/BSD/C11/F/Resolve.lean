module

public import OAI.NumberTheory.BSD.C11.F.Resolve.Fee
public import OAI.NumberTheory.BSD.C11.F.Resolve.Map
public import OAI.NumberTheory.BSD.C11.C.Lift.Uncenters
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
import OAI.NumberTheory.BSD.Prob.Degree.Law
import OAI.NumberTheory.BSD.Prob.Label.Construct

/-!
Bundles the core API on `OAI.NumberTheory.BSD.Degree.Resolved`, adding connections
to laws and to uncentering. For sandwiches see `Resolve.Sandwich`.
-/

set_option autoImplicit false

public section
open MeasureTheory Set OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.BSD.Degree.Resolved

variable {L : Type*} [RankLat L] {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
variable {D E : Degree L} {x : Label L α} {y : Label L β} {f : α → ℝ} {g : β → ℝ}

lemma law (h : D.Resolved x f) : D.law = Law.of x.mass f h.integrable :=
  law_eq_of_call (funext fun t => by rw [Law.call_of, h.call])

set_option backward.isDefEq.respectTransparency false in
lemma lawOn (h : D.Resolved x f) (s : Set α) :
    D.lawOn (x.ev s) = Law.of _ f (h.integrable.integrableOn (s := s)) :=
  lawOn_eq_of_call (funext fun t => by rw [Law.call_of, h.callOn])

/-- Add a central shift (possibly on a coarsening of the score labels). -/
lemma uncenter' (h : D.Resolved x f) (p : α → β) (hp : AEMeasurable p x.mass)
    (he : x.map p = y) (hu : D.Uncenters E y g) :
    E.Resolved x (fun a => f a + g (p a)) := by
  have hm : x.mass.map p = y.mass := by rw [← he, x.mass_map' hp]
  have hi : Integrable (fun a => g (p a)) x.mass := by
    have hi : Integrable g (x.mass.map p) := hm.symm ▸ hu.integrable
    exact (integrable_map_measure hi.1 hp).mp hi
  have hm' (s : Set α) : (x.mass.restrict s).map p = y.massOn (x.ev s) := by
    rw [← he, (x.preserves_ev s).massOn_map' hp, x.massOn_ev]
  have ht (s : Set α) (k : β → ℝ) (hk : Integrable k y.mass) :
      (∫ b, k b ∂y.massOn (x.ev s)) = ∫ a in s, k (p a) ∂x.mass := by
    rw [← hm', integral_map hp.restrict]
    rw [hm']
    exact (hk.mono_measure (y.massOn_le _)).1
  refine h.add_bound hi (by rw [hu.reg]; exact fun _ => id)
    (by rw [hu.reg]; exact fun _ _ => h.reg _) ?_ ?_
  · intro s _
    rw [hu.d (h.reg s), ht s g hu.integrable]
  · intro s _ u hur hus r
    rw [hu.reg] at hur
    rw [hu.d hur, add_sub_cancel_left,
      ← ht s (fun b => max (g b - r) 0) (integrableCall hu.integrable r)]
    have hm₀ := Label.massOn_mono (hu.preserves hur) (hu.preserves (h.reg s)) hus
    have hc : (∫ _ : β, r ∂y.massOn u) = r * len u := by
      rw [integral_const, smul_eq_mul, (hu.preserves hur).massOn_real]
      simp [mul_comm]
    have hi₀ := hu.integrable.mono_measure (y.massOn_le u)
    rw [← hc, ← integral_sub hi₀ (integrable_const _)]
    exact (integral_mono (hi₀.sub (integrable_const r)) (integrableCall hi₀ r)
      (fun _ => le_max_left ..)).trans (integral_mono_measure hm₀
        (.of_forall fun _ => le_max_right ..)
        (integrableCall (hu.integrable.mono_measure (y.massOn_le _)) r))

lemma uncenter (h : D.Resolved x f) (p : α → β) (hp : Measurable p)
    (he : x.map p = y) (hu : D.Uncenters E y g) :
    E.Resolved x (fun a => f a + g (p a)) :=
  h.uncenter' p hp.aemeasurable he hu

end OAI.NumberTheory.BSD.Degree.Resolved
