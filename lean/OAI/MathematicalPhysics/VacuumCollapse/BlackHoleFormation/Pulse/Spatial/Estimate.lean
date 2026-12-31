module

public import OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial.Twin

/-!
# Families of estimates

For extracting ultra estimates, we isolate the notion of a family of bounds
with an unspecified (but fixed) multiplicative constant. Applying the combinators
leaves a short and transparent standard-language formulation of large collections
of bounds **compatible by construction** with the chosen ultrapower.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Ultra Filter
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed

structure Estimate where
  holds : ℝ → Prop
  mono : ∀ {C D}, C ≤ D → holds C → holds D

namespace Estimate

variable (r : Hy ℝ)

def O (r : Hy ℝ) (e : Hy Estimate) : Prop :=
  ∃ C : ℝ, Ev (e.holds (C * |r|))

theorem o_iff (e : Hy Estimate) :
    O r e ↔ ∀ C : Hy ℝ, Near atTop C → Ev (e.holds (C * |r|)) := by
  constructor
  · rintro ⟨K,hK⟩ C h
    filter_upwards [hK, near_atTop.mp h K] with _ hK hC
    exact e.mono (mul_le_mul_of_nonneg_right hC (abs_nonneg _)) hK
  · intro h
    by_contra hb
    obtain ⟨N,hN,hb⟩ := overspill (fun n => ¬e.holds (n * |r|)) fun n =>
      ev_not.mpr (fun he => hb ⟨n,he⟩)
    exact ev_not.mp hb (h N (hN.map tendsto_natCast_atTop_atTop))

def exactOnly (p : Prop) : Estimate where
  holds _ := p
  mono := fun _ hp => hp

theorem o_exactOnly (p : Hy Prop) : O r (exactOnly p) ↔ Ev p :=
  ⟨fun ⟨_,h⟩ => h, fun h => ⟨0,h⟩⟩

def both (e f : Estimate) : Estimate where
  holds C := e.holds C ∧ f.holds C
  mono := fun h hC => ⟨e.mono h hC.1,f.mono h hC.2⟩

theorem o_both (e f : Hy Estimate) :
    O r (both e f) ↔ O r e ∧ O r f := by
  simp only [o_iff, both, ev_and, forall_and]

variable {α : Type}

def all (p : α → Prop) (e : α → Estimate) : Estimate where
  holds C := ∀ x, p x → (e x).holds C
  mono := fun h hC x hx => (e x).mono h (hC x hx)

theorem o_all (p : Hy (α → Prop)) (e : Hy (α → Estimate)) :
    O r (all p e) ↔ ∀ x : Hy α, Ev (p x) → O r (e x) := by
  simp only [o_iff, all, ev_forall, ev_imp]
  exact ⟨fun h x hx C hc => h C hc x hx, fun h C hc x hx => h x hx C hc⟩

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def jet (d : ℝ) (k : ℕ) (w : ℝ) (f : Bool → E → F) (p : E) : Estimate where
  holds C := TwinLE |d| k (C * |w|) f p
  mono := fun h hC => hC.mono (abs_nonneg _) le_rfl
    (mul_le_mul_of_nonneg_right h (abs_nonneg _))

theorem o_jet (d : Hy ℝ) (k : ℕ) (w : Hy ℝ) (f : Hy (Bool → E → F)) (p : Hy E) :
    O r (jet d k w f p) ↔ Twin d k (r*w) f p := by
  constructor
  · rintro ⟨C,h⟩
    exact ((Twin.of_LE h).mono_price (abs_same _).1).mono
      (.mul (.const_mul C (abs_same _).1) (abs_same _).1)
  · intro h
    refine (o_iff _ _).mpr fun C hc => ?_
    have lt : 1 ≺ C := by
      rintro h
      obtain ⟨K,hK⟩ := bound_one_iff.mp h
      obtain ⟨_,hl,hb⟩ := ((hc.ev (eventually_gt_atTop K)).and hK).exists
      exact not_le.mpr hl ((le_abs_self _).trans hb)
    apply (h.mono_price (abs_same _).2).extract
    · simpa only [one_mul] using
        (lt.little.mul_bound (abs_same r).2).mul_bound (abs_same w).2
    · exact (near_atTop.mp hc 0).mono fun h => mul_nonneg (mul_nonneg h (abs_nonneg _)) (abs_nonneg _)
    · exact .of_forall (abs_nonneg _)

def bound (x : ℝ) : Estimate where
  holds C := |x| ≤ C
  mono := fun h hC => le_trans hC h

theorem o_bound (x : Hy ℝ) : O r (bound x) ↔ x ≲ r := by
  constructor
  · rintro ⟨C,h⟩
    exact .of_at C h
  · rintro ⟨C,_,h⟩
    exact ⟨C,h⟩

end Estimate

end
end

end OAI.MathematicalPhysics.VacuumCollapse.BlackHoleFormation.Pulse.Spatial
