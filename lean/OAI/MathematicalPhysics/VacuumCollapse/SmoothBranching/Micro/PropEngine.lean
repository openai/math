module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearMean
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.MicroFourierUltra

/-!
# Duhamel estimates with budgets

For a generator on a finite box, over an (internal) interval,
`PropEngine` records operator-norm stability of its propagator.
We derive Duhamel bounds, including two-sided evolution as used on
covariances (V.D3). Operator defect bounds can be strict.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

public section

open Ultra

variable {I J : Hy Type} {b : Budget} {T : Hy (Set ℝ)} {s t c : Hy ℝ}

structure PropEngine (b : Budget) (T : Hy (Set ℝ))
    (A : Family (ℝ → Op I I)) : Prop where
  gen : Ev (∃ S, FGenOn T S A)
  bound ⦃t s : Hy ℝ⦄ : Ev (t ∈ T) → Ev (s ∈ T) → OBd b 1 1 (prop A t s) 1

namespace PropEngine

variable {A : Family (ℝ → Op J J)} {B : Family (ℝ → Op I I)}
variable {u u' : Hy (ℝ → ℝ)}
variable {R : Hy ℝ → Hy ℝ → Prop} [rel : GRel R b]

theorem interval (ha : PropEngine b T A) : Ev (IsPreconnected T) :=
  ha.gen.mono (by rintro _ ⟨_, h⟩; exact h.interval)

theorem mono (ha : PropEngine b T A) {b' : Budget} (h : b ≤ b') :
    PropEngine b' T A := ⟨ha.gen, fun _ _ ht hs => (ha.bound ht hs).mono h⟩

theorem restrict (ha : PropEngine b T A) {T' : Hy (Set ℝ)}
    (hi : Ev (IsPreconnected T')) (he : Ev (T' ⊆ T)) :
    PropEngine b T' A where
  gen := by
    filter_upwards [ha.gen, hi, he]
    rintro _ ⟨_,h⟩ hi he
    exact ⟨_, h.mono hi he⟩
  bound _ _ ht hs :=
    ha.bound (by filter_upwards [he,ht] with _ h g using h g)
      (by filter_upwards [he,hs] with _ h g using h g)

include rel

theorem transmit_bound (ha : PropEngine b T A) (hb : PropEngine b T B)
    (ht : Ev (t ∈ T)) (hs : Ev (s ∈ T))
    {D : Family (Op I J)} (h : RBd R 1 1 D c) :
    RBd R 1 1 (transmit A B t s D) c := by
  have hr := (hb.bound ht hs).adj
  simp only [inv_one] at hr
  simpa only [mul_one, one_mul] using! (ha.bound ht hs).comp_right (h.comp hr)

variable {C C' : Family (ℝ → Op I J)}

theorem duhamel_clock (ha : PropEngine b T A) (hb : PropEngine b T B)
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (hu : Ev (Tick T u u')) (h : Ev (OpDerivOn T C C'))
    (defect : ∀ r : Hy ℝ, Ev (r ∈ T) →
      RBd R 1 1 (C' r - twistBoth (A r) (B r) (C r)) (c * u' r)) :
    RBd R 1 1 (C t - transmit A B t s (C s)) (c * |u t - u s|) := by
  have hd : Ev (OpDerivOn T (fun r => transmit A B t r (C r))
      (fun r => transmit A B t r (C' r - twistBoth (A r) (B r) (C r)))) := by
    filter_upwards [ha.gen, hb.gen, ht, h]
    rintro _ ⟨_, hA⟩ ⟨_, hB⟩ ht h
    exact hA.transmit_deriv hB ht h
  simpa only [transmit_self] using RBd.meanClock hd ha.interval hs ht hu
    (fun _ hr => ha.transmit_bound hb ht hr (defect _ hr))

theorem duhamel (ha : PropEngine b T A) (hb : PropEngine b T B)
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (h : Ev (OpDerivOn T C C'))
    (defect : ∀ r : Hy ℝ, Ev (r ∈ T) → RBd R 1 1 (C' r - twistBoth (A r) (B r) (C r)) c) :
    RBd R 1 1 (C t - transmit A B t s (C s)) (c * |t - s|) :=
  ha.duhamel_clock hb hs ht (.of_forall (Tick.id _)) h
    (fun _ hr => by simpa only [mul_one] using defect _ hr)

theorem duhamel_left_clock (ha : PropEngine b T A)
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (hu : Ev (Tick T u u')) (h : Ev (OpDerivOn T C C'))
    (defect : ∀ r : Hy ℝ, Ev (r ∈ T) → RBd R 1 1 (C' r - A r ∘ₗ C r) (c * u' r)) :
    RBd R 1 1 (C t - prop A t s ∘ₗ C s) (c * |u t - u s|) := by
  have hd : Ev (OpDerivOn T (fun r => prop A t r ∘ₗ C r)
      (fun r => prop A t r ∘ₗ (C' r - A r ∘ₗ C r))) := by
    filter_upwards [ha.gen, ht, h]
    rintro _ ⟨_, hA⟩ ht h
    exact hA.deriv_left ht h
  simpa only [prop_self, LinearMap.id_comp] using RBd.meanClock hd ha.interval hs ht hu
    (fun _ hr => by simpa using (ha.bound ht hr).comp_right (defect _ hr))

theorem duhamel_left (ha : PropEngine b T A)
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (h : Ev (OpDerivOn T C C'))
    (defect : ∀ r : Hy ℝ, Ev (r ∈ T) → RBd R 1 1 (C' r - A r ∘ₗ C r) c) :
    RBd R 1 1 (C t - prop A t s ∘ₗ C s) (c * |t - s|) :=
  ha.duhamel_left_clock hs ht (.of_forall (Tick.id _)) h
    (fun _ hr => by simpa only [mul_one] using defect _ hr)

variable {A' : Family (ℝ → Op J J)}

theorem prop_diff_clock (ha : PropEngine b T A) (ha' : PropEngine b T A')
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T)) (hu : Ev (Tick T u u'))
    (hd : ∀ r : Hy ℝ, Ev (r ∈ T) → RBd R 1 1 (A r - A' r) (c * u' r)) :
    RBd R 1 1 (prop A t s - prop A' t s) (c * |u t - u s|) := by
  have h : Ev (OpDerivOn T (fun r => prop A r s) (fun r => A r ∘ₗ prop A r s)) := by
    filter_upwards [ha.gen, hs]
    rintro _ ⟨_, hA⟩ hs
    exact hA.prop_deriv hs
  simpa only [prop_self, LinearMap.comp_id] using ha'.duhamel_left_clock hs ht hu h
    (fun _ hr => by
      simpa only [LinearMap.sub_comp, mul_one] using (hd _ hr).comp (ha.bound hr hs))

theorem prop_diff (ha : PropEngine b T A) (ha' : PropEngine b T A')
    (hs : Ev (s ∈ T)) (ht : Ev (t ∈ T))
    (hd : ∀ r : Hy ℝ, Ev (r ∈ T) → RBd R 1 1 (A r - A' r) c) :
    RBd R 1 1 (prop A t s - prop A' t s) (c * |t - s|) :=
  ha.prop_diff_clock ha' hs ht (.of_forall (Tick.id _))
    (fun _ hr => by simpa only [mul_one] using hd _ hr)

end PropEngine

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
