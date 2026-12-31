module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ReflectCommonRMicroCapsErgoHSum
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM.CapsRoughAPI

/-!
# Hyperfinite sums for rough operators

Triangle inequality at the external budget level with a single cost function,
or uniform cost when the cardinality fits in budget. Use like
`ADS.RM.RMB.hsum`, `ADS.RM.RMB.hsum_card`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM

set_option autoImplicit false

public section

open Ultra Micro

variable [HPeriod] {α : Hy (Type*)} [Testable α] {s : Family (Finset α)}
  {b : Budget} {A : Hy ℝ} {p : Family (α → ℝ)}
  {I J : Type} {X : Family (α → COp I J)} {m : ℝ} {i j : Lane} {t : Bool}

theorem Shift.hsum (h : ∀ a : Family α, Ev (a ∈ s) → Shift b (p a) m i j (X a)) :
    Shift b (∑ a ∈ s, |p a|) m i j (∑ a ∈ s, X a) :=
  ⟨fun k => RMB.hsum (fun a ha => (h a ha).bound k)⟩

theorem Shift.hsum_card (hc : Nat.cast s.card ≲[b] 1)
    (h : ∀ a : Family α, Ev (a ∈ s) → Shift b A m i j (X a)) :
    Shift b A m i j (∑ a ∈ s, X a) :=
  ⟨fun k => RMB.hsum_card hc (fun a ha => (h a ha).bound k)⟩

theorem Adic.hsum (h : ∀ a : Family α, Ev (a ∈ s) → Adic t b (p a) m i j (X a)) :
    Adic t b (∑ a ∈ s, |p a|) m i j (∑ a ∈ s, X a) := by
  refine ⟨fun hb l hl => ?_⟩
  simp only [adWord_sum]
  exact Shift.hsum (fun a ha => (h a ha).test hb l hl)

theorem Adic.hsum_card (hc : Nat.cast s.card ≲[b] 1)
    (h : ∀ a : Family α, Ev (a ∈ s) → Adic t b A m i j (X a)) :
    Adic t b A m i j (∑ a ∈ s, X a) := by
  refine ⟨fun hb l hl => ?_⟩
  simp only [adWord_sum]
  exact Shift.hsum_card (hc.mono hb) (fun a ha => (h a ha).test hb l hl)

theorem Rough.hsum (h : ∀ a : Family α, Ev (a ∈ s) → Rough b (p a) m i j (X a)) :
    Rough b (∑ a ∈ s, |p a|) m i j (∑ a ∈ s, X a) :=
  Adic.hsum h

theorem Rough.hsum_card (hc : Nat.cast s.card ≲[b] 1)
    (h : ∀ a : Family α, Ev (a ∈ s) → Rough b A m i j (X a)) :
    Rough b A m i j (∑ a ∈ s, X a) :=
  Adic.hsum_card hc h

theorem Smooth.hsum (h : ∀ a : Family α, Ev (a ∈ s) → Smooth b (p a) m (X a)) :
    Smooth b (∑ a ∈ s, |p a|) m (∑ a ∈ s, X a) :=
  Adic.hsum h

theorem Smooth.hsum_card (hc : Nat.cast s.card ≲[b] 1)
    (h : ∀ a : Family α, Ev (a ∈ s) → Smooth b A m (X a)) :
    Smooth b A m (∑ a ∈ s, X a) :=
  Adic.hsum_card hc h

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.RM
