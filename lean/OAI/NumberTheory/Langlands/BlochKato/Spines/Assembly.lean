module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Portal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Slots.DivisorEval

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ChartBasic

/-!
# Assembling fresh and ambient spines

Assume ambient radix cuts at each prime satisfying freshness,
generic independence and admitting a portal. Then the surface
spines exist compatibly on fresh and ambient slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet _root_.MeasureTheory Set

variable {G ι κ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G]
variable {S T : Space} {p : Nat.Primes} {L : Surface G}
  {A : Slots G ι S} {B : Slots G κ T}
  {j : ι → κ} {e : S.NomEmb T} {k : κ}

/-- Generic independence on parents: radix vs other radix,
radix vs active slot. -/
structure Independent (B : Slots G κ T) (k : κ) (β : Nat.Primes → Radial T) : Prop where
  separate {p q} : p ≠ q → ∀ d f, 0 ≤ d → 0 ≤ f →
    ∃ P : Pack, d ≤ P.size ∧ f ≤ P.size ∧ β p P d ⊓ β q P f = ⊥
  active (p d) : 0 ≤ d → ∀ f, ∃ P : Pack, d ≤ P.size ∧ β p P d ⊓ light B k P f = ⊥

omit [T2Space G] [SecondCountableTopology G] in
lemma disjoint_parent [A.DivisorLaws] [A.DivisorAlgebra] (h : A.Scene)
    {D E : A.Divisor} {P : Pack} (he : D P.chart ⊓ E P.chart = ⊥) :
    D ⊓ E = ⊥ := by
  have hw : (0 : A.Divisor).deg < (P.chart : Chart G ι).width := by simp [P.size_pos]
  refine le_bot_iff.mp ((h.divisor_le_iff hw).mpr ?_)
  exact (le_inf (Slots.Divisor.monotone _ inf_le_left)
    (Slots.Divisor.monotone _ inf_le_right)).trans (he.trans_le bot_le)

omit [T2Space G] [SecondCountableTopology G] in
lemma onto_of_disjoint [A.DivisorLaws] [A.DivisorAlgebra] (h : A.Scene)
    {D : A.Divisor} {i : ι} (he : ∀ f, D ⊓ A.slotDivisor (.single i f) = ⊥) :
    D.Onto i := by
  intro P Q a ha f
  rw [← A.slotDivisor_apply, ← A.slotDivisor_apply,
    ← ha.image_add h.mds, ← Slots.Divisor.sup_add_inf, he]
  rw [show (⊥ : A.Divisor) = 0 from rfl, add_zero,
    Slots.Divisor.sup_apply _ _ h, sup_comm (D P), ← ha.ker, Cut.image_sup_ker]

variable [Uncountable ι] [Uncountable κ]
  [Zoom] [ZoomGeometry] [FaceTheory] [DivisorTheory] [Extension]

namespace Anchor

variable (h : Anchor A B j e) [A.DivisorAlgebra] [B.DivisorAlgebra]

def extend (s : Spines L A) : Spines L B where
  axis x := h.lift (s.axis x)
  deg hx := (h.lift_deg _).trans (s.deg hx)
  add hx hy := by rw [s.add hx hy,h.lift_add]
  inf _ _ := by rw [s.inf,h.lift_inf]
  pos _ := by rw [s.pos]

lemma lift_sup (D E) : h.lift (D ⊔ E) = h.lift D ⊔ h.lift E := by
  apply add_right_cancel (b := h.lift D ⊓ h.lift E)
  rw [Slots.Divisor.sup_add_inf,← h.lift_inf,← h.lift_add,Slots.Divisor.sup_add_inf,h.lift_add]

lemma lift_mono : Monotone h.lift := fun _ _ he => by
  rw [← inf_eq_left, ← h.lift_inf, inf_of_le_left he]

lemma lift_bot : h.lift ⊥ = ⊥ := by
  change h.lift 0 = 0
  apply add_left_cancel (a := h.lift 0)
  rw [← h.lift_add, add_zero, add_zero]

lemma extend_solid (F : Fan L A) (p d) :
    (h.extend F.spines).solid p d = h.lift ((F.atPrime p).val (Mask.const (d / logPrime p))) := by
  rw [← F.axis_prime]
  rfl

lemma disjoint_axis (F : Fan L A) {D : B.Divisor}
    (w : ∀ p d, 0 ≤ d → (h.extend F.spines).solid p d ⊓ D = ⊥) (x) :
    (h.extend F.spines).axis x ⊓ D = ⊥ := by
  classical
  change h.lift (F.value x) ⊓ D = ⊥
  rw [F.value_eq_sup]
  induction (L.supp x) using Finset.induction_on with
  | empty => rw [Finset.sup_empty,h.lift_bot,bot_inf_eq]
  | @insert p s _ ih =>
    rw [Finset.sup_insert,h.lift_sup,inf_sup_right,ih,sup_bot_eq]
    obtain ⟨c,hc,le⟩ := (F.atPrime p).bound (L.depth p x)
    have t := w p _ (mul_nonneg hc (logPrime_pos p).le)
    rw [extend_solid,mul_div_cancel_right₀ c (logPrime_pos p).ne'] at t
    exact le_bot_iff.mp ((inf_le_inf (h.lift_mono le) le_rfl).trans t.le)

lemma lift_parent (D) (P : Pack) :
    h.lift D P.chart = (D P.chart).map e.toHom :=
  h.lift_eval D P.chart

end Anchor

theorem assemble (h : Anchor A B j e) (cost : Lit A)
    (closed : L.opened = ∅) {β : Nat.Primes → Radial T}
    (fresh : ∀ p, Fresh e (β p))
    (indep : Independent B k β)
    (portal : ∀ p, Nonempty (Portal A B j e k L p (β p))) :
    ∃ (s : Spines L A) (t : Spines L B),
      (∀ p ∈ L.good, Nonempty (s.Opening p)) ∧
      (∀ x P, t.axis x (P.reindex j) = (s.axis x P).map e.toHom) ∧
      (∀ x, (t.axis x).Onto k) ∧
      (∀ p (P : Pack) d, 0 ≤ d → d ≤ P.size → t.solid p d P.chart = β p P d) := by
  have := h.source.divisorAlgebra
  have := h.ambient.divisorAlgebra
  choose b parent opens using fun p => (portal p).some.result (fresh p) cost (by simp [closed])
  have sep {p q} (hne : p ≠ q) (x y) :
      (b p).val x ⊓ (b q).val y = ⊥ := by
    obtain ⟨c,hc,hx⟩ := (b p).bound x
    obtain ⟨d,hd,hy⟩ := (b q).bound y
    refine le_bot_iff.mp ((inf_le_inf hx hy).trans ?_)
    let hp := mul_nonneg hc (logPrime_pos p).le
    let hq := mul_nonneg hd (logPrime_pos q).le
    obtain ⟨P,hw,hw',eq⟩ := indep.separate hne _ _ hp hq
    refine (disjoint_parent h.source (P := P) ?_).le
    apply e.cut_isometry.injective
    rw [Cut.map_inf,Cut.map_bot]
    rw [← parent p P _ hp hw, ← parent q P _ hq hw',
      mul_div_cancel_right₀ _ (logPrime_pos p).ne', mul_div_cancel_right₀ _ (logPrime_pos q).ne'] at eq
    exact eq
  let F : Fan L A := ⟨b,fun hp _ _ => sep hp _ _⟩
  have solid (p) (P : Pack) (d) (hd : 0 ≤ d) (hw : d ≤ P.size) :
      (h.extend F.spines).solid p d P.chart = β p P d := by
    rw [Anchor.extend_solid, Anchor.lift_parent]
    exact parent p P d hd hw
  refine ⟨_,h.extend F.spines,fun p hp => opens p hp F rfl,
    fun x P => h.lift_eval _ P, fun x => onto_of_disjoint h.ambient ?_, solid⟩
  intro f
  apply h.disjoint_axis
  intro p d hd
  obtain ⟨P,hw,eq⟩ := indep.active p d hd f
  apply disjoint_parent h.ambient (P := P)
  rw [solid p P d hd hw,B.slotDivisor_apply,B.slot_chart]
  exact eq

end OAI.NumberTheory.Langlands.BlochKato.Spines
