module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal.Pigment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.TestBasics

/-!
# Preserving cell colors along reflections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal

open Filter NumberField Thin Desk
open scoped Topology

set_option autoImplicit false

variable {lens : Unit} [Observer lens]
variable [VerticalSystem] {V : Venue}


open scoped ENNReal
open MeasureTheory

section Ink
omit [VerticalSystem]

lemma depth_ink (c : Cell Plane) (d : ℝ) : IsDepth (ink c d) :=
  (IsDepth.const d).indicator c.isOpen

lemma integrable_ink {c : Cell Plane} (hc : ¬c.IsCentral) (d : ℝ) :
    Integrable (ink c d) (Λ Plane) :=
  (integrable_indicator_iff c.measurableSet).mpr
    (integrableOn_const (Λ_lt_top (Cell.not_mem_closure hc)).ne)


lemma ink_on {c : Cell Plane} {q : Plane} (hq : q ∈ c) (d) : ink c d q = d :=
  Set.indicator_of_mem hq _

lemma ink_off {c : Cell Plane} {q : Plane} (hq : q ∉ c) (d) : ink c d q = 0 :=
  Set.indicator_of_notMem hq _

private lemma ink_depth {c : Cell Plane} {b : ℝ} (h : ∀ q ∈ c, |q.im| ≤ b)
    (d z : ℝ) (q : Plane) :
    ink c d q - (z-0) * q.im ≤ (ink c (d + |z| * b) q)⁺ ∨ ink c d q ≤ 0 := by
  by_cases hq : q ∈ c
  · left
    rw [ink_on hq, ink_on hq, sub_zero]
    apply le_trans _ (le_posPart _)
    simpa only [sub_eq_add_neg, add_le_add_iff_left] using
      ((neg_le_abs (z * q.im)).trans <| (abs_mul _ _).le.trans <|
        mul_le_mul_of_nonneg_left (h q hq) (abs_nonneg z))
  · exact Or.inr (ink_off hq _).le

lemma accepts_ink_iff {p : ℕ} [Fact p.Prime] {N L X : Type} [Finite X]
    {holds : Book N → Set L → Prop} (S : Spectrum p holds)
    {a : Apt N} {t : ℝ} {x : L → X} {r : Reading p X} {c : Cell Plane}
    (hx : Bits holds (0,t) x) (hc : ¬c.IsCentral) :
    (∀ d, S.Accepts a t x r (ink c d)) ↔ (∀ q ∈ c, S.profile a t x r q = ∞) := by
  constructor
  · intro h q hq
    refine ENNReal.eq_top_of_forall_nnreal_le fun d => ?_

    rw [← ENNReal.ofReal_coe_nnreal, ← ink_on hq (d : ℝ)]
    exact (h d).2 q fun e => hc (show (0 : Plane) ∈ c from e ▸ hq)
  · intro h d
    refine ⟨hx, fun q _ => ?_⟩
    by_cases hq : q ∈ c
    · rw [h q hq]; exact le_top
    · rw [ink_off hq, ENNReal.ofReal_zero]; exact zero_le

end Ink

variable [TestAPI]
variable {p : Nat.Primes} {L M X : Type} [Finite L] [Finite M] [Finite X]

private lemma gap_swatch {a : Apt V.N} {x : L → X} {r : Reading p X} {c : Cell Plane}
    (f : M → L) (hr : r.Valid) {b : ℝ} (h : ∀ q ∈ c, |q.im| ≤ b)
    {u : Pad V L} {t : Pad V M} {z : ℝ} (k : (u.pull f).vert z ≤ t)
    (kt : axis (info (x ∘ f)) 0 ≤ t) (i : V.cross.sample p) (d : ℝ) :
    (t p i).gap (swatch a (x ∘ f) r c d i) ≤
     (u p i).gap (swatch a x r c (d + |z| * b) i) := by
  let loc := V.cross.loc p i
  let base := loc.D.record (0,0) (x ∘ f)
  have le : base ≤ t p i := by
    rw [axis, record_info] at kt
    exact kt p i
  let mv (s : State loc.D.data L) := loc.D.vertState z (s.pull f)
  let w := swatch a x r c (d + |z| * b) i
  have le' : swatch a (x ∘ f) r c d i ≤ base ⊔ mv w := by
    refine loc.test_return (loc.held_iff.mpr le_sup_left) hr (depth_ink _ _) (depth_ink _ _)
      ?_ (.of_forall (ink_depth h d z))
    apply le_trans _ le_sup_right
    unfold mv w swatch
    rw [← State.pull_comp, Scene.vertState_pull, loc.vert_test hr (depth_ink _ _), zero_add]
  have add := State.gap_sup_le base base (mv (u p i)) (mv w)
  rw [State.gap_eq_zero.mpr le_rfl, zero_add] at add
  refine (State.gap_mono (sup_le le (k p i)) le').trans (add.trans ?_)
  unfold mv
  rw [Scene.gap_vertState]
  exact State.gap_pull ..

/-- Reflection to a raster holding the symbol preserves all colors. -/
lemma Mirrors.retains {s : Raster V L} {t : Raster V M} {f : M → L} {y : Code L}
    (mir : Mirrors s t f)
    (kt : ∀ᶠ σ in through, axis (y.pull f) 0 ≤ t σ) :
    Retains s t f y := by
  intro p A a X _ x r c hx hr _ hc sat d ε he
  obtain ⟨b,hb⟩ := hc
  let Q (z) (u : Pad V L) := ∀ i : V.cross.sample p, i.2.1 ∈ A →
    (u p i).gap (swatch a x r c (d + |z| * b) i) ≤ ε
  filter_upwards [kt,mir Q (fun _ => sat _ ε he)] with σ kh h i hi
  obtain ⟨z,u,ok,k⟩ := h
  have kt' : axis (info (x ∘ f)) 0 ≤ t σ := (record_mono _ (Code.pull_mono hx f)).trans kh
  exact (gap_swatch f hr hb k kt' i d).trans (ok i hi)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal
