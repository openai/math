module

public import OAI.NumberTheory.Langlands.BlochKato.Spines.Special
public import OAI.NumberTheory.Langlands.BlochKato.Spines

/-!
# Assembly of spine maps from single primes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spines

open ArithmeticIntersections.Packet _root_.MeasureTheory

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {F : Space} {B : Surface G} {A : Slots G ι F}

/-- One-prime component of a Spine. -/
structure Beam (p : Nat.Primes) (m : MeasurableSpace (Phase G p))
    (A : Slots G ι F) where
  val : Mask m → A.Divisor
  deg {x} : 0 ≤ x → (val x).deg = ∫ t, x t ∂phaseMeasure G p
  add {x y} : 0 ≤ x → 0 ≤ y → val (x + y) = val x + val y
  inf (x y) : val (x ⊓ y) = val x ⊓ val y
  pos (x) : val (x ⊔ 0) = val x

namespace Beam

variable {p : Nat.Primes} {m : MeasurableSpace (Phase G p)}
variable (b : Beam p m A)

/-- Restrict domain to the smaller σ-algebra. -/
def restrict {n} (h : n ≤ m) : Beam p n A where
  val x := b.val (Mask.push h x)
  deg hx := b.deg ((Mask.push h).nonneg hx)
  add hx hy := by
    rw [map_add, b.add ((Mask.push h).nonneg hx) ((Mask.push h).nonneg hy)]
  inf _ _ := by rw [map_inf, b.inf]
  pos _ := by rw [map_sup, map_zero, b.pos]

variable [A.DivisorAlgebra]

@[simp] lemma zero : b.val 0 = 0 := by
  apply add_left_cancel (a := b.val 0)
  rw [← b.add le_rfl le_rfl, add_zero, add_zero]

lemma mono : Monotone b.val := fun x y h => by
  rw [← inf_eq_left, ← b.inf, inf_of_le_left h]

lemma bound (x) : ∃ c : ℝ, 0 ≤ c ∧ b.val x ≤ b.val (Mask.const c) := by
  obtain ⟨c, hc, h⟩ := Mask.bounded x
  exact ⟨c, hc, b.mono (Mask.le_def.mpr (fun t => (le_abs_self _).trans (h t)))⟩

end Beam

/-- Beams disjoint across primes. -/
structure Fan (B : Surface G) (A : Slots G ι F) [A.DivisorAlgebra] where
  atPrime : (p : Nat.Primes) → Beam p (B.m p) A
  separate {p q} : p ≠ q → ∀ c d,
    (atPrime p).val (Mask.const c) ⊓ (atPrime q).val (Mask.const d) = ⊥

namespace Fan

variable [A.DivisorAlgebra] (L : Fan B A)

lemma cross {p q} (h : p ≠ q) (x y) :
    (L.atPrime p).val x ⊓ (L.atPrime q).val y = ⊥ := by
  obtain ⟨_, _, h₁⟩ := (L.atPrime p).bound x
  obtain ⟨_, _, h₂⟩ := (L.atPrime q).bound y
  exact le_bot_iff.mp ((inf_le_inf h₁ h₂).trans (L.separate h ..).le)

/-- Sum construction. -/
def value (x : B.Axis) : A.Divisor :=
  ∑ p ∈ B.supp x, (L.atPrime p).val (B.depth p x)

lemma eq_sum (x) {s} (hs : B.supp x ⊆ s) :
    L.value x = ∑ p ∈ s, (L.atPrime p).val (B.depth p x) :=
  Finset.sum_subset hs fun _ _ hp => by
    rw [B.mem_supp, not_ne_iff] at hp
    rw [hp, Beam.zero]

lemma value_eq_sup (x) :
    L.value x = (B.supp x).sup fun p => (L.atPrime p).val (B.depth p x) := by
  rw [value]
  induction (B.supp x) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sup_empty]; rfl
  | @insert p s hp ih =>
    rw [Finset.sum_insert hp, ih, Finset.sup_insert,
      ← Slots.Divisor.sup_add_inf, Finset.sup_inf_distrib_left]
    convert add_zero _ using 2
    exact le_bot_iff.mp (Finset.sup_le fun q hq =>
      (L.cross (by rintro rfl; contradiction) _ _).le)

lemma le_value (p x) : (L.atPrime p).val (B.depth p x) ≤ L.value x := by
  by_cases hp : p ∈ B.supp x
  · rw [L.value_eq_sup]
    exact Finset.le_sup (f := fun p => (L.atPrime p).val (B.depth p x)) hp
  · rw [B.mem_supp, not_ne_iff] at hp
    rw [hp, Beam.zero]
    exact bot_le

lemma value_le {x D} (h : ∀ p, (L.atPrime p).val (B.depth p x) ≤ D) :
    L.value x ≤ D := (L.value_eq_sup _).le.trans (Finset.sup_le fun p _ => h p)

lemma mono : Monotone L.value := fun _ _ h =>
  L.value_le fun p => ((L.atPrime p).mono ((B.depth p).monotone h)).trans (L.le_value _ _)

lemma inf (x y) : L.value (x ⊓ y) = L.value x ⊓ L.value y := by
  apply le_antisymm (le_inf (L.mono inf_le_left) (L.mono inf_le_right))
  rw [L.value_eq_sup x, L.value_eq_sup y, Finset.sup_inf_distrib_right]
  apply Finset.sup_le
  intro p _
  rw [Finset.sup_inf_distrib_left]
  apply Finset.sup_le
  intro q _
  by_cases h : p = q
  · subst q
    rw [← Beam.inf, ← map_inf]
    exact L.le_value _ _
  · rw [L.cross h]; exact bot_le

lemma degree {x} (hx : 0 ≤ x) : (L.value x).deg = B.mass x := by
  let μ : A.Divisor →+ ℝ :=
    ⟨⟨Slots.Divisor.deg, Slots.Divisor.deg_zero⟩, Slots.Divisor.deg_add⟩
  change μ (L.value x) = _
  rw [value, map_sum]
  conv_rhs => rw [← B.sum_depth x, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [B.mass_prime]
  exact (L.atPrime p).deg ((B.depth p).nonneg hx)

lemma add {x y} (hx : 0 ≤ x) (hy : 0 ≤ y) : L.value (x + y) = L.value x + L.value y := by
  classical
  let s := B.supp (x + y) ∪ (B.supp x ∪ B.supp y)
  rw [L.eq_sum (s := s) _ Finset.subset_union_left, L.eq_sum x
    (Finset.subset_union_left.trans (show _ ⊆ s from Finset.subset_union_right)),
    L.eq_sum y (Finset.subset_union_right.trans (show _ ⊆ s from Finset.subset_union_right)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by
    rw [map_add, Beam.add _ ((B.depth p).nonneg hx) ((B.depth p).nonneg hy)]

/-- Assemble across primes. -/
def spines : Spines B A where
  axis := L.value
  deg := L.degree
  add := L.add
  inf := L.inf
  pos x := le_antisymm
    (L.value_le fun p => by rw [map_sup, map_zero, Beam.pos]; exact L.le_value p x)
    (L.mono le_sup_left)

@[simp]
lemma axis_prime (p x) : L.spines.axis (B.prime p x) = (L.atPrime p).val x := by
  change L.value (B.prime p x) = _
  apply le_antisymm
  · apply L.value_le
    intro q
    by_cases h : q = p
    · subst q; simp
    · rw [B.depth_prime_ne h, Beam.zero]; exact bot_le
  · simpa using L.le_value p (B.prime p x)

end Fan

end OAI.NumberTheory.Langlands.BlochKato.Spines

namespace OAI.NumberTheory.Langlands.BlochKato.Spines.Reflects

open ArithmeticIntersections.Packet _root_.MeasureTheory

variable {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  [SecondCountableTopology G] [Uncountable ι]
variable {F T : Space} {B : Surface G} {A : Slots G ι F} {A' : Slots G ι T}
variable [Zoom] [ZoomGeometry] [FaceTheory] [DivisorTheory]
variable [A.DivisorAlgebra] [A'.DivisorAlgebra]
variable {s : Cut F → Cut T} (h : Reflects A A' s)

def plus : A.Divisor →+ A'.Divisor :=
  ⟨⟨h.map, h.zero⟩, h.add⟩

lemma map_add (D E) : h.map (D + E) = h.map D + h.map E := h.add _ _

lemma map_inf (D E) : h.map (D ⊓ E) = h.map D ⊓ h.map E :=
  h.inf_of_exact h.sup _ _

section
variable {p : Nat.Primes} {m : MeasurableSpace (Phase G p)}

/-- Map beams up. -/
def beam (b : Beam p m A) : Beam p m A' where
  val x := h.map (b.val x)
  deg hx := by rw [h.deg_map, b.deg hx]
  add hx hy := by rw [b.add hx hy, h.map_add]
  inf _ _ := by rw [b.inf, h.map_inf]
  pos _ := by rw [b.pos]

/-- Descend beams upon pointwise descent. -/
lemma beam_down (b' : Beam p m A') (w : ∀ x, b'.val x ∈ Set.range h.map) :
    ∃ b : Beam p m A, ∀ x, h.map (b.val x) = b'.val x := by
  choose v hv using w
  exact ⟨{
    val := v
    deg := fun hx => by rw [← h.deg_map, hv, b'.deg hx]
    add := fun hx hy => h.map_injective (by rw [h.map_add, hv, hv, hv, b'.add hx hy])
    inf := fun _ _ => h.map_injective (by rw [h.map_inf, hv, hv, hv, b'.inf])
    pos := fun _ => h.map_injective (by rw [hv, hv, b'.pos])
  }, hv⟩

end

variable (L : Fan B A) {p : Nat.Primes}

/-- Agreement at a prime after enlarging the phase σ-algebra. -/
def Opens {B' : Surface G} (b : Beam p (B'.m p) A') (w : B.m p ≤ B'.m p) : Prop :=
  ∀ x, b.val (Mask.push w x) = h.map ((L.atPrime p).val x)

/-- Open at one prime. -/
lemma opens_corner (b : Beam p ((B.corner p).m p) A')
    (e : h.Opens L b (B.m_le_corner p p)) :
    ∃ C : Spines (B.corner p) A',
      (∀ x, C.axis (B.pushSide p x) = h.map (L.spines.axis x)) ∧
      ∀ x, C.axis ((B.corner p).prime p x) = b.val x := by
  classical
  let f : (q : Nat.Primes) → Beam q ((B.corner p).m q) A' := fun q =>
    if hq : q = p then hq.symm ▸ b
    else (h.beam (L.atPrime q)).restrict (B.corner_m_of_ne p hq).le
  have ep : f p = b := by simp [f]
  have w (q) : h.Opens L (f q) (B.m_le_corner p q) := by
    by_cases hq : q = p
    · subst q; rwa [ep]
    · simp only [f, dite_eq_right hq]
      intro x
      rfl
  have wc (q) (c) : (f q).val (Mask.const c) =
      h.map ((L.atPrime q).val (Mask.const c)) :=
    w q (Mask.const c)
  let M : Fan (B.corner p) A' :=
    ⟨f, fun hq _ _ => by rw [wc, wc, ← h.map_inf, L.separate hq]; exact h.zero⟩
  refine ⟨M.spines, fun x => ?_, fun x => ?_⟩
  · change M.value (B.pushSide p x) = h.plus (L.value x)
    let s₀ := (B.corner p).supp (B.pushSide p x) ∪ B.supp x
    rw [M.eq_sum (s := s₀) _ Finset.subset_union_left,
      L.eq_sum (s := s₀) _ Finset.subset_union_right, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [B.depth_pushSide]
    exact w q _
  · rw [M.axis_prime, ← ep]

omit [Zoom] [ZoomGeometry] [FaceTheory] [DivisorTheory] in
/-- Additive generation from positive patches. -/
lemma generate_mask {α : Type*} {m : MeasurableSpace α} {P : Mask m → Prop}
    (zero : P 0)
    (add : ∀ {x y}, 0 ≤ x → 0 ≤ y → P x → P y → P (x + y))
    (patch : ∀ {s : Set α} (hs : MeasurableSet[m] s) {a}, 0 < a → P (Mask.patch hs a))
    {x} (hx : 0 ≤ x) : P x := by
  classical
  let f := fun a => Mask.patch (x.measurable (measurableSet_singleton a)) (a ⊔ 0)
  have eq : x = ∑ a ∈ x.finite.toFinset, f a := by
    ext t
    let ev : Mask m →+ ℝ := ⟨⟨fun y => y t, rfl⟩, fun _ _ => rfl⟩
    change x t = ev (∑ a ∈ x.finite.toFinset, f a)
    rw [map_sum, Finset.sum_eq_single_of_mem (x t) (by simp)]
    · change x t = f (x t) t
      simpa [f] using (sup_of_le_left (show 0 ≤ x t from hx t)).symm
    · intro a _ h
      change f a t = 0
      simp [f, Ne.symm h]
  rw [eq]
  have hn (a) : 0 ≤ f a := (Mask.patch _).nonneg le_sup_right
  induction x.finite.toFinset using Finset.induction_on with
  | empty => rwa [Finset.sum_empty]
  | @insert a _ ha ih =>
    rw [Finset.sum_insert ha]
    refine add (hn _) (Finset.sum_nonneg fun _ _ => hn _) ?_ ih
    rcases (show 0 ≤ a ⊔ 0 from le_sup_right).eq_or_lt with e | e
    · unfold f; rwa [← e, map_zero]
    · exact patch _ e

lemma beam_down_patch {m : MeasurableSpace (Phase G p)} (b' : Beam p m A')
    (w : ∀ {t : Set (Phase G p)} (ht : MeasurableSet[m] t) {a}, 0 < a →
      b'.val (Mask.patch ht a) ∈ Set.range h.map) :
    ∃ b : Beam p m A, ∀ x, h.map (b.val x) = b'.val x := by
  refine h.beam_down b' fun x => ?_
  rw [← b'.pos]
  apply generate_mask (P := fun y => b'.val y ∈ Set.range h.map) _ _ w le_sup_right
  · rw [b'.zero]; exact ⟨_, h.zero⟩
  · rintro _ _ hx hy ⟨D, hd⟩ ⟨E, he⟩
    exact ⟨D + E, by rw [h.map_add, hd, he, b'.add hx hy]⟩

end OAI.NumberTheory.Langlands.BlochKato.Spines.Reflects
