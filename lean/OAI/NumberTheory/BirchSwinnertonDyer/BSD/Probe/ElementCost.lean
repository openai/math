module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Capacity
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Probe.Element

/-!
# Costs on elements

This optional API allows short upper capacity proofs:

* `h_le_iff_ecost`: switch to the turn-based game of shrinking elements
  by operators to land in Parts. `ecost x A` is the cost to land `x` in `A`.
* `ecost_step`: one round, do something else first in an auxiliary
  space, then proceed with the same goal on the narrowed element.
* `ecost_end`: as `ecost_step`, but landing already achieved.

As usual, Parts need not be honest sets for infinitary unions (or
even binary union); use regular logic. All element costs are
uniform costs on orbits, unlike section costs.
-/

@[expose] public section
noncomputable section
universe u

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory
open scoped ENNReal

namespace BSD.Probe.Element
open RAb

variable {P : Probe.{u}} {X Y : P.RAb}

/-- The cost to impose `A` on `x`. -/
def ecost (x : Elt X) (A : X.Part) : ℝ≥0∞ := h (orbitPart x) A

variable {x : Elt X} {y : Elt Y} {A A' : X.Part} {B : Y.Part} {r s : ℝ≥0∞}

lemma ecost_le_h (hx : x ∈ A) (A' : X.Part) : ecost x A' ≤ h A A' :=
  h_mono_left (orbitPart_le.mpr hx) A'

lemma exists_ecost (A A' : X.Part) : ∃ x ∈ A, ecost x A' = h A A' := by
  obtain ⟨x,rfl⟩ := exists_orbitPart A
  exact ⟨x,self_emem_orbitPart _,rfl⟩

lemma h_le_iff_ecost : h A A' ≤ r ↔ ∀ x ∈ A, ecost x A' ≤ r := by
  refine ⟨fun h _ hx => (ecost_le_h hx _).trans h, fun h => ?_⟩
  obtain ⟨x,hx,e⟩ := exists_ecost A A'
  exact e ▸ h x hx

@[simp] lemma ecost_eq_zero : ecost x A = 0 ↔ x ∈ A :=
  h_eq_zero.trans orbitPart_le

@[simp] lemma ecost_zero (A : X.Part) : ecost 0 A = 0 :=
  ecost_eq_zero.mpr (zero_emem A)

@[gcongr] lemma ecost_anti (x : Elt X) (h : A ≤ A') : ecost x A' ≤ ecost x A :=
  h_anti_right _ h

lemma ecost_op_le (p : P.Operator) (x : Elt X) (A : X.Part) :
    ecost (p • x) A ≤ ecost x A := ecost_le_h (op_emem p (self_emem_orbitPart x)) _

lemma ecost_triangle (x : Elt X) (A A' : X.Part) :
    ecost x A' ≤ ecost x A + h A A' := h_triangle ..

@[simp] lemma ecost_preimage (x : Elt X) (B : Y.Part) (f : X ⟶ Y) :
    ecost x (B.preimage f) = ecost (act f x) B := by
  simp [ecost, orbitPart_act, h_image]

lemma ecost_image_le (x : Elt X) (A : X.Part) (f : X ⟶ Y) :
    ecost (act f x) (A.image f) ≤ ecost x A := by
  simpa only [ecost, orbitPart_act] using h_image_le (orbitPart x) A f

lemma ecost_inf_le (x : Elt X) (A A' : X.Part) :
    ecost x (A ⊓ A') ≤ ecost x A + ecost x A' := h_inf_le ..

lemma ecost_inf (hx : x ∈ A) (A' : X.Part) : ecost x (A ⊓ A') = ecost x A' :=
  h_inf_of_le (orbitPart_le.mpr hx) _

/-- First impose condition `B` on auxiliary element `y`, then continue. -/
lemma ecost_step (h₁ : ecost y B ≤ r)
    (h₂ : ∀ p : P.Operator, p • y ∈ B → ecost (p • x) A ≤ s) :
    ecost x A ≤ r + s := by
  rw [← fst_eprod x y, ← ecost_preimage]
  refine (h_triangle_inf (orbitPart (eprod x y)) (B.preimage (snd X Y)) _).trans
    (add_le_add ?_ ?_)
  · change ecost _ _ ≤ _
    simpa using h₁
  · rw [h_le_iff_ecost]
    intro z hz
    obtain ⟨ho,hb⟩ := emem_inf.mp hz
    obtain ⟨p,rfl⟩ := emem_orbitPart.mp ho
    simpa using h₂ p (by simpa using hb)

/-- Final round. -/
lemma ecost_end (h₁ : ecost y B ≤ r)
    (h₂ : ∀ p : P.Operator, p • y ∈ B → p • x ∈ A) :
    ecost x A ≤ r := by
  rw [← add_zero r]
  exact ecost_step h₁ fun p hp => (ecost_eq_zero.mpr (h₂ p hp)).le

lemma ecost_add_le (x x' : Elt X) (A A' : X.Part) :
    ecost (x+x') (A+A') ≤ ecost x A + ecost x' A' := by
  refine ecost_step le_rfl fun p hp => ecost_end (ecost_op_le p x' _) fun q hq => ?_
  simpa only [smul_add] using add_emem (op_emem q hp) hq

lemma ecost_sub_le (x x' : Elt X) (A A' : X.Part) :
    ecost (x-x') (A-A') ≤ ecost x A + ecost x' A' := by
  refine ecost_step le_rfl fun p hp => ecost_end (ecost_op_le p x' _) fun q hq => ?_
  simpa only [smul_sub] using sub_emem (op_emem q hp) hq

@[simp] lemma ecost_neg (x : Elt X) (A : X.Part) : ecost (-x) (-A) = ecost x A := by
  simpa using (ecost_preimage x (-A) (-(𝟙 X))).symm

end BSD.Probe.Element

namespace BSD.Probe
open Element

variable {P : Probe.{u}}

/-- Can impose condition `Q` on the operator with cost at most `c`.

For the key example, imposing `p • x ∈ A`, this says exactly
`ecost x A ≤ c`. For a more involved condition (e.g. existential
match), this syntax allows using the cost game without constructing
a Part explicitly. The definition means: even after an arbitrary
initial operator `p₀`, in attempting to impose `A` on any element,
it suffices (after spending `c`) to proceed from every state `p` where
`Q` is guaranteed for all continuations of `p * p₀`.

See `Pay.of_forall`, `Pay.map`, `Pay.bind`, `Pay.and`, `pay_mem`.
Warning: even at cost zero this need not imply existence as stated;
recover conclusions via `pay_mem`.
-/
structure Pay (c : ℝ≥0∞) (Q : P.Operator → Prop) : Prop where
  rule (p₀ : P.Operator) {X : P.RAb} {x : Elt X} {A : X.Part} {d : ℝ≥0∞} :
    (∀ p : P.Operator, (∀ q, Q (q * (p * p₀))) → ecost (p • x) A ≤ d) →
      ecost x A ≤ c + d

variable {c d : ℝ≥0∞} {Q Q' : P.Operator → Prop}

namespace Pay

lemma mono (h : Pay c Q) (le : c ≤ d) : Pay d Q :=
  ⟨fun p _ _ _ _ k => (h.rule p k).trans (add_le_add_left le _)⟩

lemma of_forall (h : ∀ p, Q p) : Pay c Q := by
  constructor
  intro p₀ X x A d g
  simpa using (g 1 (fun _ => h _)).trans (le_add_self : d ≤ c + d)

lemma map (h : Pay c Q) (f : ∀ p, Q p → Q' p) : Pay c Q' :=
  ⟨fun p _ _ _ _ k => h.rule p fun r hr => k r fun q => f _ (hr q)⟩

lemma bind (h : Pay c Q) (f : ∀ p, Q p → Pay d (fun q => Q' (q * p))) :
    Pay (c + d) Q' := by
  constructor
  intro p₀ X x A a g
  rw [add_assoc]
  refine h.rule p₀ fun p hp => ?_
  refine (f (p * p₀) (by simpa using hp 1)).rule 1 fun q hq => ?_
  rw [← mul_smul]
  refine g _ fun r => ?_
  simpa [mul_assoc] using hq r

lemma op (h : Pay c Q) (p : P.Operator) : Pay c (fun q => Q (q * p)) := by
  constructor
  intro p₀ X x A a g
  refine h.rule (p₀ * p) fun r hr => g r fun q => ?_
  simpa [mul_assoc] using hr q

lemma stable (h : Pay c Q) : Pay c (fun p => ∀ q, Q (q * p)) := by
  constructor
  intro p₀ X x A a g
  refine h.rule p₀ fun p hp => g p fun q r => ?_
  simpa [mul_assoc] using hp (r * q)

lemma and (h : Pay c Q) (k : Pay d Q') : Pay (c + d) (fun p => Q p ∧ Q' p) :=
  h.stable.bind fun p hp => (k.op p).map fun q hq => ⟨hp q, hq⟩

lemma top (Q : P.Operator → Prop) : Pay ⊤ Q := ⟨by simp⟩

lemma sum {ι : Type*} {s : Finset ι} {c : ι → ℝ≥0∞} {Q : ι → P.Operator → Prop}
    (h : ∀ i ∈ s, Pay (c i) (Q i)) :
    Pay (∑ i ∈ s, c i) (fun p => ∀ i ∈ s, Q i p) := by
  classical
  induction s using Finset.induction with
  | empty => exact of_forall (by simp)
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ((h i (by simp)).and (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))).map (by simp)

end Pay

variable {X : P.RAb} {x : Elt X} {A A' : X.Part}

lemma pay_mem : Pay c (fun p : P.Operator => p • x ∈ A) ↔ ecost x A ≤ c := by
  constructor
  · intro h
    rw [← add_zero c]
    exact h.rule 1 fun p hp => by simp; simpa using hp 1
  · intro h
    constructor
    intro p₀ Y y B d g
    exact ecost_step ((ecost_op_le p₀ x _).trans h) fun p hp =>
      g p fun q => by simpa [mul_smul] using op_emem q hp

lemma h_le_iff_pay :
    h A A' ≤ c ↔ ∀ x ∈ A, Pay c (fun p : P.Operator => p • x ∈ A') := by
  simp only [pay_mem, h_le_iff_ecost]

lemma pay_h (hx : x ∈ A) (A' : X.Part) :
    Pay (h A A') (fun p : P.Operator => p • x ∈ A') := pay_mem.mpr (ecost_le_h hx A')

end BSD.Probe

end OAI.NumberTheory.BirchSwinnertonDyer
