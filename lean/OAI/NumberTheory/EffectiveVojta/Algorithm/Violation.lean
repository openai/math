module

public import OAI.NumberTheory.EffectiveVojta.Algorithm.CutSpecification
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.ContactTest
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.HeightTest
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.FieldOperations
public import OAI.NumberTheory.EffectiveVojta.ManySortedModel.QuotationTransfer

/-!
# Transfer of a violation

Identify the internal predicate `Bad` with a violation of the inequality.
The interpretation works uniformly for quoted standard codes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Algorithm

open ManySortedModel

variable (M : ManySortedModel World)

def allowance [M.Basic] (m : Mode) : M.R :=
  (m.1 : M.R) * M.ofNat (task.iSlack M) + (m.2 : M.R)

/-- If dimension is not necessarily positive, we have unlimited allowance.
If dimension is positive, we can take bounded allowance, even negative. -/
theorem allowance_ok [M.Basic] (h : ∀ n : ℕ, (n : M.N) ≤ task.iSlack M)
    (P : Problem) (m : Mode) (hm : Allowed P m) :
    Unlimited (allowance M m) ∨
      (0 < topologicalKrullDim P.X ∧ ∃ n : ℕ, -(n : M.R) ≤ allowance M m) := by
  rcases hm with hd|rfl
  · obtain ⟨n, hn⟩ := Limited.intCast (K := M.R) m.2
    exact .inr ⟨hd, n, (abs_le.mp hn).1.trans (le_add_of_nonneg_left
      (mul_nonneg (Nat.cast_nonneg _) (M.ofNat_nonneg _)))⟩
  · left
    have hu : Unlimited (task.iSlack M) := fun n => (Nat.cast_lt.mpr
      (Nat.lt_succ_self n)).trans_le (h n.succ)
    exact hu.ofNat.mono (by simp [allowance])

/-- Violation at degree bound b, tolerance ε and allowance r. -/
def Violation (K A : M.ty (.quote HeightCode)) (D : M.ty (.quote ContactCode))
    (b : M.N) (ε r : M.R) : Prop :=
  M.degree fieldSort ≤ b ∧
  ∃ k a c : M.R,
    M.heightReading K (task.iBeta M) (task.iXs M) k ∧
    M.heightReading A (task.iBeta M) (task.iXs M) a ∧
    M.contactReading D (task.iBeta M) (task.iXs M) c ∧
    ¬ k ≤ c + M.disc fieldSort + ε * a + r

set_option synthInstance.maxSize 12288

def unfoldBad : Event fun M : ManySortedModel World =>
    ∀ K A D b (p : M.Z) (q l : M.N) (z : M.Z),
    task.iBad M (M.pair K (M.pair A D))
        (M.pair (M.pair b (M.pair p q)) (M.pair l z)) →
      Violation M K A D b (M.ofRat (M.ofInt p / M.ofNat q))
        (M.ofInt (M.ofNat l * M.ofNat (task.iSlack M) + z)) := by
  transfer
  intros; assumption

def Violations : Prop :=
  ∀ [M.Basic] (r : Packet) (p : Params), task.iBad M (M.quote r) (M.quote p) →
    Violation M (M.quote r.1) (M.quote r.2.1) (M.quote r.2.2)
      p.1.1 p.1.2.val (allowance M p.2)

/-- Uniform event for badness at quoted parameters. -/
def violations : Event Violations := by
  event_upwards [unfoldBad,
    quote_prod HeightCode (HeightCode × ContactCode), quote_prod HeightCode ContactCode,
    quote_prod (ℕ × RatCode) Mode, quote_prod ℕ RatCode, quote_prod ℤ ℕ, quote_prod ℕ ℤ,
    quote_nat, quote_int] with M h h₁ h₂ h₃ h₄ h₅ h₆ hn hz
  rintro _ ⟨K, A, D⟩ ⟨⟨b, p, q⟩, l, z⟩ hb
  rw [h₁, h₂, h₃, h₄, h₅, h₆, hn, hn, hn, hz, hz] at hb
  have v := h _ _ _ _ _ _ _ _ hb
  simpa only [ofRat_div, ofRat_natCast, ofRat_intCast, ofInt_add, ofInt_mul, ofInt_ofNat,
    ofInt_intCast, ofInt_natCast, ofNat_natCast, RatCode.val,
    OAI.NumberTheory.Transcendence.Effective.decodeRat, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    allowance] using v

end OAI.NumberTheory.EffectiveVojta.Algorithm
