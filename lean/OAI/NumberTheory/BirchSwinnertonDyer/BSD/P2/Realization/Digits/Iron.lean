module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits.Motion
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Axial

/-!
# Safe seeds and the additional guard option
-/

noncomputable section
@[expose] public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits

open BSD BSD.P3
open _root_.CategoryTheory CategoryTheory Limits Filter Topology

open Probe Probe.RAb P3 P3.Vol P3.Support SharedCat
open scoped ENNReal ERankMetric
attribute [-simp] End.one_def End.mul_def

variable (R : Realization)

variable {R} {m : ℕ} {I : Type} [Finite I]

abbrev pinned (R : Realization) (S : Set ℝ) (m : ℕ) :=
  PPSystem.fixed R.axis (R.modAction m) S

/-- Fixed under axial permutations that fix `T` pointwise. -/
def Quiet (T : Set ℝ) (x : At R m) : Prop :=
  ∀ g : R.Γ, R.Axial g → (∀ i ∈ T, R.axis g i = i) → moveAt g x = x

/-- A particularly strong form of safety, convenient for sensor proofs. -/
structure Iron (S : Set ℝ) (A : Subobject (Power (R.Wmod m) I)) : Prop where
  paint : (Paint R m).Good A
  pinned : (pinned R S m).Good A
  stable : ∀ T : Set ℝ, T.Countable → Disjoint S T →
    ∀ x : At R m, Quiet T x → Preserves x.asHom A

/-- A quiet spectator. We require positive-modulus actions quiet (over a common T). -/
def Spectator (T : Set ℝ) {f : Word R} (h : Integral f) : Prop :=
  ∀ m : ℕ, m ≠ 0 → Quiet T (ink m h)

/-- The tests used in `safePP` at positive moduli.
With guard off we use exactly the standard fixed opponents.
With guard on we additionally test reductions of integral spectators:
these need neither be standard nor have any support.

The extra `Quiet` conjunct is redundant at positive modulus.
-/
def Test (guard : Bool) (T : Set ℝ) (x : At R m) : Prop :=
  (x ∈ (Paint R m).maps ∧ x ∈ (pinned R T m).maps) ∨
    (guard ∧ Quiet T x ∧ ∃ (f : Word R) (h : Integral f), Spectator T h ∧ x = ink m h)


def safePP (R : Realization) (guard : Bool) (S : Set ℝ) (m : ℕ) : PPSystem (R.Wmod m) :=
  Paint R m ⊓ pinned R S m ⊓
  ⨅ (T : Set ℝ) (_ : T.Countable) (_ : Disjoint S T)
      (x : At R m) (_ : Test guard T x),
    PPSystem.preserved x.asHom

variable {S T : Set ℝ} {guard : Bool} {A : Subobject (Power (R.Wmod m) I)}

lemma safePP_good :
    (safePP R guard S m).Good A ↔
      (Paint R m).Good A ∧
      (pinned R S m).Good A ∧
      (∀ T : Set ℝ, T.Countable → Disjoint S T →
        ∀ x : At R m, Test guard T x → Preserves x.asHom A) := by
  simp [safePP, and_assoc]

lemma Test.quiet {x : At R m} (h : Test guard T x) : Quiet T x := by
  rcases h with h|h
  · exact fun g _ => (PPSystem.fixed_mem ..).mp h.2 g
  · exact h.2.1

lemma Spectator.test {f : Word R} {h : Integral f} (s : Spectator T h) (m : ℕ) [NeZero m] :
    Test true T (ink m h) :=
  Or.inr ⟨rfl,s m (NeZero.ne m),f,h,s,rfl⟩

lemma Iron.safe (h : Iron S A) : (safePP R guard S m).Good A :=
  safePP_good.mpr ⟨h.paint,h.pinned,fun T c d x hx => h.stable T c d x hx.quiet⟩

lemma safePP_guard :
    safePP R true S m ≤ safePP R guard S m := by
  intro J _ B h
  obtain ⟨a,b,c⟩ := safePP_good.mp h
  exact safePP_good.mpr ⟨a,b,fun T ct d x hx =>
    c T ct d x (Or.imp id (fun h => ⟨rfl,h.2⟩) hx)⟩

lemma pinned_mono (h : S ⊆ T) : pinned R S m ≤ pinned R T m :=
  fun _ _ _ ha => Fixed.mono ha h

lemma safePP_mono (h : S ⊆ T) : safePP R guard S m ≤ safePP R guard T m := by
  intro J _ B ha
  obtain ⟨a,b,c⟩ := safePP_good.mp ha
  exact safePP_good.mpr ⟨a,pinned_mono h b,fun U cu d => c U cu (d.mono_left h)⟩

lemma Quiet.move (g : R.Γ) {x : At R m} (h : Quiet T x) :
    Quiet (R.axis g '' T) (moveAt g x) := by
  intro k hk hg
  have ax : R.Axial (g⁻¹ * k * g) := fun ω => by simp [hk ω]
  have perm i (hi : i ∈ T) : R.axis (g⁻¹ * k * g) i = i := by
    rw [map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hg _ ⟨i,hi,rfl⟩]
    simp
  rw [← moveAt_mul, show k*g = g*(g⁻¹*k*g) by group, moveAt_mul, h _ ax perm]

lemma Spectator.move (g : R.Γ) {f : Word R} {hi : Integral f} (h : Spectator T hi) :
    Spectator (R.axis g '' T) (hi.move g) := by
  intro n hn
  rw [ink_move]
  exact (h n hn).move g

lemma Test.move (g : R.Γ) {x : At R m} (h : Test guard T x) :
    Test guard (R.axis g '' T) (moveAt g x) := by
  rcases h with ⟨a,b⟩ | ⟨a,b,f,i,h,rfl⟩
  · refine Or.inl ⟨?_, (PPSystem.fixed_mem ..).mpr
      (((PPSystem.fixed_mem ..).mp b).image g)⟩
    change (Paint R m).Good (picture (moveAt g x))
    rw [← move_picture]
    exact R.paint_finite_move g m a
  · exact Or.inr ⟨a,b.move g,moveWord g f,i.move g,h.move g,(ink_move g _ i).symm⟩

lemma safePP_move (g : R.Γ) (h : (safePP R guard S m).Good A) :
    (safePP R guard (R.axis g '' S) m).Good (moveSub g A) := by
  obtain ⟨a,b,c⟩ := safePP_good.mp h
  refine safePP_good.mpr ⟨R.paint_finite_move g m a, Fixed.image b g, ?_⟩
  intro T ct d x hx
  obtain ⟨x,rfl⟩ := (moveAt g).surjective x
  have hx' := hx.move g⁻¹
  rw [← moveAt_mul, inv_mul_cancel, moveAt_one] at hx'
  refine (preserves_move g x A).mpr (c _ (ct.image _) ?_ x hx')
  rw [map_inv]
  rw [Set.disjoint_right] at d ⊢
  rintro _ ⟨i,hi,rfl⟩ hs
  exact d hi ⟨_,hs,by simp⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Digits
