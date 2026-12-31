module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RouteOps
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric
public import OAI.NumberTheory.Langlands.BlochKato.TP.Euler

/-!
# Marked Riemann–Roch output

Base (`ℝ`-valued widths), in generic bed notation.
The result computes Euler length on *marked forests*, i.e. forests such
that every component ends in a unary mark. One may leave spectators,
but we ask zero bills permissible for their mutual seams. The twist is
otherwise arbitrary (even cross seams between spectator and paid axes).

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

variable {P S : Type} [AddCommGroup P] [AddCommGroup S]

/-- Cost at payer. Ignores illegality (loop). -/
@[simp]
def Job.fee (t : Bed P S ℝ) : Job P S → ℝ
  | .tag _ p => t.pole p
  | .edge _ _ x => t.mass x

/-- Product of costs, each at paying end. -/
@[simp]
def Route.fee (t : Bed P S ℝ) : Route P S → ℝ
  | .nil => 1
  | .cons c l => c.fee t * l.fee t

@[simp]
lemma Route.fee_append (t : Bed P S ℝ) (l k : Route P S) :
    (l.append k).fee t = l.fee t * k.fee t := by
  induction l <;> simp [*, mul_assoc]

variable [PartialOrder P] [PartialOrder S] [Turn S]

lemma exists_tags_fee (t : Bed P S ℝ) (a : Roads S)
    (T : Finset ℕ) (p : ℕ → P) (hp : ∀ i ∈ T, 0 ≤ p i) :
    ∃ l : Route P S, l.Legal a ∧ l.pay = T ∧ l.used = T ∧ l.cuts = marks T p ∧
      l.fee t = ∏ i ∈ T, t.pole (p i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨.nil, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨l,hl,h1,h2,h3,h4⟩ := ih fun j hj => hp j (Finset.mem_insert_of_mem hj)
    exact ⟨.cons (.tag i (p i)) l, by simp [hl,h1,h2,h3,h4,hp,hi]⟩

variable {E : Point}

namespace Fabric

/-- Euler length formula for marked forests with passive spectators. -/
def Invoice (F : Fabric E.R (Twist P S)) (t : Bed P S ℝ)
    (a : Roads S) (k : Finset ℕ → ℝ) : Prop :=
  ∀ ⦃l : Route P S⦄, l.Legal a → l.pay = l.used →
    ∀ ⦃I : Finset ℕ⦄, l.pay ⊆ I → ∀ ⦃d : Twist P S⦄, d.axes ⊆ I →
      t.Pays (l.pay : Set ℕ)ᶜ d.2 0 →
      (F.slot l.cuts d).euler = k I * l.fee t * ∏ i ∈ I \ l.pay, t.w d i

end Fabric

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
