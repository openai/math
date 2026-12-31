module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection.Link
public import OAI.NumberTheory.Langlands.BlochKato.TP.Crown.Linked

/-!
From accords to comparison by projection.
-/

@[expose] public section

noncomputable section

open Function
open scoped ENNReal
open OAI.NumberTheory.Langlands.BlochKato.TP Crown Palace

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection

section
variable {E : Point} {X : Type} [AddCommGroup X] [Module E.R X] {Δ : Type}

/-- Lengths and splitting, over a particular output function.
Convenient for the passage from vials to the tube's measurements. -/
structure Payout {Y Z : Type} [AddCommGroup Y] [Module E.R Y] [AddCommGroup Z] [Module E.R Z]
    (f : Y →ₗ[E.R] Z) (F : Submodule E.R Y) (q r : ℕ)
    (β : (Δ → X) → Δ → Bool → Y) : Prop where
  stone : E.Stone F
  test : E.length F = q + r
  peeled : E.length (f ∘ₗ F.subtype).range = q
  split : E.length (f ∘ₗ F.subtype).ker = r
  via : ∃ α : (Δ → X) →ₗ[E.R] Δ → Bool → F,
    Cleaves (f ∘ₗ F.subtype) α ∧ ∀ z i j, (α z i j).val = β z i j

lemma payout {W : Type} [AddCommGroup W] [Module E.R W]
    {g : Gaze E W} {Z : Type} [AddCommGroup Z] [Module E.R Z]
    {v : Vial E} {F : Submodule E.R v.full} {w q r : ℕ} {p : v.Parcel W Δ}
    (u : X →ₗ[E.R] W) (iso : Bijective (g.showing ∘ₗ u)) (hw : w = 2 * q)
    (acc : Accord g Δ (v.fill F) Z w r) (link : LinkAt g p F) :
    Payout v.q F q r (fun z => p (fun i => u (z i))) := by
  have half : (w : ℝ≥0∞) / 2 = q := by
    rw [hw, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by finiteness)
  refine ⟨acc.fullStone, acc.full.trans (congrArg (· + (r : ℝ≥0∞)) half),
    acc.shaved.trans half, ?_, ?_⟩
  · rw [← LinearMap.ker_rangeRestrict]
    exact acc.hem
  · obtain ⟨f, hf, eq⟩ := link
    exact ⟨_, hf.split u iso, fun _ => eq _⟩

end
variable {E : Point} {u : Ultrafilter ℕ} {s : ℕ → ℝ≥0∞} {κ : ℕ → Cardinal.{0}}
    {T : Point.Transfer (fun _ => E) u s κ}
    {J : Finset ℕ}
variable {L X Δ : Type} [AddCommGroup X] [Module T.target.R X]
    {b : Tube T J} {m : Mooring T.target L X} {g : Link m b Δ}

def Tube.bill (b : Tube T J) : b.Line .wood →ₗ[T.target.R] b.Leaves :=
  T.lin fun n => (b.seat n).shave

lemma Payout.compare {f : b.Stamps} {q r : ℕ}
    {β : (Δ → X) → Δ → Bool → b.Line .wood}
    (pay : Payout b.bill (b.test f) q r β)
    (eq : ∀ z j k i, b.proj .wood i (β z j k) =
      b.out i (g.project i (fun t => m.tag i (z t)) j k)) :
    b.Measure f q r ∧ g.Compares f := by
  refine ⟨⟨pay.stone,pay.test,pay.peeled,pay.split⟩,?_⟩
  obtain ⟨α,hα,e⟩ := pay.via
  exact ⟨α,hα,by intros; rw [e,eq]⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Capstone.Projection
