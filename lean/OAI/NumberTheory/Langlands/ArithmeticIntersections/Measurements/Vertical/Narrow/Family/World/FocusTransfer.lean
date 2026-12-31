module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Focus.FocusTrial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Narrow.Family.World.Twin

/-!
Transfer the trial to all broad routes after generic extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

namespace Narrow

open Oscillator Literal OC Filter
open scoped NNRat

variable {p : ℕ} [Fact p.Prime] {N M L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L}
variable [Finite L] [∀ n, Finite (Ls n)]

namespace Family

variable {A : Family p N κ} {u v w : A.World}
variable {t : ℝ}

namespace World

open Assembly Model
variable [Engine] [Nontrivial N] [Sound A]
variable {I : Type} {U : Model A.data} [Good U]

lemma Twin.sum {f : I → U.A w t} {g : I → Screen A t} (s : Finset I)
    (h : ∀ i, Twin (f i) (g i)) :
    Twin (∑ i ∈ s, f i) (fun v r => ∑ i ∈ s, g i v r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Twin.scalar (U := U) (w := w) (t := t) 0
  | insert _ _ hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _).add ih

open Focus

variable [Fintype I] {x : L → I} {y : I → Cp p}
variable {a : Apt N} {C : Cell Plane}

lemma vanishes_future (h : ∀ B, w.Holds (0, t) (x ⁻¹' B))
    (z : trial U w t a C x y = 0) :
    ∀ᶠ v in w.future, ∀ r, trial (A.stage r).model (v.via r) t a C x y = 0 := by
  have g : Twin (trial U w t a C x y)
      (fun v s => trial s.stage.model (v.seat s) t a C x y) :=
    (Twin.sum _ (fun i => (Twin.scalar (y i)).mul (h {i}).twin)).project a C
  rw [z] at g
  filter_upwards [g.lift Word.zero] with v g r
  have k : Word 0 (trial (A.stage r).model (v.via r) t a C x y) := g (plain r)
  rw [← k.eq]; exact Word.zero.eq

lemma test_at (h : ∀ B, w.Holds (0, t) (x ⁻¹' B))
    (z : trial U w t a C x y = 0) (k : I) :
    ∃ v, w.Free v ∧ ∀ r, Focus.Test (A.stage r).model (v.via r) t a C x y k := by
  have lf : ∀ᶠ v in w.future, ∀ r, (v.via r).Live t (Raw.bit κ (x ⁻¹' {k}ᶜ)) := by
    refine seed fun u c => ?_
    obtain ⟨v, g, l⟩ := ((h {k}ᶜ).extend c.le).realize
    exact ⟨v, g, l.future⟩
  apply attained
  filter_upwards [lf, eventually_countable_forall.mpr (fun B => (h B).future),
    vanishes_future h z] with _ l f z r
  exact ⟨fun B => f B r, l r, z r⟩

end World

end Family

end Narrow

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
