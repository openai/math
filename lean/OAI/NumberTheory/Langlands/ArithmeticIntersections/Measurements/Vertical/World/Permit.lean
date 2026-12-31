module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.ResidentAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Through

/-!
# Passive costs at worlds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical

open Oscillator Literal OC Filter
open scoped NNRat ENNReal

variable {p : ℕ} [Fact p.Prime] {N L Ω : Type} {Ls : Ω → Type} {κ : Casting Ls L} {M : Type}

namespace World

variable [Finite L] [∀ n, Finite (Ls n)] {D : Stage p N κ}
variable {w v : World D} {x y : ∀ n, State (D.c n).D.data (Ls n)} {d d' : ℝ}

lemma Permit.extend (h : w.Permit x d) (g : w ≤ v) : v.Permit x d := by
  intro ε he
  have : ∀ᶠ n in D.U, (w.k n).Sub (v.k n) := g
  filter_upwards [h ε he,this] with n hx hv using hx.extend hv

lemma Permit.mono (h : w.Permit x d) (g : y ≤ x) (hd : d ≤ d') : w.Permit y d' :=
  fun _ he => (h _ (hd.trans_lt he)).mono fun n hn => hn.mono (g n) le_rfl

lemma Permit.sup (h : w.Permit x d) (g : w.Permit y d') :
    w.Permit (x ⊔ y) (d+d') := by
  intro ε he
  obtain ⟨b,hb,hb'⟩ := exists_between (show d < ε-d' by linarith)
  filter_upwards [h b hb,g (ε-b) (by linarith)] with n hx hy
  simpa [State.val_sup] using hx.mul hy

lemma Allows.mono (h : w.Allows x) (g : y ≤ x) : w.Allows y :=
  Permit.mono h g le_rfl

lemma allows_bot : w.Allows ⊥ :=
  fun _ he => .of_forall fun _ => through_one.mono le_rfl he.le

lemma Allows.sup (h : w.Allows x) (g : w.Allows y) : w.Allows (x ⊔ y) :=
  by simpa [Allows] using Permit.sup h g

lemma allows_iSup {ι : Type*} [Finite ι] {x : ι → ∀ n, State (D.c n).D.data (Ls n)} :
    w.Allows (⨆ i, x i) ↔ ∀ i, w.Allows (x i) := by
  refine ⟨fun h i => h.mono (le_iSup x i),fun h => ?_⟩
  have aux (s : Set ι) (hs : s.Finite) : w.Allows (⨆ i ∈ s, x i) := by
    induction s,hs using Set.Finite.induction_on with
    | empty => simpa using allows_bot
    | @insert i s _ _ ih =>
      rw [iSup_insert]
      exact (h i).sup ih
  simpa using aux Set.univ Set.finite_univ

end World

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical
