module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX.WireBox

/-!
# Denominators: sums of pins

On stars we often choose axes within the active part.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX

open P2 SharedCat

variable {C : Context} (W : WX C)

/-- Positive part, as a cut. -/
def poleCut (i : W.I) (a : W.Cap) : Cut W.T :=
  ⟨W.pole i (a ⊔ 0),map_nonneg _ le_sup_right⟩

@[simp] lemma coe_poleCut (i a) :
    (W.poleCut i a).val = W.pole i (a ⊔ 0) := rfl

/-- The denominator when transferring across an edge i,j
by cost difference from a at i to b at j. -/
def denom (i j : W.I) (a b : W.Cap) : Cut W.T :=
  W.poleCut i a + W.poleCut j (-b)

variable (i j : W.I) (a b : W.Cap)

lemma pole_pos_sub_neg :
    W.pole i (a ⊔ 0) - W.pole i (-a ⊔ 0) = W.pole i a := by
  rw [← map_sub]
  rw [show a ⊔ 0 - (-a ⊔ 0) = a by exact posPart_sub_negPart a]

lemma denom_balance :
    W.pole j b - W.pole i a + W.denom i j a b = (W.denom j i b a : W.T) := by
  nth_rw 1 [← W.pole_pos_sub_neg j b,← W.pole_pos_sub_neg i a]
  simp [denom]
  abel

lemma denom_pays :
    W.pole i a ≤ W.pole j b + W.denom i j a b := by
  rw [← sub_nonneg,add_sub_right_comm,W.denom_balance]
  exact (W.denom j i b a).property

/-- Pins on s. -/
inductive Pins (s : Set W.I) : Cut W.T → Prop
  | zero : Pins s 0
  | poleCut {k} (h : k ∈ s) (c : W.Cap) : Pins s (W.poleCut k c)
  | add {p q} (hp : Pins s p) (hq : Pins s q) : Pins s (p + q)

/-- Submonoid of pins on s. -/
def pins (s : Set W.I) : AddSubmonoid (Cut W.T) where
  carrier := W.Pins s
  zero_mem' := .zero
  add_mem' := .add

lemma pin_eq_poleCut (i : W.I) (v : W.Plc) (x : W.Depth) :
    W.pin i v x = W.poleCut i (v.single (x ⊔ 0)) := by
  have h : 0 ≤ v.single (x ⊔ 0) := by simp
  apply Subtype.ext; rw [coe_pin,coe_poleCut,sup_eq_left.mpr h]

namespace Pins
variable {W i j} {s t : Set W.I} {p : Cut W.T}

lemma mono (hp : W.Pins s p) (h : s ⊆ t) :
    W.Pins t p := by
  induction hp with
  | zero => exact .zero
  | poleCut hk c => exact .poleCut (h hk) _
  | add _ _ h k => exact .add h k

lemma pin (h : i ∈ s) (v : W.Plc) (x : W.Depth) : W.Pins s (W.pin i v x) := by
  rw [W.pin_eq_poleCut]
  exact .poleCut h _

lemma denom (h : i ∈ s) (k : j ∈ s) (a b : W.Cap) :
    W.Pins s (W.denom i j a b) :=
  .add (.poleCut h _) (.poleCut k _)

end Pins

variable {W} {V : WX C}

attribute [local instance high] AddMonoidHomClass.toAddHomClass AddMonoidHomClass.toZeroHomClass

namespace Step
variable (s : W.Step V)

@[simp] lemma tm_poleCut :
    s.tm.cut (W.poleCut i a) = V.poleCut (s.e i) (s.ctrl a) :=
  Subtype.ext (by simp)

@[simp] lemma tm_denom :
    s.tm.cut (W.denom i j a b) = V.denom (s.e i) (s.e j) (s.ctrl a) (s.ctrl b) := by
  simp [denom]

end Step

lemma Pins.step {r : Set W.I} {p : Cut W.T} (hp : W.Pins r p) (s : W.Step V) :
    V.Pins (s.e '' r) (s.tm.cut p) := by
  induction hp with
  | zero => rw [map_zero]; exact .zero
  | poleCut hk c => rw [s.tm_poleCut]; exact .poleCut (Set.mem_image_of_mem _ hk) _
  | add _ _ h k => rw [map_add]; exact .add h k

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.WX
