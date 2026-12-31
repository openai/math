module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure.Scope

/-!
# Exact apertures for price-only tests

A family of context prices may have the property that inserting an
independent transaction preserves *every* price inequality valid over
that family (for example, if the family includes that insertion). One
can build an effective aperture that records exactly what is free, for
such insertions.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure

variable {D : ProbeData} {L M : Type} [Finite L] [Finite M]
variable {ι : Sort*}

namespace Socket

variable (s : Socket D L)

def cash (x : Probe D L) := (s.load * x.pull s.key).price

lemma cash_mono : Monotone s.cash :=
  fun _ _ h => Probe.price_mono (mul_le_mul_right (Probe.pull_mono _ h) _)

@[simp] lemma cash_one : s.cash 1 = s.load.price := by simp [cash]

lemma cash_iSup (x : ι → Probe D L) : s.cash (⨆ i, x i) = ⨆ i, s.cash (x i) := by
  simp [cash, Probe.pull_iSup, Probe.mul_iSup, Probe.price_iSup]

lemma cash_shift (x : Probe D L) (c : EReal) :
    s.cash (x.shift c) = s.cash x + c := by
  rw [cash, Probe.pull_shift, Probe.mul_shift, Probe.price_shift]; rfl

end Socket

namespace Scope

variable (A : Scope D L)

def Saves (x y : Probe D L) : Prop := ∀ s ∈ A, s.cash x ≤ s.cash y

/-- The multiplier preserves price comparisons throughout the shop. -/
def OpenTo (x : Probe D L) : Prop :=
  ∀ ⦃a b⦄, A.Saves a b → A.Saves (x*a) (x*b)

set_option backward.isDefEq.respectTransparency.types false in
lemma focus_saves (f : L → M) (x y) :
    (A.focus f).Saves x y ↔ A.Saves (x.pull f) (y.pull f) := by
  change (∀ s ∈ Set.image _ (A : Set _), _) ↔ _
  simp [Saves, Socket.cash, Probe.pull_comp]
  rfl

lemma focus_openTo (f : L → M) {x} (h : A.OpenTo (x.pull f)) : (A.focus f).OpenTo x := by
  intro a b
  rw [focus_saves, focus_saves, Probe.pull_mul, Probe.pull_mul]
  exact fun k => h k

lemma openTo_one : A.OpenTo 1 := by intro a b; simp

lemma openTo_iSup {x : ι → Probe D L} (h : ∀ i, A.OpenTo (x i)) : A.OpenTo (⨆ i, x i) := by
  intro a b g s hs
  simp_rw [Probe.iSup_mul, Socket.cash_iSup]
  exact iSup_mono fun i => h i g s hs

theorem openTo_of_further {x}
    (h : ∀ s ∈ A, {s with load := s.load * x.pull s.key} ∈ A) :
    A.OpenTo x := by
  intro a b g s hs
  simpa [Socket.cash,mul_assoc] using g _ (h s hs)

variable {A} {x y : Probe D L}

lemma OpenTo.mul (h : A.OpenTo x) (g : A.OpenTo y) : A.OpenTo (x*y) := by
  intro a b p
  rw [mul_assoc, mul_assoc]
  exact h (g p)

lemma OpenTo.shift (h : A.OpenTo x) (c : EReal) : A.OpenTo (x.shift c) := by
  intro a b p s hs
  simp_rw [Probe.shift_mul, Socket.cash_shift]
  gcongr; exact h p s hs

theorem openTo_approx
    (h : ∀ d : ℝ, 0 < d → ∃ y, A.OpenTo y ∧ y ≤ x.shift d ∧ x ≤ y.shift d) :
    A.OpenTo x := by
  have : x = ⨆ y, ⨆ (_ : A.OpenTo y ∧ y ≤ x), y := by
    refine le_antisymm (Probe.le_of_le_shift fun ε hε => ?_) (iSup₂_le fun _ g => g.2)
    obtain ⟨y,a,b,c⟩ := h _ (half_pos hε)
    have k := a.shift ((-(ε/2) : ℝ) : EReal)
    refine le_trans ?_ (Probe.shift_mono (le_iSup₂_of_le _ ⟨k,?_⟩ le_rfl) le_rfl)
    · rw [Probe.shift_shift, ← EReal.coe_add, show -(ε/2)+ε = ε/2 by ring]
      exact c
    · rw [Probe.shift_le_iff, EReal.coe_neg, neg_neg]
      exact b
  rw [this]
  exact A.openTo_iSup fun _ => A.openTo_iSup fun g => g.1

variable (A)

structure Credit (x : Probe D L) : Prop where
  ok : A.OpenTo x
  point l : x.point l ≤ 0
  pays : A.Saves x 1

lemma credit_one : A.Credit 1 :=
  ⟨A.openTo_one, by simp, fun _ _ => le_rfl⟩

lemma Credit.mul {A : Scope D L} (h : A.Credit x) (g : A.Credit y) : A.Credit (x*y) where
  ok := h.ok.mul g.ok
  point l := by
    rw [Probe.point_mul]; simpa using add_le_add (h.point l) (g.point l)
  pays s hs := by
    refine le_trans ?_ (h.pays s hs)
    simpa using h.ok g.pays s hs

def vault := ⨆ x, ⨆ (_ : A.Credit x), x

lemma le_vault (g : A.Credit x) : x ≤ A.vault := le_iSup₂_of_le x g le_rfl

lemma credit : A.Credit A.vault where
  ok := A.openTo_iSup fun _ => A.openTo_iSup fun g => g.ok
  point l := by
    simp_rw [vault, Probe.point_iSup]
    exact iSup₂_le fun _ g => g.point l
  pays s hs := by
    simp_rw [vault, Socket.cash_iSup]
    exact iSup₂_le fun _ g => g.pays s hs

/-- Aperture exact for price-only questions on multipliers. -/
def till : State D L :=
  .mk' _ (A.le_vault A.credit_one) (A.le_vault (A.credit.mul A.credit))
    (fun l => ((A.credit.point l).trans_lt (by simp)).ne)

def Costs (x : Probe D L) (c : ℝ) : Prop := ∀ s ∈ A, s.cash x ≤ s.load.price + c

lemma costs_of_le {c : ℝ} (h : x ≤ A.till.val.shift c) : A.Costs x c := by
  intro s hs
  refine (s.cash_mono h).trans ?_
  rw [Socket.cash_shift, ← s.cash_one]
  gcongr; exact A.credit.pays s hs

theorem toll {z : State D L} (hz : A.OpenTo z.val) {c : ℝ} (hc : 0 ≤ c) :
    A.till.gap z ≤ ENNReal.ofReal c ↔ A.Costs z.val c := by
  rw [State.gap, Probe.gap_le_ofReal_iff hc]
  refine ⟨A.costs_of_le, fun h => ?_⟩
  rw [← neg_neg c,EReal.coe_neg,← Probe.shift_le_iff]
  apply A.le_vault
  refine ⟨hz.shift _, by simpa using fun _ : L => hc, fun s hs => ?_⟩
  simpa [Socket.cash_shift, ← sub_eq_add_neg, EReal.sub_le_iff_le_add] using h s hs

set_option backward.isDefEq.respectTransparency.types false in
lemma focus_costs (f : L → M) (x c) :
    (A.focus f).Costs x c ↔ A.Costs (x.pull f) c := by
  change (∀ s ∈ Set.image _ (A : Set _), _) ↔ _
  simp [Costs, Socket.cash, Probe.pull_comp]
  rfl

end Scope
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Exposure
