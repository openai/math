module
public import OAI.NumberTheory.BSD.RADCOM.C04.Fan.Defs

/-!
# Increasing packet fans

Wrappers for C04 fan predicates, applied on the order dual.
Same definitions except reversed order and interval fixed to
`[⊥,hi]` rather than `[lo,hi]`.
-/

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM
open OrderDual

variable {L Λ Λ' ι : Type*} [Lattice L] [OrderBot L]

/-- Two sums of packets from disjoint sets with combined depth `a`. -/
def DFanPair (a : ℝ) (P : Λ → ℝ → L) (x y : L) : Prop :=
  FanPair (L := Lᵒᵈ) ⊤ a P x y

/-- Increasing packet fan. -/
def IsDFan (hi : L) (a : ℝ) (P : Λ → ℝ → L) : Prop :=
  IsFan (L := Lᵒᵈ) hi ⊤ a P

/-- Stable under packet partitions. -/
def DFanStable (hi : L) (a : ℝ) (P : Λ → ℝ → L) (x : L) : Prop :=
  FanStable (L := Lᵒᵈ) hi ⊤ a P x

/-- Two increasing fans whose packets respect the other's partitions. -/
def CompatibleDFans (hi : L) (a b : ℝ)
    (P : Λ → ℝ → L) (Q : Λ' → ℝ → L) : Prop :=
  CompatibleFans (L := Lᵒᵈ) hi ⊤ a b P Q

/-- Pairwise compatible increasing packet fans. -/
def IsDFanFam (hi : L) (s : Set ι) (a : ι → ℝ)
    (P : ι → Λ → ℝ → L) : Prop :=
  IsFanFam (L := Lᵒᵈ) hi ⊤ s a P

/-- Stable under packet partitions for every coordinate. -/
def DFamStable (hi : L) (s : Set ι) (a : ι → ℝ)
    (P : ι → Λ → ℝ → L) (x : L) : Prop :=
  FamStable (L := Lᵒᵈ) hi ⊤ s a P x

theorem packetMeet_dual (P : Λ → ℝ → L) (s : Finset Λ) (d : Λ → ℝ) :
    packetMeet (L := Lᵒᵈ) ⊤ P s d = toDual (s.sup (fun g => P g (d g))) := by
  change fmeet (L := Lᵒᵈ) ⊤ _ _ = _
  rw [fmeet_top]; rfl

theorem dFanPair_iff {a : ℝ} {P : Λ → ℝ → L} {x y} :
    DFanPair a P x y ↔
    ∃ s t : Finset Λ, ∃ d e : Λ → ℝ, Disjoint s t ∧
      (∀ i ∈ s, 0 ≤ d i) ∧ (∀ i ∈ t, 0 ≤ e i) ∧
      (∑ i ∈ s, d i) + (∑ i ∈ t, e i) = a ∧
      (s.sup fun i => P i (d i)) = x ∧ (t.sup fun i => P i (e i)) = y := by
  simp only [DFanPair, FanPair, packetMeet_dual]
  rfl

variable {hi x y z : L} {a b : ℝ} {P : Λ → ℝ → L} {Q : Λ' → ℝ → L}

namespace IsDFan
variable (h : IsDFan hi a P)
include h

theorem dual : IsFan (L := Lᵒᵈ) hi ⊤ a P := h

theorem pos : 0 < a := h.dual.pos

theorem le (g t) : P g t ≤ hi := (h.dual.mem g t).1

theorem mono (g) : Monotone (P g) := h.dual.anti g

theorem zero (g) : P g 0 = ⊥ := h.dual.zero g

theorem full (g) : P g a = hi := h.dual.full g

theorem compl (hp : DFanPair a P x y) : IsComplOn ⊥ hi x y :=
  ⟨(h.dual.compl hp).sup,(h.dual.compl hp).inf⟩

end IsDFan

namespace DFanStable
variable (h : DFanStable hi a P z)
include h

theorem dual : FanStable (L := Lᵒᵈ) hi ⊤ a P z := h

theorem le : z ≤ hi := h.dual.mem.1

theorem sup_inf (hp : DFanPair a P x y) : (z ⊔ x) ⊓ (z ⊔ y) = z :=
  (h.dual.splits hp).sup

end DFanStable

namespace CompatibleDFans
variable (h : CompatibleDFans hi a b P Q)
include h

theorem dual : CompatibleFans (L := Lᵒᵈ) hi ⊤ a b P Q := h

theorem left : IsDFan hi a P := h.dual.left

theorem right : IsDFan hi b Q := h.dual.right

theorem stable_left (g t) : DFanStable hi b Q (P g t) := h.dual.stable_left g t

theorem stable_right (g t) : DFanStable hi a P (Q g t) := h.dual.stable_right g t

theorem symm : CompatibleDFans hi b a Q P :=
  ⟨h.right,h.left,h.stable_right,h.stable_left⟩

end CompatibleDFans

variable {s : Set ι} {w : ι → ℝ} {F : ι → Λ → ℝ → L} {i j : ι}

namespace IsDFanFam
variable (h : IsDFanFam hi s w F)
include h

theorem dual : IsFanFam (L := Lᵒᵈ) hi ⊤ s w F := h

theorem fan (hi' : i ∈ s) : IsDFan hi (w i) (F i) := h.dual.fan hi'

theorem stable (hi' : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (g t) :
    DFanStable hi (w i) (F i) (F j g t) :=
  h.dual.stable hi' hj hne g t

theorem compat (hi' : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) :
    CompatibleDFans hi (w i) (w j) (F i) (F j) :=
  ⟨h.fan hi', h.fan hj, h.stable hj hi' hne.symm, h.stable hi' hj hne⟩

end IsDFanFam

namespace DFamStable
variable (h : DFamStable hi s w F x)
include h

theorem dual : FamStable (L := Lᵒᵈ) hi ⊤ s w F x := h

theorem le : x ≤ hi := h.dual.mem.1

theorem stable (hi' : i ∈ s) : DFanStable hi (w i) (F i) x := h.dual.stable hi'

end DFamStable
end OAI.NumberTheory.BSD.RADCOM
