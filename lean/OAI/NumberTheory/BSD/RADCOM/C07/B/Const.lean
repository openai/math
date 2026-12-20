module
public import OAI.NumberTheory.BSD.RADCOM.C07.A.Syntax

/-!
# Cones with constant level and slope

The offset parameter `τ` in a pairing here is indexed by *horizontal* axis:
vertical label `g` in pair `i` gets matched with horizontal label `g + τ (j i)`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Cones

namespace Pairing
variable {Λ : Type*}

def same (s : Finset ℕ) (j : ℕ → ℕ) : Pairing Λ := ⟨s, j, fun _ g => g⟩

abbrev one (i k : ℕ) : Pairing Λ := same {i} (fun _ => k)

def offset [Add Λ] (s : Finset ℕ) (j : ℕ → ℕ) (τ : ℕ → Λ) : Pairing Λ :=
  ⟨s, j, fun i g => g + τ (j i)⟩

variable (s : Finset ℕ) (j : ℕ → ℕ)
@[simp] lemma s_same : (same (Λ := Λ) s j).s = s := rfl
@[simp] lemma j_same : (same (Λ := Λ) s j).j = j := rfl
@[simp] lemma tag_same : (same (Λ := Λ) s j).tag = (fun _ g => g) := rfl

@[simp] lemma s_one (i k) : (one (Λ := Λ) i k).s = {i} := rfl
@[simp] lemma j_one (i k) : (one (Λ := Λ) i k).j = (fun _ => k) := rfl
@[simp] lemma tag_one (i k) : (one (Λ := Λ) i k).tag = (fun _ g => g) := rfl

@[simp] lemma s_offset [Add Λ] (τ : ℕ → Λ) : (offset s j τ).s = s := rfl
@[simp] lemma j_offset [Add Λ] (τ : ℕ → Λ) : (offset s j τ).j = j := rfl
@[simp] lemma tag_offset [Add Λ] (τ : ℕ → Λ) :
    (offset s j τ).tag = (fun i g => g + τ (j i)) := rfl

lemma offset_zero [AddZeroClass Λ] : offset (Λ := Λ) s j 0 = same s j := by
  unfold offset same
  simp

lemma valid_one {Y Z : Finset ℕ} {i k : ℕ} (hi : i ∈ Y) (hk : k ∈ Z) :
    (one (Λ := Λ) i k).Valid Y Z where
  left := Finset.singleton_subset_iff.mpr hi
  right _ _ := hk
  inj := by
    intro _ ha _ hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm

end Pairing

namespace Price

def const (e l : ℝ) : Price := ⟨fun _ => e, fun _ => l⟩

@[simp] lemma level_const (e l) : (const e l).level = (fun _ => e) := rfl
@[simp] lemma slope_const (e l) : (const e l).slope = (fun _ => l) := rfl
@[simp] lemma surplus_const (e l x) : (const e l).surplus x = e - l * x.2 := rfl

lemma valid_const {I : Band} {e l : ℝ} (h : I.nuHi ≤ l) : (const e l).Valid I where
  level := continuous_const
  slope := continuous_const
  le _ ht := le_trans (Real.exp_le_exp.mpr ht.2) h

end Price

namespace Test

def const (s : Finset ℕ) (e l : ℝ) : Test := ⟨s, .const e l⟩

@[simp] lemma s_const (s e l) : (const s e l).s = s := rfl
@[simp] lemma price_const (s e l) : (const s e l).price = .const e l := rfl

lemma valid_const {B : Box} {s s' : Finset ℕ} {e l : ℝ} (hs : s ⊆ s') (hl : B.nuHi ≤ l) :
    (const s e l).Valid B s' :=
  ⟨hs, Price.valid_const hl⟩

end Test

namespace Event

abbrev cone (t : Test) : Event := .var (.cone t)
abbrev box (b : Box) : Event := .var (.box b)

abbrev coneConst (s : Finset ℕ) (e l : ℝ) : Event := cone (.const s e l)

end Event

end OAI.NumberTheory.BSD.RADCOM.Cones
