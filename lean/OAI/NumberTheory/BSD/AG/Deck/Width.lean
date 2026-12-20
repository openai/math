module
public import OAI.NumberTheory.BSD.AG.Widths.Pull
public import OAI.NumberTheory.BSD.AG.Widths.Sq

/-!
# Widths amenable to deck translation

The canonical deck action by a torsion shift of order dividing
`k` works when the width is `k²` times an ordinary width.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD

set_option autoImplicit false

/-- Divisibility condition for `deck` action by `k`-torsion. -/
def DeckWidth (k : ℕ) (V : Width) : Prop :=
  k ≠ 0 ∧ ∃ W, RawWidth false W ∧ k^2 • W = V

namespace DeckWidth
variable {k l : ℕ} {V W A : Width}

lemma mk (hk : k ≠ 0) (hw : RawWidth false W) : DeckWidth k (k^2 • W) :=
  ⟨hk, _, hw, rfl⟩

lemma ne_zero (h : DeckWidth k V) : k ≠ 0 := h.1

lemma raw (h : DeckWidth k V) : RawWidth false V := by
  obtain ⟨_,_,hu,rfl⟩ := h
  exact hu.nsmul _

lemma one (hw : RawWidth false W) : DeckWidth 1 W :=
  ⟨one_ne_zero, W, hw, by simp⟩

lemma zero (hk : k ≠ 0) : DeckWidth k 0 :=
  ⟨hk, 0, .zero, smul_zero _⟩

lemma add (hv : DeckWidth k V) (hw : DeckWidth k W) : DeckWidth k (V+W) := by
  obtain ⟨hk,_,hv,rfl⟩ := hv
  obtain ⟨_,_,hw,rfl⟩ := hw
  exact ⟨hk, _, hv.add hw, smul_add ..⟩

lemma nsmul (hv : DeckWidth k V) (n : ℕ) : DeckWidth k (n • V) := by
  obtain ⟨hk,_,hv,rfl⟩ := hv
  exact ⟨hk, _, hv.nsmul n, smul_comm ..⟩

lemma of_dvd (hk : k ≠ 0) (hd : k^2 ∣ l) (hw : RawWidth false W) :
    DeckWidth k (l • W) := by
  obtain ⟨m,rfl⟩ := hd
  exact ⟨hk, _, hw.nsmul m, (mul_smul ..).symm⟩

lemma mono (hv : DeckWidth k V) (hd : l ∣ k) : DeckWidth l V := by
  obtain ⟨hk,_,hv,rfl⟩ := hv
  exact of_dvd (ne_zero_of_dvd_ne_zero hk hd) (pow_dvd_pow_of_dvd hd _) hv

lemma axis (hk : k ≠ 0) (hd : k^2 ∣ l) (i : Axis) : DeckWidth k (l • i.sq) :=
  of_dvd hk hd i.rawWidth

lemma pullW (hv : DeckWidth k V) (ha : AGSubst false false A) : DeckWidth k (pullW A V) := by
  obtain ⟨hk,_,hv,rfl⟩ := hv
  exact ⟨hk, _, hv.pullW ha, (pullW_smul ..).symm⟩

lemma recover (hk : k ≠ 0) (W : Width) :
    (((k:ℚ)^2)⁻¹ • (k^2 • W)) = W := by
  rw [← Nat.cast_smul_eq_nsmul ℚ (k^2), Nat.cast_pow, inv_smul_smul₀]
  exact pow_ne_zero _ (by exact_mod_cast hk)

lemma recover_in (hk : k ≠ 0) {J : Scope} (h : (k^2 • W).In J) : W.In J := by
  rw [← recover hk W]
  exact h.smul _

lemma recover_real (hk : k ≠ 0) (h : RealMatrix (k^2 • W)) : RealMatrix W := by
  rw [← recover hk W]
  exact h.qsmul _

end DeckWidth
end OAI.NumberTheory.BSD
