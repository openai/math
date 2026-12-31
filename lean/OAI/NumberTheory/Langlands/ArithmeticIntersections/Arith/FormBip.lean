module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormMap

/-!
# Biproduct integrality for forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

namespace Bundle.Integral

variable {A B : R.Bundle} {f g : Mor A.gen B.gen}

theorem add (hf : A.Integral B f) (hg : A.Integral B g) : A.Integral B (f + g) :=
  ⟨hf.lift + hg.lift, by simp⟩

theorem neg (hf : A.Integral B f) : A.Integral B (-f) :=
  ⟨-hf.lift, by simp⟩

theorem sub (hf : A.Integral B f) (hg : A.Integral B g) : A.Integral B (f - g) :=
  ⟨hf.lift - hg.lift, by simp⟩

end Bundle.Integral

namespace Form

variable {P Q T : R.G}

@[simp] theorem integral_zero (L : Form P) (M : Form Q) : L.Integral M 0 :=
  L.rep.integral_zero M.rep

namespace Integral

variable {L : Form P} {M : Form Q} {f g : Mor P Q}

theorem add (hf : L.Integral M f) (hg : L.Integral M g) : L.Integral M (f + g) :=
  Bundle.Integral.add hf hg

theorem neg (hf : L.Integral M f) : L.Integral M (-f) := Bundle.Integral.neg hf

theorem sub (hf : L.Integral M f) (hg : L.Integral M g) : L.Integral M (f - g) :=
  Bundle.Integral.sub hf hg

end Integral

variable (L : Form P) (M : Form Q) (N : Form T)

theorem integral_fst : (L.bip M).Integral L bip.fst := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  rw [Bundle.bip_form, Bundle.integral_form]
  exact ⟨_, A.map_fst B⟩

theorem integral_snd : (L.bip M).Integral M bip.snd := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  rw [Bundle.bip_form, Bundle.integral_form]
  exact ⟨_, A.map_snd B⟩

theorem integral_inl : L.Integral (L.bip M) bip.inl := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  rw [Bundle.bip_form, Bundle.integral_form]
  exact ⟨_, A.map_inl B⟩

theorem integral_inr : M.Integral (L.bip M) bip.inr := by
  induction L using Form.induction; rename_i A
  induction M using Form.induction; rename_i B
  rw [Bundle.bip_form, Bundle.integral_form]
  exact ⟨_, A.map_inr B⟩

theorem integral_from_bip_iff (f : Mor (Langlands.bip P Q) T) :
    (L.bip M).Integral N f ↔ L.Integral N (bip.inl ≫ₐ f) ∧ M.Integral N (bip.inr ≫ₐ f) := by
  constructor
  · exact fun h => ⟨(L.integral_inl M).seq h, (L.integral_inr M).seq h⟩
  · rintro ⟨h, k⟩
    have g := ((L.integral_fst M).seq h).add ((L.integral_snd M).seq k)
    rwa [← Mor.seq_assoc, ← Mor.seq_assoc, ← Mor.add_seq, bip.total, Mor.aid_seq] at g

theorem integral_to_bip_iff (f : Mor T (Langlands.bip P Q)) :
    N.Integral (L.bip M) f ↔ N.Integral L (f ≫ₐ bip.fst) ∧ N.Integral M (f ≫ₐ bip.snd) := by
  constructor
  · exact fun h => ⟨h.seq (L.integral_fst M), h.seq (L.integral_snd M)⟩
  · rintro ⟨h, k⟩
    have g := (h.seq (L.integral_inl M)).add (k.seq (L.integral_inr M))
    simpa [← Mor.seq_add, bip.total] using g

theorem bip_le_iff (X : Form (Langlands.bip P Q)) :
    L.bip M ≤ X ↔ L.Integral X bip.inl ∧ M.Integral X bip.inr := by
  rw [le_iff, integral_from_bip_iff, Mor.seq_aid, Mor.seq_aid]

theorem le_bip_iff (X : Form (Langlands.bip P Q)) :
    X ≤ L.bip M ↔ X.Integral L bip.fst ∧ X.Integral M bip.snd := by
  rw [le_iff, integral_to_bip_iff, Mor.aid_seq, Mor.aid_seq]

theorem bip_le_bip_iff (L' : Form P) (M' : Form Q) :
    L.bip M ≤ L'.bip M' ↔ L ≤ L' ∧ M ≤ M' := by
  simp [bip_le_iff, integral_to_bip_iff, ← le_iff]

@[simp] theorem bip_inj (L' : Form P) (M' : Form Q) :
    L.bip M = L'.bip M' ↔ L = L' ∧ M = M' := by
  simp only [le_antisymm_iff, bip_le_bip_iff]
  exact and_and_and_comm

end Form

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
