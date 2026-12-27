module
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair

/-!
# Quenching and power isogenies
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict

open _root_.CategoryTheory CategoryTheory Limits

variable {A A' : Type*} [Category* A] [Category* A'] [Abelian A] [Abelian A']
    {X Y Z : A} {p : ℕ}

/-- Killed by a power of p. -/
def Quenched (p : ℕ) (X : A) : Prop :=
  ∃ n : ℕ, p ^ n • 𝟙 X = 0

namespace Quenched

lemma of_mono (h : Quenched p Y) (f : X ⟶ Y) [Mono f] : Quenched p X := by
  obtain ⟨n, w⟩ := h
  have z := congrArg (f ≫ ·) w
  refine ⟨n, ?_⟩
  rw [← cancel_mono f]
  simpa [Preadditive.nsmul_comp, Preadditive.comp_nsmul] using z

lemma of_epi (h : Quenched p X) (f : X ⟶ Y) [Epi f] : Quenched p Y := by
  obtain ⟨n, w⟩ := h
  refine ⟨n, ?_⟩
  rw [← cancel_epi f]
  simpa [Preadditive.nsmul_comp, Preadditive.comp_nsmul] using congrArg (· ≫ f) w

lemma zero (h : IsZero X) : Quenched p X :=
  ⟨0, h.eq_of_src ..⟩

end Quenched

def PowerIso (p : ℕ) (f : X ⟶ Y) : Prop :=
  ∃ (n : ℕ) (g : Y ⟶ X), f ≫ g = p ^ n • 𝟙 X ∧ g ≫ f = p ^ n • 𝟙 Y

namespace PowerIso
variable {f : X ⟶ Y}

lemma iso (f : X ⟶ Y) [IsIso f] : PowerIso p f :=
  ⟨0, inv f, by simp, by simp⟩

lemma map (F : A ⥤ A') [F.Additive] (h : PowerIso p f) :
    PowerIso p (F.map f) := by
  obtain ⟨n, a, ha, ha'⟩ := h
  exact ⟨n, F.map a,
    by rw [← F.map_comp, ha, F.map_nsmul, F.map_id],
    by rw [← F.map_comp, ha', F.map_nsmul, F.map_id]⟩

lemma comp {g : Y ⟶ Z} (h : PowerIso p f) (k : PowerIso p g) :
    PowerIso p (f ≫ g) := by
  obtain ⟨n, a, ha, ha'⟩ := h
  obtain ⟨m, b, hb, hb'⟩ := k
  refine ⟨m + n, b ≫ a, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc g, hb, Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, ha, pow_add, mul_smul]
  · rw [Category.assoc, ← Category.assoc a, ha', Preadditive.nsmul_comp, Category.id_comp,
      Preadditive.comp_nsmul, hb', add_comm, pow_add, mul_smul]

lemma mono [Mono f] {g : Y ⟶ Z} (e : ExactPair f g) (h : Quenched p Z) :
    PowerIso p f := by
  obtain ⟨n, hn⟩ := h
  have w : (p ^ n • 𝟙 Y) ≫ g = 0 := by
    simpa [Preadditive.nsmul_comp, Preadditive.comp_nsmul] using congrArg (g ≫ ·) hn
  refine ⟨n, e.lift _ w, ?_, e.lift_f ..⟩
  rw [← cancel_mono f, Category.assoc, e.lift_f]
  simp [Preadditive.nsmul_comp, Preadditive.comp_nsmul]

lemma epi [Epi f] {g : Z ⟶ X} (e : ExactPair g f) (h : Quenched p Z) :
    PowerIso p f := by
  obtain ⟨n, hn⟩ := h
  have w : g ≫ (p ^ n • 𝟙 X) = 0 := by
    simpa [Preadditive.nsmul_comp, Preadditive.comp_nsmul] using congrArg (· ≫ g) hn
  refine ⟨n, e.desc _ w, e.g_desc .., ?_⟩
  rw [← cancel_epi f, ← Category.assoc, e.g_desc]
  simp [Preadditive.nsmul_comp, Preadditive.comp_nsmul]

lemma exact {W : A} {a : W ⟶ X} {b : Y ⟶ Z}
    (e : ExactPair a f) (e' : ExactPair f b)
    (hw : Quenched p W) (hz : Quenched p Z) :
    PowerIso p f := by
  rw [← image.fac f]
  refine (epi (g := a) ?_ hw).comp (mono (g := b) ?_ hz)
  · rw [← exactPair_comp_mono_iff (image.ι f), image.fac]; exact e
  · rw [← exactPair_epi_comp_iff (factorThruImage f), image.fac]; exact e'

lemma cok (h : PowerIso p f) : Quenched p (cokernel f) := by
  obtain ⟨n, g, _, e⟩ := h
  refine ⟨n, ?_⟩
  rw [← cancel_epi (cokernel.π f), Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp (cokernel.π f), ← Preadditive.nsmul_comp, ← e, Category.assoc,
      cokernel.condition, comp_zero, comp_zero]

lemma ker (h : PowerIso p f) : Quenched p (kernel f) := by
  obtain ⟨n, g, e, _⟩ := h
  refine ⟨n, ?_⟩
  rw [← cancel_mono (kernel.ι f), Preadditive.nsmul_comp, Category.id_comp,
    ← Category.comp_id (kernel.ι f), ← Preadditive.comp_nsmul, ← e, ← Category.assoc,
    kernel.condition, zero_comp, zero_comp]

end PowerIso

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Strict
