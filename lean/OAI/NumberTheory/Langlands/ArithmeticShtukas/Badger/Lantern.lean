module

public import OAI.NumberTheory.Langlands.Sounds
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
A *lantern* test on unary tags for actual cargo events.
Whenever the one-column center is given by coil hues (including the pure p-tag)
with **nonnegative** lags, every sufficiently close standard tag retaining at least
one unchanged coordinate passes the test. A UV local condition, not a uniform
one as center varies.

Used in two modes:
* Pure exact lag endpoints already pass.
* At a deep vertical endpoint use fixed center (e.g. lids) and one fixed low leg;
  OK for disk tags varying arbitrarily at high legs.

Constructed by Badger via finite precision and silver anchors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas

open LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {g : Config F} {p : Nat.Primes}

namespace Badger

open FieldSetup

abbrev Bundle (g : Config F) (p : Nat.Primes) := g.setup.clock.Panel → StringTag p

def Standard (z : Bundle g p) : Prop := ∀ i, ∃ x hx, z i = Tag.standard p x hx

def Dawn (z : Bundle g p) : Prop :=
  ∀ i, ∃ k : Option ℤ, (∀ j ∈ k, 0 ≤ j) ∧ z i = Coil.hue p k

def Lantern (T : Bundle g p → Prop) : Prop :=
  ∀ z, Dawn z → ∃ w : ℝ, 0 < w ∧
    ∀ z', Standard z' → TagSynch w z' z → (∃ i, z' i = z i) → T z'

variable {z : Bundle g p} {T U : Bundle g p → Prop}

lemma Dawn.standard (h : Dawn z) : Standard z := by
  intro i
  obtain ⟨k, _, hk⟩ := h i
  rw [hk]
  exact Coil.hue_standard p k

theorem panel_nonempty (g : Config F) : Nonempty g.clock.Panel := by
  have h := g.N_pos
  rw [← g.d.length_low] at h
  exact ⟨.inl (.inl ⟨0, h⟩)⟩

lemma Lantern.exact (h : Lantern T) (hz : Dawn z) : T z := by
  obtain ⟨w, -, h⟩ := h z hz
  obtain ⟨i⟩ := panel_nonempty g
  exact h z hz.standard (.refl _) ⟨i, rfl⟩

lemma Lantern.mono (h : Lantern T) (h' : ∀ z, T z → U z) : Lantern U := by
  intro z hz
  obtain ⟨w, p, h⟩ := h z hz
  exact ⟨w, p, fun z' a b c ↦ h' z' (h z' a b c)⟩

lemma Lantern.and (h : Lantern T) (h' : Lantern U) : Lantern (fun z ↦ T z ∧ U z) := by
  intro z hz
  obtain ⟨w, p, h⟩ := h z hz
  obtain ⟨w', -, h'⟩ := h' z hz
  exact ⟨max w w', p.trans_le (le_max_left ..), fun z' a b c ↦
    ⟨h z' a (b.mono (le_max_left ..)) c, h' z' a (b.mono (le_max_right ..)) c⟩⟩

lemma dawn_tones (k : g.d.Leg → Option ℤ) (hk : ∀ i, ∀ j ∈ k i, 0 ≤ j) :
    Dawn (g.tones p k) := by
  rintro (i | e)
  · exact ⟨k i, hk i, g.tones_inl k i⟩
  · exact Fin.elim0 e

lemma dawn_tags (k : g.d.Leg → ℤ) (hk : ∀ i, 0 ≤ k i) : Dawn (g.tags p k) :=
  dawn_tones _ (by intro i; simpa using hk i)

lemma dawn_lids : Dawn (g.lids p) :=
  dawn_tones _ (by rintro (i | i) <;> simp)

end Badger
end OAI.NumberTheory.Langlands.ArithmeticShtukas
