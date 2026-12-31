module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Catalog.Catalog
public import OAI.NumberTheory.Langlands.BlochKato.TP.Tests.EdgeBasic
public import OAI.NumberTheory.Langlands.BlochKato.TP.Money
public import OAI.NumberTheory.Langlands.BlochKato.TP.Rates

/-!
# Edge catalog

The concrete money/shape implementation of `Catalog.Catalog`.
`Rates.catalog` does *not* include assertions about the energy/prices
input; those are layered separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

open scoped NNReal

instance (priority := 50) {X : Type} (S : Staff X) : PosSMulMono ℝ≥0 (Voice S) where
  smul_le_smul_of_nonneg_left a _ _ _ h x := mul_le_mul_of_nonneg_left (h x) a.coe_nonneg

section

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Display pair (anchor-only pole pair satisfying the rectangular test bound). -/
def PairTest (F : Profile K) (p q : Pole K) : Prop :=
  ∃ X Y : Anchor K, Tests F X Y ∧ p = Pole.anchor X ∧ q = Pole.anchor Y

/-- Strict triangle truncation for catalog tests. -/
def Reads (F : Profile K) (p q : Pole K) : Prop :=
  ∃ (X Y : Pole K) (α β : ℝ≥0), PairTest F X Y ∧ α + β < 1 ∧ p = α • X ∧ q = β • Y

variable (K) in
abbrev EdgeFee := Catalog.Fee (Profile K) (Pole K)

/-- Dual fee, transposing pole charges. -/
def flipFee (p : EdgeFee K) : EdgeFee K :=
  (p.1.dual, fun i ↦ p.2 (!i))

@[simp] lemma flipFee_flipFee (p : EdgeFee K) : flipFee (flipFee p) = p := by simp [flipFee]

end

namespace Rates

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
variable (R : Rates K)

/-- One orientation (the opposite via `flipFee`). First two fees are targets;
last is source. Cost inequality relaxes on the right. -/
inductive Primitive : EdgeFee K → EdgeFee K → EdgeFee K → ℝ → Prop where
  | split {P F G Y c r} :
      Gentle P → Gentle F → Gentle G → F ⊓ G = 0 → 0 ≤ Y →
      Seal F G Y → R.Rated (P + F + G) c → c + Pin.width Y ≤ r →
      Primitive (P + F, 0) (P + G, 0) (P, Pi.single true (Pole.pin K Y)) r
  | anchor {F} {Y X : Anchor K} {c r} :
      0 ≤ Y → 0 ≤ X → Cover F Y X →
      R.Rated F c → c + Anchor.width X + Anchor.width Y ≤ r →
      Primitive (F, 0) (0, Pi.single true (Pole.anchor Y)) (0, Pi.single false (Pole.anchor X)) r
  | pin {F} {Y X : Pin} {c r} :
      0 ≤ Y → 0 ≤ X → Spray F Y X →
      R.Rated F c → c + Pin.width X + Pin.width Y ≤ r →
      Primitive (F, 0) (0, Pi.single true (Pole.pin K Y)) (0, Pi.single false (Pole.pin K X)) r
  | plateau {F} {v : Place ℚ} {x y c r : ℝ} :
      0 ≤ x → 0 ≤ y → Plateau F v x y →
      R.Rated F c → c + x + y ≤ r →
      Primitive (0, Pi.single false (Pole.pin K (x • Pin.base v)))
        (0, Pi.single true (Pole.pin K (y • Pin.base v))) (F, 0) r

def Guard (A B C : EdgeFee K) (r : ℝ) : Prop :=
  R.Primitive A B C r ∨ R.Primitive (flipFee A) (flipFee B) (flipFee C) r

def catalog : Catalog (Profile K) (Pole K) where
  width := Pole.width
  Good := Gentle
  Test := Reads
  Rate F μ ν E r := R.Rated F r ∧ μ = F.mass ∧ ν = F.moment ∧ E = R.energy F
  Guard := R.Guard

variable {R}

lemma Rated.rate {F r} (h : R.Rated F r) :
    R.catalog.Rate F F.mass F.moment (R.energy F) r := ⟨h, rfl, rfl, rfl⟩

variable {A B C : EdgeFee K} {r : ℝ}

lemma Primitive.guard (h : R.Primitive A B C r) : R.Guard A B C r := Or.inl h

lemma Primitive.toCatalog (h : R.Primitive A B C r) : R.catalog.Guard A B C r := h.guard

lemma Guard.flip (h : R.Guard A B C r) : R.Guard (flipFee A) (flipFee B) (flipFee C) r := by
  simpa only [Guard, flipFee_flipFee] using h.symm

end Rates

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
variable {F G : Profile K} {p q : Pole K}

lemma Tests.pairTest {X Y} (h : Tests F X Y) :
    PairTest F (Pole.anchor X) (Pole.anchor Y) := ⟨_, _, h, rfl, rfl⟩

namespace PairTest

lemma iff : PairTest F p q ↔ p.1 = 0 ∧ q.1 = 0 ∧ Tests F p.2 q.2 := by
  constructor
  · rintro ⟨X, Y, h, rfl, rfl⟩
    exact ⟨rfl, rfl, h⟩
  · rintro ⟨hp, hq, h⟩
    exact ⟨_, _, h, Prod.ext hp rfl, Prod.ext hq rfl⟩

lemma left (h : PairTest F p q) : 0 ≤ p := by
  obtain ⟨_, _, h, rfl, _⟩ := h
  simpa using h.left

lemma dual (h : PairTest F p q) : PairTest F.dual q p := by
  obtain ⟨_, _, h, rfl, rfl⟩ := h
  exact h.dual.pairTest

lemma right (h : PairTest F p q) : 0 ≤ q := h.dual.left

lemma mono (h : PairTest F p q) (hle : F ≤ G) : PairTest G p q := by
  obtain ⟨_, _, h, rfl, rfl⟩ := h
  exact (h.mono hle).pairTest

lemma zero (F : Profile K) : PairTest F 0 0 := by
  exact iff.mpr ⟨rfl, rfl, Tests.zero_left le_rfl⟩

lemma smul (h : PairTest F p q) (s : ℝ≥0) : PairTest (s • F) (s • p) (s • q) := by
  obtain ⟨_, _, h, rfl, rfl⟩ := h
  simpa only [map_smul] using! (h.scale s).pairTest

lemma add_scale {s t : ℝ≥0} (h : PairTest F (s • p) (s • q))
    (g : PairTest G (t • p) (t • q)) :
    PairTest (F+G) ((s+t) • p) ((s+t) • q) := by
  obtain ⟨h1, h2, h3⟩ := iff.mp h
  obtain ⟨g1, g2, g3⟩ := iff.mp g
  refine iff.mpr ⟨?_, ?_, ?_⟩
  · rw [add_smul, Prod.fst_add, h1, g1, add_zero]
  · rw [add_smul, Prod.fst_add, h2, g2, add_zero]
  exact Tests.add_scale s.coe_nonneg t.coe_nonneg h3 g3

lemma reads (h : PairTest F p q) {α β : ℝ≥0} (hs : α + β < 1) :
    Reads F (α • p) (β • q) := ⟨_, _, _, _, h, hs, rfl, rfl⟩

end PairTest

namespace Reads

lemma left (h : Reads F p q) : 0 ≤ p := by
  obtain ⟨_, _, s, _, h, _, rfl, _⟩ := h
  have := smul_nonneg s.coe_nonneg h.left
  exact this

lemma dual (h : Reads F p q) : Reads F.dual q p := by
  obtain ⟨_, _, _, _, h, hs, rfl, rfl⟩ := h
  exact h.dual.reads (by rwa [add_comm])

lemma right (h : Reads F p q) : 0 ≤ q := h.dual.left

lemma mono (h : Reads F p q) (hle : F ≤ G) : Reads G p q := by
  obtain ⟨_, _, _, _, h, hs, rfl, rfl⟩ := h
  exact (h.mono hle).reads hs

lemma smul (h : Reads F p q) (s : ℝ≥0) : Reads (s • F) (s • p) (s • q) := by
  obtain ⟨_, _, a, b, h, hs, rfl, rfl⟩ := h
  rw [smul_comm s a, smul_comm s b]
  exact (h.smul s).reads hs

end Reads

end OAI.NumberTheory.Langlands.BlochKato.TP
