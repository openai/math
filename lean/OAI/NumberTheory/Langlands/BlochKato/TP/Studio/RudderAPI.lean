module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Panel
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Fabric.Steer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rates

/-!
# Palette layout and pricing input to transport

The hypotheses here must later be discharged by a palette implementation.
Wind-probe placement is separate.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open HB (cubeFee natScale invScale)
open scoped Studio.RowGrowth

/-- Probe prime assignment in the reserve band. -/
structure Reef {I : Batch} (π : I.Blocks) (q : RowSeq I Nat.Primes) : Prop where
  flat : Batch.Flat π.ν (uf.cls q)
  band : ∀ᶠ n in uf.f, ∀ i,
    Real.log (n : ℕ) ^ 100 ≤ Real.log (q n i).val ∧
    Real.log (q n i).val ≤ 2 * Real.log n ^ 100

/-- Charge bound at a probe prime. -/
def Spring {I : ℕ → Type} (d : HB I) (q : RowSeq I Nat.Primes) : Prop :=
  ∀ᶠ n : ℕ in uf.f, ∀ i, reps d n i ∈ Set.Icc 0 ((n : ℝ) ^ 13 / (q n i).val)

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

section

variable {I : ℕ → Type}

/-- Uniform cost coefficient steering one leaf, both plain slot and PP slot. -/
structure Guided (p : Panel K) (x y : ℕ) (E : HS I K) (k : HB I) : Prop where
  plain {R : Type} [Ring R] {F : Fabric R (HD I K)} {hot : Bool} (use : p.Use F) :
    F.Steer (p.bed I) (hRoad I K) hot x {seam x y E} 0 {y} k
  ending {R : Type} [Ring R] {F : Fabric R (HD I K)} {hot : Bool} (use : p.Use F) :
    F.Steer (p.bed I) (hRoad I K) hot x {seam x y E} (seam x y E) {y} k

lemma Guided.mono {p : Panel K} {x y : ℕ} {E : HS I K} {k k' : HB I}
    (h : Guided p x y E k) (hk : k ≤ k') : Guided p x y E k' where
  plain u := (h.plain u).mono hk
  ending u := (h.ending u).mono hk

end

variable (K) in
/-- Palette creation, layout, pricing and coverage. -/
class PaletteAPI : Prop where
  sample (I : Batch) (P : Packets K) : ∃ E : HS I K, Sample P E
  noiseStrong (I : Batch) (P : Packets K) : ∃ E : HS I K, NoiseStrong P E
  slim {I : Batch} (P : Packets K) {M : HB I} : M ≪ₙ 1 → ∃ E, Slim P E M
  trial (I : Batch) (P : Packets K) {e : Seam K} :
    Postcard e → Trial P (HS.const I e)
  sample_triangle {I : Batch} {P : Packets K} {e : Seam K} {E : HS I K} :
    Postcard e → Sample P E → ∃ B c, Broad P B c ∧ HTriad (HS.const I e) E B
  noise_triangle {I : Batch} {P : Packets K} {e : Seam K} {E : HS I K} :
    Postcard e → NoiseStrong P E → ∃ Z, Noise Z ∧ HTriad (HS.const I e) E Z

  steer {I : ℕ → Type} {p : Panel K} {E : HS I K} {c : HT I} {r : ℝ} {h : HB I} {x y : ℕ} :
    E.Tinted p.P c r h → x ≠ y → ∃ k, k ≪ₙ h + c.back ∧ Guided p x y E k

  spray {I : ℕ → Type} {E : HS I K} {c : HT I} {r : ℝ} {h a b : HB I} {x y : ℕ}
      (S : Finset (Place ℚ)) :
    E.Dab c r h → x ≠ y → 0 ≤ b → h + c.back * b ≪ₚ a →
      HEligible (seam x y E) (mark y (HP.stamp S b)) (mark x (HP.stamp S a))

  regen {I : Batch} {π : I.Blocks} {P : Packets K} {E : HS I K} {c : HT I}
      {q : RowSeq I Nat.Primes} {j : ℕ} :
    Broad P E c → Reef π q → 0 < j →
      ∃ C, Pencil π P C ∧ Notch C c q (fun _ _ => j) ∧
        ∀ {x y}, x ≠ y → ∀ {d}, Spring d q →
          ∀ {p : Panel K} {R : Type} [Ring R] {F : Fabric R (HD I K)}, p.Use F →
            F.Guard {seam x y E, mark x (HP.tagPrime q d)} (seam x y C)

variable [PaletteAPI K]

section

variable {I : ℕ → Type} {p : Panel K} {E : HS I K} {x y : ℕ}

lemma HS.Familiar.guided (he : E.Familiar p.P) (hxy : x ≠ y) :
    ∃ k, k ≪ₙ 1 ∧ Guided p x y E k := by
  obtain ⟨_,_,_,ht,hc,hy⟩ := he
  obtain ⟨k,hk,h⟩ := PaletteAPI.steer (p := p) ht hxy
  exact ⟨k, hk.trans ((ht.dab.share_left hc hy).add_left hc), h⟩

lemma HS.Dab.spray {c : HT I} {r : ℝ} {h a b : HB I}
    (he : E.Dab c r h) (S : Finset (Place ℚ)) (hxy : x ≠ y)
    (hb : 0 ≤ b) (ha : h + c.back * b ≪ₚ a)
    {R : Type} [Ring R] {F : Fabric R (HD I K)} (use : p.Use F) :
    F.Guard {seam x y E, mark y (HP.stamp S b)} (mark x (HP.stamp S a)) :=
  use.guard (.seam_mark hxy he.nonneg (HP.stamp_nonneg _ hb) he.short)
    (PaletteAPI.spray _ he hxy hb ha)

end

variable {I : Batch} {π : I.Blocks} {p : Panel K} {E : HS I K} {x y : ℕ}

lemma Broad.guided {c : HT I} (he : Broad p.P E c) (hxy : x ≠ y) :
    ∃ k, k ≪ₙ 1 ∧ Guided p x y E k := by
  obtain ⟨_,ht,hh,hc,_⟩ := he
  have hb : c.back ≤ 1 := by row_growth [hc]
  obtain ⟨k,hk,h⟩ := PaletteAPI.steer (p := p) ht hxy
  exact ⟨k, hk.trans (hh.add_left (.of_le hb zero_le_one)), h⟩

lemma Pencil.guided (he : Pencil π p.P E) (hxy : x ≠ y) :
    Guided p x y E (cubeFee ^ 2 * natScale) := by
  obtain ⟨_,_,hs,hh,hf,_⟩ := he
  obtain ⟨k,hk,h⟩ := PaletteAPI.steer (p := p) hs.toTinted hxy
  apply h.mono
  obtain ⟨_, hb⟩ := hk.nat_bound
  row_growth [hs.dab.thick, hh, hf, hb]

lemma Sample.guided (he : Sample p.P E) (hxy : x ≠ y) :
    ∃ k, k ≪ₙ sampleHeight ∧ Guided p x y E k := by
  obtain ⟨k,hk,h⟩ := PaletteAPI.steer (p := p) he.stout.toTinted hxy
  have hb : (sampleTime : HT I).back ≤ sampleHeight := by row_growth []
  exact ⟨k, hk.trans ((Nano.refl he.stout.dab.thick).add_left
    (.of_le hb he.stout.dab.thick)), h⟩

lemma Postcard.trial {e : Seam K} (he : Postcard e) (I : Batch) (P : Packets K) :
    Trial P (HS.const I e) :=
  PaletteAPI.trial I P he

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
