module

public import OAI.Analysis.Langlands.Age.Support
public import OAI.NumberTheory.Langlands.BlochKato.Surface.AxisMaps

/-!
# Ordinary thermal slots (P9)

An elementary thermal reading may sit on a **slot**: a short relative patch or
a piece of one ordinary axis. Remote sites on the omitted primes are treated
separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Surface

open Analysis.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- Relative support condition for slots. -/
def Short (f : Age G) : Prop :=
  ∃ a b, b - a < 1/10 ∧ f.InPitch (Set.Icc a b)

/-- Elementary ordinary thermal slot. -/
inductive Slot (B : Surface G) : B.D → Prop
  | rel {f : Age G} (h : 0 ≤ f) (hw : Short f) : Slot B (B.rel f)
  | axis (i : Bool) {p} (hp : p ∈ B.good) {x : Mask (B.m p)} (h : 0 ≤ x) :
      Slot B (B.axis i (B.prime p x))

variable {B : Surface G}

lemma Slot.nonneg {d : B.D} (hd : B.Slot d) : 0 ≤ d := by
  cases hd with
  | rel h => exact B.rel_nonneg.mpr h
  | axis i _ h =>
    exact (B.axis_nonneg_iff i).mpr (by simpa using (B.prime _).monotone h)

lemma Slot.zero : B.Slot 0 := by
  simpa using (Slot.rel (B := B) le_rfl ⟨0,0,by norm_num, .zero⟩)

lemma Slot.smul {d : B.D} (hd : B.Slot d) {c : ℝ} (hc : 0 ≤ c) : B.Slot (c • d) := by
  cases hd with
  | rel h hw =>
    obtain ⟨a,b,hab,hf⟩ := hw
    rw [← map_smul]
    exact .rel (smul_nonneg hc h) ⟨a,b,hab,hf.smul c⟩
  | axis i hp h =>
    rw [← map_smul, ← map_smul]
    exact .axis i hp (smul_nonneg hc h)

lemma Slot.of_le {d e : B.D} (hd : B.Slot d) (hn : 0 ≤ e) (he : e ≤ d) : B.Slot e := by
  rw [B.nonneg_iff] at hn
  rw [B.le_iff] at he
  cases hd with
  | rel h hw =>
    have : e = B.rel (B.age e) := B.extDiv (by simp) fun i => by
      simpa using le_antisymm (show B.side i e ≤ 0 from by simpa using he.2 i) (hn.2 i)
    obtain ⟨a,b,hab,hf⟩ := hw
    rw [this]
    exact .rel hn.1 ⟨a,b,hab,hf.of_le hn.1 (by simpa using he.1)⟩
  | @axis i p hp x h =>
    have : e = B.axis i (B.prime p (B.depth p (B.side i e))) := by
      apply B.extDiv
      · simpa using le_antisymm (show B.age e ≤ 0 from by simpa using he.1) hn.1
      intro j
      by_cases hj : j = i
      · subst j
        rw [side_axis_self]
        apply B.axis_ext
        intro q
        by_cases hq : q = p
        · subst q; simp
        · rw [depth_prime_ne _ hq]
          exact le_antisymm (by simpa [hq] using (B.depth q).monotone (he.2 i))
            (B.axis_nonneg.mp (hn.2 i) q)
      · rw [side_axis_ne _ hj]
        exact le_antisymm (by simpa [hj] using he.2 j) (hn.2 j)
    rw [this]
    exact .axis i hp (B.axis_nonneg.mp (hn.2 i) p)

end OAI.NumberTheory.Langlands.BlochKato.Surface
