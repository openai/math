module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Label
public import OAI.NumberTheory.Langlands.BlochKato.TP.Visit.Own.Margin
public import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.EntryDay
import OAI.NumberTheory.Langlands.BlochKato.TP.Gait.Time

/-!
# Prices reached by a high-stage trial

We attach the geometry of Day to our slim trial. Its test scales
are tall on both sides. Thus we can reach the infinity valley
and every fixed finite shave price. Conversely the trial's pushing
lemmas work at the depth of Day.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP

namespace Visit.Own

open Filter Studio Scale Gait

variable {tick : Unit} [Epoch tick]
variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  {d : Desk K} {k : ℕ → ℕ}

structure Tall (k : ℕ → ℕ) : Prop where
  swift : swift k
  deep : isDeep k

lemma grand.tall (g : grand k) (ok : swift k) : Tall k := by
  refine ⟨ok, ?_⟩
  unfold isDeep reachN days
  unfold grand at g
  growth [g, huge_N]

lemma trial_tall (P : Packets K) (I : Batch) {m : ℝ} (hm : 0 ≤ m) :
    ∃ (l : ℕ → Label K) (k : ℕ → ℕ), Drive l k ∧ Tall k ∧ Tall (following l k) ∧
      Slim P (path I l) (HB.const I m) := by
  obtain ⟨l, k, dr, a, b, sl⟩ := trial P I hm
  exact ⟨l, k, dr, a.tall dr.swift, b.tall dr.following_swift, sl⟩

lemma reach_size (I : Batch) : HB.natScale ^ 8 ≤ reach I := by
  apply ((HB.draw_natScale.pow 8).le (reach_draw I)).mpr
  have b : ∀ᶠ n : ℕ in uf.f, (n : ℝ)^8 ≤ reachN n := by growth unfold [reachN] [huge_N]
  exact b.mono fun _ h _ => h

namespace Tall

variable (r : Tall k)
include r

lemma days_ge (t : ℝ) : ∀ᶠ n in uf.f, t ≤ days (k n) := by
  filter_upwards [reachN_ge t, r.deep] with _ a b using a.trans b

lemma high (m : ℕ) : ∀ᶠ n in uf.f, m ≤ k n := by
  have mono : StrictMono days := fun _ _ h =>
    pow_lt_pow_left₀
      (Nat.cast_lt.mpr (pow_lt_pow_right₀ (by decide : (1 : ℕ) < 2) h))
      (Nat.cast_nonneg _) (by decide)
  exact (r.days_ge (days m)).mono fun _ => mono.le_iff_le.mp

variable (I : Batch) (h : d.Valid)

include h

lemma flush (x : ℕ) (t : ℝ) : HP.const I (d.flush x t) ≤ d.stripe I k :=
  h.flush_le_stripe I x r.swift (r.days_ge t)

lemma bill (x : ℕ) (t : ℝ) : d.bill I x k ≤ price d I x t :=
  d.leaf_anti x (r.flush I h x t)

variable (g : Place.infinite default ∈ d.S)
include g

lemma valley (x : ℕ) (t : ℝ) : d.bill I x k ≤ d.Valley x (HB.const I t) :=
  h.bill_le_valley g x r.swift r.deep (le_reach I t)

lemma hill (x : ℕ) : d.bill I x k ≤ d.Hill I x :=
  (r.valley I h g x 0).trans (d.valley_le_hill x (by simp))

end Tall

variable (d) (I : Batch)

lemma valley_le (x : ℕ) {t : ℝ} (ht : 0 ≤ t) (u : ℝ) :
    d.Valley x (HB.const I t) ≤ price d I x u := by
  rw [price_eq]
  exact (d.valley_le_hill x (HB.nonneg_const ht)).trans
    (finitePrice_anti d x (le_reach I u))

lemma valley_rect (x : ℕ) (v : HB I) : (d.Valley x v).2 = 0 := by
  have a : (d.base I).2 = 0 := rfl
  simp [Desk.Valley, Desk.Hill, a]

end Visit.Own
end OAI.NumberTheory.Langlands.BlochKato.TP
