module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.RudderAPI
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Discharge

/-!
# Splicing periods at a notch

A short plateau covers the center of a period; a long plateau covers
the rest. Assuming geometric era and off-resonance rules, only the
short plateau has to be paid.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

variable {I : Batch}

namespace Rudder

def Period (q : RowSeq I Nat.Primes) (ℓ : HT I) : Prop :=
  Draw ℓ (fun n i => Real.log (q n i).val)

section

variable {K : Type} [Group K] [TopologicalSpace K]

def Roof (E : HS I K) (t ℓ : HT I) (a : HB I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i z, z.1.toAdd ∈ Set.Icc (reps t n i) (reps t n i + reps ℓ n i) →
    reps a n i ≤ reps E n i z

def Miss (E D : HS I K) (ℓ : HT I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i z z', reps E n i z ≠ 0 → reps D n i z' ≠ 0 →
    ∀ k : ℤ, z'.1.toAdd - z.1.toAdd ≠ k * reps ℓ n i

def Plank (D : HS I K) (l r : HT I) (a : HB I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i z,
    (z.1.toAdd ∈ Set.Icc (reps l n i) (reps r n i) → reps a n i ≤ reps D n i z) ∧
    (reps D n i z ≠ 0 → z.1.toAdd ∈ Set.Icc (reps l n i - 0.01) (reps r n i + 0.01))

end
end Rudder

namespace Slices
open Rudder

variable {K : Type} [Group K] [TopologicalSpace K]

variable {E D : HS I K} {l r t ℓ : HT I} {a : HB I}

@[scoped ultra_rule] lemma reel_roof {e f g p}
    (he : Draw E e) (hf : Draw t f) (hg : Draw ℓ g) (hp : Draw a p) :
    Roof (reel he) (reel hf) (reel hg) (reel hp) ↔
      ∀ᶠ n in uf.f, ∀ i z, z.1.toAdd ∈ Set.Icc (f n i) (f n i + g n i) →
        p n i ≤ e n i z := by
  change Roof E t ℓ a ↔ _
  unfold Roof
  apply eventually_congr
  filter_upwards [he.eventually, hf.eventually, hg.eventually, hp.eventually] with _ he hf hg hp
  exact forall_congr' fun i => by rw [he i, hf i, hg i, hp i]

@[scoped ultra_rule] lemma reel_miss {e f g}
    (he : Draw E e) (hf : Draw D f) (hg : Draw ℓ g) :
    Miss (reel he) (reel hf) (reel hg) ↔
      ∀ᶠ n in uf.f, ∀ i z z', e n i z ≠ 0 → f n i z' ≠ 0 →
        ∀ k : ℤ, z'.1.toAdd - z.1.toAdd ≠ k * g n i := by
  change Miss E D ℓ ↔ _
  unfold Miss
  apply eventually_congr
  filter_upwards [he.eventually, hf.eventually, hg.eventually] with _ he hf hg
  exact forall_congr' fun i => by rw [he i, hf i, hg i]

@[scoped ultra_rule] lemma reel_plank {e f g p}
    (he : Draw D e) (hf : Draw l f) (hg : Draw r g) (hp : Draw a p) :
    Plank (reel he) (reel hf) (reel hg) (reel hp) ↔
      ∀ᶠ n in uf.f, ∀ i z,
        (z.1.toAdd ∈ Set.Icc (f n i) (g n i) → p n i ≤ e n i z) ∧
        (e n i z ≠ 0 → z.1.toAdd ∈ Set.Icc (f n i - 0.01) (g n i + 0.01)) := by
  change Plank D l r a ↔ _
  unfold Plank
  apply eventually_congr
  filter_upwards [he.eventually, hf.eventually, hg.eventually, hp.eventually] with _ he hf hg hp
  exact forall_congr' fun i => by rw [he i, hf i, hg i, hp i]

end Slices

namespace Rudder

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

variable (K I) in
structure Arc : Prop where
  bleed {x y : ℕ} {E : HS I K} {c ℓ : HT I} {h d b : HB I}
      {q : RowSeq I Nat.Primes} :
    x ≠ y → E.Dab c 0.13 h → Period q ℓ → 4 ≤ ℓ.felt → 0 ≤ d →
    1000 * c.front * (h * ℓ.felt + d) ≤ b →
    HEligible (seam x y E) (mark x (HP.tagPrime q d)) (mark y (HP.tagPrime q b))
  step {l r : HT I} {a : HB I} :
    l ≤ r → 0 ≤ a → ∃ D : HS I K, 0 ≤ D ∧ D.Short ∧ Plank D l r a
  cover {x y : ℕ} {G : HS I K} {q : RowSeq I Nat.Primes} {t ℓ : HT I} {a d b : HB I}
      {R : Type} [Ring R] {F : Fabric R (HD I K)} :
    x ≠ y → Period q ℓ → 4 ≤ ℓ.felt → Roof G t ℓ a →
    0 ≤ G → G.Short → 0 ≤ d → 0 ≤ b → 1000*d ≤ a → 1000*b*t.back ≤ a →
    F.HWeft → F.Guard {mark x (HP.tagPrime q d), mark y (HP.tagPrime q b)} (seam x y G)
  bypass {x y : ℕ} {E D : HS I K} {q : RowSeq I Nat.Primes} {ℓ : HT I} {d : HB I} :
    x ≠ y → Period q ℓ → Miss E D ℓ → 0 ≤ E → 0 ≤ D → E.Short → D.Short →
    E.Apart D → 0 ≤ d →
    ∃ p : HP I K, HEligible (seam x y E) (seam x y D) (mark x p) ∧ HP.tagPrime q d ⊓ p = 0

private lemma between {ℓ m c x y : ℝ} {j : ℕ}
    (hj : 0 < j) (hl : 4 ≤ ℓ) (hm : m = c + j*ℓ)
    (hx : x ∈ Set.Icc (c-0.13) (c+0.13))
    (hy : y ∈ Set.Icc (m+0.15-0.01) (m-0.15+ℓ+0.01)) :
    1 ≤ |x-y| ∧ ∀ k : ℤ, y-x ≠ k*ℓ := by
  have lo : j*ℓ < y-x := by linarith [hx.2,hy.1]
  have hi : y-x < (j+1:ℝ)*ℓ := by linarith [hx.1,hy.2]
  have lp : 0 < ℓ := by linarith
  constructor
  · have big : ℓ ≤ j*ℓ := le_mul_of_one_le_left lp.le (by exact_mod_cast hj)
    linarith [neg_le_abs (x-y)]
  · intro k he
    rw [he, mul_lt_mul_iff_left₀ lp] at lo hi
    have l : (j : ℤ) < k := by exact_mod_cast lo
    have u : k < j+1 := by exact_mod_cast hi
    omega

variable {x y : ℕ} {q : RowSeq I Nat.Primes} {j : ℕ}
variable {E C : HS I K} {ℓ m c : HT I} {h d a b : HB I}

omit [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K] in
private lemma clearance {D : HS I K}
    (hj : 0 < j) (hl : 4 ≤ ℓ.felt) (hm : m.felt = c.felt + j*ℓ.felt)
    (he : E.Dab c 0.13 h)
    (hd : Plank D (m + HT.const I 0.15) (m - HT.const I 0.15 + ℓ) a) :
    E.Apart D ∧ Miss E D ℓ := by
  constructor
  · ultra [hl,hm,he,hd] with n hl hm he hd i
    intro z z' hz hz'
    exact (between hj (hl i) (hm i) ((he i).span z hz) ((hd i z').2 hz')).1
  · ultra [hl,hm,he,hd] with n hl hm he hd i
    intro z z' hz hz'
    exact (between hj (hl i) (hm i) ((he i).span z hz) ((hd i z').2 hz')).2

omit [GalCompact K] [Stabilizers K] [MeasurableSpace K] [BorelSpace K]
    [SecondCountableTopology K] [HasContact K] in
private lemma roof {D : HS I K}
    (hf : C.Filled m 0.16 a) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hp : Plank D (m + HT.const I 0.15) (m - HT.const I 0.15 + ℓ) a) :
    Roof (C + D) (m - HT.const I 0.15) ℓ a := by
  ultra [hf,hc,hd,hp] with n hf hc hd hp i z hz
  rcases le_total z.1.toAdd (reps m n i + 0.15) with h | h
  · exact le_add_of_le_of_nonneg (hf i z (abs_le.mpr
      ⟨by linarith [hz.1], by linarith⟩)) (hd i z)
  · exact ((hp i z).1 ⟨h,hz.2⟩).trans (le_add_of_nonneg_left (hc i z))

lemma Arc.notch (w : Arc I K)
    {p : Panel K} {R : Type} [Ring R] {F : Fabric R (HD I K)} (use : p.Use F)
    (hxy : x ≠ y) (hq : Period q ℓ)
    (hj : 0 < j) (hl : 4 ≤ ℓ.felt) (hm : m.felt = c.felt + j*ℓ.felt)
    (he : E.Dab c 0.13 h)
    (hf : C.Filled m 0.16 a) (hc : 0 ≤ C) (hs : C.Short)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (h1 : 1000 * c.front * (h * ℓ.felt + d) ≤ b)
    (h2 : 1000*d ≤ a) (h3 : 1000*b*(m - HT.const I 0.15).back ≤ a) :
    F.Guard {seam x y E, mark x (HP.tagPrime q d)} (seam x y C) := by
  have le : m + HT.const I 0.15 ≤ m - HT.const I 0.15 + ℓ := by
    ultra [hl] with n hl i
    linarith [hl i]
  obtain ⟨D,hn,ht,hp⟩ := w.step le ha
  obtain ⟨sep,miss⟩ := clearance hj hl hm he hp
  obtain ⟨_,el,disj⟩ := w.bypass hxy hq miss he.nonneg hn he.short ht sep hd
  have off := use.guard (.apart hxy he.nonneg hn he.short ht sep) el
  have eg := use.guard (.seam_mark hxy he.nonneg (HP.tagPrime_nonneg _ hd) he.short)
    (w.bleed hxy he hq hl hd h1)
  have lock := w.cover hxy hq hl (roof hf hc hn hp) (add_nonneg hc hn) (hs.add ht)
    hd hb h2 h3 use.toHWeft
  rw [map_add] at lock
  exact splice (seam_nonneg hc) (seam_nonneg hn) eg lock off (use.loom.covered _ disj)

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
