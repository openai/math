module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rudder.Stations
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Rates
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.LongBlocks

/-!
# Wheel itinerary in a batch

Assign spoke probes and certify periods.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

open Filter Scale
open scoped Studio.Slices

open Real (log exp)
open scoped Studio.RowGrowth

namespace Rudder

variable {I : Batch} {π : I.Blocks} {S : Finset (Place ℚ)}

structure Gap (π : I.Blocks) (d : HT I) : Prop where
  lower : HB.logScale ≤ d.felt
  upper : d.felt ≤ HB.logScale ^ 301
  flat : Batch.Flat π.ν (rows d)

def Itinerary (π : I.Blocks) (S : Finset (Place ℚ)) (d : HT I) (k : HB I)
    (q : RowSeq I Nat.Primes) (g : HB I) : Prop :=
  ∀ᶠ n in uf.f, ∀ i, Stations S (fiber (π.pick n) i)
    (reps d n i) (reps k n i) (q n) (reps g n)

variable {d : HT I} {k g : HB I} {q : RowSeq I Nat.Primes}

lemma choose_ae {A : ℕ → Type} [∀ n, Nonempty (A n)] {p : ∀ n, A n → Prop}
    (h : ∀ᶠ n in uf.f, ∃ x, p n x) : ∃ f : ∀ n, A n, ∀ᶠ n in uf.f, p n (f n) := by
  classical
  exact ⟨fun n => if u : ∃ x, p n x then u.choose else Classical.ofNonempty,
    h.mono fun n hn => by dsimp only; rw [dite_eq_left hn]; exact hn.choose_spec⟩

lemma Gap.plan (hd : Gap π d) (S : Finset (Place ℚ)) (hl : LongBlocks π)
    (hk : Batch.Flat π.ν (rows k)) (hn : 0 ≤ k) :
    ∃ q g, Itinerary π S d k q g := by
  obtain ⟨D,hD⟩ := wheel_nonempty S
  have bounds : HB.const I D ≤ d.felt ∧ d.felt + HB.const I 0.5 ≤ HB.logScale ^ 400 :=
    ⟨by row_growth [hd.lower], by row_growth [hd.lower, hd.upper]⟩
  have ae : ∀ᶠ n in uf.f, ∃ q g, ∀ i, Stations S (fiber (π.pick n) i)
      (reps d n i) (reps k n i) q g := by
    obtain ⟨lo,hi⟩ := bounds
    have hf := hd.flat
    ultra at lo
    ultra at hi
    ultra at hf
    ultra at hk
    ultra at hn
    filter_upwards [lo,hi,hf,hk,hn,hl] with n lo hi hf hk hn hl
    apply layout _ _ (π.idem n) _ _
      (fun i => hf _ _ (by simp [π.idem])) (fun i => hk _ _ (by simp [π.idem]))
      hn (fun i => hD _ (lo i))
    intro i
    have hh := (wheel_card S _).trans ((Real.exp_le_exp.mpr (hi i)).trans (hl i))
    rw [Fintype.card_subtype] at hh
    exact_mod_cast hh
  obtain ⟨q,hq⟩ := choose_ae ae
  obtain ⟨g,hg⟩ := choose_ae hq
  have fit : RowQP g := by
    apply k.qp.of_abs_le
    filter_upwards [hg] with n h i
    obtain ⟨lo,hi⟩ := (h i).range (i := i) (by simp)
    rwa [abs_of_nonneg lo]
  refine ⟨q,HB.mk g fit, ?_⟩
  have eq := (draw _).iff.mp (HB.draw_mk g fit)
  filter_upwards [eq,hg] with n h hn i
  rw [funext h]
  exact hn i

lemma Itinerary.ok (h : Itinerary π S d k q g) :
    ∀ᶠ n in uf.f, ∀ i, q n i ∈ wheel S (reps d n i) :=
  h.mono fun _ hn i => (hn i).ok i (by simp)

lemma Itinerary.tick (h : Itinerary π S d k q g) : Tick S q where
  outside := h.ok.mono fun _ hn i => (mem_wheel.mp (hn i)).1
  qp := by
    apply (d.fit.exponential.mul (RowQP.const (exp 0.5))).of_abs_le
    filter_upwards [h.ok] with n hn i
    rw [abs_of_nonneg (by positivity), ← Real.exp_add]
    exact wheel_bound (hn i)

lemma Itinerary.nonneg (h : Itinerary π S d k q g) : 0 ≤ g := by
  ultra
  exact h.mono fun _ hn i => ((hn i).range (by simp)).1

variable {K : Type} [Group K] [TopologicalSpace K]

lemma Itinerary.follows {e f : HT I} {r : ℝ} {a : HB I} {E F : HS I K}
    (h : Itinerary π S (e-f) k q g)
    (he : E.Dab e r a) (hr : r ≤ 0.25) (hf : Cue F f) :
    ∃ j, Follows E F q j := by
  have eq := (draw _).iff.mp ((draw e).sub (draw f))
  have ae : ∀ᶠ n in uf.f, ∃ j : I n → ℕ, ∀ i, Near (reps e n i - reps f n i) (q n i) (j i) := by
    filter_upwards [eq, h.ok] with n eq hn
    refine ⟨fun i => (mem_wheel.mp (hn i)).2.choose, fun i => ?_⟩
    rw [← eq i]
    exact (mem_wheel.mp (hn i)).2.choose_spec.2
  obtain ⟨j,hj⟩ := choose_ae ae
  let ε := fun n i => reps e n i - reps f n i - j n i * log (q n i).val
  have fit : TimeFit ε := by
    apply (RowQP.const (exp 0.5)).of_abs_le
    filter_upwards [hj] with n hn i
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hn i)
  refine ⟨j, f, hf, e - HT.mk ε fit, ?_, ?_⟩
  · ultra at he
    ultra
    filter_upwards [he, hj] with n he hj i z hz
    obtain ⟨lo,hi⟩ := (he i).span z hz
    have hu : |ε n i| ≤ 0.5 := hj i
    rw [abs_le] at hu ⊢
    constructor <;> linarith
  · ultra with n i
    unfold ε
    ring

lemma Gap.big (h : Gap π d) : 4 ≤ d.felt := by row_growth [h.lower]

lemma Gap.apart {e f : HT I} {E F : HS I K}
    (h : Gap π (e-f)) (he : Cue E e) (hf : Cue F f) : E.Apart F := by
  have hb := h.big
  ultra [hb, he, hf] with n hb he hf i
  intro z w hz hw
  exact le_trans (by linarith [(abs_le.mp (he i z hz)).1, (abs_le.mp (hf i w hw)).2, hb i])
    (le_abs_self _)

end Rudder

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
