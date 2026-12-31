module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Statement
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Alternation
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Principal
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme.Recurrence

/-!
# Proof of extreme detection

We apply recurrence limits to each pair of assignments, then add. Assuming
the peak weight (first prime) is at most minus the pit weight (second prime),
we compare

* the initial pairing of the first creator with the pit component of the
  second creator (nonzero by the row),
* a transported pairing of the first creator projected to minus the pit
  weight, with the whole second creator.

Each pair contributes equally in the limit: at equality of opposite
weights the orbit is effectively constant along multiples of our
stations, a faster-decaying pair tends to zero after the transient,
a growing one must start small. Consequently

1. the inequality cannot be strict if forms exist;
2. we have detection at equality.

Use the first point also in reverse to get the needed inequality. This
last step uses the relation between the contragredient lists.

This proves a version of Paper 5 `detec:main` under stronger hypotheses on
the return filter; it does not address the auxiliary quantitative bound.
-/

open Finset Filter Topology Module

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme

variable {n : ℕ} {Emb : Type} {d : Lists n Emb}
    {x y : Emb → Fin n → ℂˣ}
    (X : DetOrbit d x) (Y : DetOrbit d y)
    {p q : ℕ}

/-- Keep a spectral piece if of a specified weight. -/
def keep (q : ℕ) (w : Weight d.High) (a : d.High → ℂˣ) : X.V :=
  if weight q a = w then piece X a else 0

/-- Weight projection of the creator. -/
def part (q : ℕ) (w : Weight d.High) : X.V :=
  ∑ a ∈ pool d x, keep X q w a

lemma part_zero {w : Weight d.High} (h : peak d x q < w) : part X q w = 0 :=
  sum_eq_zero fun _ ha => ite_eq_right ((peak_ge ha).trans_lt h).ne

lemma row_bound : unitMass d ≤ ‖Y.row (part Y p (pit d y p))‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  obtain ⟨b, hb, h⟩ := pit_attained (d := d) (rt := y) (p := p)
  rw [part, map_sum, Complex.re_sum]
  refine le_trans ?_ (single_le_sum ?_ hb)
  · rw [keep, ite_eq_left h.symm, row_piece Y hb, Complex.ofReal_re]
    exact le_prob d y hb
  · intro a ha
    unfold keep
    split
    · rw [row_piece Y ha, Complex.ofReal_re]
      exact (unitMass_pos d).le.trans (le_prob d y ha)
    · simp

lemma move_neg_mul (k : d.High → ℤ) (j : ℕ) :
    X.move (-(j • k)) = X.move (-k) ^ j := by
  rw [← smul_neg]
  induction j with
  | zero => simp [X.move_zero]
  | succ j ih => rw [succ_nsmul, pow_succ, X.move_add, ih]

/-- Common transient bound, also our station multiplier. -/
def cutoff : ℕ := finrank ℂ X.V + finrank ℂ Y.V + 1

lemma cutoff_pos : 0 < cutoff X Y := Nat.succ_pos _

section Limit

variable {I : Type} (V : UFrame I) (s : I → Station d.High)
  (B : I → Form X Y)

structure Tested : Prop where
  row : ∀ᶠ i in V.f, ∀ v, B i X.z v = Y.row v
  bound (u v) : ∃ C, ∀ j : ℕ, ∀ᶠ i in V.f, ‖adv X Y ((s i).mul j) (B i) u v‖ ≤ C

variable {X Y V s B} (hB : Tested X Y V s B)
  (hs : Returns p q V.f s) (h : peak d x q ≤ -pit d y p)

include hB

lemma piece_recurs (a b) :
    RecursAlong V.ultra (cutoff X Y) (fun i => rate a b (s i))
      (fun i j => adv X Y ((s i).mul j) (B i) (piece X a) (piece Y b)) where
  bound := hB.bound ..
  recur i := by
    simp_rw [adv_apply]
    simp only [Station.mul, move_neg_mul]
    exact recurs_bilin _ _ _ (Nat.le_succ _)
      (mem_joint.mp (piece_joint X a) _) (mem_joint.mp (piece_joint Y b) _)

include hs h

lemma compare_pair {a b} (ha : a ∈ pool d x) (hb : b ∈ pool d y) :
    Tendsto (fun i =>
      adv X Y ((s i).mul (cutoff X Y)) (B i) (keep X q (-pit d y p) a) (piece Y b) -
        B i (piece X a) (keep Y p (pit d y p) b)) V.f (𝓝 0) := by
  have r := piece_recurs hB a b
  rcases ((peak_ge ha).trans h).eq_or_lt with ea | ea <;>
    rcases (pit_le (p := p) hb).eq_or_lt with eb | eb
  · rw [keep, keep, ite_eq_left ea, ite_eq_left eb.symm]
    simpa only [Station.mul_zero, adv_zero] using
      r.of_one (hs.one (by rw [ea, ← eb, neg_add_cancel]))
  · rw [keep, keep, ite_eq_left ea, ite_eq_right eb.ne']
    simpa only [map_zero, sub_zero] using
      r.of_small (hs.small (by rw [ea, add_comm, ← sub_eq_add_neg]; exact sub_pos.mpr eb))
  · rw [keep, keep, ite_eq_right ea.ne, ite_eq_left eb.symm]
    simpa [adv_zero] using
      (r.of_large (hs.large (by rw [← eb]; exact (lt_neg_iff_add_neg).mp ea))
        (fun _ => rate_ne_zero _ _ _)).neg
  · rw [keep, keep, ite_eq_right ea.ne, ite_eq_right eb.ne']
    simp

lemma force_tested :
    ∀ᶠ i in V.f, unitMass d / 2 <
      ‖adv X Y ((s i).mul (cutoff X Y)) (B i) (part X q (-pit d y p)) Y.z‖ := by
  have H : Tendsto (fun i =>
      adv X Y ((s i).mul (cutoff X Y)) (B i) (part X q (-pit d y p)) Y.z -
      B i X.z (part Y p (pit d y p))) V.f (𝓝 0) := by
    rw [← piece_sum Y, ← piece_sum X]
    simp only [part, map_sum, LinearMap.sum_apply]
    have := tendsto_finsetSum _ fun _ hb =>
      tendsto_finsetSum _ fun _ ha => compare_pair hB hs h ha hb
    simpa only [sum_sub_distrib, sum_const_zero] using this
  have e := H.norm.eventually (gt_mem_nhds (show ‖(0 : ℂ)‖ < unitMass d / 2 by
    simpa using half_pos (unitMass_pos d)))
  filter_upwards [hB.row, e] with i row ei
  rw [row, norm_sub_rev] at ei
  have := (norm_sub_norm_le _ _).trans_lt ei
  linarith [row_bound (p := p) Y]

lemma force_peak :
    ∀ᶠ i in V.f, peak d x q = -pit d y p ∧
      unitMass d / 2 < ‖adv X Y ((s i).mul (cutoff X Y)) (B i)
        (part X q (peak d x q)) Y.z‖ := by
  filter_upwards [force_tested hB hs h] with i hi
  rcases h.eq_or_lt with e | h'
  · exact ⟨e, by rwa [e]⟩
  · simp [part_zero X h'] at hi
    exfalso
    linarith [unitMass_pos d]

end Limit

section Finite

variable [Nonempty d.High] (P : Principal d.High p q)

/-- Choose finite test sets: use multiples of station divided by the
transient, up to an index tending to infinity; drop invalid stations. -/
lemma sheets (C : Costs X Y) {ε : ℝ} (hε : 0 < ε) (h : peak d x q ≤ -pit d y p) :
    ∀ᶠ k in P.u.f,
      ∃ T : Finset (Station d.High), (∀ s ∈ T, s.Valid p q ε) ∧
        ∀ B, Meets X Y C T B → peak d x q = -pit d y p ∧
          unitMass d / 2 < ‖adv X Y (P.station k) B (part X q (peak d x q)) Y.z‖ := by
  classical
  obtain ⟨f, hf⟩ := UFrame.CI.exists_tendsto P.u
  let s k := (P.station k).div (cutoff X Y)
  have hs : Returns p q P.u.f s := P.returns.div (cutoff_pos X Y)
  let T k := ((Finset.range (f k)).image (s k).mul).filter (fun t => t.Valid p q ε)
  have tests j : ∀ᶠ k in P.u.f, (s k).mul j ∈ T k := by
    filter_upwards [hs.eventually_valid_mul hε j, hf.eventually (eventually_gt_atTop j)]
      with k hk hj
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_range.mpr hj), hk⟩
  -- Simultaneous forcing by choosing the form arbitrarily on each sheet.
  suffices ∀ᶠ k in P.u.f, ∀ B, Meets X Y C (T k) B →
      peak d x q = -pit d y p ∧
      unitMass d / 2 < ‖adv X Y (P.station k) B (part X q (peak d x q)) Y.z‖ from
    this.mono fun k hk => ⟨T k, (fun _ ht => (mem_filter.mp ht).2), hk⟩
  refine P.u.eventually_forall.mpr fun B => ?_
  by_cases hb : ∀ᶠ k in P.u.f, Meets X Y C (T k) (B k)
  · have hB : Tested X Y P.u s B := {
      row := hb.mono fun _ hm => hm.row
      bound := fun u v => ⟨C u v, fun j =>
        (hb.and (tests j)).mono fun _ hm => hm.1.bound _ hm.2 u v⟩
    }
    filter_upwards [force_peak hB hs h, P.returns.div_mul (cutoff_pos X Y)] with k hk e
    intro
    rwa [← e]
  · exact (Ultrafilter.eventually_not.mpr hb).mono fun _ hn hm => (hn hm).elim

lemma peak_bound (hp : 1 < p) (hq : 1 < q) (h : Testable X Y p q) :
    -pit d y p ≤ peak d x q := by
  obtain ⟨C, ε, hε, ht⟩ := h
  by_contra! hl
  obtain ⟨P⟩ := principal_exists d.High hp hq
  obtain ⟨_, T, hT, hf⟩ := (sheets X Y P C hε hl.le).exists
  obtain ⟨B, hb⟩ := ht T hT
  exact hl.ne (hf B hb).1

lemma hit (hq : 1 < q) : Hit X q (part X q (peak d x q)) := by
  intro p hp y x' y' Y X' Y' hx hy ht C ε hε P
  have h : peak d x q ≤ -pit d y p := by
    rw [hx.symm.peak_eq, ← hy.peak_eq]
    exact peak_bound Y' X' hq hp ht
  filter_upwards [sheets X Y P C hε h] with k hk
  obtain ⟨T, hT, hf⟩ := hk
  exact ⟨T, hT, fun B hb => (hf B hb).2⟩

end Finite

public theorem detection : Detection :=
  fun X _ hq => ⟨_, hit X hq⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Extreme
