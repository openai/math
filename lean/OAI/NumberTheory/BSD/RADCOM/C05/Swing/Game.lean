module

public import OAI.NumberTheory.BSD.RADCOM.C05.Swing.Orchard
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Threshold optimization game with irreversible extensions

Starting with a stage and a threshold interval, find a chain of near optimizers
that cannot be significantly beaten even on **any extension**. We also capture
the release inequality (the chain's objective on cuts by a term has controlled
rise as more of the chain is released).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Orchard

open Set MeasureTheory
variable {B : Energy.Blocks} {v : Energy.Dims B} (O : Orchard v)

structure Game where
  start : O.Stage
  low : ℝ
  high : ℝ
  f : O.Stage → ℝ → O.Term → ℝ
  m : O.Stage → O.Term → ℝ

namespace Game

variable {O} (G : O.Game)

structure Rules : Prop extends O.Setup where
  lt : G.low < G.high
  mono (i) : Monotone (G.m i)
  range (i U) : G.m i U ∈ Icc 0 2
  stable {i j U} : G.start ≤ i → i ≤ j → O.Fresh i U → ∀ t, G.f j t U = G.f i t U
  affine (i t u U) : G.f i t U - G.f i u U = (u - t) * G.m i U
  supnd (i t U V) : G.f i t U + G.f i t V ≤ G.f i t (U ⊓ V) + G.f i t (U ⊔ V)
  bottom {i U} : G.start ≤ i → O.Fresh i U → G.f i G.high U ≤ G.f i G.high ⊥
  top {i U} : G.start ≤ i → O.Fresh i U → G.f i G.low U ≤ G.f i G.low ⊤

structure Near (i : O.Stage) (t : ℝ) (U : O.Term) (δ : ℝ) : Prop where
  fresh : O.Fresh i U
  good {j V} : i ≤ j → O.Fresh j V → G.f j t V ≤ G.f j t U + δ

structure Chain (i : O.Stage) (p : ℝ → O.Term) (δ : ℝ) : Prop where
  above : G.start ≤ i
  anti : AntitoneOn p (Icc G.low G.high)
  low : p G.low = ⊤
  high : p G.high = ⊥
  near (t) : t ∈ Icc G.low G.high → G.Near i t (p t) δ

namespace Rules

variable {G} (h : G.Rules)
include h

lemma extend {i j t U δ} (hij : i ≤ j) (hu : G.Near i t U δ) :
    G.Near j t U δ :=
  ⟨h.fresh_mono hij hu.fresh, fun le => hu.good (hij.trans le)⟩

lemma greedy {i} (hi : G.start ≤ i) {t δ} (ht : t ≤ G.high) (hd : 0 < δ) :
    ∃ j V, i ≤ j ∧ G.Near j t V δ ∧ (t = G.high → V = ⊥) := by
  rcases ht.lt_or_eq with lt | rfl
  case inr =>
    exact ⟨i, ⊥, le_rfl, ⟨h.fresh_bot _, fun hj hv =>
      (h.bottom (hi.trans hj) hv).trans (le_add_of_nonneg_right hd.le)⟩, fun _ => rfl⟩
  let E := {x | ∃ j V, i ≤ j ∧ O.Fresh j V ∧ x = G.f j t V}
  have ne : E.Nonempty := ⟨_, i, ⊥, le_rfl, h.fresh_bot i, rfl⟩
  have bd : BddAbove E := by
    refine ⟨G.f i G.high ⊥ + (G.high - t) * 2, ?_⟩
    rintro _ ⟨j, V, hj, hv, rfl⟩
    linarith only [h.bottom (hi.trans hj) hv, h.stable hi hj (h.fresh_bot i) G.high,
      h.affine j t G.high V,
      mul_le_mul_of_nonneg_left (h.range j V).2 (sub_nonneg.mpr ht)]
  obtain ⟨_, ⟨j, V, hj, hv, rfl⟩, lb⟩ :=
    exists_lt_of_lt_csSup ne (show sSup E - δ < sSup E by linarith)
  refine ⟨j, V, hj, ⟨hv, ?_⟩, fun he => (lt.ne he).elim⟩
  intro k W hk hw
  rw [h.stable (hi.trans hj) hk hv]
  exact (le_csSup bd ⟨k, W, hj.trans hk, hw, rfl⟩).trans (by linarith)

lemma move {i t U δ s ε} (hu : G.Near i t U δ) (ht : t ≤ s) (he : δ + (s-t)*2 ≤ ε) :
    G.Near i s U ε := by
  refine ⟨hu.fresh, ?_⟩
  intro j V hj hv
  linarith only [he, hu.good hj hv, h.affine j t s V, h.affine j t s U,
    mul_le_mul_of_nonneg_left (h.range j U).2 (sub_nonneg.mpr ht),
    mul_nonneg (sub_nonneg.mpr ht) (h.range j V).1]

lemma trim {i t s U V δ ε} (hu : G.Near i t U δ) (hv : G.Near i s V ε) (ht : t ≤ s) :
    G.Near i s (U ⊓ V) (δ+ε) := by
  refine ⟨h.fresh_inf hu.fresh hv.fresh, ?_⟩
  intro j W hj hw
  have le : G.m j U ≤ G.m j (U ⊔ V) := h.mono j le_sup_left
  linarith only [hv.good hj hw,
    hu.good hj (h.fresh_mono hj (h.fresh_sup hu.fresh hv.fresh)),
    h.affine j t s U, h.affine j t s (U ⊔ V), h.supnd j s U V,
    mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht)]

lemma build (ε : ℝ) (n : ℕ) {a b : ℝ} (hab : a < b)
    (hb : b ≤ G.high) (size : b-a ≤ 2^n*(ε/4))
    {i} (hi : G.start ≤ i) {U δ} (hd : δ < ε/2) (hu : G.Near i a U δ) :
    ∃ j, ∃ p : ℝ → O.Term, ∃ δ', i ≤ j ∧ p a = U ∧ AntitoneOn p (Icc a b) ∧
      (∀ t ∈ Icc a b, G.Near j t (p t) ε) ∧
      δ' < ε/2 ∧ G.Near j b (p b) δ' ∧ (b = G.high → p b = ⊥) := by
  induction n generalizing a b i U δ with
  | zero =>
    rw [pow_zero] at size
    obtain ⟨η, hη, lt⟩ := exists_between (sub_pos.mpr hd)
    obtain ⟨j, V, hj, hv, endpt⟩ := h.greedy hi hb hη
    let p := fun t => if t < b then U else U ⊓ V
    have pb : p b = U ⊓ V := ite_eq_right (lt_irrefl b)
    have nb : G.Near j b (p b) (δ + η) :=
      pb.symm ▸ h.trim (h.extend hj hu) hv hab.le
    refine ⟨j, p, δ+η, hj, ite_eq_left hab, ?_, ?_, by linarith, nb, ?_⟩
    · intro t _ u _ le
      dsimp only [p]
      split
      · rw [ite_eq_left (le.trans_lt ‹u < b›)]
      · split
        · exact inf_le_left
        · exact le_rfl
    · intro t ht
      rcases ht.2.lt_or_eq with htb | rfl
      · rw [show p t = U from ite_eq_left htb]
        exact h.move (h.extend hj hu) ht.1 (by linarith)
      · exact h.move nb le_rfl (by linarith)
    · intro e
      rw [pb, endpt e, inf_bot_eq]
  | succ n ih =>
    rw [pow_succ] at size
    let m := (a+b)/2
    have hm : a < m := by dsimp [m]; linarith
    have hmb : m < b := by dsimp [m]; linarith
    obtain ⟨j, p, d, hj, pa, anti, near, dlt, pm, _⟩ :=
      ih hm (hmb.le.trans hb) (by dsimp [m]; linarith) hi hd hu
    obtain ⟨k, q, d', hk, qm, anti', near', dlt', qb, ep⟩ :=
      ih hmb hb (by dsimp [m]; linarith) (hi.trans hj) dlt pm
    refine ⟨k, fun t => if t < m then p t else q t, d', hj.trans hk,
      by dsimp only; rw [ite_eq_left hm, pa], ?_, ?_, dlt', by dsimp only; rwa [ite_eq_right (not_lt.mpr hmb.le)],
      by dsimp only; rwa [ite_eq_right (not_lt.mpr hmb.le)]⟩
    · intro t ht u hu' le
      dsimp only
      split
      next hu =>
        rw [ite_eq_left (le.trans_lt hu)]
        exact anti ⟨ht.1, (le.trans_lt hu).le⟩ ⟨hu'.1, hu.le⟩ le
      next hu =>
        have um : u ∈ Icc m b := ⟨not_lt.mp hu, hu'.2⟩
        split
        next lt =>
          exact (anti' ⟨le_rfl, hmb.le⟩ um um.1).trans
            (qm.trans_le (anti ⟨ht.1, lt.le⟩ ⟨hm.le, le_rfl⟩ lt.le))
        next h => exact anti' ⟨not_lt.mp h, ht.2⟩ um le
    · intro t ht
      dsimp only
      split
      next lt => exact h.extend hk (near _ ⟨ht.1, lt.le⟩)
      next h => exact near' _ ⟨not_lt.mp h, ht.2⟩

lemma chain {δ : ℝ} (hd : 0 < δ) : ∃ i p, G.Chain i p δ := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((G.high-G.low)/(δ/4)) one_lt_two
  obtain ⟨i, p, _, hi, lo, anti, near, _, _, ep⟩ :=
    h.build δ n h.lt le_rfl ((div_le_iff₀ (by positivity)).mp hn.le)
      le_rfl (half_pos hd) ⟨h.fresh_top _, fun hj hv => by simpa using h.top hj hv⟩
  exact ⟨i, p, hi, anti, lo, ep rfl, near⟩

end Rules

private lemma quadrature {a b δ : ℝ} {f g F : ℝ → ℝ}
    (hf : AntitoneOn f (Icc a b)) (hg : AntitoneOn g (Icc a b))
    (h : ∀ {t u}, a ≤ t → t ≤ u → u ≤ b →
      F t - F u ≤ (u-t)*(f t - g u) + δ)
    (n : ℕ) {r t u} (ht : a ≤ t) (le : t ≤ u) (hu : u ≤ b)
    (step : u-t ≤ 2^n*r) :
    F t - F u ≤ (∫ v in t..u, f v - g v) +
      r * ((f t - f u) + (g t - g u)) + 2^n*δ := by
  have hi {t u} (ht : a ≤ t) (le : t ≤ u) (hu : u ≤ b) :
      IntervalIntegrable (fun v => f v - g v) volume t u := by
    have sub : uIcc t u ⊆ Icc a b := by
      rw [uIcc_of_le le]
      exact Icc_subset_Icc ht hu
    exact (hf.mono sub).intervalIntegrable.sub (hg.mono sub).intervalIntegrable
  induction n generalizing t u with
  | zero =>
    have tm : t ∈ Icc a b := ⟨ht, le.trans hu⟩
    have um : u ∈ Icc a b := ⟨ht.trans le, hu⟩
    have bnd := intervalIntegral.integral_mono_on le
      (intervalIntegrable_const (c := f u - g t)) (hi ht le hu) (by
        intro v hv
        have vm := Icc_subset_Icc ht hu hv
        exact sub_le_sub (hf vm um hv.2) (hg tm vm hv.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at bnd
    rw [pow_zero, one_mul] at step ⊢
    linarith only [h ht le hu, bnd,
      mul_le_mul_of_nonneg_right step (add_nonneg
        (sub_nonneg.mpr (hf tm um le)) (sub_nonneg.mpr (hg tm um le)))]
  | succ n ih =>
    rw [pow_succ] at step ⊢
    let m := (t+u)/2
    have l : t ≤ m := by dsimp [m]; linarith only [le]
    have r' : m ≤ u := by dsimp [m]; linarith only [le]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi ht l (r'.trans hu)) (hi (ht.trans l) r' hu)]
    linarith only [ih ht l (r'.trans hu) (by dsimp [m]; linarith only [step]),
      ih (ht.trans l) r' hu (by dsimp [m]; linarith only [step])]

def ob (j : O.Stage) (p : ℝ → O.Term) (V : O.Term) (L t : ℝ) : ℝ :=
  G.f j t (V ⊓ p t) - L * G.f j t (p t)

def rate (j : O.Stage) (p : ℝ → O.Term) (V : O.Term) (L t : ℝ) : ℝ :=
  G.m j (V ⊓ p t) - L * G.m j (p t)

/-- An ε-maximizing chain, with release accuracy also ε. -/
structure Releasing (i : O.Stage) (p : ℝ → O.Term) (ε : ℝ) : Prop
    extends G.Chain i p ε where
  integrable (j V L) : IntervalIntegrable (G.rate j p V L) volume G.low G.high
  release {j V L t u} : i ≤ j → O.Fresh j V → L ∈ Icc 0 1 →
    G.low ≤ t → t ≤ u → u ≤ G.high →
      G.ob j p V L t - G.ob j p V L u ≤ (∫ v in t..u, G.rate j p V L v) + ε

namespace Rules

variable {G} (h : G.Rules)
include h

lemma one_step {δ i p} (hd : 0 ≤ δ) (hp : G.Chain i p δ)
    {j V L t u} (hj : i ≤ j) (hv : O.Fresh j V) (hL : L ∈ Icc 0 1)
    (ht : G.low ≤ t) (le : t ≤ u) (hu : u ≤ G.high) :
    G.ob j p V L t - G.ob j p V L u ≤
      (u-t)*(G.m j (V ⊓ p t) - L*G.m j (p u)) + 2*δ := by
  have tm : t ∈ Icc G.low G.high := ⟨ht, le.trans hu⟩
  have um : u ∈ Icc G.low G.high := ⟨ht.trans le, hu⟩
  have nt := hp.near t tm
  have nu := hp.near u um
  have ft := h.fresh_mono hj nt.fresh
  have fu := h.fresh_mono hj nu.fresh
  have cmp := h.supnd j u (V ⊓ p t) (p u)
  rw [inf_assoc, inf_eq_right.mpr (hp.anti tm um le)] at cmp
  unfold ob
  linarith only [cmp, nu.good hj (h.fresh_sup (h.fresh_inf hv ft) fu),
    mul_le_mul_of_nonneg_left (nt.good hj fu) hL.1,
    congrArg (L * ·) (h.affine j t u (p u)),
    h.affine j t u (V ⊓ p t),
    mul_le_mul_of_nonneg_right hL.2 hd]

theorem releasing {ε : ℝ} (he : 0 < ε) : ∃ i p, G.Releasing i p ε := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((G.high-G.low)/(ε/8)) one_lt_two
  let δ := min ε ((ε/4)/2^n)
  have hd : 0 < δ := by unfold δ; positivity
  have de : δ ≤ ε := min_le_left ..
  obtain ⟨i, p, hp⟩ := h.chain hd
  have am (j) : AntitoneOn (fun t => G.m j (p t)) (Icc G.low G.high) :=
    fun _ hs _ ht le => h.mono j (hp.anti hs ht le)
  have av (j V) : AntitoneOn (fun t => G.m j (V ⊓ p t)) (Icc G.low G.high) :=
    fun _ hs _ ht le => h.mono j (inf_le_inf le_rfl (hp.anti hs ht le))
  refine ⟨i, p, ⟨hp.above, hp.anti, hp.low, hp.high,
    fun t ht => h.move (hp.near t ht) le_rfl (by linarith only [de])⟩, ?_, ?_⟩
  · intro j V L
    rw [← uIcc_of_le h.lt.le] at am av
    exact (av j V).intervalIntegrable.sub ((am j).intervalIntegrable.const_mul L)
  · intro j V L t u hj hv hL ht le hu
    have size : u-t ≤ 2^n*(ε/8) :=
      (sub_le_sub hu ht).trans ((div_le_iff₀ (by positivity)).mp hn.le)
    apply (quadrature (av j V) (g := fun t => L * G.m j (p t))
      (fun _ hs _ ht le => mul_le_mul_of_nonneg_left (am j hs ht le) hL.1)
      (fun ht => h.one_step hd.le hp hj hv hL ht) n ht le hu size).trans
    rw [add_assoc]
    apply add_le_add le_rfl
    have osc (U W) : G.m j U - G.m j W ≤ 2 :=
      (sub_le_self _ (h.range j W).1).trans (h.range j U).2
    rw [← mul_sub]
    apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add (osc _ _)
      (mul_le_mul_of_nonneg_left (osc _ _) hL.1)) (by positivity)) le_rfl).trans
    linarith only [(le_div_iff₀ (by positivity)).mp
      (show δ ≤ (ε/4)/2^n by exact min_le_right ..), mul_le_mul_of_nonneg_right hL.2 he.le]

end Rules
end Game
end OAI.NumberTheory.BSD.RADCOM.Orchard
