module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Facts
import OAI.MathematicalPhysics.NewtonianGravity.Three.Laws
import OAI.MathematicalPhysics.NewtonianGravity.Est

/-!
# Calculus of charged tails and extreme terms

We give here the basic reason that positive extreme charges can be
tracked with their estimates. Products or brackets involving two tidal
parts always stay away from extreme charges, even when either factor
itself has terms at those charges. The slower-propagation part of
a comparison field acting on tidal terms also doesn't contribute
to extreme charges (the assertions are through the finite cutoff).

The language goes from charged tails (`Tail`, avoiding a particular
extreme) to dimensionless tidal parts (`Wave`, specified extremes plus
such tails), to full expansions with comparison (`Info` and specializations).
For the decoder we track at the same time a sharpening: brackets lose
any term of charge zero at power three, as yaw kills charge zero.
-/

open scoped OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.Three.FastCore

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
open Filter Asymptotics

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}
  {J : ι → Type} [∀ i, Fintype (J i)]
  {D : Dim} {M : Model D l} {p q : ℝ} {r v : ι → ℝ}
  {sharp sharp' strict : Prop}
open AGerm

/-! ## Charged Tails -/

namespace Tail

variable {m : ℕ} {f g : NGerm D l ℂ}

-- It is convenient to allow all powers k≥3.
private theorem q_factor (k : ℕ) (h : Est M.scale p f) :
    Est M.scale p (ofReal NB.q ^ k * f) :=
  ((((NB.gest_q.est M.scale).ofReal).pow k).mul h).mono (by rw [zero_mul, zero_add])

private theorem piece {k : ℕ} (hk : 3 ≤ k)
    (h : Est M.scale p f)
    (hc : k < D.maxMoment + 3 → ∃ j : ℤ,
      |j| < (k : ℤ) ∧ (k = m + 1 → j ≠ (m : ℤ)) ∧ (sharp → k = 3 → j ≠ 0) ∧ NB.Charge j f) :
    M.Tail sharp p m (ofReal NB.q ^ k * f) := by
  rcases lt_or_ge k (D.maxMoment + 3) with lo | hi
  · obtain ⟨_, hj, hn, hz, h'⟩ := hc lo
    exact .low hk lo hj hn hz h' h
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [pow_add, mul_assoc]
    exact .high (q_factor k' h)

@[elab_as_elim]
private theorem pieces {P : NGerm D l ℂ → Prop} (h : M.Tail sharp p m f)
    (add : ∀ a b, P a → P b → P (a + b))
    (term : ∀ k : ℕ, 3 ≤ k → ∀ t, Est M.scale p t →
      (k < D.maxMoment + 3 → ∃ j : ℤ,
        |j| < (k : ℤ) ∧ (k = m + 1 → j ≠ (m : ℤ)) ∧ (sharp → k = 3 → j ≠ 0) ∧ NB.Charge j t) →
      P (ofReal NB.q ^ k * t)) :
    P f := by
  have high : ∀ t, Est M.scale p t → P (ofReal NB.q ^ (D.maxMoment + 3) * t) :=
    fun t ht => term _ (by omega) t ht (fun e => (lt_irrefl _ e).elim)
  induction h with
  | zero => simpa only [mul_zero] using high 0 .zero
  | add _ _ i j => exact add _ _ i j
  | low hk _ hj hn hz hc he => exact term _ hk _ he fun _ => ⟨_, hj, hn, hz, hc⟩
  | high ht => exact high _ ht

theorem mono (h : M.Tail sharp p m f) (hp : p ≤ q) : M.Tail sharp q m f := by
  refine h.pieces (fun _ _ => Tail.add) ?_
  exact fun _ hk _ he => piece hk (he.mono hp)

theorem est (h : M.Tail sharp p m f) : Est M.scale p f := by
  refine h.pieces (fun _ _ => Est.add) ?_
  exact fun k _ _ he _ => q_factor k he

theorem neg (h : M.Tail sharp p m f) : M.Tail sharp p m (-f) := by
  refine h.pieces (fun a b i j => neg_add a b ▸ i.add j) ?_
  intro k hk t he hc
  rw [← mul_neg]
  refine piece hk he.neg fun lo => ?_
  obtain ⟨_, hj, hn, hz, h'⟩ := hc lo
  exact ⟨_, hj, hn, hz, h'.neg⟩

theorem sub (h : M.Tail sharp p m f) (k : M.Tail sharp p m g) : M.Tail sharp p m (f - g) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem sum {A : Type} {s : Finset A} {F : A → NGerm D l ℂ}
    (h : ∀ i ∈ s, M.Tail sharp p m (F i)) : M.Tail sharp p m (∑ i ∈ s, F i) :=
  Finset.sum_induction F _ (fun _ _ => Tail.add) .zero h

private theorem forget (h : M.Tail sharp p m f) : M.Tail sharp p 0 f := by
  refine h.pieces (fun _ _ => Tail.add) ?_
  intro k hk t he hc
  refine piece hk he fun lo => ?_
  obtain ⟨_, hj, _, hz, h'⟩ := hc lo
  exact ⟨_, hj, by omega, hz, h'⟩

private theorem diff (h : M.Tail sharp p m f) :
    ∃ t, Est M.scale p t ∧ f = ofReal NB.q ^ 3 * t := by
  refine h.pieces ?_ ?_
  · rintro _ _ ⟨_, ha, rfl⟩ ⟨_, hb, rfl⟩
    exact ⟨_, ha.add hb, (mul_add ..).symm⟩
  · intro k hk t he _
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact ⟨_, q_factor n he, by rw [pow_add, mul_assoc]⟩

private theorem times (h : M.Tail sharp p m f) (he : Est M.scale q g) (hg : NB.Charge 0 g) :
    M.Tail sharp (p + q) m (f * g) := by
  refine h.pieces ?_ ?_
  · intro a b ha hb
    rw [add_mul]
    exact ha.add hb
  · intro k hk t ht hc
    rw [mul_assoc]
    refine piece hk (ht.mul he) fun lo => ?_
    obtain ⟨j, hj, hn, hz, h'⟩ := hc lo
    exact ⟨_, hj, hn, hz, (add_zero j) ▸ h'.mul hg⟩

-- Addition of two charged tails' powers. This is where k−1 rather
-- than k is crucial: the strict charge bounds give *two* units of
-- slack, not just one, so missing the extreme is automatic.
private theorem bi (op : NGerm D l ℂ → NGerm D l ℂ → NGerm D l ℂ)
    (hf : M.Tail sharp p 0 f) (hg : M.Tail sharp' q 0 g) {r : ℝ}
    (ladd : ∀ a b c, op (a + b) c = op a c + op b c)
    (radd : ∀ a b c, op a (b + c) = op a b + op a c)
    (factor : ∀ k n : ℕ, ∀ a b,
      op (ofReal NB.q ^ k * a) (ofReal NB.q ^ n * b) = ofReal NB.q ^ (k + n) * op a b)
    (bound : ∀ a b, Est M.scale p a → Est M.scale q b → Est M.scale r (op a b))
    (charge : ∀ i j a b, NB.Charge i a → NB.Charge j b → NB.Charge (i + j) (op a b)) :
    M.Tail strict r m (op f g) := by
  refine hf.pieces (fun a b ha hb => ladd a b g ▸ ha.add hb) ?_
  intro k hk a ha ca
  refine hg.pieces ?_ ?_
  · intro b c hb hc
    rw [radd]
    exact hb.add hc
  · intro n hn b hb cb
    rw [factor]
    refine piece (by omega) (bound a b ha hb) fun lo => ?_
    obtain ⟨i, hi, -, -, hca⟩ := ca (by omega)
    obtain ⟨j, hj, -, -, hcb⟩ := cb (by omega)
    rw [abs_lt] at hi hj
    exact ⟨i + j, abs_lt.mpr (by omega), by omega, by omega, charge i j a b hca hcb⟩

private theorem mul (hf : M.Tail sharp p 0 f) (hg : M.Tail sharp' q 0 g) :
    M.Tail sharp (p + q) m (f * g) :=
  bi _ hf hg add_mul mul_add
    (fun _ _ _ _ => by rw [pow_add]; exact mul_mul_mul_comm ..)
    (fun _ _ => Est.mul) (fun _ _ _ _ => NB.Charge.mul)

private theorem cpb_factor (M : Model D l) (k : ℕ) (a b : NGerm D l ℂ) :
    M.tensor.cpb (ofReal NB.q ^ k * a) b = ofReal NB.q ^ k * M.tensor.cpb a b := by
  induction k with
  | zero => rw [pow_zero, one_mul, one_mul]
  | succ k ih =>
    have eq : M.tensor.cpb (ofReal NB.q) b = 0 := by
      rw [Tensor.cpb_skew, Tensor.cpb_ofReal, Tensor.act_eq, M.valid.ham_q, dir_zero, neg_zero]
    rw [pow_succ', mul_assoc, Tensor.mul_cpb, eq, mul_zero, add_zero, ih, mul_assoc]

end Tail

theorem est_cpb (M : Model D l) {a b : NGerm D l ℂ} (ha : Est M.scale p a)
    (hb : Est M.scale q b) : Est M.scale (p + q + 1.001) (M.tensor.cpb a b) :=
  (M.est_tensor.act ha hb.re).add ((M.est_tensor.act ha hb.im).const_smul Complex.I)

namespace Tail

variable {m : ℕ} {f g : NGerm D l ℂ}

private theorem cpb (hf : M.Tail sharp p 0 f) (hg : M.Tail sharp q 0 g) :
    M.Tail True (p + q + 1.001) m (M.tensor.cpb f g) := by
  refine bi M.tensor.cpb hf hg M.tensor.add_cpb M.tensor.cpb_add ?_ (fun _ _ => M.est_cpb)
    (fun _ _ _ _ ha hb => ha.cpb hb M.valid)
  intro k n a b
  rw [cpb_factor, Tensor.cpb_skew, cpb_factor, ← mul_neg, ← Tensor.cpb_skew, pow_add, mul_assoc]

private theorem yaw (hf : M.Tail sharp p m f) : M.Tail True p m (f.dir NB.yaw) := by
  refine hf.pieces ?_ ?_
  · intro a b ha hb
    rw [add_dir]
    exact ha.add hb
  · intro k hk a ha hc
    rw [← M.valid.cpb_inertia, cpb_factor, M.valid.cpb_inertia]
    refine piece hk ((ha.dir (NB.gest_yaw.est _)).mono (add_zero _).le) fun lo => ?_
    obtain ⟨j, hj, hn, -, h'⟩ := hc lo
    by_cases hz : j = 0
    · -- Yaw kills charge zero; the result is the zero germ.
      subst j
      refine ⟨-1, abs_lt.mpr (by omega), by omega, by omega, ?_⟩
      rw [h', Int.cast_zero, mul_zero, zero_smul]
      exact .zero
    · refine ⟨_, hj, hn, fun _ _ => hz, ?_⟩
      rw [NB.Charge, h', complex_smul_dir, h']

-- When exterior propagation acts, there's one additional λ,
-- so again we end up with two units of slack.
private theorem propagate (hf : M.Tail sharp p 0 f) :
    M.Tail True (p - 10) m (M.tensor.cpb f (ofReal M.valid.sc)) := by
  refine hf.pieces ?_ ?_
  · intro a b ha hb
    rw [Tensor.add_cpb]
    exact ha.add hb
  · intro k hk a ha hc
    rw [cpb_factor, Tensor.cpb_ofReal, M.valid.act_sc, NBScale.Valid.lam,
      mul_comm (const _), mul_smul, ← smul_neg, real_smul, ← mul_assoc, ← pow_succ]
    refine piece (by omega) ?_ fun lo => ?_
    · have he := (Est.const M.dq_upper).smul (ha.dir (M.valid.gest_propField.est _))
      exact he.neg.mono (by est)
    · obtain ⟨_, hj, -, -, h'⟩ := hc (by omega)
      rw [abs_lt] at hj
      exact ⟨_, abs_lt.mpr (by omega), by omega, by omega,
        ((h'.prop M.valid).smul (const_dir ..)).neg⟩

end Tail

/-! ### Reindexing and aggregates -/

private theorem reidx_yaw (e : Tendsto ρ u l) :
    NB.yaw.reidx e = (NB.yaw : NGerm D u D.NB) :=
  (NB.yaw_rep.reidx e).eq' NB.yaw_rep

private theorem reidx_charge (e : Tendsto ρ u l) {j} {f : NGerm D l ℂ}
    (h : NB.Charge j f) : NB.Charge j (f.reidx e) := by
  rw [NB.Charge, ← reidx_yaw e, ← reidx_dir, h]
  exact ((f.rep_ok.const_smul _).reidx e).eq ((f.rep_ok.reidx e).const_smul _)
    (.of_forall fun _ => rfl)

private theorem aggregate_charge {j} {f : NGerm D (widen l J) ℂ}
    (h : NB.Charge j f) : NB.Charge j (f.aggregate J v) := by
  rw [NB.Charge, ← aggregate_dir_left, reidx_yaw, h]
  exact ((f.rep_ok.const_smul _).aggregate J v).eq ((f.rep_ok.aggregate J v).const_smul _)
    (.of_forall fun _ => by rw [← Finset.smul_sum, smul_comm])

private theorem reidx_ofReal (e : Tendsto ρ u l) (f : NGerm D l ℝ) :
    (ofReal f).reidx e = ofReal (f.reidx e) :=
  reidx_map ..

private theorem reidx_qpow (e : Tendsto ρ u l) (k : ℕ) :
    (ofReal NB.q ^ k).reidx e = (ofReal NB.q ^ k : NGerm D u ℂ) := by
  have eq : NB.q.reidx e = (NB.q : NGerm D u ℝ) :=
    (NB.q_rep.reidx e).eq' NB.q_rep
  rw [reidx_pow, reidx_ofReal, eq]

variable {m : ℕ}

namespace Tail

private theorem reidx {f} (h : M.Tail sharp p m f) (e : Tendsto ρ u l) :
    (M.reindex e).Tail sharp p m (f.reidx e) := by
  refine h.pieces (fun a b ha hb => reidx_add e a b ▸ ha.add hb) ?_
  intro k hk a ha ca
  rw [reidx_mul, reidx_qpow]
  refine piece hk (ha.reidx e) fun lo => ?_
  obtain ⟨_, hj, hn, hz, h'⟩ := ca lo
  exact ⟨_, hj, hn, hz, reidx_charge e h'⟩

private theorem aggregate {f} (h : (M.wide J).Tail sharp p m f)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] M.w q) :
    M.Tail sharp (p + q) m (f.aggregate J v) := by
  refine h.pieces (fun a b ha hb => aggregate_add J v a b ▸ ha.add hb) ?_
  intro k hk a ha ca
  rw [← reidx_qpow tendsto_widen_fst, aggregate_mul_right]
  refine piece hk (ha.aggregate hv) fun lo => ?_
  obtain ⟨_, hj, hn, hz, h'⟩ := ca lo
  exact ⟨_, hj, hn, hz, aggregate_charge h'⟩

end Tail

/-! ## Extreme terms -/

private theorem charge_pow {f : NGerm D l ℂ} (h : NB.Charge 0 f) (n : ℕ) :
    NB.Charge 0 (f ^ n) := by
  induction n with
  | zero =>
      rw [pow_zero, ← (NB.lift D).map_one]
      exact .lift ..
  | succ k ih =>
      rw [pow_succ]
      simpa only [add_zero] using ih.mul h

private theorem edge_loose {b} (he : Est M.scale p b) (hm : D.Required m) :
    M.Tail sharp (p - 22) 0 (M.edge m b) := by
  rw [edge, NBScale.Valid.lam, mul_comm (const _), map_mul, mul_pow, mul_assoc]
  have hm' := hm.1
  apply Tail.piece (by omega)
  · have hdq := (Est.const (S := D.nbDom) M.dq_upper).ofReal.pow (m + 1)
    have hmb := ((NB.gest_moment m).est M.scale).mul (he.lift D)
    refine (hdq.mul hmb).mono ?_
    rw [Nat.cast_add, Nat.cast_one]
    have hmr : (2 : ℝ) ≤ m := by exact_mod_cast hm'
    est [hmr]
  · intro _
    refine ⟨m, abs_lt.mpr (by omega), by omega, by omega, ?_⟩
    simpa only [zero_add, add_zero] using (charge_pow
      (.ofReal (const_dir (fun i => (M.nb i).dq) _)) (m + 1)).mul
      ((NB.charge_moment m).mul (NB.Charge.lift D b))

private theorem edge_yaw (M : Model D l) (m : ℕ) (b : AlphaGerm l ℂ) :
    (M.edge m b).dir NB.yaw = M.edge m ((Complex.I * m) • b) := by
  have hc : NB.Charge m (M.edge m b) := by
    simpa only [zero_add, add_zero, edge] using
      (charge_pow (.ofReal M.valid.lam_dir_yaw) (m + 1)).mul
        ((NB.charge_moment m).mul (NB.Charge.lift D b))
  have eq (c : ℂ) : NB.lift D (c • b) = c • NB.lift D b :=
    ((b.rep_ok.const_smul c).lift D).eq ((b.rep_ok.lift D).const_smul c)
      (.of_forall fun _ => rfl)
  rw [hc, Int.cast_natCast, edge, edge, eq, mul_smul_comm, mul_smul_comm]

private theorem edge_zero (M : Model D l) (m : ℕ) : M.edge m 0 = 0 := by
  rw [edge, map_zero, mul_zero, mul_zero]

private theorem reidx_lam_pow (M : Model D l) (e : Tendsto ρ u l) (m : ℕ) :
    (ofReal M.valid.lam ^ m).reidx e = ofReal (M.reindex e).valid.lam ^ m := by
  have eq : M.valid.lam.reidx e = (M.reindex e).valid.lam :=
    (M.valid.lam_rep.reidx e).eq' (M.reindex e).valid.lam_rep
  rw [reidx_pow, reidx_ofReal, eq]

private theorem reidx_moment (e : Tendsto ρ u l) (m : ℕ) :
    (NB.moment m).reidx e = (NB.moment m : NGerm D u ℂ) :=
  ((NB.moment_rep m).reidx e).eq' (NB.moment_rep m)

private theorem aggregate_lift {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]
    (f : AlphaGerm (widen l J) R) :
    (NB.lift D f).aggregate J v = NB.lift D (f.aggregate J v) :=
  ((f.rep_ok.lift D).aggregate J v).eq ((f.rep_ok.aggregate J v).lift D)
    (.of_forall fun _ => rfl)

/-! ## Tidal terms

These are the parts beyond comparison. The following rules show how to
track their estimates and positive extreme coefficients.
-/

/-- Tidal part with exact decomposition into extreme plus tail
at every required mode. -/
private structure Wave (M : Model D l) (sharp : Prop) (p : ℝ) (f : NGerm D l ℝ)
    (b : ℕ → AlphaGerm l ℂ) : Prop where
  amp : ∀ {m}, D.Required m → Est M.scale p (b m)
  tail : ∀ {m}, D.Required m → M.Tail sharp (p - 22) m (ofReal f - M.edge m (b m))

namespace Wave

variable {f g : NGerm D l ℝ} {b c : ℕ → AlphaGerm l ℂ}

private theorem mono (h : M.Wave sharp p f b) (hp : p ≤ q) : M.Wave sharp q f b :=
  ⟨fun hm => (h.amp hm).mono hp, fun hm => (h.tail hm).mono (by est [hp])⟩

private theorem of_tail (h : ∀ m, M.Tail sharp (p - 22) m (ofReal f)) : M.Wave sharp p f 0 := by
  refine ⟨fun _ => Est.zero, fun _ => ?_⟩
  rw [Pi.zero_apply, edge_zero, sub_zero]
  exact h _

private theorem zero : M.Wave sharp p 0 0 := of_tail fun _ => by rw [map_zero]; exact .zero

private theorem add (h : M.Wave sharp p f b) (k : M.Wave sharp p g c) : M.Wave sharp p (f + g) (b + c) := by
  refine ⟨fun hm => (h.amp hm).add (k.amp hm), fun hm => ?_⟩
  rw [map_add, Pi.add_apply, edge, map_add, mul_add, mul_add, add_sub_add_comm]
  exact (h.tail hm).add (k.tail hm)

private theorem neg (h : M.Wave sharp p f b) : M.Wave sharp p (-f) (-b) := by
  refine ⟨fun hm => (h.amp hm).neg, fun hm => ?_⟩
  rw [map_neg, Pi.neg_apply, edge, map_neg, mul_neg, mul_neg, neg_sub_neg, ← neg_sub (ofReal f)]
  exact (h.tail hm).neg

private theorem sub (h : M.Wave sharp p f b) (k : M.Wave sharp p g c) : M.Wave sharp p (f - g) (b - c) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

private theorem loose (h : M.Wave sharp p f b) : M.Tail sharp (p - 22) 0 (ofReal f) := by
  rw [← sub_add_cancel (ofReal f) (M.edge 2 (b 2))]
  exact (h.tail D.required_two).forget.add (edge_loose (h.amp D.required_two) D.required_two)

private theorem diff (h : M.Wave sharp p f b) :
    ∃ t, Est M.scale (p - 22) t ∧ f = NB.q ^ 3 * t := by
  obtain ⟨t, ht, eq⟩ := h.loose.diff
  refine ⟨_, ht.re, ?_⟩
  rw [← re_ofReal f, eq, ← map_pow, ← real_smul]
  exact ((NB.q ^ 3).rep_ok.smul t.rep_ok).re.eq
    ((NB.q ^ 3).rep_ok.mul t.rep_ok.re) (.of_forall fun _ => Complex.smul_re ..)

private theorem est (h : M.Wave sharp p f b) : Est M.scale (p - 22) f :=
  re_ofReal f ▸ h.loose.est.re

private theorem reidx (h : M.Wave sharp p f b) (e : Tendsto ρ u l) :
    (M.reindex e).Wave sharp p (f.reidx e) (fun n => (b n).reidx e) := by
  refine ⟨fun hm => (h.amp hm).reidx e, fun hm => ?_⟩
  have t := (h.tail hm).reidx e
  rw [reidx_sub, reidx_ofReal, edge, reidx_mul, reidx_mul, reidx_lam_pow,
    reidx_moment, reidx_lift] at t
  exact t

private theorem aggregate {f b} (h : (M.wide J).Wave sharp p f b)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] M.w q) :
    M.Wave sharp (p + q) (f.aggregate J v) (fun n => (b n).aggregate J v) := by
  refine ⟨fun hm => (h.amp hm).aggregate hv, fun hm => ?_⟩
  have eq : (ofReal f).aggregate J v = ofReal (f.aggregate J v) := aggregate_map ..
  have t := (h.tail hm).aggregate hv
  rw [aggregate_sub, eq, edge, wide, ← reidx_lam_pow, aggregate_mul_right,
    ← reidx_moment tendsto_widen_fst, aggregate_mul_right, aggregate_lift] at t
  exact t.mono (by est)

private theorem mul (h : M.Wave sharp p f b) (k : M.Wave sharp' q g c) :
    M.Wave sharp (p + q - 22) (f * g) 0 := by
  refine of_tail fun _ => ?_
  rw [map_mul]
  exact (h.loose.mul k.loose).mono (by est)

-- Use pointwise notation for amplitudes (avoiding a scalar action on a function).
private theorem mul_lift (h : M.Wave sharp p f b) {a : AlphaGerm l ℝ} (ha : Est M.scale q a) :
    M.Wave sharp (p + q) (f * NB.lift D a) (fun n => a • b n) := by
  refine ⟨fun hm => (ha.smul (h.amp hm)).mono (by est), fun {m} hm => ?_⟩
  have eq : M.edge m (a • b m) = M.edge m (b m) * NB.lift D (ofReal a) := by
    rw [edge, edge, real_smul, map_mul, mul_comm (NB.lift D (ofReal a)),
      ← mul_assoc (NB.moment _), ← mul_assoc]
  rw [map_mul, NB.ofReal_lift, eq, ← sub_mul]
  exact ((h.tail hm).times (ha.ofReal.lift D) (.lift D _)).mono (by est)

private theorem pb (h : M.Wave sharp p f b) (k : M.Wave sharp q g c) :
    M.Wave True (p + q - 20.999) (M.valid.sc * M.tensor.pb f g) 0 := by
  refine of_tail fun _ => ?_
  rw [mul_comm, map_mul, ← Tensor.cpb_real]
  have hs := (M.valid.gest_sc.est M.scale).ofReal
  exact ((h.loose.cpb k.loose).times hs (.ofReal M.valid.yaw_sc)).mono (by est)

private theorem drift (h : M.Wave sharp p f b) : M.Wave True (p - 10) (M.tensor.pb f M.valid.sc) 0 := by
  refine of_tail fun _ => ?_
  rw [← Tensor.cpb_real]
  exact h.loose.propagate.mono (by est)

private theorem yaw (h : M.Wave sharp p f b) :
    M.Wave True p (f.dir NB.yaw) (fun n => (Complex.I * n) • b n) := by
  refine ⟨fun hm => (h.amp hm).const_smul _, fun hm => ?_⟩
  rw [← edge_yaw, ← ofReal_dir, ← sub_dir]
  exact (h.tail hm).yaw

private theorem transport (h : M.Wave sharp p f b) :
    M.Wave True p
      (f.dir NB.yaw + (NB.lift D M.valid.j * M.valid.lam) • f.dir M.valid.propField)
      (fun n => (Complex.I * n) • b n) := by
  have t := h.drift.mul_lift M.est_j
  have z : (fun _ : ℕ => M.valid.j • (0 : AlphaGerm l ℂ)) = 0 :=
    funext fun _ => smul_zero _
  rw [Tensor.pb_eq, M.valid.act_sc, mul_comm, mul_neg, smul_eq_mul, ← mul_assoc] at t
  have s := h.yaw.sub (t.mono (by est))
  simp only [Pi.zero_apply, z, sub_zero, sub_neg_eq_add] at s
  exact s

private theorem pb_lift (h : M.Wave sharp p f b) {a : AlphaGerm l ℝ}
    (hd : Est M.scale q (M.valid.delta a)) :
    M.Wave True (p + q) (M.valid.sc * M.tensor.pb f (NB.lift D a))
      (fun n => (Complex.I * n) • M.valid.delta a • b n) := by
  rw [Tensor.pb_eq, ← smul_eq_mul, M.valid.sc_smul_act_lift, smul_eq_mul, mul_comm]
  have eq : (fun n : ℕ => (Complex.I * n) • M.valid.delta a • b n) =
      fun n : ℕ => M.valid.delta a • (Complex.I * n) • b n :=
    funext fun _ => smul_comm ..
  rw [eq]
  exact h.transport.mul_lift hd

private theorem relax (h : M.Wave sharp p f b) : M.Wave False p f b := by
  refine ⟨h.amp, fun hm => ?_⟩
  refine (h.tail hm).pieces (fun _ _ => Tail.add) ?_
  intro k hk t ht hc
  refine Tail.piece hk ht fun lo => ?_
  obtain ⟨_, hj, hn, -, h'⟩ := hc lo
  exact ⟨_, hj, hn, False.elim, h'⟩

end Wave

/-! ## Scalar expansions with specified witnesses -/

theorem reidx_delta (M : Model D l) (e : Tendsto ρ u l) (g : AlphaGerm l ℝ) :
    (M.valid.delta g).reidx e = (M.reindex e).valid.delta (g.reidx e) :=
  ((M.valid.delta_rep g.rep_ok).reidx e).eq
    ((M.reindex e).valid.delta_rep (g.rep_ok.reidx e)) (.of_forall fun _ => rfl)

private theorem delta_def (M : Model D l) (g : AlphaGerm l ℝ) :
    M.valid.delta g = g.dir (const fun i => ((M.nb i).ell⁻¹, 0)) := rfl

theorem aggregate_delta (M : Model D l) (g : AlphaGerm (widen l J) ℝ) :
    ((M.wide J).valid.delta g).aggregate J v = M.valid.delta (g.aggregate J v) := by
  rw [delta_def, delta_def, ← aggregate_dir_left, reidx_const]
  rfl

theorem delta_mul (M : Model D l) (a b : AlphaGerm l ℝ) :
    M.valid.delta (a * b) = a * M.valid.delta b + b * M.valid.delta a :=
  mul_dir ..

theorem delta_scale (M : Model D l) (g : AlphaGerm l ℝ) :
    M.valid.delta (const r * g) = const r * M.valid.delta g := by
  rw [delta_mul, delta_def _ (const _), const_dir, mul_zero, add_zero]

theorem lift_const :
    NB.lift D (const r) = (const r : NGerm D l ℝ) :=
  ((const_rep r).lift D).eq' (const_rep r)

variable {d a : ℝ}
  {f f' H H' : NGerm D l ℝ} {g g' : AlphaGerm l ℝ}
  {b b' : ℕ → AlphaGerm l ℂ}

namespace Info

private theorem wave (h : M.Info p d a f g b) : M.Wave False a (f - NB.lift D g) b :=
  ⟨h.amp, h.tail⟩

private theorem assemble (hi : NB.Invariant 0 f)
    (hc : Est M.scale p g) (hd : Est M.scale d (M.valid.delta g))
    (ht : M.Wave False a (f - NB.lift D g) b) :
    M.Info p d a f g b :=
  ⟨hi, hc, hd, ht.amp, ht.tail⟩

private theorem tidal (hi : NB.Invariant 0 f) (ht : M.Wave False a f b) :
    M.Info p d a f 0 b := by
  refine assemble hi .zero (by rw [map_zero]; exact .zero) ?_
  rwa [map_zero, sub_zero]

theorem diff (h : M.Info p d a f g b) :
    ∃ t : NGerm D l ℝ, Est M.scale (a - 22) t ∧ f - NB.lift D g = NB.q ^ 3 * t := h.wave.diff

theorem est (h : M.Info p d a f g b) (ha : a - 22 ≤ p) : Est M.scale p f := by
  rw [← sub_add_cancel f (NB.lift D g)]
  exact (h.wave.est.mono ha).add (h.cmp.lift D)

theorem mono (h : M.Info p d a f g b) {d' a' : ℝ} (hp : p ≤ q) (hd : d ≤ d') (ha : a ≤ a') :
    M.Info q d' a' f g b :=
  assemble h.invariant (h.cmp.mono hp) (h.delta.mono hd) (h.wave.mono ha)

theorem of_lift (h : Est M.scale p g) (hd : Est M.scale d (M.valid.delta g)) :
    M.Info p d a (NB.lift D g) g 0 := by
  refine assemble (.lift ..) h hd ?_
  rw [sub_self]
  exact .zero

theorem zero : M.Info p d a 0 0 0 := tidal .zero .zero

theorem add (h : M.Info p d a f g b) (k : M.Info p d a f' g' b') :
    M.Info p d a (f + f') (g + g') (b + b') := by
  refine assemble (h.invariant.add k.invariant) (h.cmp.add k.cmp) ?_ ?_
  · rw [map_add]
    exact h.delta.add k.delta
  · rw [map_add, add_sub_add_comm]
    exact h.wave.add k.wave

theorem neg (h : M.Info p d a f g b) : M.Info p d a (-f) (-g) (-b) := by
  refine assemble h.invariant.neg h.cmp.neg ?_ ?_
  · rw [map_neg]
    exact h.delta.neg
  · rw [map_neg, neg_sub_neg, ← neg_sub]
    exact h.wave.neg

theorem sub (h : M.Info p d a f g b) (k : M.Info p d a f' g' b') :
    M.Info p d a (f - f') (g - g') (b - b') := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  exact h.add k.neg

theorem reidx (h : M.Info p d a f g b) (e : Tendsto ρ u l) :
    (M.reindex e).Info p d a (f.reidx e) (g.reidx e) (fun n => (b n).reidx e) := by
  refine assemble ?_ (h.cmp.reidx e) ?_ ?_
  · exact (NB.invariant_iff (f.rep_ok.reidx e)).mpr
      ((ADom.tendsto_local_reindex e).eventually h.invariant)
  · rw [← reidx_delta]
    exact h.delta.reidx e
  · rw [← reidx_lift, ← reidx_sub]
    exact h.wave.reidx e

theorem aggregate {f g b} (h : (M.wide J).Info p d a f g b)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] M.w q) :
    M.Info (p + q) (d + q) (a + q) (f.aggregate J v) (g.aggregate J v)
      (fun n => (b n).aggregate J v) := by
  refine assemble ?_ (h.cmp.aggregate hv) ?_ ?_
  · apply (NB.invariant_iff (f.rep_ok.aggregate J v)).mpr
    filter_upwards [ADom.eventually_local_widen.mp h.invariant] with z hz s hd he
    rw [smul_comm (s.factor ^ _)]
    refine congrArg (_ • ·) ?_
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => hz j s hd he
  · rw [← aggregate_delta]
    exact h.delta.aggregate hv
  · rw [← aggregate_lift, ← aggregate_sub]
    exact h.wave.aggregate hv

/-! ### Products -/

variable {d' a' : ℝ}

private theorem times (h : M.Info p d a f g b) (hg : Est M.scale q g')
    {e} (hd : Est M.scale e (M.valid.delta (g * g'))) :
    M.Info (p + q) e (a + q) (f * NB.lift D g') (g * g') (fun n => g' • b n) := by
  have hi := h.invariant.mul (.lift D g')
  refine assemble hi (h.cmp.mul hg) hd ?_
  rw [map_mul, ← sub_mul]
  exact h.wave.mul_lift hg

theorem mul_lift (h : M.Info p d a f g b) (hg : Est M.scale q g')
    {e} (h₁ : d + q ≤ e) (h₂ : p + q + 1.001 ≤ e) :
    M.Info (p + q) e (a + q) (f * NB.lift D g') (g * g') (fun n => g' • b n) := by
  apply h.times hg
  rw [delta_mul]
  exact ((h.cmp.mul (M.est_delta hg)).mono (by est [h₂])).add
    ((hg.mul h.delta).mono (by est [h₁]))

theorem scale (h : M.Info p d a f g b) (hr : r =O[l] M.w q) :
    M.Info (p + q) (d + q) (a + q) (const r * f) (const r * g)
      (fun m => (const r : AlphaGerm l ℝ) • b m) := by
  rw [mul_comm _ f, mul_comm _ g, ← lift_const (D := D)]
  apply h.times (Est.const hr)
  rw [mul_comm, delta_scale, mul_comm]
  exact h.delta.mul (Est.const hr)

theorem tidal_mul (h : M.Info p d a f 0 b) (hg : Est M.scale q g)
    {e r} : M.Info r e (a + q) (f * NB.lift D g) 0 (fun n => g • b n) := by
  have hi := h.invariant.mul (.lift D g)
  apply tidal hi
  have w := h.wave
  rw [map_zero, sub_zero] at w
  exact w.mul_lift hg

private theorem product_identity {R : Type} [CommRing R] (x y a b : R) :
    x * y - a * b = (x - a) * b + (y - b) * a + (x - a) * (y - b) := by ring

theorem mul (h : M.Info p d a f g b) (k : M.Info q d' a' f' g' b')
    {e t} (h₁ : p + d' ≤ e) (h₂ : q + d ≤ e)
    (h₃ : a + q ≤ t) (h₄ : a' + p ≤ t) (h₅ : a + a' - 22 ≤ t) :
    M.Info (p + q) e t (f * f') (g * g') (fun n => g' • b n + g • b' n) := by
  have hi := h.invariant.mul k.invariant
  refine assemble hi (h.cmp.mul k.cmp) ?_ ?_
  · rw [delta_mul]
    exact ((h.cmp.mul k.delta).mono h₁).add ((k.cmp.mul h.delta).mono h₂)
  · rw [map_mul, product_identity]
    have w := (((h.wave.mul_lift k.cmp).mono h₃).add
      ((k.wave.mul_lift h.cmp).mono h₄)).add ((h.wave.mul k.wave).mono h₅)
    rw [add_zero] at w
    exact w

/-! ### Poisson brackets

`pb_wave` first considers the dimensionless bracket (s_c times
bracket). For units of action we then have extra terms (`correction`)
from differentiating s_c; among these, again none contribute to
positive extreme charges.
-/

private theorem pb_lifts (M : Model D l) (g g' : AlphaGerm l ℝ) :
    M.valid.sc * M.tensor.pb (NB.lift D g) (NB.lift D g') = 0 := by
  rw [Tensor.pb_eq, ← smul_eq_mul, M.valid.sc_smul_act_lift, NB.lift_dir_yaw,
    M.valid.lift_dir_prop, smul_zero, add_zero, smul_zero]

private theorem bracket_identity {R : Type} [CommRing R] [Algebra ℝ R]
    (B : R →ₗ[ℝ] R →ₗ[ℝ] R) (sk : ∀ x y, B x y = -B y x) (x y a b c : R)
    (ab : c * B a b = 0) :
    c * B (x + a) (y + b) = c * B x y + (c * B x b - c * B y a) := by
  rw [map_add B, LinearMap.add_apply, map_add, map_add, mul_add, mul_add, mul_add,
    ab, add_zero, sk a, mul_neg, add_assoc, sub_eq_add_neg]

private def bracketCoeff (M : Model D l) (g g' : AlphaGerm l ℝ)
    (b b' : ℕ → AlphaGerm l ℂ) (m : ℕ) :=
  (Complex.I * m) • (M.valid.delta g' • b m - M.valid.delta g • b' m)

private theorem pb_wave (h : M.Info p d a f g b) (k : M.Info q d' a' f' g' b')
    {t : ℝ} (h₁ : a + d' ≤ t) (h₂ : a' + d ≤ t) (h₃ : a + a' - 20.999 ≤ t) :
    M.Wave True t (M.valid.sc * M.tensor.pb f f') (bracketCoeff M g g' b b') := by
  rw [← sub_add_cancel f (NB.lift D g), ← sub_add_cancel f' (NB.lift D g'),
    bracket_identity _ M.tensor.pb_skew _ _ _ _ _ (pb_lifts M g g')]
  have w := ((h.wave.pb k.wave).mono h₃).add
    (((h.wave.pb_lift k.delta).mono h₁).sub ((k.wave.pb_lift h.delta).mono h₂))
  have eq : bracketCoeff M g g' b b' =
      (fun n : ℕ => (Complex.I * n) • M.valid.delta g' • b n) -
      (fun n : ℕ => (Complex.I * n) • M.valid.delta g • b' n) :=
    funext fun _ => smul_sub _ _ _
  rwa [zero_add, ← eq] at w

private theorem drift (h : M.Info p d a f g b) :
    M.Wave True (a - 10) (M.tensor.pb f M.valid.sc) 0 := by
  have eq : M.tensor.pb (NB.lift D g) M.valid.sc = 0 := by
    rw [Tensor.pb_eq, M.valid.act_sc, M.valid.lift_dir_prop, smul_zero, neg_zero]
  have w := h.wave.drift
  rwa [map_sub, LinearMap.sub_apply, eq, sub_zero] at w

private theorem correction (h : M.Info p d a f g b) (k : M.Info q d' a' f' g' b')
    {t : ℝ} (h₁ : a - 10 + a' - 22 ≤ t) (h₂ : a - 10 + q ≤ t) :
    M.Wave True t (M.tensor.pb f M.valid.sc * f') 0 := by
  rw [← sub_add_cancel f' (NB.lift D g'), mul_add]
  have w := ((h.drift.mul k.wave).mono h₁).add ((h.drift.mul_lift k.cmp).mono h₂)
  simpa only [Pi.zero_apply, smul_zero, Pi.zero_def, Pi.add_def, add_zero] using w

end Info

theorem denorm (M : Model D l) (f : NGerm D l ℝ) :
    M.valid.sc * (M.valid.scInv * f) = f := by
  rw [← mul_assoc, M.valid.sc_mul_inv, one_mul]

theorem renorm (M : Model D l) (f : NGerm D l ℝ) :
    M.valid.scInv * (M.valid.sc * f) = f := by
  rw [mul_left_comm, denorm]

private theorem pb_renorm (M : Model D l) (f g : NGerm D l ℝ) :
    M.valid.scInv * M.tensor.pb (M.valid.sc * f) (M.valid.sc * g) =
      (M.tensor.pb f M.valid.sc * g + M.valid.sc * M.tensor.pb f g) -
        M.tensor.pb g M.valid.sc * f := by
  rw [Tensor.mul_pb, mul_add, renorm, Tensor.pb_mul, Tensor.pb_mul,
    Tensor.pb_self, zero_mul, zero_add, mul_left_comm _ f, renorm,
    Tensor.pb_skew _ M.valid.sc g, mul_neg, mul_comm f, sub_eq_add_neg]

/-! ## Specialized rules -/

namespace BaseInfo

theorem zero : M.BaseInfo p 0 0 0 := by
  unfold BaseInfo
  rw [mul_zero]
  exact Info.zero

theorem add (h : M.BaseInfo p H g b) (k : M.BaseInfo p H' g' b') :
    M.BaseInfo p (H + H') (g + g') (b + b') := by
  unfold BaseInfo
  rw [mul_add]
  exact Info.add h k

theorem mono (h : M.BaseInfo p H g b) (hp : p ≤ q) : M.BaseInfo q H g b :=
  Info.mono h hp (by est [hp]) hp

theorem of_lift (h : Est M.scale p g) (hd : Est M.scale (p - 0.99) (M.valid.delta g)) :
    M.BaseInfo p (M.valid.sc * NB.lift D g) g 0 := by
  unfold BaseInfo
  rw [renorm]
  exact Info.of_lift h hd

theorem pure (h : M.BaseInfo p H g b) : M.Pure p H := ⟨_, _, h⟩

theorem invariant_base (h : M.BaseInfo p H g b) :
    NB.Invariant 2 H := by
  have hi := M.valid.invariant_sc.mul h.invariant
  rwa [denorm] at hi

theorem base_scale (h : M.BaseInfo p H g b) (hr : r =O[l] M.w q) :
    M.BaseInfo (p + q) (const r * H) (const r * g)
      (fun m => (const r : AlphaGerm l ℝ) • b m) := by
  unfold BaseInfo
  rw [mul_left_comm]
  exact (Info.scale h hr).mono le_rfl (by est) le_rfl

theorem base_reidx (h : M.BaseInfo p H g b) (e : Tendsto ρ u l) :
    (M.reindex e).BaseInfo p (H.reidx e) (g.reidx e) (fun n => (b n).reidx e) := by
  unfold BaseInfo
  rw [← reidx_scInv, ← reidx_mul]
  exact Info.reidx h e

theorem base_aggregate {H g b} (h : (M.wide J).BaseInfo p H g b)
    (hv : (fun i => v i * Fintype.card (J i)) =O[l] M.w q) :
    M.BaseInfo (p + q) (H.aggregate J v) (g.aggregate J v)
      (fun n => (b n).aggregate J v) := by
  unfold BaseInfo
  rw [← aggregate_mul_right, reidx_scInv]
  exact (Info.aggregate h hv).mono le_rfl (by est) le_rfl

theorem pb (h : M.BaseInfo p H g b) (k : M.BaseInfo q H' g' b') :
    M.BaseInfo (p + q - 0.99) (M.tensor.pb H H') 0
      (fun m => (Complex.I * m) • (M.valid.delta g' • b m - M.valid.delta g • b' m)) := by
  have hi := M.valid.invariant_scInv.mul
    (h.invariant_base.pb k.invariant_base M.valid)
  apply Info.tidal hi
  rw [← M.denorm H, ← M.denorm H', pb_renorm]
  have w := h.pb_wave k (t := p + q - 0.99) (by est) (by est) (by est)
  have w' := ((h.correction k (t := p + q - 0.99) (by est) (by est)).add w).sub
    (k.correction h (by est) (by est))
  rw [zero_add, sub_zero] at w'
  exact w'.relax

end BaseInfo

namespace CoeffInfo

theorem of_lift (h : Est M.scale p g) :
    M.CoeffInfo p (NB.lift D g) g 0 :=
  Info.of_lift h (M.est_delta h)

theorem coeff_mono (h : M.CoeffInfo p f g b) (hp : p ≤ q) : M.CoeffInfo q f g b :=
  h.mono hp (by est [hp]) (by est [hp])

theorem coeff_scale (h : M.CoeffInfo p f g b) (hr : r =O[l] M.w q) :
    M.CoeffInfo (p + q) (const r * f) (const r * g)
      (fun m => (const r : AlphaGerm l ℝ) • b m) :=
  (h.scale hr).mono le_rfl (by est) (by est)

theorem unitless (h : M.CoeffInfo p f g b) : M.Unitless p f := ⟨_, _, h⟩

private theorem pb_wave_right (h : M.CoeffInfo p f g b) (k : M.BaseInfo q H g' b') :
    M.Wave True (p + q - 0.1 + 1.975) (M.tensor.pb f H) (Info.bracketCoeff M g g' b b') := by
  rw [← M.denorm H, Tensor.pb_mul]
  rw [← zero_add (Info.bracketCoeff M g g' b b')]
  exact (h.correction k (t := p + q - 0.1 + 1.975) (by est) (by est)).add
    (h.pb_wave k (by est) (by est) (by est))

theorem pb_base (h : M.CoeffInfo p f g b) (k : M.BaseInfo q H g' b') :
    M.CoeffInfo (p + q - 0.1) (M.tensor.pb f H) 0
      (fun m => (Complex.I * m) • (M.valid.delta g' • b m - M.valid.delta g • b' m)) := by
  have hi := h.invariant.pb k.invariant_base M.valid
  exact Info.tidal hi (h.pb_wave_right k).relax

/-- Sharper tail, useful for the moment decoder: no charge zero at power 3. -/
theorem pb_base_sharp (h : M.CoeffInfo p f g b) (k : M.BaseInfo q H g' b')
    (hm : D.Required m) :
    M.Tail True (p + q - 0.1 + 1.975 - 22) m (ofReal (M.tensor.pb f H) -
      M.edge m ((Complex.I * m) • (M.valid.delta g' • b m - M.valid.delta g • b' m))) :=
  (h.pb_wave_right k).tail hm

end CoeffInfo

theorem Info.tail0 (h : M.Info p d a f g b) :
    M.Tail False (a - 22) 0 (ofReal (f - NB.lift D g)) :=
  h.wave.loose

theorem BaseInfo.tail_base (h : M.BaseInfo p H g b) :
    M.Tail False (p - 22) 0 (ofReal (H - M.valid.sc * NB.lift D g)) := by
  rw [← M.denorm H, ← mul_sub, mul_comm, map_mul]
  have hs := (M.valid.gest_sc.est M.scale).ofReal
  exact (h.tail0.times hs (.ofReal M.valid.yaw_sc)).mono (add_zero _).le

private theorem transport_identity {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (g d l j : R) (x y : V) :
    d • (x + (j * l) • y) + g • -(l • y) =
      d • x + (l * (j * d - g)) • y := by
  rw [smul_add, smul_neg, ← mul_smul, ← mul_smul, add_assoc, ← sub_eq_add_neg, ← sub_smul,
    mul_comm j l, mul_comm g l, mul_left_comm, mul_comm d j, mul_sub]

/-- The comparison field decomposes into yaw and slow propagation. -/
theorem ham_lift (M : Model D l) (g : AlphaGerm l ℝ) :
    M.tensor.ham (M.valid.sc * NB.lift D g) =
      NB.lift D (M.valid.delta g) • NB.yaw +
      (M.valid.lam * NB.lift D (M.duration g)) • M.valid.propField := by
  rw [Tensor.ham_mul, M.valid.sc_smul_ham_lift, M.valid.ham_sc, transport_identity,
    duration, map_sub, map_mul]

theorem act_lift {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (M : Model D l) (f : NGerm D l V) (g : AlphaGerm l ℝ) :
    M.tensor.act f (M.valid.sc * NB.lift D g) =
      NB.lift D (M.valid.delta g) • f.dir NB.yaw +
      (M.valid.lam * NB.lift D (M.duration g)) • f.dir M.valid.propField := by
  rw [Tensor.act_eq, ham_lift, dir_add, dir_smul, dir_smul]

end OAI.MathematicalPhysics.NewtonianGravity.Three.Cal.Model
