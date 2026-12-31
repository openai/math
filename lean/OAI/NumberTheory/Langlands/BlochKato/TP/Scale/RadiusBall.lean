module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Gauge
import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Cover
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Scale balls from finite cap-radius gauges
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter

lemma Den.exists_nat {d : HZ} (hd : Den d) : ∃ a : ℕ → ℕ,
    uf.cls (fun i => (a i : ℤ)) = d ∧ ∀ᶠ i in uf.f, a i ∣ mg i := by
  let a := fun i => (d.rep i).toNat
  have h : uf.cls (fun i => (a i : ℤ)) = d := by
    have := hd.pos
    ultra at this
    ultra
    exact this.mono fun _ e => Int.toNat_of_nonneg e.le
  refine ⟨a, h, ?_⟩
  have := hd.dvd_M
  rw [← h] at this
  exact ((cls_dvd _ _).mp this).mono fun _ => Int.ofNat_dvd.mp

lemma qp_logmg : QP' (fun i => Real.log (mg i)) := by
  have e : uf.cls (fun i => Real.log (mg i)) = M.intReal.log := by
    unfold M; ultra; simp
  unfold QP'
  rw [e]
  exact qp_logM

private lemma logmg (i : ℕ) : 0 ≤ Real.log (mg i) :=
  Real.log_nonneg (by exact_mod_cast mg_pos i)

private lemma depth : ∃ k : ℕ → ℕ, PL' (fun i => k i) ∧
    ∀ i, Real.log (mg i) / Real.log 2 ≤ 2 ^ k i := by
  refine ⟨fun i => ⌈Real.log (Real.log (mg i) / Real.log 2 + 1) / Real.log 2⌉₊, ?_, ?_⟩
  · growth [qp_logmg, huge_N, Eventually.of_forall (f := uf.f) logmg]
  · intro i
    have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
    have := logmg i
    refine le_trans (le_add_of_nonneg_right zero_le_one) ?_
    rw [← Real.log_le_log_iff (by positivity) (by positivity), Real.log_pow, ← div_le_iff₀ hl]
    exact Nat.le_ceil _

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} (T : Transfer src κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
variable {P : ∀ i, ℝ → Set (V i)}

lemma QP'.seqMul {a b : ℕ → ℝ} (ha : QP' a) (hb : QP' b) :
    QP' (fun i => a i * b i) := by
  have e : uf.cls (fun i => a i * b i) = uf.cls a * uf.cls b := by ultra; simp
  unfold QP'
  rw [e]; exact QP.mul ha hb

lemma QP'.seqPow {a : ℕ → ℝ} {C : ℝ} (ha : QP' a) (hc : 1 ≤ C)
    (h : ∀ᶠ i in uf.f, 1 ≤ a i) : QP' (fun i => a i ^ C) := by
  growth [ha, hc, h, huge_N]

private lemma cover_ae (h : Gauge src P) {a : ℕ → ℕ}
    (ha : ∀ᶠ i in uf.f, a i ∣ mg i) :
    ∃ c : ℕ → ℝ, QP' c ∧ (∀ᶠ i in uf.f, 1 ≤ c i) ∧
    ∀ᶠ i in uf.f, (src i).h Set.univ
      {x | ∃ y : V i, x - a i • y ∈ P i (c i * a i)} ≤ 1 := by
  obtain ⟨C, v, hv, hh⟩ := h
  obtain ⟨k, hk, hk'⟩ := depth
  have hB (i : ℕ) : (1:ℝ) ≤ roof i := by
    have := le_roof i
    exact_mod_cast (by omega : 1 ≤ roof i)
  let s := fun i => C * v i * (1 + Real.log (mg i))
  let H := fun i => 2 + 2 ^ k i * s i
  have hC := hh.exists.choose_spec.one_le
  have hH : ∀ᶠ i in uf.f, 2 ≤ H i := by
    filter_upwards [hh] with i e
    have := e.nonneg
    have := logmg i
    exact le_add_of_nonneg_right (by unfold s; positivity)
  refine ⟨fun i => (C^2)^k i * (H i * roof i)^C, ?_, ?_, ?_⟩
  · have : QP' H := by dsimp [H, s]; growth [hk, hv, qp_logmg, huge_N]
    apply QP'.seqMul
    · growth [hk, hC, huge_N]
    · exact (this.seqMul qp_roof).seqPow hC
        (hH.mono fun i e => one_le_mul_of_one_le_of_one_le (by linarith) (hB i))
  · filter_upwards [hH] with i e
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ hC))
      (Real.one_le_rpow (one_le_mul_of_one_le_of_one_le (by linarith) (hB i)) (by positivity))
  · filter_upwards [hh, hH, ha] with i e he hd
    have hr (p : ℕ) (hp : p.Prime) (hd : p ∣ mg i) : (p:ℝ) ≤ roof i :=
      Nat.cast_le.mpr (hp.dvd_factorial.mp (hp.dvd_of_dvd_pow (hp.dvd_of_dvd_pow hd)))
    refine (e.cover_divisor (mg_pos i) hd he (hB i) hr (hk' i)).trans ?_
    rw [ENNReal.ofReal_le_one, ← mul_div_assoc, div_le_one (by linarith)]
    exact le_add_of_nonneg_left (by norm_num)

lemma Gauge.cover (h : Gauge src P) {d : HZ} (hd : Den d) (x : T.Obj V) :
    ∃ y, T.Low P d.intReal (x - T.hz V d y) := by
  obtain ⟨a, rfl, ha⟩ := hd.exists_nat
  let d := uf.cls (fun i => (a i : ℤ))
  obtain ⟨c, hc, hc', hh⟩ := cover_ae h ha
  have h1 : ∀ᶠ i in uf.f, 1 ≤ c i * a i := by
    filter_upwards [hc', ha] with i e g
    exact one_le_mul_of_one_le_of_one_le e
      (by exact_mod_cast Nat.pos_of_dvd_of_pos g (mg_pos i))
  let S := fun i => P i (c i * a i)
  let R := fun i => {p : V i × V i | p.1 - a i • p.2 ∈ S i}
  let B := fun i => {x | ∃ y, (x, y) ∈ R i}
  have hR : ∀ᶠ i in uf.f, (src i).Stable (R i) := by
    filter_upwards [h.stable h1] with i e
    intro m p hp
    change m • p.1 - a i • m • p.2 ∈ S i
    rw [smul_comm, ← smul_sub]
    exact e m hp
  have hB : ∀ᶠ i in uf.f, (src i).Stable (B i) := by
    filter_upwards [hR] with i e
    rintro m x ⟨y, hy⟩
    exact ⟨m • y, e m hy⟩
  have hx : x ∈ T.set B :=
    T.subset_of_le_one (Eventually.of_forall fun _ => Point.stable_univ) hB hh
      (by rw [T.set_univ]; trivial)
  obtain ⟨y, hy⟩ := T.solve R hR x hx
  refine ⟨y, fun i => c i * a i, uf.cls c, h1, ?_, hc, ?_, ?_⟩
  · ultra
    exact hc'.mono fun _ e => zero_le_one.trans e
  · ultra; simp
  · rw [T.mem_set]
    filter_upwards [T.rep_sub x (T.hz V d y), T.rep_hz (a := d) rfl y, hy] with ω h g e
    rw [h, g, natCast_zsmul]
    exact e

def Gauge.ball (h : Gauge src P) : Ball T.target.R (T.Obj V) where
  hz := T.hz V
  b := h.b T
  small hr hs hc hr' hx :=
    (h.mem_b hs).mpr (h.smudge_hz hs hc hr' ((h.mem_b hr).mp hx))
  reflect hd _ hr _ hx :=
    (h.mem_b hr).mpr (smudge_reflect hd ((h.mem_b (hd.raise hr)).mp hx))
  cover hd x := by
    obtain ⟨y, hy⟩ := h.cover T hd x
    exact ⟨y, (h.mem_b hd.one_le).mpr (smudge_of_low hy)⟩

lemma Gauge.ball_mem (h : Gauge src P) {r : HR} (hr : 1 ≤ r) (x : T.Obj V) :
    x ∈ (h.ball T).b r ↔ T.Smudge P r x :=
  h.mem_b hr

variable {W : ℕ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]

lemma Gauge.ball_map {P' : ∀ i, ℝ → Set (W i)}
    (h : Gauge src P) (h' : Gauge src P')
    {f : ∀ i, V i →ₗ[(src i).R] W i} {l : ℕ → ℝ}
    (hl : ∀ᶠ i in uf.f, 1 ≤ l i)
    (hf : ∀ᶠ i in uf.f, ∀ t : ℝ, 1 ≤ t →
      (src i).h (P i t) (f i ⁻¹' P' i (l i * t)) ≤ 1)
    {d : HZ} (hd : Den d) {c : HR} (hc : QP c) (hle : uf.cls l ≤ c*d.intReal) :
    (h.ball T).Map (h'.ball T) d (T.lin f) where
  den := hd
  comm := T.lin_hz f
  bound {r} hr _ hx :=
    h.b_map h' hl hf hr (hd.raise hr) hc
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle (zero_le_one.trans hr)) hx

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
