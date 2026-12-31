module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.RadiusBall
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Level

/-!
# Kernel and cokernel calculations comparing a gauge window with
reduction modulo prime powers

Writing L for our prime power modulus:
* the Den-torsion subgroup (`tor`) agrees with the intersection of L V
  and the ball at radius `topCut`;
* when short (e.g. for pulses of bounded relative volume), it additionally
  agrees with the ball at radius one; and L V plus the top ball covers V.

Uses purity, and for the short case, a length bound. This file includes
the derivation of these inputs from finite-stage assumptions.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands

open Filter

section

variable {R V : Type} [Ring R] [AddCommGroup V] [Module R V]
variable (hz : HZ →+* Module.End R V)

def tor : Submodule R V where
  carrier := {x | ∃ d, Den d ∧ hz d x = 0}
  zero_mem' := ⟨1, Den.one, map_zero _⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a*b, ha.mul hb, ?_⟩
    rw [map_add, map_mul, Module.End.mul_apply _ _ y, hy, map_zero, add_zero,
      ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hx, map_zero]
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [map_smul, hx, smul_zero]⟩

lemma Ball.tor_le (B : Ball R V) : tor B.hz ≤ B.b 1 := by
  rintro x ⟨a, ha, hx⟩
  rw [← B.hz_min_iff ha, hx]
  exact Submodule.zero_mem _

def Clean : Prop :=
  ∀ d, Den d → tor hz ≤ (hz d).range

def Short : Prop :=
  ∀ d, Den d → d.intReal.log ≺ₙ uf.cls unit → ⊤ ≤ (hz d).range

lemma Ball.level_cover (B : Ball R V) (hs : Short B.hz) {p : ℕ} (hp : 1 < p) :
    B.b topCut ⊔ (B.hz (Level p)).range = ⊤ := by
  obtain ⟨a, b, ha, hb, e, -, hl, hb'⟩ := Level_split hp
  refine top_unique fun x _ => ?_
  obtain ⟨w, hw⟩ := B.cover hb x
  obtain ⟨z, rfl⟩ := hs a ha hl (Submodule.mem_top (x := w))
  refine Submodule.mem_sup.mpr ⟨_, B.mono hb.one_le hb' hw, _, ⟨z, rfl⟩, ?_⟩
  rw [e, map_mul, Module.End.mul_apply, sub_add_cancel]

end

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} (T : Transfer src κ)
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]
variable {P : ∀ i, ℝ → Set (V i)}

lemma Gauge.detect (h : Gauge src P) {r : HR} {d : HZ} (hd : Den d)
    (hr : ∀ c, QP c → c*r < d.intReal) {x : T.Obj V} (hx : T.Low P r x)
    (hy : x ∈ (T.hz V d).range) :
    x = 0 := by
  obtain ⟨a, rfl, ha⟩ := hd.exists_nat
  let d := uf.cls (fun i => (a i : ℤ))
  obtain ⟨y, rfl⟩ := hy
  obtain ⟨C, v, -, hh⟩ := h
  obtain ⟨s, c, hs, -, hc, hle, hx⟩ := hx
  have hc' : uf.std C * uf.cls s < d.intReal := by
    refine lt_of_le_of_lt ?_ (hr _ ((qp_std C).mul hc))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by ultra; exact hh.mono fun _ e => zero_le_one.trans e.one_le)
  unfold d at hc'
  ultra at hc'
  simp only [Int.cast_natCast] at hc'
  rw [T.mem_set] at hx
  apply T.ext
  filter_upwards [hx, T.rep_zero (X := V), T.rep_hz (a := d) rfl y,
    T.eventually hh, T.eventually hs, T.eventually ha, T.eventually hc'] with ω x z y' h' s' a' c'
  rw [y', natCast_zsmul] at x ⊢
  rw [z]
  exact h'.detect s' a' c' _ x

lemma Gauge.detect_b (h : Gauge src P) {r : HR} {d : HZ} (hd : Den d) (h1 : 1 ≤ r)
    (hr : ∀ c, QP c → c*r < d.intReal) :
    (h.ball T).b r ⊓ (T.hz V d).range ≤ tor (T.hz V) := by
  rintro x ⟨hx, y, rfl⟩
  obtain ⟨a, ha, hx⟩ := (h.ball_mem T h1 _).mp hx
  refine ⟨a, ha, h.detect T (ha.mul hd) ?_ hx ⟨y, ?_⟩⟩
  · intro c hc
    rw [intReal_mul, mul_left_comm c]
    exact mul_lt_mul_of_pos_left (hr c hc) (lt_of_lt_of_le zero_lt_one ha.one_le)
  · rw [map_mul, Module.End.mul_apply]

lemma Gauge.level_ker (h : Gauge src P) (hc : Clean (T.hz V)) {p : ℕ} (hp : 1 < p) :
    (h.ball T).b topCut ⊓ (T.hz V (Level p)).range = tor (T.hz V) := by
  apply le_antisymm
  · refine h.detect_b T (den_Level hp) topCut_ge (fun c hc => lt_of_lt_of_le ?_ (Q_le_Level hp))
    growth [Q_space hc, den_Q.one_le]
  · exact le_inf ((h.ball T).tor_le.trans ((h.ball T).mono le_rfl topCut_ge)) (hc _ (den_Level hp))

lemma Gauge.one_eq (h : Gauge src P) (hs : Short (T.hz V)) :
    (h.ball T).b 1 = tor (T.hz V) := by
  obtain ⟨a, _, ha, -, -, hf, hl, -⟩ := Level_split (by norm_num : 1 < 2)
  have e := h.detect_b T ha le_rfl (by simpa)
  rw [top_unique (hs a ha hl), inf_top_eq] at e
  exact le_antisymm e (h.ball T).tor_le

variable (V) in
lemma Transfer.clean
    (h : ∀ᶠ i in uf.f, ∀ a b : ℕ, a*b ∣ mg i → ∀ x : V i, a • x = 0 → ∃ y, b • y = x) :
    Clean (T.hz V) := by
  rintro d hd x ⟨e, he, hx⟩
  obtain ⟨a, rfl, -⟩ := he.exists_nat
  obtain ⟨b, rfl, -⟩ := hd.exists_nat
  have e : uf.cls (fun i => ((a i * b i : ℕ) : ℤ)) =
      uf.cls (fun i => (a i : ℤ)) * uf.cls (fun i => (b i : ℤ)) := by
    ultra; simp
  have hab := (he.mul hd).dvd_M
  rw [← e] at hab
  rw [T.hz_cls, ← LinearMap.mem_ker, ← T.submodule_ker] at hx
  rw [T.hz_cls, ← T.submodule_range]
  refine T.submodule_mono ?_ hx
  filter_upwards [h, (cls_dvd _ _).mp hab] with i h' e'
  intro x hx
  change (a i : ℤ) • x = 0 at hx
  change ∃ y, (b i : ℤ) • y = x
  simp only [natCast_zsmul] at hx ⊢
  exact h' _ _ (Int.ofNat_dvd.mp e') _ hx

variable (V) in
lemma Transfer.short {v : ℕ → ℝ} (hv : Limited (uf.cls v))
    (h : ∀ᶠ i in uf.f, ∀ a : ℕ, a ∣ mg i →
      (src i).h Set.univ {x : V i | ∃ y, a • y = x} ≤ ENNReal.ofReal (v i * Real.log a)) :
    Short (T.hz V) := by
  intro d hd hl
  obtain ⟨a, rfl, ha⟩ := hd.exists_nat
  rw [T.hz_cls, ← T.submodule_range, ← T.submodule_top]
  apply T.submodule_le_iff.mpr
  have ha' : uf.cls (fun i => v i * Real.log (a i)) / uf.cls unit ≈ₙ uf.std 0 := by
    growth [hv, hl, huge_unit]
  have ht := weight_tendsto_of_approx ha'
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h, ha] with i h' ha'
  apply mul_le_mul_of_nonneg_left _ bot_le
  change (src i).h Set.univ {x : V i | ∃ y, (a i : ℤ) • y = x} ≤ _
  simp only [natCast_zsmul]
  exact h' _ ha'

end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
