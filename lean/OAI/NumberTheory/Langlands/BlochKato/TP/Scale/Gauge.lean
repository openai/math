module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Transfer
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Radius
public import OAI.NumberTheory.Langlands.BlochKato.TP.Scale.Ball

/-!
# Transferred radius gauges

`Low r`: radius ≤ r up to QP factors. `Smudge r`: after multiplication
by some denominator d, low at radius dr. Both used at r ≥ 1.
-/

open OAI.NumberTheory.Langlands.BlochKato

variable {epochIndex : Unit} [epoch : TP.Epoch epochIndex]

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Scale

open Filter

variable {src : ℕ → Point} {κ : ℕ → Cardinal.{0}} {T : Transfer src κ}
variable {V : ℕ → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module (src i).R (V i)]

variable (src) in
/-- A family of gauges with QP total volume. -/
def Gauge (P : ∀ i, ℝ → Set (V i)) : Prop :=
  ∃ (C : ℝ) (v : ℕ → ℝ), QP' v ∧
    ∀ᶠ i in uf.f, Radius (src i) (mg i) (v i) C (P i)

variable (T) in
def Transfer.Low (P : ∀ i, ℝ → Set (V i)) (r : HR) (x : T.Obj V) : Prop :=
  ∃ (s : ℕ → ℝ) (c : HR), (∀ᶠ i in uf.f, 1 ≤ s i) ∧ 0 ≤ c ∧ QP c ∧
    uf.cls s ≤ c*r ∧ x ∈ T.set (fun i => P i (s i))

variable (T) in
def Transfer.Smudge (P : ∀ i, ℝ → Set (V i)) (r : HR) (x : T.Obj V) : Prop :=
  ∃ d, Den d ∧ T.Low P (d.intReal*r) (T.hz V d x)

namespace Gauge

variable {W : ℕ → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module (src i).R (W i)]
variable {P : ∀ i, ℝ → Set (V i)} {P' : ∀ i, ℝ → Set (W i)}
variable {r r' c : HR} {x y : T.Obj V}

lemma stable (h : Gauge src P) {s : ℕ → ℝ} (hs : ∀ᶠ i in uf.f, 1 ≤ s i) :
    ∀ᶠ i in uf.f, (src i).Stable (P i (s i)) := by
  obtain ⟨C, v, -, hh⟩ := h
  exact (hh.and hs).mono fun _ e => e.1.stable e.2

variable (T) in
lemma low_zero (h : Gauge src P) (hr : 1 ≤ r) : T.Low P r 0 := by
  obtain ⟨C, v, -, hh⟩ := h
  refine ⟨fun _ => 1, 1, Eventually.of_forall fun _ => le_rfl, zero_le_one, qp_one, ?_, ?_⟩
  · rw [one_mul]
    exact le_trans (by ultra; simp) hr
  · rw [T.mem_set]
    filter_upwards [T.rep_zero (X := V), T.eventually hh] with ω e he
    rw [e]
    exact he.zero

lemma low_smul (h : Gauge src P) (hx : T.Low P r x) (m : T.target.M) :
    T.Low P r (m • x) := by
  obtain ⟨s, c, hs, hc, hq, hl, hx⟩ := hx
  exact ⟨s, c, hs, hc, hq, hl, T.stable_set (h.stable hs) m hx⟩

lemma low_add (h : Gauge src P) (hx : T.Low P r x) (hy : T.Low P r y) :
    T.Low P r (x+y) := by
  obtain ⟨C, v, -, hh⟩ := h
  obtain ⟨s, c, hs, hc, hq, hl, hx⟩ := hx
  obtain ⟨s', c', hs', hc', hq', hl', hy⟩ := hy
  have hC : 0 ≤ uf.std C := by
    ultra; exact hh.mono fun _ e => zero_le_one.trans e.one_le
  refine ⟨fun i => C*(s i + s' i), uf.std C*(c+c'), ?_, by positivity,
    (qp_std C).mul (hq.add hq'), ?_, ?_⟩
  · filter_upwards [hh, hs, hs'] with i e a b
    exact one_le_mul_of_one_le_of_one_le e.one_le (by linarith)
  · rw [mul_assoc, add_mul]
    exact le_trans (by ultra; simp) (mul_le_mul_of_nonneg_left (add_le_add hl hl') hC)
  · rw [T.mem_set] at hx hy ⊢
    filter_upwards [T.rep_add x y, hx, hy, T.eventually hh, T.eventually hs, T.eventually hs']
      with ω e x' y' hw a b
    rw [e]
    exact hw.add (by linarith) (hw.mono a (by linarith) x') (hw.mono b (by linarith) y')

lemma low_read (h' : Gauge src P') {z : T.Obj W} {l : ℕ → ℝ}
    (hl : ∀ᶠ i in uf.f, 1 ≤ l i)
    (hf : ∀ᶠ ω in T.env, ∀ t : ℝ, 1 ≤ t → T.rep x ω ∈ P (T.idx ω) t →
      (src (T.idx ω)).Force 1 (fun m => m • T.rep z ω ∈ P' (T.idx ω) (l (T.idx ω) * t)))
    (hr' : 1 ≤ r') (hc : QP c) (hr : uf.cls l * r ≤ c*r')
    (hx : T.Low P r x) :
    T.Low P' r' z := by
  obtain ⟨s, b, hs, hb, hq, hs', hx⟩ := hx
  have hs'' := (hl.and hs).mono fun _ e => one_le_mul_of_one_le_of_one_le e.1 e.2
  refine ⟨fun i => l i * s i, b*|c|, hs'', by positivity, hq.mul ?_, ?_, ?_⟩
  · simpa only [QP, abs_abs] using hc
  · calc
      _ ≤ uf.cls l * uf.cls s := by ultra; simp
      _ ≤ uf.cls l * (b*r) :=
          mul_le_mul_of_nonneg_left hs' (by ultra; exact hl.mono fun _ e => zero_le_one.trans e)
      _ = b * (uf.cls l * r) := mul_left_comm ..
      _ ≤ b * (|c| * r') := mul_le_mul_of_nonneg_left (hr.trans
        (mul_le_mul_of_nonneg_right (le_abs_self c) (zero_le_one.trans hr'))) hb
      _ = _ := (mul_assoc ..).symm
  · refine T.reflect_force (h'.stable hs'') ?_
    rw [T.mem_set] at hx
    filter_upwards [hf, T.eventually hs, hx] with ω h e hx using h _ e hx

lemma low_map (h' : Gauge src P')
    {f : ∀ i, V i →ₗ[(src i).R] W i} {l : ℕ → ℝ}
    (hl : ∀ᶠ i in uf.f, 1 ≤ l i)
    (hf : ∀ᶠ i in uf.f, ∀ t : ℝ, 1 ≤ t →
      (src i).h (P i t) (f i ⁻¹' P' i (l i * t)) ≤ 1)
    (hr' : 1 ≤ r') (hc : QP c) (hr : uf.cls l * r ≤ c*r')
    (hx : T.Low P r x) :
    T.Low P' r' (T.lin f x) := by
  refine h'.low_read hl ?_ hr' hc hr hx
  filter_upwards [T.eventually hf, T.rep_lin f x] with ω e g
  intro t ht hx
  refine (Point.Force.of_h zero_le_one ((e t ht).trans ENNReal.ofReal_one.ge) hx).imp ?_
  intro m hm
  rw [g, ← (src _).equivar_linearMap]
  exact hm

lemma low_hz (h : Gauge src P) {a : HZ} (hr' : 1 ≤ r') (hc : QP c)
    (hr : |a.intReal| * r ≤ c*r') (hx : T.Low P r x) :
    T.Low P r' (T.hz V a x) := by
  by_cases ha : a = 0
  · simpa [ha] using h.low_zero T hr'
  obtain ⟨C, v, -, hh⟩ := id h
  have ha' : ∀ᶠ i in uf.f, a.rep i ≠ 0 := by ultra at ha; exact ha
  rw [← a.cls_rep, T.hz_cls]
  refine h.low_map (l := fun i => C * |(a.rep i : ℝ)|) ?_ ?_
    hr' ((qp_std C).mul hc) ?_ hx
  · filter_upwards [hh, ha'] with i e g
    refine one_le_mul_of_one_le_of_one_le e.one_le ?_
    exact_mod_cast (show (1:ℤ) ≤ |a.rep i| by have := abs_pos.mpr g; omega)
  · filter_upwards [hh, ha'] with i e g
    intro t ht
    rw [(e.stable ht).h_subset]
    · exact zero_le_one
    · exact fun _ => e.zsmul ht _ g
  · rw [show uf.cls _ = uf.std C * |a.intReal| by ultra; simp, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hr (by ultra; exact hh.mono fun _ e => zero_le_one.trans e.one_le)

lemma low_neg (h : Gauge src P) (hr : 1 ≤ r) (hx : T.Low P r x) :
    T.Low P r (-x) := by
  simpa using h.low_hz (a := -1) hr qp_one (by ultra; simp) hx

lemma low_expand (h : Gauge src P) (hr : 1 ≤ r) {a : HZ} (ha : Den a) (hx : T.Low P r x) :
    T.Low P (a.intReal*r) (T.hz V a x) :=
  h.low_hz (ha.raise hr) qp_one
    (by rw [abs_of_nonneg (zero_le_one.trans ha.one_le), one_mul]) hx

lemma smudge_of_low (hx : T.Low P r x) : T.Smudge P r x :=
  ⟨1, Den.one, by simpa [intReal_one]⟩

lemma smudge_sub (h : Gauge src P) (hr : 1 ≤ r)
    (hx : T.Smudge P r x) (hy : T.Smudge P r y) :
    T.Smudge P r (x - y) := by
  obtain ⟨a, ha, hx⟩ := hx
  obtain ⟨b, hb, hy⟩ := hy
  refine ⟨a*b, ha.mul hb, ?_⟩
  rw [map_sub, sub_eq_add_neg]
  apply h.low_add
  · rw [mul_comm a b, map_mul, Module.End.mul_apply, intReal_mul, mul_assoc]
    exact h.low_expand (ha.raise hr) hb hx
  · apply h.low_neg ((ha.mul hb).raise hr)
    rw [map_mul, Module.End.mul_apply, intReal_mul, mul_assoc]
    exact h.low_expand (hb.raise hr) ha hy

private lemma raise {a : HZ} {v : HR} (ha : Den a)
    (hr : v*r ≤ c*r') : v*(a.intReal*r) ≤ c*(a.intReal*r') := by
  rw [mul_left_comm v, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left hr (zero_le_one.trans ha.one_le)

lemma smudge_map (h' : Gauge src P')
    {f : ∀ i, V i →ₗ[(src i).R] W i} {l : ℕ → ℝ}
    (hl : ∀ᶠ i in uf.f, 1 ≤ l i)
    (hf : ∀ᶠ i in uf.f, ∀ t : ℝ, 1 ≤ t →
      (src i).h (P i t) (f i ⁻¹' P' i (l i * t)) ≤ 1)
    (hr' : 1 ≤ r') (hc : QP c) (hr : uf.cls l * r ≤ c*r')
    (hx : T.Smudge P r x) :
    T.Smudge P' r' (T.lin f x) := by
  obtain ⟨a, ha, hx⟩ := hx
  refine ⟨a, ha, ?_⟩
  rw [← T.lin_hz]
  exact h'.low_map hl hf (ha.raise hr') hc (raise ha hr) hx

lemma smudge_hz (h : Gauge src P) {a : HZ} (hr' : 1 ≤ r') (hc : QP c)
    (hr : |a.intReal| * r ≤ c*r') (hx : T.Smudge P r x) :
    T.Smudge P r' (T.hz V a x) := by
  obtain ⟨b, hb, hx⟩ := hx
  refine ⟨b, hb, ?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_comm b, map_mul, Module.End.mul_apply]
  exact h.low_hz (hb.raise hr') hc (raise hb hr) hx

lemma smudge_reflect {d : HZ} (hd : Den d)
    (hx : T.Smudge P (d.intReal*r) (T.hz V d x)) :
    T.Smudge P r x := by
  obtain ⟨a, ha, hx⟩ := hx
  refine ⟨a*d, ha.mul hd, ?_⟩
  rwa [map_mul, Module.End.mul_apply, intReal_mul, mul_assoc]

variable (T) in
def b (h : Gauge src P) (r : HR) : Submodule T.target.R (T.Obj V) :=
  Point.Stable.submodule (A := {x | T.Smudge P (max r 1) x}) (by
    rintro m x ⟨a, ha, hx⟩
    refine ⟨a, ha, ?_⟩
    rw [T.target.equivar_linearMap (T.hz V a)]
    exact h.low_smul hx m)
    (smudge_of_low (h.low_zero T (le_max_right ..)))
    (fun _ hx _ => h.smudge_sub (le_max_right ..) hx)

lemma mem_b (h : Gauge src P) (hr : 1 ≤ r) :
    x ∈ h.b T r ↔ T.Smudge P r x := by
  change T.Smudge P (max r 1) x ↔ _
  rw [max_eq_left hr]

lemma b_map (h : Gauge src P) (h' : Gauge src P')
    {f : ∀ i, V i →ₗ[(src i).R] W i} {l : ℕ → ℝ}
    (hl : ∀ᶠ i in uf.f, 1 ≤ l i)
    (hf : ∀ᶠ i in uf.f, ∀ t : ℝ, 1 ≤ t →
      (src i).h (P i t) (f i ⁻¹' P' i (l i * t)) ≤ 1)
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (hc : QP c) (hle : uf.cls l * r ≤ c*r')
    (hx : x ∈ h.b T r) :
    T.lin f x ∈ h'.b T r' :=
  (h'.mem_b hr').mpr (h'.smudge_map hl hf hr' hc hle ((h.mem_b hr).mp hx))

lemma b_read (h : Gauge src P) (h' : Gauge src P') {z : T.Obj W} {l : ℕ → ℝ}
    (hl : ∀ᶠ i in uf.f, 1 ≤ l i)
    (hf : ∀ᶠ ω in T.env, ∀ (a : ℤ) (t : ℝ), 1 ≤ t → a • T.rep x ω ∈ P (T.idx ω) t →
      (src (T.idx ω)).Force 1
        (fun m => m • a • T.rep z ω ∈ P' (T.idx ω) (l (T.idx ω) * t)))
    (hr : 1 ≤ r) (hr' : 1 ≤ r') (hc : QP c) (hle : uf.cls l * r ≤ c*r')
    (hx : x ∈ h.b T r) :
    z ∈ h'.b T r' := by
  obtain ⟨d, hd, hx⟩ := (h.mem_b hr).mp hx
  refine (h'.mem_b hr').mpr ⟨d, hd, h'.low_read hl ?_ (hd.raise hr') hc (raise hd hle) hx⟩
  filter_upwards [hf, T.rep_hz d.cls_rep x, T.rep_hz d.cls_rep z] with ω e ex ez
  rw [ex, ez]
  exact e _

end Gauge
end OAI.NumberTheory.Langlands.BlochKato.TP.Scale
