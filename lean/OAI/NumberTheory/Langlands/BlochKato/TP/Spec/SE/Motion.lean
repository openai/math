module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE.Packets

/-!
# Input and basic denominator signals for certificate work

A motion gives t and the input signals; frequency and order bounds at current tilt.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE


open NNReal

variable {ι σ : Type} {X Y : Sky ι} {e : Aspect} {c : ℝ≥0}
    {P : σ → Rect ι} {N : ℕ} {δ : ℝ}

/-- The signed displacement in face j corresponding to exponent coordinates w. -/
def center (w : Option ι → ℝ) : Face ι → ℝ
  | (none, _) => 0
  | (some i, true) => w (some i)
  | (some i, false) => -w (some i)

open scoped Classical in
def spike (i : Option ι) : Face ι → ℝ :=
  center (fun k => if k = i then 1 else 0)

theorem spike_le (i : Option ι) (j : Face ι) : spike i j ≤ 1 := by
  rcases j with ⟨_|_, _|_⟩ <;> simp only [spike, center] <;>
    first | split <;> norm_num | norm_num

structure Planted (X : Sky ι) (c : ℝ≥0) (e : Aspect) (N : ℕ) (δ : ℝ)
    (t : Option ι → X.R) : Prop where
  tick (i) : X.Tick c 0 (t i)
  bound (i j) : X.Bound home (normal e j) ((spike i j + δ)/N) (t i)

structure Motion (X : Sky ι) (c : ℝ≥0) (e : Aspect) (N : ℕ) (δ : ℝ)
    (t : Option ι → X.R) (P : σ → Rect ι) (x : σ → X.R) : Prop where
  plant : Planted X c e N δ t
  tick (i) : X.Tick c 0 (x i)
  bound (i j) : X.Bound home (normal e j) (walls (P i) j) (x i)

variable [Fintype ι] {t : Option ι → X.R}

/-- t-monomial. -/
def hop {R : Type*} [CommMonoid R] (t : Option ι → R) (w : Exp ι) : R :=
  ∏ i, t i ^ w i

def common {R : Type*} [CommMonoid R] (t : Option ι → R) (K N : ℕ) : R :=
  hop t (fun _ => K * N)

section
variable {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {u : Option ι → R} {v : Option ι → S}

theorem map_hop (hu : ∀ i, f (u i) = v i) (w : Exp ι) :
    f (hop u w) = hop v w := by simp only [hop, map_prod, map_pow, hu]

theorem map_common (hu : ∀ i, f (u i) = v i) (K N : ℕ) :
    f (common u K N) = common v K N :=
  map_hop f hu _

end

/-- Dimension plus one. -/
def axes (ι : Type) [Fintype ι] : ℝ := Fintype.card (Option ι)

theorem axes_pos : 0 < axes ι := by simp [axes]; positivity

theorem sum_spike (w : Option ι → ℝ) (j : Face ι) :
    ∑ i, w i * spike i j = center w j := by
  classical
  rcases j with ⟨_|_, _|_⟩ <;> simp [spike, center]

namespace Planted

theorem tick_hop (h : Planted X c e N δ t) (w : Exp ι) :
    X.Tick c 0 (hop t w) :=
  (Gauge.Cap.prod (s := Finset.univ) (fun i _ => (h.tick i).pow' (w i))).mono (by simp)

theorem tick_common (h : Planted X c e N δ t) (K : ℕ) :
    X.Tick c 0 (common t K N) :=
  h.tick_hop _

/-- Frequency bound of a hopping monomial, with error estimated from an exponent
bound. -/
theorem bound_hop (h : Planted X c e N δ t) (hp : 0 < N) (hd : 0 ≤ δ)
    {w : Exp ι} {M : ℝ} (hw : ∀ i, (w i : ℝ) ≤ M*N)
    (j : Face ι) :
    X.Bound home (normal e j) (center (fun i => w i/N) j + M*(axes ι * δ))
      (hop t w) := by
  refine (Gauge.Cap.prod (s := Finset.univ) (fun i _ => (h.bound i j).pow' (w i))).mono ?_
  rw [← sum_spike]
  calc
    _ ≤ ∑ i, (w i / (N:ℝ) * spike i j + M*δ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h₁ := (div_le_iff₀ (by positivity)).mpr (hw i)
      rw [← mul_div_assoc, mul_div_right_comm, mul_add]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h₁ hd)
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      unfold axes
      ring

theorem bound_common (h : Planted X c e N δ t) (hp : 0 < N) (hd : 0 ≤ δ)
    (K : ℕ) (j : Face ι) :
    X.Bound home (normal e j) (edges 0 0 (offset K) j + K*(axes ι * δ))
      (common t K N) := by
  have hb := h.bound_hop hp hd (M := K) (w := fun _ => K*N) (by simp) j
  have hp' : (N:ℝ) ≠ 0 := by positivity
  simp only [Nat.cast_mul, mul_div_cancel_right₀ _ hp'] at hb
  apply hb.mono
  rcases j with ⟨_|_, _|_⟩ <;> simp [center, edges, offset]

/-- Cheap bound for short hops (N large). -/
theorem bound_short (h : Planted X c e N δ t)
    (hd : δ ≤ 1) {w : Exp ι} {L : ℝ} (hw : ∀ i, (w i : ℝ) ≤ L)
    (j : Face ι) :
    X.Bound home (normal e j) (axes ι * (L*(2/N))) (hop t w) := by
  refine (Gauge.Cap.prod (s := Finset.univ) (fun i _ => (h.bound i j).pow' (w i))).mono ?_
  rw [axes, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg
    (hw i) (div_le_div_of_nonneg_right (by linarith [spike_le i j]) (by positivity))
    (by positivity) (by positivity)

end Planted
end OAI.NumberTheory.Langlands.BlochKato.TP.Spec.SE
