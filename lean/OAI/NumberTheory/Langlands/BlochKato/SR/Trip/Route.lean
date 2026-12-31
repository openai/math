module

public import OAI.NumberTheory.Langlands.BlochKato.SR.Single
import OAI.Analysis.Langlands.Age.Score.Kernel
import Mathlib.Tactic.LinearCombination

/-!
# Comparison along a tree

Paper 9 SR §42, propagation of comparisons. We maintain locality:
states can vary over the slot's support (after the leaves).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.BlochKato.SR

open scoped RealInnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R : Spectrum ι}
variable {D : Deck} {L : Layer R D} {w : D.X → R.M.Space}

variable {s : Slot L}

/-- Settings for a trip.

* `ℓ`: allowance for the source displacement
* `r`: controls move lengths and quadratic budget
* `z`: bound for kernel negativity
* `u`: square root of the destination surplus; for the dummy cost
* `price`: linear intercept target
-/
structure Trip (s : Slot L) (w : D.X → R.M.Space) where
  ex : Exchange L w
  ℓ : ℝ
  r : ℝ
  z : ℝ
  u : ℝ
  price : ℝ
  nh : 0 ≤ ℓ
  nz : 0 ≤ z
  nu : 0 ≤ u
  le : ℓ ≤ r
  tax (y) : s.f y ≠ 0 → -R.M.r s.f y ≤ z

namespace Trip

open Analysis.Langlands

variable (T : Trip s w)

def risk (c : ℝ) := T.u + c * T.r ^ 2

lemma risk_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ T.risk c :=
  add_nonneg T.nu (by positivity)

lemma nr : 0 ≤ T.r := T.nh.trans T.le

lemma rate (i : s.Place) {c : ℝ} (hc : 0 < c) : -R.M.r (c • s.f) i.z ≤ c * T.z := by
  rw [s.tile.test.r_smul R.valid.toSound, Pi.smul_apply, smul_eq_mul, ← mul_neg]
  exact mul_le_mul_of_nonneg_left (T.tax i.z i.pos.ne') hc.le

/-- Certified route, with cost factor K, to state Y.
This is our invariant on nodes. -/
structure Route (Y : R.Time → D.X) (K : ℝ) : Prop where
  nn : 0 ≤ K
  ride (c : ℝ) : 0 < c →
    ∃ t : Ticket s, T.ex.valid c t ∧
      c * (T.price - K * T.risk c) ≤ t.prize ∧
      ∀ i : s.Place,
        (t.st i).η (Y i.z) ≤ T.ℓ ∧
        t.toll i ≤ c * T.z * (K * T.r ^ 2 - (t.st i).γ (Y i.z))

variable {Y Y₁ Y₂ : R.Time → D.X} {K K₁ K₂ : ℝ}

lemma leaf {x y : D.X} (hm : x ∈ D.d.dom) (hd : dist x y ≤ T.ℓ) (hk : 1 ≤ K)
    (hp : T.price - K * T.u ≤ R.fare w s.f x) :
    T.Route (fun _ => y) K := by
  have hk' : 0 ≤ K := by linarith
  refine ⟨hk', ?_⟩
  intro c hc
  obtain ⟨t, h, prize, toll, hn⟩ := T.ex.solar s hc hm
  refine ⟨_, h, ?_, ?_⟩
  · rw [prize, Spectrum.fare_smul]
    apply mul_le_mul_of_nonneg_left _ hc.le
    unfold risk
    have : 0 ≤ K * (c * T.r ^ 2) := by positivity
    linear_combination hp + this

  · intro i
    have hx : (t.st i).η x = 0 := by
      have := (t.st i).discrepancy x
      rw [hn] at this
      nlinarith
    constructor
    · linarith [(t.st i).lip x y]
    · rw [toll, Pi.zero_apply]
      apply mul_nonneg (mul_nonneg hc.le T.nz)
      have := (t.st i).change x y x
      rw [hx, hn, halfDist, dist_comm y x] at this
      have hs := pow_le_pow_left₀ dist_nonneg (hd.trans T.le) 2
      nlinarith [sq_nonneg T.r]

variable {T}

lemma Route.congr (h : T.Route Y₁ K) (e : ∀ z, s.f z ≠ 0 → Y₁ z = Y z) :
    T.Route Y K := by
  refine ⟨h.nn, ?_⟩
  intro c hc
  obtain ⟨t, ht, ht', p⟩ := h.ride c hc
  refine ⟨_, ht, ht', fun i => ?_⟩
  rw [← e i.z i.pos.ne']
  exact p i

lemma Route.splice (h₁ : T.Route Y₁ K₁) (h₂ : T.Route Y₂ K₂) (hk : 0 ≤ K)
    (step : ∀ z, s.f z ≠ 0 →
      Y z = interp (Y₁ z) (Y₂ z) (1/2) ∧
      T.ℓ * dist (Y₁ z) (Y₂ z) ≤ K * T.r ^ 2 ∧
      ∀ c : ℝ, 0 < c → s.pane.Preserves (c • s.f) (Y₁ z) (Y₂ z)) :
    T.Route Y ((K₁+K₂)/2 + 2*K) := by
  have := h₁.nn
  have := h₂.nn
  refine ⟨by positivity, ?_⟩

  intro c hc
  obtain ⟨t, ht, pt, st⟩ := h₁.ride c hc
  obtain ⟨v, hv, pv, sv⟩ := h₂.ride c hc
  obtain ⟨r, hr, pr, sr⟩ := T.ex.splice hc ht hv
  refine ⟨_, hr, ?_, ?_⟩
  · linear_combination (pt + pv)/2 - pr + c * 2*K * T.risk_nonneg hc
  · intro i
    obtain ⟨e, len, pres⟩ := step i.z i.pos.ne'
    obtain ⟨d, hd, toll, hv⟩ := sr i
    obtain ⟨p, q⟩ := hv _ _ (pres c hc)
    rw [← e] at p q
    constructor
    · linarith only [p, (st i).1, (sv i).1]
    · have gain :
          (r.st i).γ (Y i.z) + d ≤
            ((t.st i).γ (Y₁ i.z) + (v.st i).γ (Y₂ i.z))/2 + 2*K * T.r ^ 2 := by
        linear_combination q +
          dist (Y₁ i.z) (Y₂ i.z) * ((st i).1 + (sv i).1) + 2 * len
      rw [toll]
      have := T.nz
      linear_combination ((st i).2 + (sv i).2)/2 + c * T.z * gain + d * T.rate i hc

/-- Local payment in a thermal move. -/
def bill (R : Spectrum ι) (g : Age R.G) (N : R.Time → ℝ) :=
  ∫ z, g z * R.M.r g z * (N z / 2) ∂TimeGroup.kappa R.G

lemma Route.pulse (h₁ : T.Route Y₁ K₁) (hk : 0 ≤ K)
    {N : R.Time → ℝ} {test} (hN : Continuous N)
    (hot : ∀ c : ℝ, 0 < c → ∃ p, s.pane.Hot (c • s.f) N p test ∧
      bill R (c • s.f) N - p ≤ c^2 * K * T.r^2)
    (step : ∀ z, s.f z ≠ 0 →
      T.ℓ * dist (Y z) (Y₁ z) ≤ K * T.r^2 ∧
      dist (Y z) (Y₁ z)^2 = N z ∧
      ∃ x, dist x (Y₁ z)^2 = N z ∧ test z x (Y z) (2 * N z)) :
    T.Route Y (2*K₁ + 2*K) := by
  have := h₁.nn
  refine ⟨by positivity, ?_⟩
  intro c hc
  obtain ⟨t, ht, pt, st⟩ := h₁.ride (2*c) (by positivity)
  obtain ⟨p, hp, loss⟩ := hot (2*c) (by positivity)
  obtain ⟨v, hv, pv, sv⟩ := T.ex.pulse hc ht hN hp
  refine ⟨_, hv, ?_, ?_⟩

  · change v.prize = (t.prize + (p - bill R ((2*c) • s.f) N))/2 at pv
    rw [pv]
    unfold risk at pt ⊢
    linear_combination (pt + loss)/2 + c * (K₁ + 2*K) * T.nu
  · intro i
    obtain ⟨len, dy, x, dx, test⟩ := step i.z i.pos.ne'
    obtain ⟨d, hd, toll, step'⟩ := sv i
    obtain ⟨p,q⟩ := step' _ _ _ test (Y i.z) (2 * N i.z) (by simp)
    constructor
    · specialize q (Y₁ i.z)
      rw [halfDist, dy, halfDist, dx] at q
      have e : N i.z/2 + N i.z/2 + N i.z - 2*N i.z = 0 := by ring
      rw [e, mul_zero, Real.sqrt_zero, add_zero] at q
      exact q.trans (st i).1
    · have change (y) (e : dist y (Y₁ i.z)^2 = N i.z) :
          (t.st i).γ y - (t.st i).γ (Y₁ i.z) ≤ N i.z/2 + K * T.r^2 := by
        have := (t.st i).change (Y₁ i.z) y (Y₁ i.z)
        rw [halfDist, e, (sq_eq_sq₀ dist_nonneg dist_nonneg).mp (e.trans dy.symm)] at this
        linear_combination this + len + dist (Y i.z) (Y₁ i.z) * (st i).1
      have gain :
          (v.st i).γ (Y i.z) + d ≤ 2 * (t.st i).γ (Y₁ i.z) + 2*K * T.r^2 := by
        linear_combination p + change _ dx + change _ dy

      rw [toll]
      have := T.nz
      linear_combination (st i).2 + c * T.z * gain + d * T.rate i hc

end Trip
end OAI.NumberTheory.Langlands.BlochKato.SR
