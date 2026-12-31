module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bow
public import OAI.NumberTheory.Langlands.Price.CompareDefs
import OAI.NumberTheory.Langlands.Price.Tangent

/-!
# Rate input to Glow
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow

open CategoryTheory UpperHalfPlane LatticeModifications.Sweep

variable {C : TriCat.{0}}

/-- The analytic bounds along the vertical line and
**uniformly horizontally**. No uniformity in the budget itself.
`P z` is price zH, in the upper half-plane. -/
structure Drive (P : ℍ → Price C) (g : ℕ) (a : Bow C) (w : ℝ) : Prop where
  pos : 0 < w
  sends (z) : (P z).Sends (P z) a.A 0
  passive : ∃ s : ℝ, 0 < s ∧ ∀ z X, (P z).Z (a.A.obj X) = s • (P z).Z X
  drift : ∃ r : ℝ, ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ z : ℍ, r ≤ δ ^ g * z.im →
    ∀ X, Drift (P z) (P z) w δ X (a.T.obj X)

namespace Drive

lemma of_clutches {X : Dial} {a : Bow X.C.triCat} {w : ℝ} {g : ℕ} {m : Meter}
    {r b : ℝ} (hw : 0 < w) (hs : ∀ z, (X.price z).Sends (X.price z) a.A 0)
    (hp : ∃ s : ℝ, 0 < s ∧ ∀ z Y, (X.price z).Z (a.A.obj Y) = s • (X.price z).Z Y)
    (hc : m.Clutches X X a.T.obj r b w) (hg : m.g ≤ g) :
    Drive X.price g a w := by
  refine ⟨hw,hs,hp,m.R * (r + |b|), ?_⟩
  intro δ h l z k
  refine hc z δ ⟨h,l,k.trans ?_⟩
  rw [mul_comm, ← Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge h l hg) z.im_pos.le

lemma stable {P : Price C} {F : C ⥤ C} {w δ : ℝ} (hw : 0 < w)
    (h₀ : 0 ≤ δ) (h₁ : δ ≤ 1) (hf : TriCat.Exact F)
    (h : ∀ X, Drift P P w δ X (F.obj X)) :
    P.Sends P F δ ∧ (∃ M, 0 < M ∧ ∀ X, P.mass (F.obj X) ≤ M * P.mass X) ∧
    ∀ X, (1 - δ) * P.mass X ≤ w * P.mass (F.obj X) := by
  have s : P.Sends P F δ := ⟨fun _ X => (h X).lower, fun _ X => (h X).upper⟩
  have m : ∀ X, P.mass (F.obj X) ≤ ((1+δ)/w) * P.mass X := by
    intro X
    rw [div_mul_eq_mul_div, le_div_iff₀ hw, mul_comm]
    exact (h X).mass
  refine ⟨s, ⟨_, by positivity, m⟩, ?_⟩
  intro X
  have b : P.BddCharge (fun X => P.Z (F.obj X)) :=
    ⟨fun _ _ _ t => P.bddCharge.charge (t.map hf), (1+δ)/w, by positivity,
     fun X => (P.norm_Z_le_mass _).trans (m X)⟩
  have t := (neg_le_abs _ |>.trans (Complex.abs_re_le_norm _)).trans
    (((b.mul w).sub P.bddCharge).norm_tangent_le (fun X => (h X).charge) X)
  rw [(b.mul w).tangent_sub P.bddCharge, P.tangent_Z, P.tangent_mul, Complex.sub_re,
    Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_re] at t
  exact le_trans (by linarith)
    (mul_le_mul_of_nonneg_left (s.tangent_le h₁ hf b X) hw.le)

variable {P : ℍ → Price C} {g : ℕ} {a : Bow C} {w : ℝ}

/-- Error used when iterating Shine j times. -/
@[expose] noncomputable def slack (j : ℕ) : ℝ := 1 / (128*j)

lemma slack_mul {j : ℕ} (h : 0 < j) : slack j * j = 1/128 := by
  unfold slack
  field_simp

lemma slack_pos {j : ℕ} (h : 0 < j) : 0 < slack j := by
  unfold slack
  positivity

lemma loss (d : Drive P g a w) : ∃ c : ℝ, ∀ j : ℕ, 0 < j →
    ∀ z : ℍ, c * j ^ g ≤ z.im →
    (P z).Sends (P z) a.T (slack j) ∧
    (∃ M, 0 < M ∧ ∀ X, (P z).mass (a.T.obj X) ≤ M * (P z).mass X) ∧
    ∀ X, (1 - slack j) * (P z).mass X ≤ w * (P z).mass (a.T.obj X) := by
  obtain ⟨r,hr⟩ := d.drift
  refine ⟨r * 128 ^ g, ?_⟩
  intro j hj z hz'
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have t : slack j ≤ 1 := by
    unfold slack
    apply one_div_le_one_div_of_le zero_lt_one (by linarith) |>.trans
    norm_num
  have b := hr (slack j) (slack_pos hj) t z (by
    unfold slack
    rw [one_div, inv_pow]
    exact (le_inv_mul_iff₀ (by positivity)).2 (by
      rw [mul_comm _ r, mul_pow, ← mul_assoc]
      exact hz'))
  exact stable d.pos (slack_pos hj).le t a.exactT b

end Drive

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Glow
