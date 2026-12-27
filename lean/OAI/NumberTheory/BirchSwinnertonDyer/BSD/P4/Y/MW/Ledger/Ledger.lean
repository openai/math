module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW.Scroll.Beat

/-!
# Coarse and sharp budgets per unit of depth
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 40000

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW

open Common P2 Filter
open scoped Classical

variable {M : Dyad} {I : Type} {R : Grid M Ω I}
variable {K : Type} [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]

namespace Ledger

open Scroll

/-- Coarse selectors: same family in all venues. -/
def Works [Fintype I] (R : Grid M Ω I) (G : Set (Set I)) : Prop :=
  ∀ (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
    (e : Ω →+* K) (D : Bud K) b, D.Disc M b → b⁻¹ ≤ ‖D.δ‖ →
    (R.map e).Plays D b (b^64) G

/-- In the coarse regime, the disc needed to keep the bill at c. -/
def Backed (K : Type) [NontriviallyNormedField K] [Algebra ℚ K] [Venue K]
    (M : Dyad) (c : ℝ) : Prop :=
  ∀ ζ, 0 < ζ →
    ∃ (D : Bud K) (b : ℝ), D.Disc M b ∧ b⁻¹ ≤ ‖D.δ‖ ∧
      b⁻¹ ≤ ‖M.m * D.δ‖ ∧ ‖M.m * D.δ‖ ≤ b ∧ 2368 * Real.log b ≤ c + ζ

lemma Backed.offers [Fintype I] {G} {c} (h : Backed K M c) (works : Works R G)
    (e : Ω →+* K) : Offers R G e True c := by
  intro ζ hζ
  obtain ⟨D, b, d, cheap, lo, hi, cost⟩ := h ζ hζ
  have hp := zero_lt_one.trans d.one_lt
  have le : b ≤ b^64 := le_self_pow₀ d.one_lt.le (by decide)
  refine ⟨D, b, b^64, ⟨d, le, (inv_anti₀ hp le).trans lo, hi.trans le⟩,
    works _ e D b d cheap, fun _ => (inv_le_of_inv_le₀ hp cheap).trans le, ?_⟩
  rw [Real.log_pow, Nat.cast_ofNat]
  linarith

/-- At infinity the sharp selectors need only work in a single venue. -/
def Sharp (M : Dyad) (c : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (R : Grid M Ω I) (e : Ω →+* ℂ),
    ∃ G, Separates G ∧ Offers R G e False c

private lemma m_ge (M : Dyad) : 1 ≤ (M.m : ℝ) := by
  exact_mod_cast (show 1 ≤ M.m from M.m_pos)

private lemma prepared (air : Airborne) :
    ∃ b, 4 ≤ b ∧ ∀ M, ∃ D : Bud ℂ, D.Draft M b ∧ M.m * ‖D.δ‖ ≤ b := by
  obtain ⟨⟨a, ap, polar⟩, b, b4, h⟩ := air
  have bp : 0 < b := by linarith
  let C := max b (Real.sqrt (b*a*b^2))
  have le : b ≤ C := le_max_left ..
  refine ⟨C, b4.trans le, fun M => ?_⟩
  obtain ⟨D, d⟩ := h M
  refine ⟨D, ⟨d.toDisc.mono le, (inv_anti₀ bp le).trans d.lower, ?_, ?_⟩, ?_⟩
  · intro t ht
    exact (d.rad_lo t ht).trans (mul_le_mul_of_nonneg_right le
      (mul_nonneg (Nat.cast_nonneg _) (rad_nonneg _)))
  · intro t ht
    exact (d.rad_hi t ht).trans (mul_le_mul_of_nonneg_right le (norm_nonneg _))
  · refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_max_right ..)
    have e : ‖D.δ‖^2 ≤ b * g (D.put 1) := d.edge 1 (by simp)
    have high := d.rad_hi 1 (by simp)
    rw [norm_one, mul_one] at high
    rw [mul_pow]
    calc
      _ ≤ (M.m:ℝ)^2 * (b * (a * rad (D.put 1)^2)) :=
        mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left
          (polar _).2.1 bp.le)) (sq_nonneg _)
      _ = b*a*(M.m * rad (D.put 1))^2 := by ring
      _ ≤ _ := by
        have := rad_nonneg (D.put 1)
        gcongr

private lemma arch (air : Airborne) (heat : Heated) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 < d ∧ ∀ M, Sharp M c ∧ Backed ℂ M (c+d*M.a) := by
  obtain ⟨b, b4, h⟩ := prepared air
  obtain ⟨C, bc, hC⟩ := heat b b4
  have bp : 0 < b := by linarith
  have cl := Real.log_nonneg (show 1 ≤ C by linarith)
  refine ⟨2368 * Real.log C, 2368 * Real.log 2, by positivity, by positivity, fun M => ?_⟩
  obtain ⟨D, d, hi⟩ := h M
  have n : ‖M.m * D.δ‖ = M.m * ‖D.δ‖ := by simp
  constructor
  · intro I _ R e
    obtain ⟨G, sep, plays⟩ := hC D d (R.map e)
    refine ⟨G, sep, fun ζ hζ =>
      ⟨D, b, C, ⟨d.toDisc, bc, ?_, ?_⟩, plays, False.elim, by linarith⟩⟩
    · rw [n]
      exact (inv_anti₀ bp bc).trans d.lower
    · rw [n]
      exact hi.trans bc
  · intro ζ hζ
    have mp := zero_lt_one.trans_le (m_ge M)
    have le : b ≤ b*M.m := le_mul_of_one_le_right bp.le (m_ge M)
    refine ⟨D, b*M.m, d.toDisc.mono le, ?_, ?_, n ▸ hi.trans le, ?_⟩
    · rw [mul_inv_rev]
      exact (inv_mul_le_iff₀ mp).mpr d.lower
    · rw [n]
      exact (inv_anti₀ bp le).trans d.lower
    · rw [Real.log_mul bp.ne' mp.ne', Dyad.m, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      linarith [Real.log_le_log bp bc]

private lemma odd {p : Nat.Primes} (hp : p.val ≠ 2) (c : ℝ)
    (h : ∀ ζ : ℝ, 0 < ζ → ∃ (D : Bud (Cp p)) (b : ℝ),
      D.Disc M b ∧ b⁻¹ ≤ ‖D.δ‖ ∧ 2368 * Real.log b ≤ c + ζ) :
    Backed (Cp p) M c := by
  have htwo : ‖(2:Cp p)‖ = 1 := by
    have e := norm_algebraMap' (Cp p) ((2:ℕ) : ℚ_[p.val])
    rw [Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes p.prop Nat.prime_two).mpr hp)] at e
    simpa only [map_ofNat, Nat.cast_ofNat] using e
  intro ζ hζ
  obtain ⟨D, b, d, lo, rate⟩ := h ζ hζ
  refine ⟨D, b, d, lo, ?_, ?_, rate⟩ <;>
    rw [norm_mul, Dyad.m, Nat.cast_pow, Nat.cast_ofNat, norm_pow, htwo, one_pow, one_mul]
  · exact lo
  · exact d.small.trans d.one_lt.le

private lemma warm (r : Reeds) : ∀ᶠ p in cofinite, ∀ M, Backed (Cp p) M 0 := by
  filter_upwards [r.cheap, eventually_cofinite_ne p2] with p hp pne M
  refine odd (fun h => pne (Subtype.ext h)) _ (fun ζ hζ => ?_)
  obtain ⟨D, d, lo⟩ := hp (Real.exp (ζ/2368)) (Real.one_lt_exp_iff.mpr (by positivity)) M
  exact ⟨D, _, d, lo, by rw [Real.log_exp]; linarith⟩

private lemma two (r : Reeds) (p : Nat.Primes) (hp : p.val = 2) :
    ∃ c d : ℝ, 0 ≤ c ∧ 0 < d ∧ ∀ M, Backed (Cp p) M (c+d*M.a) := by
  have htwo : ‖(2:Cp p)‖ = (2:ℝ)⁻¹ := by
    have e := norm_algebraMap' (Cp p) (p.val : ℚ_[p.val])
    rw [Padic.norm_p] at e
    rw [map_natCast] at e
    simpa only [hp, Nat.cast_ofNat] using e
  obtain ⟨B, a, hB, r⟩ := r.two p hp
  have := Real.log_nonneg hB.le
  have bp := zero_lt_one.trans hB
  refine ⟨2368 * Real.log B, 2368 * (a+1) * Real.log 2,
    by positivity, by positivity, fun M ζ hζ => ?_⟩
  obtain ⟨D, d, lo⟩ := r M
  let b := B * M.m^a
  have mp := zero_lt_one.trans_le (m_ge M)
  have le : b ≤ b*M.m := le_mul_of_one_le_right (by unfold b; positivity) (m_ge M)
  have scale : ‖(M.m:Cp p)‖ = (M.m:ℝ)⁻¹ := by simp [Dyad.m, htwo]
  refine ⟨D, b*M.m, d.mono le,
    (inv_anti₀ (zero_lt_one.trans d.one_lt) le).trans lo, ?_, ?_, ?_⟩
  · rw [norm_mul, scale, mul_inv_rev]
    exact mul_le_mul_of_nonneg_left lo (by positivity)
  · rw [norm_mul, scale]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (m_ge M))) ?_
    exact d.small.trans (d.one_lt.le.trans le)
  · unfold b
    rw [Real.log_mul (by positivity) mp.ne', Real.log_mul bp.ne' (by positivity),
        Real.log_pow, Dyad.m, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    linarith

def bump (d : ℝ) (M : Dyad) :=
  (Finsupp.single (.finite (ratPlace p2)) (d * M.a) : Place ℚ →₀ ℝ)

private lemma finite_ready (r : Reeds) :
    ∃ (d : ℝ) (_ : 0 < d) (b : Nat.Primes → ℝ),
      0 ≤ b ∧ (Function.support b).Finite ∧
      ∀ p M, Backed (Cp p) M (b p + bump d M (.finite (ratPlace p))) := by
  obtain ⟨C, d, hC, hd, ht⟩ := two r p2 rfl
  let free p := p ≠ p2 ∧ ∀ M, Backed (Cp p) M 0
  have hw (p : Nat.Primes) :
      ∃ c, 0 ≤ c ∧ (free p → c = 0) ∧
        ∀ M, Backed (Cp p) M (c + bump d M (.finite (ratPlace p))) := by
    by_cases e : p = p2
    · subst p
      refine ⟨C, hC, fun h => (h.1 rfl).elim, fun M => ?_⟩
      rw [bump, Finsupp.single_eq_same]
      exact ht M
    simp only [bump, Finsupp.single_eq_of_ne
      (show (Place.finite (ratPlace p)) ≠ Place.finite (ratPlace p2) from
        fun h => e (Place.finite.inj h)), add_zero]
    by_cases hf : free p
    · exact ⟨_, le_rfl, fun _ => rfl, hf.2⟩
    obtain ⟨b, hb, H⟩ := r.fixed p (fun h => e (Subtype.ext h))
    have hc := mul_nonneg (show (0:ℝ) ≤ 2368 by norm_num) (Real.log_nonneg hb.le)
    refine ⟨_, hc, fun h => (hf h).elim, fun M => odd (fun h => e (Subtype.ext h)) _ ?_⟩
    intro ε hε
    obtain ⟨D, hd1, hd2⟩ := H M
    exact ⟨D, _, hd1, hd2, le_add_of_nonneg_right hε.le⟩
  choose b lo hw hb using hw
  refine ⟨d, hd, b, lo, ?_, hb⟩
  have : ∀ᶠ p in cofinite, b p = 0 := by
    filter_upwards [warm r, eventually_cofinite_ne p2] with p hp he
    exact hw p ⟨he, hp⟩
  exact eventually_cofinite.mp this

def due (f : Fare) (M : Dyad) : Place ℚ →₀ ℝ :=
  f.base + bump f.slope M

/-- The coarse price: same as sharp away from infinity;
at infinity an additional multiple of the dyadic exponent. -/
def coarse (f : Fare) (d : ℝ) (M : Dyad) : Place ℚ →₀ ℝ :=
  due f M + Finsupp.single (.infinite ratInf) (d*M.a)

lemma coarse_finite (f : Fare) (d : ℝ) (M : Dyad) (p : FPlace ℚ) :
    coarse f d M (.finite p) = due f M (.finite p) := by
  rw [coarse, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), add_zero]

def Budget (f : Fare) (d : ℝ) (M : Dyad) : Prop :=
  Sharp M (due f M (.infinite ratInf)) ∧
  Backed ℂ M (coarse f d M (.infinite ratInf)) ∧
  ∀ p, Backed (Cp p) M (coarse f d M (.finite (ratPlace p)))

lemma reserve (r : Reeds) (air : Airborne) (heat : Heated) :
    ∃ (f : Fare) (d : ℝ), 0 < d ∧ ∀ M, Budget f d M := by
  obtain ⟨d, hd, b, lo, hf, hb⟩ := finite_ready r
  obtain ⟨c, D, hc, hD, hA⟩ := arch air heat
  let base (v : Place ℚ) := match v with
    | .infinite _ => c
    | .finite p => b p
  have hfin : (Function.support base).Finite := by
    apply ((hf.image fun p => Place.finite (ratPlace p)).insert (Place.infinite ratInf)).subset
    rintro (_ | _) hv
    · exact .inr ⟨_, hv, rfl⟩
    · exact .inl rfl
  let f : Fare :=
    ⟨Finsupp.ofSupportFinite base hfin, fun | .infinite _ => hc | .finite p => lo p, d, hd⟩
  refine ⟨f, D, hD, fun M => ?_⟩
  have eq : due f M (.infinite ratInf) = c := by
    rw [due, bump, Finsupp.add_apply, Finsupp.single_eq_of_ne (by simp), add_zero]
    rfl
  refine ⟨?_, ?_, fun p => ?_⟩
  · rw [eq]; exact (hA M).1
  · rw [coarse, Finsupp.add_apply, Finsupp.single_eq_same, eq]; exact (hA M).2
  · rw [coarse_finite]; exact hb p M

lemma Budget.global [Fintype I] {G f d} (h : Budget f d M)
    (sep : Separates G) (works : Works R G) :
    Global R G (coarse f d M) :=
  ⟨sep, h.2.1.offers works, fun p => (h.2.2 p).offers works⟩

lemma due_nonneg (f : Fare) (M : Dyad) : 0 ≤ due f M :=
  add_nonneg f.nonneg (Finsupp.single_nonneg.mpr (mul_nonneg f.slope_pos.le (Nat.cast_nonneg _)))

lemma coarse_nonneg (f : Fare) {d : ℝ} (hd : 0 < d) (M : Dyad) : 0 ≤ coarse f d M :=
  add_nonneg (due_nonneg f M) (Finsupp.single_nonneg.mpr (mul_nonneg hd.le (Nat.cast_nonneg _)))

/-- Multiply the sharp rate by the intersection count to pay for all selectors. -/
def finalFare (f : Fare) : Fare :=
  ⟨(8:ℝ) • f.base, fun v => mul_nonneg (by norm_num) (f.nonneg v),
    8*f.slope, mul_pos (by norm_num) f.slope_pos⟩

lemma final_bill (f : Fare) (M : Dyad) (u : ℚ) (v) :
    (finalFare f).bill M u v = 8 * ((u:ℝ) * due f M v) := by
  rw [Fare.bill, due, bump]
  by_cases h : v = .finite (ratPlace p2)
  · simp [finalFare, h]; ring
  · simp [finalFare, Finsupp.single_eq_of_ne h]; ring

end Ledger
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Y.MW
