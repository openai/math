module

public import OAI.NumberTheory.ShaFiniteness.Descent.Class
import OAI.NumberTheory.ShaFiniteness.Section.Balance
import OAI.NumberTheory.ShaFiniteness.Pad.Dense

/-!
# Algebraic witnesses for local triviality

Use the common ambient field and elliptic curve model of the Sha descent.
Approximate the x-coordinate of a local point by a rational number. The chord
identity controls the choice of sign, and the distribution formula controls
the choice of a division point. Both choices descend by separation of the
finite fibers. This also works at bad primes and at primes dividing the degree.
-/

noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.LocalWitness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open scoped Classical Topology

variable {E : Geo} {w : World} {K L : Amb}

private lemma small_conjugates (E : Geo) (w : World) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ P : Pt, E.delta w P < ε →
      ∀ g : AutC, w.v (g (E.T.x P)) = w.v (E.T.x P) → E.rho w (E.auto g P) < r := by
  have hs := lt_of_lt_of_le zero_lt_one (E.one_le_slack w)
  refine ⟨r / (E.slack w * E.slack w), by positivity, fun P hp g hg => ?_⟩
  by_cases h : P = 0
  · simpa [h] using hr
  have h' : E.auto g P ≠ 0 := by simpa using h
  have hδ : E.delta w (E.auto g P) ≤ E.slack w * E.delta w P := by
    have ha := (E.delta_x w h').1
    rw [E.auto_x, hg] at ha
    have hb := (E.delta_x w h).2
    apply le_of_sq_le_sq _ (mul_nonneg hs.le (E.delta_nonneg ..))
    apply le_of_mul_le_mul_right _
      (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) (w.v (E.T.x P))))
    refine ha.trans ?_
    calc
      _ = E.slack w * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hs.le
      _ = _ := by ring
  refine (E.delta_compare w _).2.trans_lt ?_
  refine (mul_le_mul_of_nonneg_left hδ hs.le).trans_lt ?_
  rw [← mul_assoc, mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp hp

private lemma sign_of_rat_x {P : Pt} (h : P ≠ 0) {q : ℚ} (hx : E.T.x P = q) (g : AutC) :
    E.auto g P = P ∨ E.auto g P = -P := by
  apply (E.T.x_eq_iff (by simpa using h) h).mp
  rw [E.auto_x, hx, map_ratCast]

private lemma close_sign {A B : Pt} (ha : A ≠ 0) (hb : B ≠ 0)
    {ε : ℝ} (hε : 0 < ε)
    (h : w.v (E.T.x A - E.T.x B) < ε ^ 2 / (E.slack w ^ 2 * E.slack w ^ 2)) :
    E.delta w (A - B) < ε ∨ E.delta w (A + B) < ε := by
  have hs := lt_of_lt_of_le zero_lt_one (E.one_le_slack w)
  by_contra! hn
  apply ((lt_div_iff₀ (by positivity)).mp h).not_ge
  rw [mul_comm (w.v _), sq ε]
  refine (mul_le_mul hn.2 hn.1 hε.le (E.delta_nonneg ..)).trans ?_
  rw [← E.chordal w ha hb]
  have hA := E.delta_nonneg w A
  have hB := E.delta_nonneg w B
  gcongr <;> apply E.delta_le

/-- Algebraic local points approximate any local point. The estimate is uniform
over automorphisms fixing the local field on its algebraic closure. -/
private lemma approximate (hKL : K ≤ L) (hL : alg ≤ L)
    (hd : ∀ x ∈ K, ∀ r : ℝ, 0 < r → ∃ q : ℚ, w.v (x - q) < r)
    (hi : ∀ g : AutC, Fixes g K → ∀ x ∈ L, w.v (g x) = w.v x)
    {A : Pt} (ha : A ∈ Defined E K) {r : ℝ} (hr : 0 < r) :
    ∃ B ∈ Algebraic E, B ∈ Defined E K ∧ E.delta w (A - B) < r := by
  by_cases hz : A + A = 0
  · have h2 : 2 • A = 0 := by rwa [two_smul]
    exact ⟨A, grid_algebraic E 2 (mem_grid.mpr h2), ha, by simpa using hr⟩
  have hA : A ≠ 0 := by rintro rfl; simp at hz
  have ht : 0 < E.rho w (A + A) :=
    lt_of_le_of_ne (E.rho_nonneg ..) (Ne.symm ((E.rho_eq_zero ..).not.mpr hz))
  obtain ⟨ε, hε, small⟩ := small_conjugates E w (half_pos ht)
  have hs := lt_of_lt_of_le zero_lt_one (E.one_le_slack w)
  obtain ⟨q, hq⟩ := hd _ (mem_defined.mp ha).1
    ((min ε r) ^ 2 / (E.slack w ^ 2 * E.slack w ^ 2)) (by positivity)
  obtain ⟨X, hX, hx⟩ := E.T.x_surj q
  rw [← hx] at hq
  obtain ⟨B, hB, hb, near⟩ :
      ∃ B : Pt, B ≠ 0 ∧ E.T.x B = q ∧ E.delta w (A - B) < min ε r := by
    rcases close_sign hA hX (lt_min hε hr) hq with h | h
    · exact ⟨X, hX, hx, h⟩
    · exact ⟨-X, neg_ne_zero.mpr hX, by rwa [Theta.x_neg], by simpa using h⟩
  have algB : B ∈ Algebraic E := by
    apply algebraic_of_finite_orbit (Set.finite_singleton B |>.insert (-B))
    intro g _
    exact (sign_of_rat_x hB hb g).symm
  refine ⟨B, algB, ?_, (lt_min_iff.mp near).2⟩
  intro g hg
  rcases sign_of_rat_x hB hb g with e | e
  · exact e
  have hP := (Defined E L).sub_mem (Defined.mono hKL ha) (Defined.mono hL algB)
  have hn := small _ (lt_min_iff.mp near).1
  have h₁ := hn 1 (by rfl)
  have h₂ := hn g (hi g hg _ (mem_defined.mp hP).1)
  rw [E.auto_one] at h₁
  rw [map_sub, ha g hg, e] at h₂
  have h₃ := (E.rho_triangle w (A - B) (A - -B)).trans_lt (add_lt_add h₁ h₂)
  rw [show A - B + (A - -B) = A + A by abel, add_halves] at h₃
  exact (lt_irrefl _ h₃).elim

/-- A sufficiently small multiple has a small division point. The threshold
can depend on the place, the degree and the desired radius. -/
private lemma small_division (E : Geo) (w : World) (n : ℕ) [NeZero n] {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ A, E.delta w A < r → ∃ R, n • R = A ∧ E.delta w R < ε := by
  obtain ⟨D, _, _, hd⟩ := delta_distribution E n
  refine ⟨Real.exp (D w) * ∏ _ : Grid n, ε, mul_pos (Real.exp_pos _) (Finset.prod_pos
    fun _ _ => hε), fun A ha => ?_⟩
  let P := DivisibleBy.div A n
  have hp : n • P = A := DivisibleBy.div_cancel _ (NeZero.ne n)
  rw [← hp, hd] at ha
  by_contra! h
  refine ha.not_ge (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
    (fun _ _ => hε.le) fun t _ => h (P - t.val) ?_) (Real.exp_pos _).le)
  rw [smul_sub, hp, t.val_killed, sub_zero]

private lemma separation (E : Geo) (w : World) (n : ℕ) [NeZero n] :
    ∃ r : ℝ, 0 < r ∧ ∀ P, n • P = 0 → E.rho w P < r → P = 0 := by
  have h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : Grid n, E.rho w t.val < r → t.val = 0 := by
    apply eventually_all.mpr
    intro t
    by_cases ht : t.val = 0
    · exact Eventually.of_forall fun _ _ => ht
    have hp : 0 < E.rho w t.val :=
      lt_of_le_of_ne (E.rho_nonneg ..) (Ne.symm ((E.rho_eq_zero ..).not.mpr ht))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hp)] with r hr hrt
    exact (not_lt_of_ge hrt.le hr).elim
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, hr, h'⟩ := (pos.and h).exists
  exact ⟨r, hr, fun P hp => h' ⟨P, mem_grid.mpr hp⟩⟩

/-- Replace a twisted local fixed point by an algebraic one. Multiplying by the
period of the twist and translating by U gives an ordinary local point. -/
private lemma algebraic_witness (T : Twist E) (hKL : K ≤ L) (hL : alg ≤ L)
    (hd : ∀ x ∈ K, ∀ r : ℝ, 0 < r → ∃ q : ℚ, w.v (x - q) < r)
    (hi : ∀ g : AutC, Fixes g K → ∀ x ∈ L, w.v (g x) = w.v x)
    {P : Pt} (hP : T.Defined K P) :
    ∃ Q ∈ Algebraic E, T.Defined K Q := by
  let n := T.period
  have : NeZero n := ⟨T.period_pos.ne'⟩
  have hz : n • T.toClass = 0 := addOrderOf_nsmul_eq_zero _
  rw [Twist.toClass, ← map_nsmul, Twist.mkClass_eq_zero] at hz
  obtain ⟨U, hU⟩ := hz
  have hu : U ∈ Algebraic E := by
    intro g hg
    rw [← sub_eq_zero, ← Twist.boundary_apply, hU, Pi.smul_apply,
      T.defined_zero.mp T.defined_zero_alg g hg, smul_zero]
  have ha : n • P + U ∈ Defined E K := by
    intro g hg
    have h := congrFun hU g
    rw [Twist.boundary_apply, Pi.smul_apply, sub_eq_iff_eq_add] at h
    rw [map_add, map_nsmul, h, ← add_assoc, ← smul_add,
      show E.auto g P + T.coc g = P from hP g hg]
  obtain ⟨s, hs, sep⟩ := separation E w n
  obtain ⟨ε, hε, small⟩ := small_conjugates E w (half_pos hs)
  obtain ⟨r, hr, div⟩ := small_division E w n hε
  obtain ⟨B, hb, hbK, near⟩ := approximate hKL hL hd hi ha hr
  obtain ⟨R, he, hR⟩ := div _ near
  -- The n-fold multiple of P - R is B - U, hence algebraic.
  have hq : P - R ∈ Algebraic E := by
    rw [← nsmul_mem_algebraic n, smul_sub, he, show n • P - (n • P + U - B) = B - U by abel]
    exact (Algebraic E).sub_mem hb hu
  refine ⟨P - R, hq, hP.sub' ?_⟩
  have hPL := (Twist.defined_iff (T.defined_zero_alg.mono hL)).mp (hP.mono hKL)
  have hRL : R ∈ Defined E L := by
    simpa using (Defined E L).sub_mem hPL (Defined.mono hL hq)
  -- Every conjugate of R differs from R by a small n-torsion point.
  intro g hg
  apply sub_eq_zero.mp
  apply sep
  · have h := (Defined E K).sub_mem ha hbK
    rw [smul_sub, ← map_nsmul, he, h g hg, sub_self]
  · have h₁ := small R hR g (hi g hg _ (mem_defined.mp hRL).1)
    have h₂ := small R hR 1 rfl
    rw [E.auto_one] at h₂
    rw [sub_eq_add_neg]
    apply (E.rho_triangle ..).trans_lt
    rw [E.rho_neg]
    exact (add_lt_add h₁ h₂).trans_eq (add_halves _)

/-- Twisted p-adic fixed points can be taken over the algebraic numbers. -/
public theorem finitePlace (T : Twist E) {p : Nat.Primes} (e : Pad p) :
    ∃ Q ∈ Algebraic E, T.Defined (padQ e) Q := by
  refine algebraic_witness (w := .fin e) T (padQ_le e) (alg_le_padAlg e) ?_
    (fun _ hg _ hx => hg.pad_norm hx) (T.fix e)
  intro x hx r hr
  obtain ⟨y, hy⟩ := padApprox (⊥ : Amb) e (z := x) (by simpa using hx) hr
  obtain ⟨q, hq⟩ := y.property
  refine ⟨q, ?_⟩
  change ‖e (x - (q : ℂ))‖ < r
  rw [eq_ratCast] at hq
  rw [hq, map_sub, norm_sub_rev, ← map_sub]
  exact hy

private lemma norm_fixed (g : AutC) (h : ∀ x : ℝ, g x = x) (x : ℂ) :
    ‖g x‖ = ‖x‖ := by
  have hI : (g Complex.I) ^ 2 = Complex.I ^ 2 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  conv_lhs => rw [← Complex.re_add_im x, map_add, map_mul, h, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI with e | e
  · rw [e, Complex.re_add_im]
  · rw [e, ← Complex.norm_conj x]
    congr 1
    conv_rhs => rw [← Complex.re_add_im x, map_add, map_mul]
    simp

/-- Twisted real fixed points can be taken over the algebraic numbers. -/
public theorem realPlace (T : Twist E) :
    ∃ Q ∈ Algebraic E, ∀ g : AutC, (∀ x : ℝ, g x = x) → T.twist g Q = Q := by
  let K := Complex.ofRealHom.toRatAlgHom.fieldRange
  have hf (g : AutC) : Fixes g K ↔ ∀ x : ℝ, g x = x :=
    ⟨fun h x => h _ ⟨x, rfl⟩, by rintro h _ ⟨x, rfl⟩; exact h x⟩
  obtain ⟨P, hp⟩ := T.atInfinity
  have hP : T.Defined K P := fun g hg => hp g ((hf g).mp hg)
  have hd : ∀ x ∈ K, ∀ r : ℝ, 0 < r → ∃ q : ℚ, (World.inf 1).v (x - q) < r := by
    rintro _ ⟨x, rfl⟩ r hr
    obtain ⟨q,hq⟩ := Metric.denseRange_iff.mp (Rat.denseRange_cast (𝕜 := ℝ)) x r hr
    refine ⟨q, ?_⟩
    change ‖(x : ℂ) - q‖ < r
    rwa [← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm_sub]
  obtain ⟨Q, hQ, h⟩ := algebraic_witness T le_top le_top hd
    (fun g hg x _ => norm_fixed g ((hf g).mp hg) x) hP
  exact ⟨Q, hQ, fun g hg => h g ((hf g).mpr hg)⟩

end OAI.NumberTheory.ShaFiniteness.LocalWitness
