module

public import OAI.NumberTheory.BSD.C04.Small.Shift

/-!
## Comparing local metric and coordinates via a single orbit

We use all n² translates of one section `f`. If coordinates on these
obey a bound in terms of the sup metric, coordinates on *all* sections
obey that bound with an extra factor of n, by the resolution identity.

We use this both at infinity for peak sections and at finite places for
the base extension problem: how to promote a bound for **rational**
sections to a bound for all sections? We make rational sections by
summing translates of a fixed rational section with Galois-compatible
coefficients. Testing power sums suffices for an individual coordinate
bound on each translate up to an extra factor n².
-/

noncomputable section

namespace OAI.NumberTheory.BSD.AG.UnaryShift

open RankCircuits RankCircuits.EC ShaFiniteness Module Filter

variable {E : Geo} {n : ℕ}

local notation "S" => Sects E 1 n
local notation "N" => supS E n

public lemma orbit [NeZero n] (w : World)
    (hle : ∀ (f : S) P, feeS E 1 n w f P ≤ N w f)
    (f : S) (hf : 0 < N w f) (L : S →ₗ[ℂ] ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ t : Grid n, w.v (L (shift E t f)) ≤ B * N w f)
    (x : S) :
    w.v (L x) ≤ (n * B) * N w x := by
  have e : ((n * L x) • f : S) = ∑ t : Grid n, L (shift E t f) • (shift E t).symm x := by
    ext P
    have r := congrArg L (resolve E P x f)
    simpa [Finset.sum_apply, mul_comm, mul_left_comm, mul_assoc] using r
  have hx := (feeS_nonneg ..).trans (hle x 0)
  have hh : w.v n * w.v (L x) * N w f ≤
      w.loss ((n : ℝ) ^ 2) * (B * N w f * N w x) := by
    rw [← map_mul]
    unfold supS
    rw [Real.mul_iSup_of_nonneg (w.v.nonneg _)]
    refine ciSup_le fun P => ?_
    rw [← feeS_smul]
    change feeS E 1 n w (((n * L x) • f : S).val) P ≤ _
    rw [e, Submodule.coe_sum, ← Nat.cast_pow, ← Grid.card, ← Finset.card_univ]
    refine feeS_sum _ _ _ _ _ _ _ (mul_nonneg (mul_nonneg hB hf.le) hx) fun t _ => ?_
    rw [Submodule.coe_smul_of_tower, feeS_smul]
    refine mul_le_mul (h t) ((hle _ _).trans ?_) (feeS_nonneg ..) (mul_nonneg hB hf.le)
    rw [← sup E w t, LinearEquiv.apply_symm_apply]
    exact le_rfl
  cases w with
  | inf g => mist only [hh, hf, show 0 < (n:ℝ) by exact_mod_cast Nat.pos_of_neZero n]
  | @fin p j => mist only [hh, hf, (World.fin j).v_nat_both n (NeZero.ne n)]

section PowerSum

/- A power sum with bases of absolute value one, small at large indices,
is small throughout. Kill one term by differencing, then induct. -/
private lemma descend {ι : Type} (w : World) [Mist.Ultra w.v]
    (x : ι → ℂ) {B : ℝ} (hB : 0 < B) (s : Finset ι)
    (hx : ∀ i ∈ s, w.v (x i) = 1) (c : ι → ℂ)
    (h : ∀ᶠ k : ℕ in atTop, w.v (∑ i ∈ s, c i * x i ^ k) < B)
    (k : ℕ) :
    w.v (∑ i ∈ s, c i * x i ^ k) < B := by
  classical
  induction s using Finset.induction_on generalizing c k with
  | empty => simpa
  | @insert a s ha ih =>
    let z (j : ℕ) := ∑ i ∈ insert a s, c i * x i ^ j
    let d i := c i * (x i - x a)
    have e (j : ℕ) : ∑ i ∈ s, d i * x i ^ j = z (j+1) - z j * x a := by
      unfold z d
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_insert ha]
      rw [show c a * x a ^ (j + 1) - c a * x a ^ j * x a = 0 by ring, zero_add]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have hu := hx a (Finset.mem_insert_self ..)
    change ∀ᶠ j in atTop, w.v (z j) < B at h
    have hd (j : ℕ) : w.v (z (j+1) - z j * x a) < B := by
      rw [← e]
      refine ih (fun i hi => hx _ (Finset.mem_insert_of_mem hi)) d ?_ j
      filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with l hl hl'
      rw [e]
      mist only [hu, hl, hl']
    obtain ⟨l,hkl,hl⟩ := ((eventually_ge_atTop k).and h).exists
    refine Nat.decreasingInduction (motive := fun i _ => w.v (z i) < B)
      (fun j _ h' => ?_) hl hkl
    mist only [h', hd j, hu]

private lemma powerSum {ι : Type} [Fintype ι] (w : World) [Mist.Ultra w.v]
    (x : ι → ℂ) (hx : ∀ i, w.v (x i) ≤ 1) (h : ∃ i, w.v (x i) = 1) :
    ∃ k : ℕ, 0 < k ∧ (Fintype.card ι : ℝ)⁻¹ ≤ w.v (∑ i, x i ^ k) := by
  classical
  by_contra! bad
  let s := Finset.univ.filter (fun i => w.v (x i) = 1)
  have hs : s.Nonempty := by simpa [Finset.Nonempty, s]
  let B := (Fintype.card ι : ℝ)⁻¹
  have hc := s.card_le_univ
  have hB : 0 < B :=
    inv_pos.mpr (by exact_mod_cast hs.card_pos.trans_le hc)
  have tail : ∀ᶠ k : ℕ in atTop, ∀ i ∈ sᶜ, w.v (x i ^ k) < B := by
    simp only [map_pow]
    refine (Finset.eventually_all _).mpr fun i hi => ?_
    simp [s] at hi
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one (w.v.nonneg _) ((hx i).lt_of_ne hi)).eventually
      (gt_mem_nhds hB)
  have h' : ∀ᶠ k : ℕ in atTop, w.v (∑ i ∈ s, 1 * x i ^ k) < B := by
    filter_upwards [tail, eventually_gt_atTop 0] with k hk hk0
    have htail : w.v (∑ i ∈ sᶜ, x i ^ k) < B := by
      rcases (sᶜ).eq_empty_or_nonempty with e | ne
      · simpa [e]
      exact (Mist.Ultra.na.apply_sum_le_sup ne).trans_lt ((Finset.sup'_lt_iff _).mpr hk)
    simp only [one_mul]
    rw [← add_sub_cancel_right (∑ i ∈ s, x i ^ k) (∑ i ∈ sᶜ, x i ^ k), s.sum_add_sum_compl]
    mist only [bad k hk0, htail]
  have lo := descend w x hB s (by simp +contextual [s]) (fun _ => 1) h' 0
  simp at lo
  exact lo.not_ge ((inv_anti₀ (by exact_mod_cast hs.card_pos) (by exact_mod_cast hc)).trans
    (w.v_nat_both s.card hs.card_pos.ne').2.1)

private lemma unscale {ι : Type} [Fintype ι] (w : World) [Mist.Ultra w.v]
    (x : ι → ℂ) (a : ι) (ha : 0 < w.v (x a)) (hx : ∀ i, w.v (x i) ≤ w.v (x a))
    (d : ℕ) :
    ∃ k : ℕ, 0 < k ∧
      (Fintype.card ι : ℝ)⁻¹ * w.v (x a) ^ (d*k) ≤ w.v (∑ i, x i ^ (d*k)) := by
  have le (i) : w.v ((x i / x a) ^ d) ≤ 1 := by
    rw [map_pow, map_div₀]
    exact pow_le_one₀ (div_nonneg (w.v.nonneg _) ha.le) ((div_le_one ha).mpr (hx i))
  obtain ⟨k,hk,h⟩ := powerSum w _ le ⟨a, by rw [map_pow, map_div₀, div_self ha.ne', one_pow]⟩
  refine ⟨k,hk,(le_div_iff₀ (pow_pos ha _)).mp ?_⟩
  rw [← map_pow, ← map_div₀, Finset.sum_div]
  simpa only [← pow_mul, div_pow] using h

end PowerSum

@[expose] public def Rational (x : S) : Prop :=
  ∀ (g : AutC) P, x.val (E.auto g P) = g (x.val P)

public lemma sum_auto {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ S) (h : ∀ i, Rational (b i)) (x : S) (g : AutC) (P : Pt) :
    (∑ i, g (b.repr x i) • b i).val (E.auto g P) = g (x.val P) := by
  conv_rhs => rw [← b.sum_repr x]
  simp [Finset.sum_apply, h _ g P, -Basis.sum_repr]

public lemma repr_auto {ι : Type*} [Fintype ι]
    (b : Basis ι ℂ S) (h : ∀ i, Rational (b i)) (x y : S) (g : AutC)
    (hy : ∀ P, g (x.val P) = y.val (E.auto g P)) (i : ι) :
    g (b.repr x i) = b.repr y i := by
  have e : y = ∑ i, g (b.repr x i) • b i := by
    ext P
    obtain ⟨P,rfl⟩ := (E.auto g).surjective P
    rw [sum_auto b h, hy]
  rw [e, b.repr_sum_self]

variable [NeZero n]

private lemma trace_rational (b : Basis (Fin n) ℂ S) (h : ∀ i, Rational (b i))
    (f : S) (hf : Rational f) (i : Fin n) {l : ℕ} (hl : n * 2 ∣ l+1) :
    Rational (∑ t : Grid n, (b.repr (shift E t f) i) ^ l • shift E t f) := by
  intro g P
  obtain ⟨j,hj⟩ := galois E g f (hf g)
  simp only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul_of_tower,
    Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow]
  symm
  apply Fintype.sum_equiv j
  intro t
  obtain ⟨z,hz,hval⟩ := hj t
  have he : z ^ l * z = 1 := by
    obtain ⟨k,hk⟩ := hl
    rw [← pow_succ, hk, pow_mul, hz, one_pow]
  rw [repr_auto b h _ (z • shift E (j t) f) g hval, hval, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_pow, mul_mul_mul_comm, he, one_mul]

public lemma finite_coord (w : World) [Mist.Ultra w.v]
    (hle : ∀ (x : S) P, feeS E 1 n w x P ≤ N w x)
    (hpos : ∀ (x : S), x ≠ 0 → 0 < N w x)
    (b : Basis (Fin n) ℂ S) (h : ∀ i, Rational (b i))
    (i : Fin n) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ x, Rational x → w.v (b.repr x i) ≤ C * N w x)
    (x : S) :
    w.v (b.repr x i) ≤ (C * n^3) * N w x := by
  have hf := hpos _ (b.ne_zero i)
  rw [show C * n^3 = (n:ℝ) * (C * n^2) by ring]
  refine orbit w hle (b i) hf (b.coord i) (by positivity) ?_ x
  let g (t : Grid n) := shift E t (b i)
  let a t := b.repr (g t) i
  obtain ⟨s,hs⟩ := Finite.exists_max (fun t => w.v (a t))
  let D := w.v (a s)
  intro t
  refine (hs t).trans ?_
  rcases le_or_gt D 0 with hz|hp
  · exact hz.trans (by positivity)
  obtain ⟨k,hk,hm⟩ := unscale w a s hp hs (n*2)
  have hn := Nat.pos_of_neZero n
  obtain ⟨l,hl⟩ := Nat.exists_eq_succ_of_ne_zero
    (show n * 2 * k ≠ 0 by positivity)
  rw [Grid.card, Nat.cast_pow, hl] at hm
  let y := ∑ t, a t ^ l • g t
  have up : N w y ≤ D ^ l * N w (b i) := by
    apply ciSup_le
    intro P
    have e := feeS_sum E 1 n w Finset.univ (fun t => (a t ^ l • g t).val) P
      (show 0 ≤ D ^ l * N w (b i) by positivity) (by
        intro t _
        rw [Submodule.coe_smul_of_tower, feeS_smul, map_pow]
        refine mul_le_mul (pow_le_pow_left₀ (w.v.nonneg _) (hs t) _) ?_
          (feeS_nonneg ..) (pow_nonneg hp.le _)
        exact (hle (g t) P).trans (sup E w t (b i)).le)
    rw [World.loss_ultra, one_mul, ← Submodule.coe_sum] at e
    exact e
  have rate := hr y (trace_rational b h (b i) (h i) i ⟨k, hl.symm⟩)
  have ye : b.repr y i = ∑ t, a t ^ (l+1) := by simp [y, pow_succ, a]
  rw [ye] at rate
  have both := (hm.trans rate).trans (mul_le_mul_of_nonneg_left up hC)
  rw [pow_succ _ l, inv_mul_le_iff₀ (by positivity)] at both
  apply le_of_mul_le_mul_left _ (pow_pos hp l)
  exact both.trans_eq (by dsimp [D]; ring)

end OAI.NumberTheory.BSD.AG.UnaryShift
