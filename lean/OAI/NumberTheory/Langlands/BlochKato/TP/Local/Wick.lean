module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta

/-!
# Lifting a Witt action through a nil thickening

A convenient variant with target larger ring. This is used for endomorphism
rings on torsion window slots.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Local

section Comm
variable (p : ℕ) [Fact p.Prime]
variable {B C R : Type*} [CommRing B] [Ring C] [CommRing R]

lemma add_pow_mod (x y : B) (n : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : B)}) ((x + y) ^ p ^ n) =
      Ideal.Quotient.mk (Ideal.span {(p : B)}) (x ^ p ^ n + y ^ p ^ n) := by
  let I := Ideal.span {(p : B)}
  cases subsingleton_or_nontrivial (B ⧸ I)
  · exact Subsingleton.elim ..
  have : CharP (B ⧸ I) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk I) p]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
  rw [map_add, map_pow, map_add, map_pow, map_pow]
  exact add_pow_expChar_pow (R := B ⧸ I) _ _ _ _

/-- Under our hypotheses, lift the residue action into the commutative ring B. -/
theorem wick_comm [CharP R p] [PerfectRing R p]
    (red : B →+* C) (σ : R →+* C) (lift : ∀ x, ∃ y, red y = σ x)
    (n : ℕ) (hp : (p : B) ^ (n+1) = 0)
    (m : ℕ) (hpow : ∀ x y : B, red x = red y → x ^ p ^ m = y ^ p ^ m) :
    ∃ τ : WittVector p R →+* B, ∀ x, red (τ (WittVector.teichmuller p x)) = σ x := by
  have pm : p ^ m ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  choose f hf using lift
  let I := Ideal.span {(p : B)}
  let q := Ideal.Quotient.mk I
  let g : R →+* B ⧸ I :=
    { toFun := fun x => q (f x ^ p ^ m)
      map_zero' := by
        rw [hpow (f 0) 0 (by simp [hf]), zero_pow pm, map_zero]
      map_one' := by
        rw [hpow (f 1) 1 (by simp [hf]), one_pow, map_one]
      map_add' := fun x y => by
        rw [hpow (f (x + y)) (f x + f y) (by simp [hf]), ← map_add]
        exact add_pow_mod p _ _ _
      map_mul' := fun x y => by
        rw [hpow (f (x * y)) (f x * f y) (by simp [hf]), ← map_mul, mul_pow] }
  have hI : I ^ (n+1) = ⊥ := by rw [Ideal.span_singleton_pow, hp, Ideal.span_singleton_eq_bot]
  let s : B ⧸ I ^ (n+1) →+* B :=
    Ideal.Quotient.lift _ (.id _) fun x hx => by rw [hI] at hx; exact hx
  let r := (iterateFrobeniusEquiv R p (m+n)).symm.toRingHom
  refine ⟨(s.comp (WittVector.ghostComponentModPPow n)).comp
    (WittVector.map (g.comp r)), fun x => ?_⟩
  rw [RingHom.comp_apply, WittVector.map_teichmuller]
  change red (s ((WittVector.ghostComponentModPPow n)
    (WittVector.teichmuller p (Ideal.Quotient.mk I (f (r x) ^ p ^ m))))) = σ x
  rw [← WittVector.map_teichmuller, WittVector.ghostComponentModPPow_map_mk,
    WittVector.ghostComponent_teichmuller]
  change red ((f (r x) ^ p ^ m) ^ p ^ n) = _
  rw [← pow_mul, ← pow_add, map_pow, hf, ← map_pow]
  exact congrArg σ ((iterateFrobeniusEquiv R p (m+n)).apply_symm_apply x)

end Comm

section Net
open Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {R B C : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
  [Ring B] [Ring C] [MetricSpace B] [MetricSpace C]
  [IsTopologicalRing B] [IsTopologicalRing C]

/-- Uniform gain of accuracy on lifting, after raising commuting elements
to the power q. -/
def WickGain (red : B →+* C) (q : ℕ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ a b : B, Commute a b →
    dist (red a) (red b) < δ → dist (a ^ q) (b ^ q) < ε

omit [IsTopologicalRing B] [IsTopologicalRing C] in
lemma WickGain.eq {red : B →+* C} {q : ℕ} (gain : WickGain red q)
    {a b : B} (hc : Commute a b) (hr : red a = red b) :
    a ^ q = b ^ q := by
  by_contra ne
  obtain ⟨δ,hδ,h⟩ := gain _ (dist_pos.mpr ne)
  exact lt_irrefl _ (h _ _ hc (by rwa [hr, dist_self]))

variable {ι : Type*} {l : Filter ι} [l.NeBot]

omit [IsTopologicalRing B] [IsTopologicalRing C] in
lemma WickGain.limit [CompleteSpace B] {red : B →+* C} {q : ℕ} (gain : WickGain red q)
    (x : ι → B) (y : C) (hx : Tendsto (fun i => red (x i)) l (𝓝 y))
    (hc : ∀ i, ∀ᶠ j in l, Commute (x i) (x j)) :
    ∃ b, Tendsto (fun i => x i ^ q) l (𝓝 b) := by
  let f (i : ι) := x i ^ q
  change ∃ b, l.map f ≤ 𝓝 b
  rw [← cauchy_iff_exists_le_nhds, Metric.cauchy_iff]
  refine ⟨by infer_instance, ?_⟩
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := gain (ε/2) (by positivity)
  let s := {i | dist (red (x i)) y < δ/2}
  have hs : s ∈ l := (Metric.tendsto_nhds.mp hx) _ (by positivity)
  refine ⟨f '' s, image_mem_map hs, ?_⟩
  have d (i j) (hi : i ∈ s) (hj : j ∈ s) :
      dist (red (x i)) (red (x j)) < δ :=
    (dist_triangle_right _ _ y).trans_lt <|
      (add_lt_add hi hj).trans_eq (add_halves _)
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  obtain ⟨k,⟨hk,hk'⟩,m⟩ := (((hc i).and (hc j)).and (eventually_mem_set.mpr hs)).exists
  exact (dist_triangle_right _ _ (f k)).trans_lt <|
    (add_lt_add (h _ _ hk (d _ _ hi m)) (h _ _ hk' (d _ _ hj m))).trans_eq (add_halves _)

omit [IsTopologicalRing B] [IsTopologicalRing C] [l.NeBot] in
lemma WickGain.raise {red : B →+* C} {q : ℕ} (gain : WickGain red q)
    (x : ι → B) (b : B) (hx : Tendsto (fun i => red (x i)) l (𝓝 (red b)))
    (hc : ∀ i, Commute (x i) b) :
    Tendsto (fun i => x i ^ q) l (𝓝 (b ^ q)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := gain ε hε
  filter_upwards [Metric.tendsto_nhds.mp hx δ hδ] with i hi
  exact h _ _ (hc i) hi

variable [CompleteSpace B]

/-- Repetition approximant to a lifted action, uniform across slots.
Independent of slot length, coefficient exponent or length units.
Use e.g. filter `atTop.curry l` (eventually m, eventually i).
-/
def wickGhost (f : R → ι → B) (x : WittVector p R) (m : ℕ) (i : ι) : B :=
  ∑ j ∈ Finset.Iic m, f ((iterateFrobeniusEquiv R p m).symm
    (((frobeniusEquiv R p).symm ^ j) (x.coeff j))) i ^ p ^ m * (p : B) ^ j

private theorem wickCenter
    (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]
    (red : B →+* C) (hr : Continuous red)
    (m : ℕ) (gain : WickGain red (p ^ m)) (n : ℕ) (hp : (p : B) ^ (n+1) = 0)
    (σ : R →+* C)
    (f : R → ι → B) (hl : ∀ x, Tendsto (fun i => red (f x i)) l (𝓝 (σ x)))
    (hc : ∀ x y i, ∀ᶠ j in l, Commute (f x i) (f y j)) :
    ∃ τ : WittVector p R →+* B,
      (∀ x, red (τ (WittVector.teichmuller p x)) = σ x) ∧
      (∀ x y i, Commute (f y i) (τ x)) := by
  let G := Subring.centralizer (Set.range (Function.uncurry f))
  let D := G ⊓ Subring.centralizer (G : Set B)
  have comm {a b} (ha : a ∈ D) (hb : b ∈ D) : Commute a b :=
    Subring.mem_centralizer_iff.mp hb.2 a ha.1
  let : CommRing D :=
    { (inferInstance : Ring D) with
      mul_comm := fun a b => Subtype.ext (comm a.property b.property) }
  let π := red.comp D.subtype
  have hpD : (p : D) ^ (n+1) = 0 := by
    apply Subtype.ext
    change D.subtype ((p : D) ^ (n+1)) = D.subtype 0
    rwa [map_pow, map_natCast, map_zero]
  have key (x : R) : ∃ z : D, π z = σ x := by
    let y := (iterateFrobeniusEquiv R p m).symm x
    obtain ⟨b,hb⟩ := gain.limit (f y) _ (hl y) (hc y y)
    have central (a : B) (ha : ∀ᶠ i in l, Commute a (f y i)) : Commute a b :=
      tendsto_nhds_unique_of_eventuallyEq
        (tendsto_const_nhds.mul hb) (hb.mul tendsto_const_nhds)
        (ha.mono fun _ h => h.pow_right _)
    have hG : b ∈ G := by
      apply Subring.mem_centralizer_iff.mpr
      rintro _ ⟨⟨z,i⟩,rfl⟩
      exact central _ (hc z y i)
    have hD : b ∈ D :=
      ⟨hG, Subring.mem_centralizer_iff.mpr fun a ha => central _ <| Eventually.of_forall fun i =>
        (Subring.mem_centralizer_iff.mp ha _ ⟨(y,i), rfl⟩).symm⟩
    refine ⟨⟨b,hD⟩, ?_⟩
    have ef : red b = σ y ^ (p ^ m) :=
      tendsto_nhds_unique_of_eventuallyEq
        ((hr.tendsto _).comp hb) ((hl y).pow _) (Eventually.of_forall fun _ => red.map_pow _ _)
    change red b = _
    rw [ef, ← map_pow]
    exact congrArg σ ((iterateFrobeniusEquiv R p m).apply_symm_apply x)
  have rig (x y : D) (h : π x = π y) : x ^ p ^ m = y ^ p ^ m :=
    Subtype.ext <| gain.eq (comm x.property y.property) h
  obtain ⟨τ,hτ⟩ := wick_comm p (B := D) π σ key n hpD m rig
  exact ⟨D.subtype.comp τ, hτ, fun x y i =>
    Subring.mem_centralizer_iff.mp (τ x).property.1 _ ⟨(y,i),rfl⟩⟩

theorem wick
    (red : B →+* C) (hr : Continuous red)
    (m : ℕ) (gain : WickGain red (p ^ m)) (n : ℕ) (hp : (p : B) ^ (n+1) = 0)
    (σ : R →+* C)
    (f : R → ι → B) (hl : ∀ x, Tendsto (fun i => red (f x i)) l (𝓝 (σ x)))
    (hc : ∀ x y i, ∀ᶠ j in l, Commute (f x i) (f y j)) :
    ∃ τ : WittVector p R →+* B,
      (∀ x, red (τ (WittVector.teichmuller p x)) = σ x) ∧
      ∀ x, ∀ᶠ k in atTop, Tendsto (wickGhost f x k) l (𝓝 (τ x)) := by
  obtain ⟨τ,hτ,hcτ⟩ := wickCenter p red hr m gain n hp σ f hl hc
  refine ⟨τ,hτ, fun x => ?_⟩
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop n] with k hmk hnk
  let T := WittVector.teichmuller p (R := R)
  have key (a : R) : Tendsto
      (fun i => (f ((iterateFrobeniusEquiv R p k).symm a) i) ^ p ^ k)
      l (𝓝 (τ (T a))) := by
    let y := (iterateFrobeniusEquiv R p k).symm a
    have hy : y ^ p ^ k = a := (iterateFrobeniusEquiv R p k).apply_symm_apply a
    have l₀ : Tendsto (fun i => red (f y i)) l (𝓝 (red (τ (T y)))) := by
      rw [hτ]
      exact hl y
    have l₁ := gain.raise _ _ l₀ (hcτ _ _)
    have l₂ := l₁.pow (p ^ (k-m))
    simp only [← pow_mul, ← pow_add, Nat.add_sub_of_le hmk] at l₂
    rw [← map_pow, ← map_pow, hy] at l₂
    exact l₂
  let c (j : ℕ) := ((frobeniusEquiv R p).symm ^ j) (x.coeff j)
  have eq : τ x = ∑ j ∈ Finset.Iic k, τ (T (c j)) * (p : B) ^ j := by
    have e : τ x = τ (∑ j ∈ Finset.Iic k, T (c j) * (p : WittVector p R) ^ j) := by
      rw [← sub_eq_zero, ← map_sub]
      apply eq_zero_of_zero_dvd
      have hz : τ ((p : WittVector p R) ^ (k+1)) = 0 := by
        rw [map_pow, map_natCast]
        exact pow_eq_zero_of_le (Nat.add_le_add_right hnk _) hp
      rw [← hz]
      exact map_dvd τ (x.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff k)
    simpa only [map_sum, map_mul, map_pow, map_natCast] using e
  rw [eq]
  exact tendsto_finsetSum _ (fun j _ => (key (c j)).mul tendsto_const_nhds)

end Net

section Power
variable (p : ℕ) [Fact p.Prime]

private lemma left_small {m n k l : ℕ} (hk : 0 < k) (hsmall : k < p^m)
    (hd : p^(m+n) ∣ k*l) : p^n ∣ l := by
  have hp : p.Prime := Fact.out
  induction m generalizing k with
  | zero => simp only [pow_zero] at hsmall; omega
  | succ m ih =>
    rcases Nat.coprime_or_dvd_of_prime hp k with h|⟨k,rfl⟩
    · apply (h.pow_left n).dvd_of_dvd_mul_left
      exact dvd_trans (pow_dvd_pow p (by omega)) hd
    · rw [pow_succ'] at hsmall
      rw [show m+1+n = m+n+1 by omega, pow_succ', mul_assoc] at hd
      exact ih (Nat.pos_of_mul_pos_left hk)
        ((Nat.mul_lt_mul_left hp.pos).mp hsmall) (Nat.dvd_of_mul_dvd_mul_left hp.pos hd)

private lemma low_choose {n k : ℕ} (hk : 0 < k) (hkn : k < n) :
    p^n ∣ (p^(n+n)).choose k := by
  have h : 1 < p := (Fact.out : p.Prime).one_lt
  apply left_small p hk (hkn.trans (Nat.lt_pow_self h))
  have e := Nat.choose_mul (n := p^(n+n)) (show 1 ≤ k from hk)
  simp only [Nat.choose_one_right] at e
  rw [mul_comm,e]
  exact dvd_mul_right ..

/-- If a difference mod p is small, a sufficiently high power of it should
still be small (using p nilpotence). This divisibility transfers to a
difference of high powers, as needed for `WickGain` in rank metric. -/
lemma dvd_high {B : Type*} [Ring B] (n : ℕ) (hp : (p : B) ^ n = 0)
    (x y : B) (hc : Commute x y) :
    (x-y)^n ∣ x^(p^(n+n)) - y^(p^(n+n)) := by
  have h := (hc.sub_left (Commute.refl y)).add_pow (p ^ (n+n))
  rw [sub_add_cancel, Finset.sum_range_succ'] at h
  rw [h]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    mul_one, add_sub_cancel_right]
  apply Finset.dvd_sum
  intro k _
  rcases le_or_gt n (k+1) with hk|hk
  · rw [mul_assoc]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ hk) _
  · obtain ⟨c,e⟩ := low_choose p (Nat.succ_pos _) hk
    rw [e, Nat.cast_mul, Nat.cast_pow, hp, zero_mul, mul_zero]
    exact dvd_zero _

end Power
