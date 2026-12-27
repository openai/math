module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.Denom.Amount


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
open Common.Hodge P3 _root_.MeasureTheory MeasureTheory

section
variable {R : Type*} [CommRing R]

private def Bez (a b z : R) : Prop := ∃ s t, s*a + t*b = z

namespace Bez

variable {a b c z w : R}

private lemma symm (h : Bez a b z) : Bez b a z :=
  let ⟨_,_,e⟩ := h; ⟨_,_,(add_comm ..).trans e⟩

private lemma mul (h : Bez a b z) (g : Bez c b w) : Bez (a*c) b (z*w) := by
  obtain ⟨s,t,rfl⟩ := h
  obtain ⟨u,v,rfl⟩ := g
  exact ⟨s*u,t*(u*c+v*b)+v*(s*a),by ring⟩

private lemma mono (h : Bez a b z) (hd : z ∣ w) : Bez a b w := by
  obtain ⟨s,t,rfl⟩ := h
  obtain ⟨u,rfl⟩ := hd
  exact ⟨s*u,t*u,by ring⟩

private lemma one : Bez 1 b z := ⟨z,0,by simp⟩

private lemma pow (h : Bez a b z) (n : ℕ) : Bez (a^n) b (z^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

private lemma congr (h : a ∣ b - z) : Bez a b z := by
  obtain ⟨s,hs⟩ := h
  exact ⟨-s,1,by rw [neg_mul,mul_comm s,← hs]; ring⟩

private lemma simple {α : Type*} [MeasurableSpace α] {a b : SimpleFunc α R} (m : ℕ)
    (h : ∀ x, Bez (a x) (b x) m) : Bez a b m := by
  choose! s t ht using show ∀ z ∈ Set.range (a.pair b), Bez z.1 z.2 (m : R) from
    by rintro _ ⟨x,rfl⟩; exact h x
  refine ⟨(a.pair b).map s,(a.pair b).map t,SimpleFunc.ext fun x => ?_⟩
  simpa using ht _ (Set.mem_range_self x)

end Bez
end

variable {p : Nat.Primes}

variable {x y : Leg} {a D : ℝ}

lemma xi_coprime
    (hx : ∀ t, t ∉ Set.Ico a (a+D) → x t = 0)
    (hy : ∀ t, t ∉ Set.Ico a (a+D) → y t = 0)
    (h : ∀ t, x t = 0 ∨ y t = 0)
    (hd : D ≤ Phase.period p) : IsCoprime (x.xi p) (y.xi p) := by
  change Bez _ _ _
  rw [← Nat.cast_one]
  refine Bez.simple _ (fun q => ?_)
  have narrow (z : Leg) (hz : ∀ t, t ∉ Set.Ico a (a+D) → z t = 0)
      (hz' : z (freqVal q (freq p a q)) = 0) : z.xi p q = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    rw [Finsupp.mem_support_iff,profile_apply] at hi
    have mem : i ∈ freqs p a (a+D) q :=
      (mem_freqs q).mpr (by by_contra h'; exact hi (hz _ h'))
    obtain rfl := Finset.mem_singleton.mp (freqs_subsingleton q (by simpa) mem)
    exact (hi hz').elim
  rcases h (freqVal q (freq p a q)) with e|e
  · rw [narrow _ hx e]; exact Bez.one
  · rw [narrow _ hy e]; exact Bez.one.symm

lemma xiA_coprime
    (hx : ∀ t, t ∉ Set.Ico a (a+D) → x t = 0)
    (hy : ∀ t, t ∉ Set.Ico a (a+D) → y t = 0)
    (h : ∀ t, x t = 0 ∨ y t = 0)
    (hd : D ≤ Phase.period p) (k : ℕ) :
    IsCoprime (x.xiA p k) (y.xiA p k) :=
  (xi_coprime hx hy h hd).map (SimpleFunc.mapRingHom (WInt.map p k))


lemma xi_congr (p : Nat.Primes) (j : ℤ) :
    AInf.d p j ∣ AInf.xi p j - (p.val : AInf p) := by
  have : (p.val : AInf p) = ∑ n ∈ Finset.range p.val, (1 : AInf p)^n := by simp
  rw [this,AInf.xi,← Finset.sum_sub_distrib]
  exact Finset.dvd_sum (fun _ _ => sub_dvd_pow_sub_pow _ _ _)

lemma xi_bezout_pair (p : Nat.Primes) {i j : ℤ} (h : i ≠ j) :
    ∃ s t, s * AInf.xi p i + t * AInf.xi p j = (p.val : AInf p) := by
  change Bez _ _ _
  wlog lt : i < j
  · exact (this p h.symm (by omega)).symm
  exact Bez.congr ((AInf.xi_dvd_d_of_lt p lt).trans (xi_congr p j))

private lemma prod_congr {ι R : Type*} [CommRing R] (s : Finset ι) (f g : ι → R)
    {z : R} (h : ∀ i ∈ s, z ∣ f i - g i) :
    z ∣ (∏ i ∈ s, f i) - ∏ i ∈ s, g i := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero,
    map_prod, map_prod]
  exact Finset.prod_congr rfl fun i hi => Ideal.Quotient.eq.mpr
    (Ideal.mem_span_singleton.mpr (h i hi))

variable {b c d : ℝ}

/-- Upper frequency product is `p^count` modulo the lower. -/
lemma band_congr (q : Phase p) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d) :
    (band a b).xi p q ∣
      (band c d).xi p q - (p.val : AInf p) ^ (freqs p c d q).card := by
  rw [xi_band q ab, xi_band q cd, freqs_apply, ← Finset.prod_const]
  apply prod_congr
  intro j hj
  have le : freq p b q ≤ j := (freq_mono q bc).trans (Finset.mem_Ico.mp hj).1
  refine dvd_trans ?_ ((AInf.d_dvd_d p le).trans (xi_congr p j))
  rw [← AInf.d_mul_xiProd p (freq_mono q ab)]
  exact dvd_mul_left ..

variable {z m n : ℕ}

private lemma shift (q : Phase p) (bc : b ≤ c)
    (h : Denom.Enough z a b c d m n) (hne : (freqs p a b q).Nonempty) :
    (p.val ^ (freqs p c d q).card)^(m*n) ∣ z := by
  obtain ⟨i,hi⟩ := hne
  have lt : ∀ j ∈ freqs p c d q, i < j := by
    simp only [freqs_apply, Finset.mem_Ico] at hi ⊢
    intro j hj
    exact hi.2.trans_le ((freq_mono q bc).trans hj.1)
  rw [← Finset.card_image_iff (f := fun j => (j - i).toNat) |>.mpr
      (fun j hj k hk e => by dsimp at e; have := lt _ hj; have := lt _ hk; omega)]
  refine h p _ ((mem_freqs q).mp hi) _ ?_
  simp only [Finset.mem_image]
  rintro _ ⟨j,hj,rfl⟩
  have := lt j hj
  refine ⟨by omega, ?_⟩
  change freqVal q i + _ * Phase.period p ∈ _
  rw [← Int.cast_natCast, ← freqVal_add,
    show i + ((j-i).toNat : ℤ) = j from by omega]
  exact (mem_freqs q).mp hj

lemma band_bezout (p : Nat.Primes) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (h : Denom.Enough z a b c d m n) :
    ∃ s t, s * (m • band a b).xi p + t * (n • band c d).xi p = z := by
  rw [xi_nsmul p (band_nonneg.mpr ab), xi_nsmul p (band_nonneg.mpr cd)]
  refine Bez.simple _ fun q => ?_
  rw [SimpleFunc.pow_apply,SimpleFunc.pow_apply]
  rcases (freqs p a b q).eq_empty_or_nonempty with e|hne
  · rw [freqs_apply] at e
    rw [xi_band q ab, AInf.xiProd, e, Finset.prod_empty, one_pow]
    exact Bez.one
  refine Bez.mono ((((Bez.congr (band_congr q ab bc cd)).pow m).symm.pow n).symm) ?_
  rw [← pow_mul _ m n]
  simpa only [Nat.cast_pow] using (Nat.cast_dvd_cast (α := AInf p) (shift q bc h hne))

lemma band_bezoutA (p : Nat.Primes) (k : ℕ) (ab : a ≤ b) (bc : b ≤ c) (cd : c ≤ d)
    (h : Denom.Enough z a b c d m n) :
    ∃ s t, s * (m • band a b).xiA p k + t * (n • band c d).xiA p k = z := by
  obtain ⟨s,t,e⟩ := band_bezout p ab bc cd h
  let ρ := SimpleFunc.mapRingHom (X := Phase p) (WInt.map p k)
  refine ⟨ρ s, ρ t, ?_⟩
  simpa only [map_add,map_mul,map_natCast] using! congrArg ρ e

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg
