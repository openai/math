module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo.LS

/-!
# Purely inseparable independence in Laurent series
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo

open LaurentSeries

variable {k : Type} [Field k] {ι : Type*}

namespace LS

abbrev slot (k : Type) [Field k] : k⸨X⸩ := toLaurent _ PowerSeries.X

abbrev base (k : Type) [Field k] : Subfield k⸨X⸩ := line k (slot k)

lemma trans_slot [IsAlgClosed k] : Transcendental k (slot k) := by
  simpa only [slot,RF.germ,map_zero,add_zero] using RF.trans_germ (0 : k)

lemma slot_ne : slot k ≠ 0 :=
  (map_ne_zero_iff _ (toLaurent_injective k)).mpr PowerSeries.X_ne_zero

lemma independent_order {s : Finset ι} (r : ι → k⸨X⸩)
    (ind : ∀ i ∈ s, ∀ j ∈ s, r i ≠ 0 → r j ≠ 0 → (r i).order = (r j).order → i = j)
    (he : ∑ i ∈ s, r i = 0) :
    ∀ i ∈ s, r i = 0 := by
  classical
  intro i hi
  by_contra ne
  obtain ⟨i,hi,h⟩ := (s.filter (r · ≠ 0)).exists_min_image (fun j => (r j).order)
    ⟨i,Finset.mem_filter.mpr ⟨hi,ne⟩⟩
  obtain ⟨hi,ne⟩ := Finset.mem_filter.mp hi
  have e := congrArg (fun x : k⸨X⸩ => x.coeff (r i).order) he
  rw [HahnSeries.coeff_sum,Finset.sum_eq_single_of_mem i hi] at e
  · exact ne (HahnSeries.coeff_order_eq_zero.mp e)
  intro j hj n
  by_cases hz : r j = 0
  · rw [hz]; rfl
  exact HahnSeries.coeff_eq_zero_of_lt_order
    ((h j (Finset.mem_filter.mpr ⟨hj,hz⟩)).lt_of_ne fun e => n (ind j hj i hi hz ne e.symm))

lemma independent_slot (d : ℕ) (r : ℕ → k⸨X⸩)
    (div : ∀ i, (d : ℤ) ∣ (r i).order)
    (he : ∑ i ∈ Finset.range d, slot k ^ i * r i = 0) :
    ∀ i ∈ Finset.range d, r i = 0 := by
  have ord (i) (hi : i ∈ Finset.range d) (ne : slot k ^ i * r i ≠ 0) :
      (slot k ^ i * r i).order % d = i := by
    obtain ⟨z,hz⟩ := div i
    rw [HahnSeries.order_mul (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne),
      HahnSeries.order_pow,ps_order_X,nsmul_eq_mul,mul_one,hz,Int.add_mul_emod_self_left,
      Int.emod_eq_of_lt (Int.natCast_nonneg i) (Int.ofNat_lt.mpr (Finset.mem_range.mp hi))]
  refine fun i hi => (mul_eq_zero.mp (independent_order _ ?_ he i hi)).resolve_left
    (pow_ne_zero _ slot_ne)
  intro i hi j hj ni nj e
  exact Int.ofNat_inj.mp (by rw [← ord i hi ni,e,ord j hj nj])

variable [IsAlgClosed k]

open Polynomial in
lemma split (d : ℕ) (hd : 0 < d) (F : k⸨X⸩ →+* k⸨X⸩)
    (hf : ∀ x, F x = x^d) (x : base k) :
    ∃ a : ℕ → base k, ∑ i ∈ Finset.range d, slot k ^ i * F (a i) = x := by
  let j := RF.eval (trans_slot (k := k))
  let g := j.toRingHom.comp (algebraMap k[X] (RatFunc k))
  have mem (p) : g p ∈ base k := RF.mem trans_slot _
  have gx : g X = slot k := by simp [g,j]
  have aux (p) : ∃ a : ℕ → base k, ∑ i ∈ Finset.range d, slot k ^ i * F (a i) = g p := by
    induction p using Polynomial.induction_on' with
    | add _ _ e h =>
      obtain ⟨a,ea⟩ := e
      obtain ⟨b,eb⟩ := h
      refine ⟨fun i => a i + b i,?_⟩
      simp only [Subfield.coe_add,map_add,mul_add,Finset.sum_add_distrib,ea,eb]
    | monomial n c =>
      obtain ⟨b,rfl⟩ := IsAlgClosed.exists_pow_nat_eq c hd
      refine ⟨fun i => if i = n % d then ⟨_,mem (C b * X^(n/d))⟩ else 0,?_⟩
      rw [Finset.sum_eq_single_of_mem (n%d) (Finset.mem_range.mpr (Nat.mod_lt _ hd))]
      · beta_reduce
        rw [_root_.ite_eq_left rfl,hf,← gx]
        simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow]
        rw [mul_pow,mul_left_comm,← pow_mul,← pow_add,Nat.mod_add_div']
      · intro i _ ne
        simp [ne]
  obtain ⟨r,hr⟩ := RF.of_mem trans_slot x.property
  obtain ⟨p,q,-,rfl⟩ := IsFractionRing.div_surjective k[X] r
  rw [← hr,map_div₀]
  change ∃ _, _ = g p / g q
  obtain ⟨a,ea⟩ := aux (p*q^(d-1))
  let t : base k := ⟨_,mem q⟩
  refine ⟨fun i => a i * t⁻¹,?_⟩
  simp only [Subfield.coe_mul,map_mul,← mul_assoc,← Finset.sum_mul,ea]
  rw [Subfield.coe_inv,hf,map_pow]
  change _ * (g q)⁻¹ ^ d = _
  by_cases h : g q = 0
  · simp [h,hd.ne']
  rw [inv_pow,← div_eq_mul_inv]
  apply (div_eq_div_iff (pow_ne_zero _ h) h).mpr
  rw [mul_assoc,← pow_succ,Nat.sub_add_cancel hd]

lemma independent_frob {r : ι → k⸨X⸩} (li : LinearIndependent (base k) r)
    (d : ℕ) (hd : 0 < d) (F : k⸨X⸩ →+* k⸨X⸩) (hf : ∀ x, F x = x^d) :
    LinearIndependent (base k) (fun i => F (r i)) := by
  rw [linearIndependent_iff']
  intro s c e
  change ∑ j ∈ s, (c j).val * F (r j) = 0 at e
  choose a ha using fun j => split d hd F hf (c j)
  let u (i) := ∑ j ∈ s, (a j i).val * r j
  have zero : ∀ i ∈ Finset.range d, F (u i) = 0 := by
    apply independent_slot
    · intro i; rw [hf,HahnSeries.order_pow,nsmul_eq_mul]; exact dvd_mul_right ..
    simp only [u,map_sum,map_mul,Finset.mul_sum]
    rw [Finset.sum_comm,← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← ha,Finset.sum_mul]
    simp only [mul_assoc]
  have ai (i) (hi : i ∈ Finset.range d) : ∀ j ∈ s, a j i = 0 :=
    linearIndependent_iff'.mp li _ _ ((map_eq_zero F).mp (zero i hi))
  intro j hj
  apply Subtype.ext
  rw [← ha]
  exact Finset.sum_eq_zero (fun i hi => by rw [ai i hi j hj,Subfield.coe_zero,map_zero,mul_zero])

end LS

variable {F : Type} [Field F]

lemma orbit_independent (K : Subfield F) (r : ι → F)
    (li : ∀ (s : Finset ι) (x : ι → F), (∑ i ∈ s, r i * x i) = 0 →
      (∀ σ, Fixes K σ → ∀ i ∈ s, σ (x i) = x i) →
      ∀ i ∈ s, x i = 0)
    (s : Finset ι) (x : ι → F)
    (h : ∀ σ, Fixes K σ → ∑ i ∈ s, r i * σ (x i) = 0) :
    ∀ i ∈ s, x i = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    by_cases z : x i = 0
    · rw [Finset.forall_mem_insert]
      exact ⟨z,ih x (fun σ hσ => by simpa [hi,z] using h σ hσ)⟩
    exfalso
    let y (j) := x j / x i
    have rel (σ) (hσ : Fixes K σ) : ∑ j ∈ insert i s, r j * σ (y j) = 0 := by
      simp only [y,map_div₀,← mul_div_assoc,← Finset.sum_div,h σ hσ,zero_div]
    have yi : y i = 1 := div_self z
    refine one_ne_zero (yi.symm.trans
      (li _ y (rel _ Fixes.one) (fun σ hσ => ?_) i (Finset.mem_insert_self ..)))
    let d (j) := σ (y j) - y j
    have di : d i = 0 := by simp [d,yi]
    suffices ∀ j ∈ insert i s, d j = 0 from fun j hj => sub_eq_zero.mp (this j hj)
    rw [Finset.forall_mem_insert]
    refine ⟨di,ih d (fun τ hτ => ?_)⟩
    suffices ∑ j ∈ insert i s, r j * τ (d j) = 0 by simpa [hi,di]
    simp only [d,map_sub,mul_sub,Finset.sum_sub_distrib,rel τ hτ,sub_zero]
    exact rel _ (hτ.mul hσ)

lemma Ambient.fixed_finset [IsAlgClosed F] [Ambient F] {E : Subfield F}
    (h : Modest E) (p : ℕ) [ExpChar F p] (s : Finset ι) (x : ι → F)
    (hx : ∀ σ, Fixes E σ → ∀ i ∈ s, σ (x i) = x i) :
    ∃ n : ℕ, ∀ i ∈ s, (x i) ^ (p^n) ∈ E := by
  choose! n hn using fun i hi => Ambient.fixed_pow h p (fun σ hσ => hx σ hσ i hi)
  refine ⟨s.sup n,fun i hi => ?_⟩
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (Finset.le_sup (f := n) hi)
  rw [e,pow_add,pow_mul]
  exact pow_mem (hn i hi) _

variable [IsAlgClosed k] [IsAlgClosed F] [Ambient F]

lemma LS.orbit (hk : Modest k) (p : ℕ) (hp : 0 < p) [ExpChar F p]
    (f : k⸨X⸩ →+* F) {r : ι → k⸨X⸩} (li : LinearIndependent (base k) r)
    (s : Finset ι) (x : ι → F)
    (h : ∀ σ, Fixes ((base k).map f) σ →
      ∑ i ∈ s, f (r i) * σ (x i) = 0) :
    ∀ i ∈ s, x i = 0 := by
  refine orbit_independent _ _ ?_ _ _ h
  intro s x he hx
  have md : Modest ((base k).map f) := by
    let g (a : base k) : ((base k).map f) := ⟨_,⟨_,a.property,rfl⟩⟩
    exact (RF.modest trans_slot hk).of_surjective (f := g) (by
      rintro ⟨_,a,ha,rfl⟩; exact ⟨⟨a,ha⟩,rfl⟩)
  obtain ⟨n,hn⟩ := Ambient.fixed_finset md p s x hx
  have : ExpChar k⸨X⸩ p := f.expChar f.injective p
  have li' := independent_frob li (p^n) (pow_pos hp _) _ (iterateFrobenius_def p n)
  have coeff (i) (hi : i ∈ s) : ∃ a : base k, f a = iterateFrobenius F p n (x i) :=
    let ⟨a,ha,e⟩ := hn i hi; ⟨⟨a,ha⟩,e⟩
  choose! c hc using coeff
  have zero : ∀ i ∈ s, c i = 0 := by
    apply linearIndependent_iff'.mp li'
    apply f.injective
    rw [map_sum,map_zero,← map_zero (iterateFrobenius F p n),← he,map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    change f ((c i).val * (r i)^(p^n)) = _
    rw [map_mul,hc i hi,map_pow,map_mul,mul_comm]
    rfl
  intro i hi
  apply (map_eq_zero (iterateFrobenius F p n)).mp
  rw [← hc i hi,zero i hi,Subfield.coe_zero,map_zero]

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Geo
