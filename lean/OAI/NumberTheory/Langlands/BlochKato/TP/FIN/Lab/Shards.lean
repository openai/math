module

public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Data.Matrix.Mul

/-!
# CRT shards

Unit times product of pairwise coprime elements.
Congruences tested by arbitrary ring homomorphisms killing one selected factor; similarly in two variables.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab


universe u

variable {I J m n : Type*} {R : Type u} [CommRing R] {S : Type*} [CommRing S]

structure Shards (x : R) (s : Finset I) (a : I → R) : Prop where
  total : Associated x (∏ i ∈ s, a i)
  cops : (s : Set I).Pairwise (Function.onFun IsCoprime a)

variable {x y z : R} {s : Finset I} {a : I → R} {t : Finset J} {b : J → R}

lemma dvd_of_test (h : ∀ {Q : Type u} [CommRing Q] (f : R →+* Q), f x = 0 → f z = 0) :
    x ∣ z :=
  Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp
    (h (Ideal.Quotient.mk (Ideal.span {x}))
     (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr dvd_rfl))))

lemma test_dvd (f : R →+* S) (h : f x = 0) (e : x ∣ z) : f z = 0 := by
  have d : f x ∣ f z := map_dvd f e
  rwa [h,zero_dvd_iff] at d

lemma test_diff (f : R →+* S) (h : f x = 0) (e : x ∣ z - y) : f z = f y :=
  sub_eq_zero.mp (by rw [← map_sub]; exact test_dvd f h e)

namespace Shards

lemma map (h : Shards x s a) (f : R →+* S) : Shards (f x) s (fun i => f (a i)) :=
  ⟨map_prod f a s ▸ h.total.map f, fun _ i _ j n => (show IsCoprime _ _ from h.cops i j n).map f⟩

lemma pow (h : Shards x s a) (k : ℕ) : Shards (x^k) s (fun i => a i ^ k) :=
  ⟨by rw [Finset.prod_pow]; exact h.total.pow_pow, fun _ i _ j n => (show IsCoprime _ _ from h.cops i j n).pow⟩

lemma single (h : Shards x s a) {i} (hi : i ∈ s) : a i ∣ x :=
  dvd_trans (Finset.dvd_prod_of_mem a hi) h.total.symm.dvd

lemma all (h : Shards x s a) (hz : ∀ i ∈ s, a i ∣ z) : x ∣ z :=
  dvd_trans h.total.dvd (Finset.prod_dvd_of_coprime h.cops hz)

lemma cop (h : Shards x s a) (hy : ∀ i ∈ s, IsCoprime (a i) y) : IsCoprime x y :=
  (IsCoprime.prod_left hy).of_isCoprime_of_dvd_left h.total.dvd

lemma test (h : Shards x s a)
    (hz : ∀ i ∈ s, ∀ {Q : Type u} [CommRing Q] (f : R →+* Q), f (a i) = 0 → f z = 0) :
    x ∣ z :=
  h.all fun i hi => dvd_of_test (hz i hi)

lemma double (h : Shards x s a) (k : Shards y t b)
    (hz : ∀ i ∈ s, ∀ j ∈ t, ∀ {Q : Type u} [CommRing Q] (f : R →+* Q),
      f (a i) = 0 → f (b j) = 0 → f z = 0) :
    ∃ c d, z = x*c + y*d := by
  let P := Ideal.span ({x,y} : Set R)
  let F := Ideal.Quotient.mk P
  have fx : F x = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have fy : F y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have : F x ∣ F z := by
    apply (h.map F).test
    intro i hi Q _ g gx
    have d : g (F y) ∣ g (F z) := by
      apply ((k.map F).map g).test
      intro j hj Q' _ f ey
      exact hz i hi j hj (f.comp (g.comp F)) (by change f (g (F (a i))) = _; rw [gx,map_zero]) ey
    rwa [fy,map_zero,zero_dvd_iff] at d
  rw [fx,zero_dvd_iff] at this
  obtain ⟨c,d,e⟩ := Ideal.mem_span_pair.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
  exact ⟨c,d, by rw [← e,mul_comm c,mul_comm d]⟩

lemma rest (h : Shards x s a) {i} (hi : i ∈ s) :
    ∃ v, x = a i * v ∧ IsCoprime (a i) v ∧ ∀ j ∈ s, j ≠ i → a j ∣ v := by
  classical
  obtain ⟨u,e⟩ := h.total.symm
  refine ⟨(∏ j ∈ s.erase i, a j) * ↑u, ?_, ?_, ?_⟩
  · rw [← mul_assoc, Finset.mul_prod_erase _ _ hi,e]
  · apply IsCoprime.mul_right _ ⟨0,↑u⁻¹,by simp⟩
    apply IsCoprime.prod_right
    intro j hj
    exact h.cops hi (Finset.mem_erase.mp hj).2 (Ne.symm (Finset.mem_erase.mp hj).1)
  · exact fun _ j n => dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨n,j⟩)) _

lemma piece (h : Shards x s a) (i : I) :
    ∃ e : R, (i ∈ s → a i ∣ e-1) ∧ ∀ j ∈ s, j ≠ i → a j ∣ e := by
  by_cases hi : i ∈ s
  · obtain ⟨v,-,⟨c,d,t⟩,g⟩ := h.rest hi
    exact ⟨d*v,fun _ => ⟨-c, by rw [← t]; ring⟩,fun j hj n => dvd_mul_of_dvd_right (g j hj n) _⟩
  · exact ⟨0, fun k => (hi k).elim, fun _ _ _ => dvd_zero _⟩

lemma interpolate (h : Shards x s a) (g : I → R) :
    ∃ z, ∀ i ∈ s, a i ∣ z-g i := by
  choose e one zero using h.piece
  refine ⟨∑ i ∈ s, g i * e i, fun i hi => ?_⟩
  apply dvd_of_test
  intro Q _ f ha
  rw [map_sub,map_sum,Finset.sum_eq_single_of_mem i hi,map_mul,test_diff f ha (one i hi),
      map_one,mul_one,sub_self]
  exact fun j _ n => by rw [map_mul, test_dvd f ha (zero j i hi (Ne.symm n)), mul_zero]

lemma interpolate_mat (h : Shards x s a) (g : I → Matrix m n R) :
    ∃ M : Matrix m n R, ∀ i ∈ s, ∀ r c, a i ∣ M r c - g i r c := by
  choose M H using fun r c => h.interpolate (fun i => g i r c)
  exact ⟨Matrix.of M, fun i hi r c => H r c i hi⟩

end Shards

end OAI.NumberTheory.Langlands.BlochKato.TP.FIN.Lab
