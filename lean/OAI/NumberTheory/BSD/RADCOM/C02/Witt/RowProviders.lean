module

public import OAI.NumberTheory.BSD.RADCOM.C02.Witt.RowAPI
import OAI.NumberTheory.BSD.RADCOM.C02.Witt.Equations

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Witt

open OAI.NumberTheory.RankCircuits Length

public theorem rowAPI : RowAPI where
  mk_sized := Rows.sized
  ker_anti r _ _ h := r.ker_anti h
  ker_of_nonpos r _ h := r.ker_nonpos h
  ker_cut := Row.ker_cut
  ker_comp := Rows.ker_comp
  len_nil := Rows.len_nil
  len_nonneg l := l.sized.nonneg
  len_anti := fun h => (Rows.sized _).colength_le h
  len_cons := Rows.len_cons
  len_append := Rows.len_append
  len_comp_le := Rows.len_comp_le
  len_comp_equiv l f := l.len_comp_surj _ f.surjective
  len_prod := Rows.len_prod
  ker_full_le := Rows.full_le
  ker_shift h l _ ha := Rows.ker_shift h l ha
  len_full := Rows.len_full
  len_shift h l _ ha := Rows.len_shift h l ha
  dir_step := Rows.dir_step
  equations h L hL _ ha hb := equations h L hL ha hb

namespace Transfer

universe u
variable {p : Nat.Primes}
  {B : Type u} [NormedCommRing B] [WBase B] [NormedAlgebra (Cp p) B]
  {ι J : Type} [Fintype ι] [Fintype J]
  {k l : ℕ} {a b : ℝ}

def test (v : ι → Ainf p) : (ι → Ainf p) →ₗ[Ainf p] Ainf p where
  toFun z := ∑ i, z i * v i
  map_add' _ _ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum]

lemma test_single [DecidableEq ι] (v : ι → Ainf p) (i : ι) :
    test v (Pi.single i 1) = v i := by
  change (∑ j, (Pi.single i 1 : ι → Ainf p) j * v j) = _
  simp [Pi.single_apply]

def eval (v : ι → Ainf p) (z : ι → W p B) : W p B :=
  ∑ i, z i * W.scalar B (v i)

lemma eval_self (v z : ι → Ainf p) : eval v z = test v z := by
  simp only [eval, W.scalar_self]; rfl

lemma eval_mix (v : J → ι → Ainf p) (c : J → Ainf p) (z : ι → W p B) :
    eval (fun i => ∑ j, c j * v j i) z =
      ∑ j, W.scalar B (c j) * eval (v j) z := by
  simp only [eval, map_sum, map_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => mul_left_comm ..))

lemma eval_congr {v w : ι → Ainf p}
    (h : ∀ i, W.Deep k a (v i - w i))
    (z : ι → W p B) : W.Deep k a (eval v z - eval w z) := by
  rw [eval, eval, ← Finset.sum_sub_distrib]
  refine (W.deep_filtered k).sum (fun i _ => ?_)
  rw [← mul_sub, ← map_sub]
  rw [mul_comm]
  refine ((h i).apply (W.scalar B).toAddMonoidHom ?_).mul_right _
  intro t x
  rw [W.scalar_self]
  exact map_mul (W.scalar B) t x

/-- One common rectangle. -/
lemma common (ha : Attain p a) {v : J → ι → Ainf p} {w : ι → Ainf p}
    (hs : ∀ z : ι → Ainf p, (∀ j, W.Deep (k+1) a (eval (v j) z)) →
      W.Deep (k+1) a (eval w z))
    (y : ι → W p B) (hy : ∀ j, W.Deep (k+1) a (eval (v j) y)) :
    W.Deep (k+1) a (eval w y) := by
  classical
  simp only [eval_self] at hs
  obtain ⟨c,hc⟩ := BoundCell.combination ha
    (fun j => (cell p (k+1) a).comp (test (v j))) ((cell p (k+1) a).comp (test w))
    (fun z hz => cell_eq_zero.mpr (hs z (fun j => cell_eq_zero.mp (hz j))))
  let w' i := ∑ j, c j * v j i
  have he : ∀ i, W.Deep (k+1) a (w i - w' i) := by
    intro i
    rw [← cell_eq_zero, map_sub, sub_eq_zero]
    simpa only [w', map_sum, cell_mul, LinearMap.comp_apply, test_single] using hc (Pi.single i 1)
  rw [← sub_add_cancel (eval w y) (eval w' y)]
  refine (eval_congr he y).add ?_
  unfold w'
  rw [eval_mix]
  exact (W.deep_filtered _).sum (fun j _ => (hy j).mul_left _)

lemma eval_smul (v : ι → Ainf p) (r : Ainf p) (y : ι → W p B) :
    eval (r • v) y = W.scalar B r * eval v y := by
  simp only [eval, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

def up (K : ℕ) (A : ℝ) (k : ℕ) (a : ℝ) (v : ι → Ainf p) : ι → Ainf p :=
  ((p.val : Ainf p) ^ (K-k) * theta p (A-a)) • v

lemma up_iff (ha : Attain p a) (hb : Attain p b) (hab : a ≤ b) (hkl : k ≤ l)
    {v : ι → Ainf p} {y : ι → W p B} :
    W.Deep l b (eval (up l b k a v) y) ↔ W.Deep k a (eval v y) := by
  rw [up, eval_smul, map_mul, map_pow, map_natCast, mul_assoc]
  conv_lhs => arg 1; rw [← Nat.sub_add_cancel hkl]
  rw [deep_p_pow_mul, (hb.sub ha hab).deep_scalar_mul, sub_sub_cancel]

lemma attained {k : J → ℕ} {a : J → ℝ} (ha : ∀ j, Attain p (a j)) (hb : Attain p b)
    {v : J → ι → Ainf p} {w : ι → Ainf p}
    (hs : ∀ z : ι → Ainf p, (∀ j, W.Deep (k j) (a j) (eval (v j) z)) →
      W.Deep l b (eval w z))
    (y : ι → W p B) (hy : ∀ j, W.Deep (k j) (a j) (eval (v j) y)) :
    W.Deep l b (eval w y) := by
  obtain ⟨A',hA'⟩ := (Set.finite_range a).bddAbove
  obtain ⟨A,hA,hge⟩ := Attain.above p (max b A')
  have hbA := (le_max_left ..).trans hge.le
  have haA (j) := (hA' (Set.mem_range_self j)).trans ((le_max_right ..).trans hge.le)
  let K := max l (Finset.univ.sup k)
  have hlK : l ≤ K + 1 := (le_max_left ..).trans (Nat.le_succ K)
  have hkK (j) : k j ≤ K + 1 :=
    (Finset.le_sup (Finset.mem_univ j)).trans ((le_max_right ..).trans (Nat.le_succ K))
  rw [← up_iff hb hA hbA hlK]
  refine common hA (v := fun j => up (K+1) A (k j) (a j) (v j)) ?_ y
    (fun j => (up_iff (ha j) hA (haA j) (hkK j)).mpr (hy j))
  exact fun z hz => (up_iff hb hA hbA hlK).mpr
    (hs z (fun j => (up_iff (ha j) hA (haA j) (hkK j)).mp (hz j)))

lemma round (p : Nat.Primes) {e : ℝ} (he : 0 < e) (a : ℝ) :
    ∃ c, Attain p c ∧ a - e ≤ c ∧ (c ≤ 0 ∨ c ≤ a) := by
  rcases le_total (a - e) 0 with h|h
  · exact ⟨_, Attain.zero p, h, Or.inl le_rfl⟩
  obtain ⟨c,hc,hlo,hhi⟩ := Attain.between p h (sub_lt_self _ he)
  exact ⟨c,hc,hlo.le,Or.inr hhi.le⟩

lemma scalar_shift (ha : Attain p a) {v z : ι → Ainf p} :
    W.Deep k b (eval v (theta p a • z)) ↔ W.Deep k (b-a) (eval v z) := by
  rw [eval_self, eval_self, map_smul, smul_eq_mul, ha.deep_mul]

lemma transfer {k : J → ℕ} {a : J → ℝ}
    {v : J → ι → Ainf p} {w : ι → Ainf p}
    (hs : ∀ z : ι → Ainf p, (∀ j, W.Deep (k j) (a j) (eval (v j) z)) →
      W.Deep l b (eval w z))
    (y : ι → W p B) (hy : ∀ j, W.Deep (k j) (a j) (eval (v j) y)) :
    W.Deep l b (eval w y) := by
  apply deep_of_lt
  intro b' hb' hlt
  obtain ⟨e,he,hpos,hsmall⟩ := Attain.between p le_rfl (sub_pos.mpr hlt)
  choose c hc hlo hhi using fun j => round p hpos (a j)
  refine attained (k := k) (v := v) hc hb' ?_ y ?_
  · intro z hz
    have := hs (theta p e • z) (fun j => (scalar_shift he).mpr ((hz j).mono (hlo j)))
    exact ((scalar_shift he).mp this).mono (le_sub_comm.mp hsmall.le)
  · intro j
    rcases hhi j with h|h
    · exact W.deep_nonpos h
    · exact (hy j).mono h

open scoped TensorProduct
variable {D : Type} [AddCommGroup D]

lemma force (l : Rows p D) (x : ι → D) (y : ι → W p B)
    (h : ∀ z ∈ l, W.Deep z.1.k z.2 (eval (fun i => z.1.val (x i)) y))
    (r : Row p D) (a : ℝ) (hr : l.ker ≤ r.ker a) :
    W.Deep r.k a (eval (fun i => r.val (x i)) y) := by
  classical
  refine transfer (J := {z // z ∈ l})
    (k := fun z => z.val.1.k) (a := fun z => z.val.2)
    (v := fun z i => z.val.1.val (x i))
    ?_ y (fun z => h z z.property)
  simp only [eval_self]
  intro z hz
  apply (r.mem_ker_sum z x).mp
  apply hr
  rw [Rows.mem_ker]
  exact fun s hs => (s.1.mem_ker_sum z x).mpr (hz ⟨s,hs⟩)

/-- A row increases colength by d, so is already implied to depth a-d. -/
lemma reduced (l : Rows p D) (r : Row p D) (a : ℝ) :
    l.ker ≤ r.ker (a - Rows.len ((r,a) :: l) + l.len) := by
  have h := (r.sized a).inf l.sized
  rw [Rows.len, Rows.len, Rows.ker_cons, sub_add, h.colength_sub inf_le_right]
  have g := h.below inf_le_right
  intro z hz
  apply r.mem_of_lt
  intro b _ hlt
  obtain ⟨e,he,hlo,hhi⟩ := Attain.between p g.nonneg (lt_sub_comm.mp hlt)
  exact r.ker_anti (le_sub_comm.mp hhi.le)
    ((r.smul_mem he z).mp (g.kills he hlo hz).1)

end Transfer

public theorem transferAPI : TransferAPI where
  force := Transfer.force
  one_digit l x y h r a := Transfer.force l x y h r _ (Transfer.reduced l r a)

end OAI.NumberTheory.BSD.RADCOM.Witt
