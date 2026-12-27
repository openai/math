module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA.Fiber

/-!
# Triangular region bounds

Over any set of high variables, inverse images of bounded targets
are bounded, and on bounded sets the map is uniformly continuous.
-/

public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
open BSD.Common.Hodge

variable {p : Nat.Primes}

variable {ι : Type} {h : ι → ℕ}

/-- Upward closed under height. -/
@[expose] def Up (h : ι → ℕ) (A : Finset ι) : Prop :=
  ∀ i ∈ A, ∀ j, h i < h j → j ∈ A

lemma up_ind [DecidableEq ι] {P : Finset ι → Prop}
    (empty : P ∅)
    (step : ∀ i B, i ∉ B → Up h (insert i B) → Up h B → P B → P (insert i B))
    (A : Finset ι) (hA : Up h A) : P A := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with e|he
    · simpa [e] using empty
    obtain ⟨i,hi,hm⟩ := A.exists_min_image h he
    have hB : Up h (A.erase i) := by
      intro j hj k hk
      have hj' := (Finset.mem_erase.mp hj).2
      exact Finset.mem_erase.mpr
        ⟨fun e => ((hm j hj').trans_lt hk).ne' (congrArg h e), hA j hj' k hk⟩
    rw [← Finset.insert_erase hi]
    exact step i _ (Finset.notMem_erase _ _) (by rwa [Finset.insert_erase hi]) hB
      (ih _ (Finset.erase_ssubset hi) hB)

lemma common {ι : Type} [Finite ι] (w : ι → ℝ) :
    ∃ m : ℝ, 0 ≤ m ∧ ∀ i, w i ≤ m := by
  obtain ⟨m,hm⟩ := (Set.finite_range w).bddAbove
  exact ⟨max 0 m, le_max_left .., fun i => (hm (Set.mem_range_self i)).trans (le_max_right ..)⟩

open MvPolynomial

variable (T : Tri ι (Cp p)) {i : ι} {A : Finset ι}

private lemma lower {k} (hk : k ∈ (T.F i).support)
    (ne : k ≠ Finsupp.single i (T.d i)) :
    k i < T.d i ∧ ∀ j, j ≠ i → T.height j ≤ T.height i → k j = 0 := by
  classical
  exact T.shape i k (by simpa [mem_support_iff, coeff_sub, coeff_X_pow, ne.symm] using hk)

private lemma off (hA : Up T.height A) (hi : i ∈ A)
    {k} (hk : k ∈ (T.F i).support) {j} (hj : j ∉ A) : k j = 0 := by
  classical
  have ne : j ≠ i := by rintro rfl; exact hj hi
  by_cases h : k = Finsupp.single i (T.d i)
  · simp [h,ne.symm]
  · exact (lower T hk h).2 _ ne (le_of_not_gt fun h => hj (hA i hi j h))

variable [Fintype ι]

private lemma val_eq (x : ι → Cp p) (i) : eval x (T.F i) =
    ∑ k ∈ (T.F i).support, AddMonoidAlgebra.coeff (T.F i) k * ∏ j, (x j)^(k j) := by
  nth_rw 1 [(T.F i).as_sum]
  rw [map_sum]
  simp [eval_monomial, Finsupp.prod_fintype]

lemma up_eval (hA : Up T.height A) (hi : i ∈ A)
    {x y : ι → Cp p} (h : ∀ j ∈ A, x j = y j) :
    eval x (T.F i) = eval y (T.F i) := by
  rw [val_eq, val_eq]
  refine Finset.sum_congr rfl fun k hk =>
    congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  by_cases hj : j ∈ A
  · rw [h j hj]
  · rw [off T hA hi hk hj, pow_zero, pow_zero]

section
variable [DecidableEq ι]

private def side (x : ι → Cp p) (i : ι) (k : ι →₀ ℕ) :=
  AddMonoidAlgebra.coeff (T.F i) k * ∏ j ∈ Finset.univ.erase i, x j ^ k j

lemma specialize (x : ι → Cp p) (i) :
    ∃ P : Polynomial (Cp p), P.Monic ∧ P.natDegree = T.d i ∧
      ∀ z, eval (Function.update x i z) (T.F i) = P.eval z := by
  let S := (T.F i).support
  let e k := (k : ι →₀ ℕ) i
  let L := Finsupp.single i (T.d i)
  have hL : L ∈ S := mem_support_iff.mpr (by rw [T.leader]; exact one_ne_zero)
  let P := series S e (side T x i)
  have hc : P.coeff (T.d i) = 1 := by
    rw [coeff_series, Finset.sum_eq_single_of_mem L
      (Finset.mem_filter.mpr ⟨hL,by simp [e,L]⟩)]
    · simp [side,L,T.leader,Finsupp.single_apply]
    · intro k hk ne
      obtain ⟨hk,he⟩ := Finset.mem_filter.mp hk
      exact ((lower T hk ne).1.ne he).elim
  have hd : P.natDegree = T.d i := by
    refine le_antisymm ?_ (Polynomial.le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
    refine (Nat.cast_le (α := ℝ)).mp (degree_series _ _ _ (by positivity) ?_)
    intro k hk
    refine Nat.cast_le.mpr ?_
    by_cases ne : k = L
    · simp [ne,e,L]
    · exact (lower T hk ne).1.le
  refine ⟨P, by rw [Polynomial.Monic, Polynomial.leadingCoeff, hd, hc], hd, ?_⟩
  intro z
  rw [val_eq, eval_series]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, ← mul_assoc]
  exact congrArg₂ (· * ·) (congrArg _ (Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])) rfl

end

variable (w : ι → ℝ)

private lemma normalizer :
    ∃ s : ι → ℝ, (∀ i, s i ≤ w i) ∧
      ∀ i, ∀ k ∈ (T.F i).support, s i * T.d i ≤ ∑ j, s j * k j := by
  obtain ⟨v,hv,hpos⟩ := T.exists_valid
  obtain ⟨m,hm,h⟩ := common (fun i => -w i/v i)
  refine ⟨fun i => -m*v i, fun i => ?_, ?_⟩
  · linarith [(div_le_iff₀ (hpos i)).mp (h i)]
  intro i k hk
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_le_mul_of_nonpos_left (hv i k hk) (neg_nonpos.mpr hm)

/-- Boundedness of all partial regions. -/
lemma bounded :
    ∃ b : ℝ, b ≤ 0 ∧ ∀ A, Up T.height A →
      ∀ x, (∀ i ∈ A, V (w i*T.d i) (eval x (T.F i))) →
      ∀ i ∈ A, V b (x i) := by
  classical
  obtain ⟨s,hs,hv⟩ := normalizer T w
  obtain ⟨m,hm,h⟩ := common (fun i => -s i)
  refine ⟨-m,by linarith,?_⟩
  intro A hA x
  suffices (∀ i ∈ A, V (w i*T.d i) (eval x (T.F i))) → ∀ i ∈ A, V (s i) (x i) from
    fun hx i hi => (this hx i hi).mono (by linarith [h i])
  refine up_ind (P := fun A =>
    (∀ i ∈ A, V (w i*T.d i) (eval x (T.F i))) → ∀ i ∈ A, V (s i) (x i)) (by simp) ?_ _ hA
  intro i B hi hA' _ ih hx
  rw [Finset.forall_mem_insert] at hx ⊢
  specialize ih hx.2
  refine ⟨?_, ih⟩
  by_contra he
  have hlt : valp p (x i) < ↑(s i) := not_le.mp he
  obtain ⟨z,hz⟩ := WithTop.ne_top_iff_exists.mp (hlt.trans (WithTop.coe_lt_top _)).ne
  let δ := s i - z
  have hδ : 0 < δ := sub_pos.mpr (WithTop.coe_lt_coe.mp (hz.trans_lt hlt))
  let r := z*T.d i + δ
  let L := Finsupp.single i (T.d i)
  let term k := AddMonoidAlgebra.coeff (T.F i) k * ∏ j, (x j)^(k j)
  have hL : L ∈ (T.F i).support := mem_support_iff.mpr (by rw [T.leader]; exact one_ne_zero)
  have lo : V r (∑ k ∈ (T.F i).support.erase L, term k) := by
    apply V.sum
    intro k hk
    obtain ⟨hne,hk⟩ := Finset.mem_erase.mp hk
    have hc : V 0 (AddMonoidAlgebra.coeff (T.F i) k) := (valp_nonneg p).mpr (T.integral ..)
    let price (j : ι) := s j * k j - if j = i then δ * k i else 0
    refine (hc.mul (V.prod (w := price) ?_)).mono ?_
    · intro j _
      unfold price
      split
      next e =>
        subst j
        exact ((show V z (x i) from hz.le).pow _).mono (by unfold δ; linarith)
      next e =>
        rw [sub_zero]
        by_cases hj : j ∈ B
        · exact (ih j hj).pow _
        · rw [off T hA' (Finset.mem_insert_self ..) hk (by simp [e,hj]),
            Nat.cast_zero, mul_zero, pow_zero]
          exact V.one
    · have hx' : (k i : ℝ) + 1 ≤ T.d i := by exact_mod_cast (lower T hk hne).1
      have hmul := mul_le_mul_of_nonneg_left hx' hδ.le
      unfold price r
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, _root_.ite_true]
      unfold δ at *
      linarith [hv i k hk]
  have tot : V r (∑ k ∈ (T.F i).support, term k) := by
    rw [← val_eq]
    refine hx.1.mono ?_
    have : (1 : ℝ) ≤ T.d i := by exact_mod_cast T.pos i
    calc
      r ≤ s i*T.d i := by unfold r; dsimp only [δ] at *; nlinarith
      _ ≤ _ := by gcongr; exact hs i
  rw [← Finset.add_sum_erase _ _ hL] at tot
  have e := tot.sub lo
  rw [add_sub_cancel_right, show term L = x i^T.d i by
    simp [term,L,T.leader,Finsupp.single_apply], V, AddValuation.map_pow, ← hz,
    ← WithTop.coe_nsmul, WithTop.coe_le_coe, nsmul_eq_mul] at e
  unfold r at e
  linarith

private structure Close (δ a : ℝ) (x y : Cp p) : Prop where
  left : V a x
  right : V a y
  diff : V (a+δ) (x-y)

namespace Close
variable {δ a b : ℝ} {x y z t : Cp p}

private lemma refl (hx : V a x) : Close δ a x x := ⟨hx,hx,by simp⟩

private lemma mul (hx : Close δ a x y) (hz : Close δ b z t) :
    Close δ (a+b) (x*z) (y*t) := by
  refine ⟨hx.left.mul hz.left, hx.right.mul hz.right, ?_⟩
  rw [show x*z-y*t = (x-y)*z + y*(z-t) by ring]
  exact ((hx.diff.mul hz.left).mono (by linarith)).add
    ((hx.right.mul hz.diff).mono (by linarith))

private lemma pow (hx : Close δ a x y) (n : ℕ) : Close δ (a*n) (x^n) (y^n) := by
  induction n with
  | zero => simpa using refl V.one
  | succ n ih => simpa [pow_succ,mul_add] using ih.mul hx

omit [Fintype ι] in
private lemma prod {S : Finset ι} {x y : ι → Cp p} {a : ι → ℝ}
    (h : ∀ j, Close δ (a j) (x j) (y j)) :
    Close δ (∑ j ∈ S, a j) (∏ j ∈ S, x j) (∏ j ∈ S, y j) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using refl V.one
  | @insert i S hi ih => simpa [hi] using (h i).mul ih

end Close

lemma uniform (u : ℝ) :
    ∃ v, ∀ A, Up T.height A →
      ∀ x y, (∀ i ∈ A, V (w i*T.d i) (eval x (T.F i))) →
      (∀ i ∈ A, V v (x i-y i)) →
      ∀ i ∈ A, V u (eval x (T.F i)-eval y (T.F i)) := by
  obtain ⟨b,_,h⟩ := bounded T w
  obtain ⟨δ,hδ,hv⟩ := common
    (fun ik : Σ i, ((T.F i).support : Finset _) => u - ∑ j, b * (ik.2.val j))
  refine ⟨b+δ, ?_⟩
  intro A hA x y hx hxy i hi
  rw [val_eq, val_eq, ← Finset.sum_sub_distrib]
  refine V.sum fun k hk => ?_
  have hc : V 0 (AddMonoidAlgebra.coeff (T.F i) k) := (valp_nonneg p).mpr (T.integral ..)
  refine ((Close.refl (δ := δ) hc).mul (Close.prod (a := fun j => b*k j) ?_)).diff.mono ?_
  · intro j
    by_cases hj : j ∈ A
    · have hx' := h A hA x hx j hj
      have hy' : V b (y j) := by
        rw [← sub_sub_cancel (x j) (y j)]
        exact hx'.sub ((hxy j hj).mono (by linarith))
      exact Close.pow ⟨hx',hy',hxy j hj⟩ _
    rw [off T hA hi hk hj]
    simpa using Close.refl V.one
  · specialize hv ⟨i,k,hk⟩
    dsimp at hv
    linarith

/-- Factor for a triangular monomial. -/
@[expose] def atom (x : ι → Cp p) (i : ι) (k : ℕ) :=
  eval x (T.F i)^(k / T.d i) * x i ^ (k % T.d i)

lemma repr_eval (f : MvPolynomial ι (Cp p)) (x : ι → Cp p) :
    eval x f = ∑ k ∈ (T.basis.repr f).support, T.basis.repr f k * ∏ i, atom T x i (k i) := by
  nth_rw 1 [← T.repr_sum f]
  simp [Tri.mono, smul_eq_C_mul, atom]

lemma up_univ (h : ι → ℕ) : Up h Finset.univ :=
  fun _ _ _ _ => Finset.mem_univ _

theorem region_bound :
    ∃ C : ℝ, ∀ s, ∀ f ∈ T.level w s, ∀ x ∈ T.region w,
      ↑(s - C) ≤ valp p (eval x f) := by
  obtain ⟨b,_,h⟩ := bounded T w
  let c i := |w i-b| * T.d i
  refine ⟨∑ i, c i, ?_⟩
  intro s f hf x hx
  rw [repr_eval]
  refine V.sum fun k _ => ?_
  have h1 : V (s - Tri.weight w k) (T.basis.repr f k) :=
    (T.mem_level ..).mp hf k
  refine (h1.mul (V.prod (w := fun i => w i*k i - c i) ?_)).mono ?_
  · intro i hi
    have h2 : V (w i * T.d i) (eval x (T.F i)) := hx i
    have h3 := h _ (up_univ _) x (fun i _ => hx i) i hi
    refine ((h2.pow _).mul (h3.pow _)).mono ?_
    have he : (T.d i : ℝ) * ((k i / T.d i : ℕ) : ℝ) + (k i % T.d i : ℕ) = k i := by
      exact_mod_cast Nat.div_add_mod _ _
    have hle : (w i-b) * (k i % T.d i : ℕ) ≤ c i := by
      unfold c
      gcongr
      · exact le_abs_self _
      · exact (Nat.mod_lt _ (T.pos i)).le
    linarith [congrArg (w i * ·) he]
  · rw [Finset.sum_sub_distrib, Tri.weight]
    linarith

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Jump.GA
