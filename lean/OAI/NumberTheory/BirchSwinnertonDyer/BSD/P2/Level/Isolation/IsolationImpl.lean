module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.AbsoluteDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Tensor
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD

namespace P2.Level.Isolation

open Filter Topology Polynomial NumberField

variable {K : Type} [Field K]

/-- Root in each disk, by factoring. -/
lemma exists_near (u : AbsoluteValue K ℝ) {r : ℝ} (hr : 0 ≤ r) {P : K[X]}
    (hs : P.Splits) (hm : P.Monic) (a : K) (ha : u (P.eval a) < r ^ P.natDegree) :
    ∃ x, P.IsRoot x ∧ u (a - x) < r := by
  by_contra! h
  rw [hs.eval_eq_prod_roots_of_monic hm, hs.natDegree_eq_card_roots] at ha
  apply ha.not_ge
  suffices ∀ l : Multiset K, (∀ x ∈ l, r ≤ u (a - x)) →
      r ^ l.card ≤ u (l.map (fun x => a - x)).prod from
    this _ (fun x hx => h _ ((mem_roots hm.ne_zero).mp hx))
  intro l
  induction l using Multiset.induction with
  | empty => simp
  | cons x l ih =>
    intro hb
    rw [Multiset.card_cons, pow_succ', Multiset.map_cons, Multiset.prod_cons, map_mul]
    exact mul_le_mul (hb x (by simp)) (ih (fun y hy => hb y (by simp [hy])))
      (pow_nonneg hr _) (u.nonneg _)

lemma disk (u : AbsoluteValue K ℝ) {a b x : K} {r : ℝ}
    (h₁ : u (a - x) < r) (h₂ : u (b - x) < r) : u (a - b) < r + r := by
  rw [u.map_sub] at h₂
  exact (u.sub_le ..).trans_lt (add_lt_add h₁ h₂)

/-- If there are degree-many disjoint disks fixed by the automorphism,
each contains exactly one root; all roots are fixed. -/
lemma fixes_near (u : AbsoluteValue K ℝ) (g : K →+* K) (hgu : ∀ x, u (g x) = u x)
    {r : ℝ} (hr : 0 ≤ r) {P : K[X]} (hs : P.Splits) (hm : P.Monic) (hgP : P.map g = P)
    {n : ℕ} (hd : P.natDegree = n) (b : Fin n → K)
    (hgb : ∀ i, g (b i) = b i)
    (hsep : ∀ i j, u (b i - b j) < r + r → i = j)
    (hb : ∀ i, u (P.eval (b i)) < r ^ n)
    (x : K) (hx : P.IsRoot x) : g x = x := by
  classical
  let S := P.roots.toFinset
  have hS {y : K} : y ∈ S ↔ P.IsRoot y := by simp [S, mem_roots hm.ne_zero]
  have h (i) : ∃ y : S, u (b i - y.val) < r := by
    obtain ⟨y, hy, hyr⟩ := exists_near u hr hs hm (b i) (hd ▸ hb i)
    exact ⟨⟨y, hS.mpr hy⟩, hyr⟩
  choose y hy using h
  have hj : Function.Injective y := fun i j e =>
    hsep _ _ (disk u (hy i) (e.symm ▸ hy j))
  have hsur : Function.Surjective y := by
    refine ((Fintype.bijective_iff_injective_and_card y).mpr
      ⟨hj, le_antisymm (Fintype.card_le_of_injective y hj) ?_⟩).2
    rw [Fintype.card_fin, Fintype.card_coe]
    exact (Multiset.toFinset_card_le _).trans ((hs.natDegree_eq_card_roots.symm.trans hd).le)
  have hx' : P.IsRoot (g x) := by simpa only [hgP] using hx.map (f := g)
  obtain ⟨i, hi⟩ := hsur ⟨x, hS.mpr hx⟩
  obtain ⟨j, hj⟩ := hsur ⟨g x, hS.mpr hx'⟩
  have hi' : u (b i - g x) < r := by
    rw [← hgb, ← map_sub, hgu]
    simpa only [hi] using hy i
  obtain rfl := hsep i j (disk u hi' (by simpa only [hj] using hy j))
  exact Subtype.mk.inj (hj.symm.trans hi)

variable [NumberField K] [Places K]

lemma approx {v w : Place K} (h : v ≠ w) :
    ∃ t : ℕ → K, Tendsto (fun i => v.abs (t i)) atTop (𝓝 0) ∧
      Tendsto (fun i => w.abs (1 - t i)) atTop (𝓝 0) := by
  let p : Bool → Place K := Bool.rec v w
  have hj : Function.Injective p := by
    rintro (_|_) (_|_) e
    · rfl
    · exact (h e).elim
    · exact (h e.symm).elim
    · rfl
  let z : ∀ b, (p b).Completion := Bool.rec (0 : v.Completion) (1 : w.Completion)
  obtain ⟨x, hx, hx'⟩ := mem_closure_iff_seq_limit.mp (Place.denseRange_pi p hj z)
  choose t ht using hx
  rw [← funext ht, tendsto_pi_nhds] at hx'
  refine ⟨t, ?_, ?_⟩
  · exact (norm_zero (E := v.Completion)) ▸ (hx' false).norm
  · simp only [Place.abs_apply, map_sub, map_one]
    have h1 : Tendsto (fun i => algebraMap K w.Completion (t i)) atTop (𝓝 1) := hx' true
    simpa using (h1.const_sub 1).norm

/-- Work with the fixed field (even for the whole stabilizer of v),
where the places restrict distinctly by transitivity. -/
lemma approx_fixed [IsGalois ℚ K] {v w : Place K} (h : v ≠ w) :
    ∃ t : ℕ → K, Tendsto (fun i => v.abs (t i)) atTop (𝓝 0) ∧
      Tendsto (fun i => w.abs (1 - t i)) atTop (𝓝 0) ∧
      ∀ g : Gal(K/ℚ), g • v = v → ∀ i, g (t i) = t i := by
  let H := MulAction.stabilizer (Gal(K/ℚ)) v
  let M := IntermediateField.fixedField H
  have := IsGalois.tower_top_of_isGalois ℚ M K
  have ne : v.below M ≠ w.below M := by
    intro e
    obtain ⟨σ, rfl⟩ := Place.exists_smul_eq e
    have hs : σ.restrictScalars ℚ ∈ H :=
      IntermediateField.fixingSubgroup_fixedField H ▸
        (IntermediateField.mem_fixingSubgroup_iff M _).mpr
          (fun x hx => σ.commutes (⟨x, hx⟩ : M))
    exact h <| (v.restrictScalars_smul (K := ℚ) σ).symm.trans hs |>.symm
  obtain ⟨t, hv, hw⟩ := approx ne
  refine ⟨fun i => algebraMap M K (t i), ?_, ?_, fun g hg i => ?_⟩
  · simpa only [Place.abs_algebraMap] using hv
  · simpa only [← Place.abs_algebraMap, map_sub, map_one] using hw
  · exact (IntermediateField.mem_fixedField_iff H _).mp (t i).property g hg

lemma sep (u : Place K) (a b : K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, u.abs (a - b) < r + r → a = b := by
  by_cases h : a = b
  · exact Eventually.of_forall fun _ _ => h
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (half_pos (u.abs.pos (sub_ne_zero.mpr h))))] with r hr h'
  exact (h'.not_ge ((add_le_add hr.le hr.le).trans_eq (add_halves _))).elim

/-- Polynomial and radius witnessing isolation. -/
lemma witness [IsGalois ℚ K] {v w : Place K} (h : v ≠ w) :
    ∃ (a : K) (n : ℕ) (P : K[X]) (r : ℝ),
      P.Monic ∧ P.natDegree = n ∧ 0 < r ∧
      (∀ σ : Gal(K/ℚ), σ • v = v → P.map σ.toRingEquiv.toRingHom = P) ∧
      (∀ σ : Gal(K/ℚ), v.abs (a - σ a) < r + r → σ = 1) ∧
      v.abs (P.eval a) < r ^ n ∧
      (∀ i j : Fin n, w.abs ((i.val : K) - j.val) < r + r → i = j) ∧
      (∀ i : Fin n, w.abs (P.eval (i.val : K)) < r ^ n) := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  have ha' : IsAlgebraic ℚ a := Algebra.IsAlgebraic.isAlgebraic a
  rw [IntermediateField.adjoin_simple_eq_top_iff_of_isAlgebraic ha'] at ha
  let n := (minpoly ℚ a).natDegree
  have hn : n ≠ 0 := (minpoly.natDegree_pos ha'.isIntegral).ne'
  -- radius
  let b (i : Fin n) : K := i.val
  obtain ⟨r, hr, hv, hw⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and
    ((eventually_all.mpr (fun σ : Gal(K/ℚ) => sep v a (σ a))).and
      (eventually_all.mpr (fun i => eventually_all.mpr (fun j => sep w (b i) (b j)))))).exists
  -- interpolate between A, B
  let A := (minpoly ℚ a).map (algebraMap ℚ K)
  have hA : A.IsMonicOfDegree n :=
    ⟨(minpoly.monic ha'.isIntegral).natDegree_map _, (minpoly.monic ha'.isIntegral).map _⟩
  have hAv : A.eval a = 0 := by rw [eval_map_algebraMap, minpoly.aeval]
  let B := ∏ i, (X - C (b i))
  have hB : B.IsMonicOfDegree n := by
    refine ⟨?_, monic_prod_X_sub_C ..⟩
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    simp
  have hBw (i) : B.eval (b i) = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨t, htv, htw, ht⟩ := approx_fixed h
  let P k := A + C (t k) * (B - A)
  have hP (k) : (P k).IsMonicOfDegree n :=
    hA.add_right ((natDegree_C_mul_le ..).trans_lt (hB.natDegree_sub_lt hn hA))
  have hPv : Tendsto (fun k => v.abs ((P k).eval a)) atTop (𝓝 0) := by
    simpa [P, hAv] using htv.mul_const (v.abs (B.eval a))
  have hPw (i) : Tendsto (fun k => w.abs ((P k).eval (b i))) atTop (𝓝 0) := by
    have hval (k) : (P k).eval (b i) = (1 - t k) * A.eval (b i) := by
      simp only [P, eval_add, eval_mul, eval_C, eval_sub, hBw]
      ring
    simpa [hval] using htw.mul_const (w.abs (A.eval (b i)))
  obtain ⟨k, hv', hw'⟩ := ((hPv.eventually (gt_mem_nhds (pow_pos hr n))).and
    (eventually_all.mpr (fun i => (hPw i).eventually (gt_mem_nhds (pow_pos hr n))))).exists
  refine ⟨a, n, P k, r, (hP k).2, (hP k).1, hr, ?_, ?_, hv', ?_, hw'⟩
  · intro σ hσ
    let f := σ.toRingEquiv.toRingHom
    have ha : A.map f = A := by
      rw [Polynomial.map_map, Subsingleton.elim (f.comp _) (algebraMap ℚ K)]
    have hb : B.map f = B := by
      simp only [B, b, Polynomial.map_prod, Polynomial.map_sub, map_X, map_natCast,
        Polynomial.map_natCast]
    have ht' : f (t k) = t k := ht _ hσ k
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, map_C, ha, hb, ht']
  · intro σ hσ
    have he : σ.toAlgHom = AlgHom.id ℚ K := AlgHom.ext_of_adjoin_eq_top ha
      (Set.eqOn_singleton.mpr (hv σ hσ).symm)
    ext x
    exact DFunLike.congr_fun he x
  · exact fun i j e => Fin.ext (Nat.cast_injective (hw i j e))

lemma eventually_mem (x : Qbar) :
    ∀ᶠ L : Level in atTop, x ∈ L.toIntermediateField := by
  obtain ⟨F, hx⟩ := Level.exists_mem x
  exact (eventually_ge_atTop F).mono (fun _ h => le_iff.mp h hx)

lemma eventually_splits {F : Level} (P : F[X]) :
    ∀ᶠ L : Level in atTop, ∀ h : F ≤ L, (P.map (incl h).toRingHom).Splits := by
  classical
  let S := (P.map (algebraMap F Qbar)).roots.toFinset
  filter_upwards [eventually_all.mpr (fun x : S => eventually_mem x.val)] with L hL h
  refine Splits.of_splits_map (algebraMap L Qbar) (IsAlgClosed.splits _) ?_
  rw [Polynomial.map_map]
  change ∀ x ∈ (P.map (algebraMap F Qbar)).roots, _
  intro x hx
  exact ⟨⟨x, hL ⟨x, Multiset.mem_toFinset.mpr hx⟩⟩, rfl⟩

lemma eventually_of_smul {F : Level} {v w : Place F} (h : v ≠ w) :
    ∀ᶠ L in atTop, ∀ (hFL : F ≤ L) (x y : Place L) (g : L.G),
      below hFL x = v → below hFL y = w → g • x = x → g • y = y → restr hFL g = 1 := by
  obtain ⟨a, n, P, r, hm, hd, hr, hP, hsep, hv, hsep', hw⟩ := witness h
  filter_upwards [eventually_splits P] with L hs hFL x y g hx hy hgx hgy
  let : Algebra F L := (incl hFL).toAlgebra
  change x.below F = v at hx
  change y.below F = w at hy
  let Q := P.map (algebraMap F L)
  have hQ : Q.Splits := hs hFL
  have hQd : Q.natDegree = n := (hm.natDegree_map _).trans hd
  have hQm : Q.Monic := hm.map _
  let σ := restr hFL g
  have hc (z : F) : algebraMap F L (σ z) = g (algebraMap F L z) := incl_restr hFL g z
  have hσ : σ • v = v := by
    rw [← hx, ← x.below_smul_of_commutes g σ (fun z => (hc z).symm), hgx]
  have hgabs (u : Place L) (hu : g • u = u) (z : L) : u.abs (g z) = u.abs z := by
    simpa only [hu, g.symm_apply_apply] using u.abs_smul g (g z)
  have hgQ : Q.map g.toRingEquiv.toRingHom = Q := by
    have he : g.toRingEquiv.toRingHom.comp (algebraMap F L) =
        (algebraMap F L).comp σ.toRingEquiv.toRingHom :=
      RingHom.ext (fun z => (hc z).symm)
    rw [Polynomial.map_map, he, ← Polynomial.map_map, hP σ hσ]
  obtain ⟨z, hz, hnear⟩ :=
    exists_near x.abs hr.le hQ hQm (algebraMap F L a)
      (by rw [hQd, eval_map_apply, x.abs_algebraMap, hx]; exact hv)
  have fixed : g z = z := by
    refine fixes_near y.abs _ (hgabs y hgy) hr.le hQ hQm hgQ hQd
      (fun i => algebraMap F L i.val) ?_ ?_ ?_ z hz
    · intro i
      rw [map_natCast, map_natCast]
    · intro i j
      rw [← map_sub, y.abs_algebraMap, hy]
      exact hsep' i j
    · intro i
      rw [eval_map_apply, y.abs_algebraMap, hy]
      exact hw i
  apply hsep σ
  rw [← hx, ← x.abs_algebraMap, map_sub, hc]
  refine disk x.abs hnear ?_
  rw [← fixed, ← map_sub, hgabs x hgx]
  exact hnear

lemma card_of_primitive (w : FPlace K) {x : K} {m : ℕ}
    (hm : 0 < m) (hp : ¬ w.p.val ∣ m) (hx : IsPrimitiveRoot x m) :
    m ≤ w.q := by
  let z : 𝓞 K := ⟨x, IsIntegral.of_pow hm (hx.pow_eq_one ▸ isIntegral_one)⟩
  have hz : IsPrimitiveRoot z m :=
    IsPrimitiveRoot.of_map_of_injective hx RingOfIntegers.coe_injective
  let f := Ideal.Quotient.mk w.asIdeal
  have hn : NeZero (m : 𝓞 K ⧸ w.asIdeal) := ⟨by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ne, Ideal.Quotient.eq_zero_iff_mem,
      w.natCast_mem]
    exact hp⟩
  have hy : IsPrimitiveRoot (f z) m := by
    rw [← isRoot_cyclotomic_iff, ← map_cyclotomic _ f]
    exact (hz.isRoot_cyclotomic hm).map
  have := w.asIdeal.finiteQuotientOfFreeOfNeBot w.toPrime.ne_bot
  rw [w.q_eq, Ideal.absNorm_apply]
  have hj : Function.Injective (fun i : Fin m => f z ^ i.val) :=
    fun i j h => Fin.ext (hy.pow_inj i.isLt j.isLt h)
  change m ≤ Nat.card (𝓞 K ⧸ w.asIdeal)
  exact (Nat.card_fin m).symm.le.trans (Nat.card_le_card_of_injective _ hj)

/-- Forcing large residue degree by adjoining roots of unity. -/
lemma eventually_inertiaDeg_gt (p : Nat.Primes) (n : ℕ) :
    ∀ᶠ L : Level in atTop, ∀ w : FPlace L, w.p = p → n < w.inertiaDeg ℚ := by
  let m := p.val * p.val ^ n + 1
  have hp := p.property.one_lt
  have hm : 0 < m := Nat.succ_pos _
  have hm' : NeZero m := ⟨hm.ne'⟩
  have hp' : ¬ p.val ∣ m := by
    rw [← Nat.dvd_add_iff_right (dvd_mul_right _ _), Nat.dvd_one]
    exact hp.ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ (degree_cyclotomic_pos m Qbar hm).ne'
  rw [isRoot_cyclotomic_iff] at hx
  filter_upwards [eventually_mem x] with L hL w hw
  have hx' : IsPrimitiveRoot (⟨x, hL⟩ : L) m :=
    IsPrimitiveRoot.of_map_of_injective hx (algebraMap L Qbar).injective
  apply lt_of_not_ge
  intro h
  exact (card_of_primitive w hm (hw ▸ hp') hx').not_gt (by
    rw [w.q_eq_p_pow, hw]
    exact (Nat.pow_le_pow_right (by omega) h).trans_lt (Nat.lt_succ_of_le
      (Nat.le_mul_of_pos_left _ (by omega))))

end P2.Level.Isolation
end OAI.NumberTheory.BirchSwinnertonDyer.BSD
