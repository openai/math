module

public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.GaloisBasic

/-!
# Uniqueness of a prolongation stabilized by a nonidentity automorphism

For normalized nontrivial absolute values. This strengthens P2
`fc:orb:prolongation`, with a similar proof (approximate a polynomial at the
two absolute values, here working directly over the algebraic closure).
-/

noncomputable section

open Filter Polynomial Topology

namespace OAI.NumberTheory.Langlands.AbsGal

variable {A : Type} [Field A]

private lemma near [IsAlgClosed A] (a : AbsoluteValue A ℝ) (p : A[X]) (x : A) {r : ℝ}
    (hr : 0 ≤ r)
    (h : a (p.eval x) < a p.leadingCoeff * r ^ p.natDegree) :
    ∃ y ∈ p.roots, a (x - y) < r := by
  by_contra! he
  apply h.not_ge
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots, map_mul, map_multiset_prod,
    Multiset.map_map, (IsAlgClosed.splits p).natDegree_eq_card_roots]
  apply mul_le_mul_of_nonneg_left _ (a.nonneg _)
  simpa using Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => hr) he

variable {F : Type} [Field F]

private abbrev Ω := AlgClosure

private def both (a b : AbsoluteValue (Ω F) ℝ) : Subgroup (AbsGal F) where
  carrier := {σ | (∀ x, a (σ x) = a x) ∧ ∀ x, b (σ x) = b x}
  one_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
  mul_mem' := fun h k =>
    ⟨fun _ => (h.1 _).trans (k.1 _), fun _ => (h.2 _).trans (k.2 _)⟩
  inv_mem' := by
    intro σ h
    constructor
    · intro x; simpa using (h.1 (σ⁻¹ x)).symm
    · intro x; simpa using (h.2 (σ⁻¹ x)).symm

variable {a b : AbsoluteValue (Ω F) ℝ}

variable (a b) in
private lemma orbit (x : Ω F) :
    ∃ S : Finset (Ω F), ∀ y, y ∈ S ↔ ∃ σ ∈ both a b, σ x = y := by
  have : {y | ∃ σ ∈ both a b, σ x = y}.Finite := by
    apply (minpoly F x).rootSet_finite (Ω F) |>.subset
    rintro _ ⟨σ, -, rfl⟩
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), ?_⟩
    rw [aeval_algHom_apply, minpoly.aeval, map_zero]
  exact ⟨this.toFinset, fun _ => this.mem_toFinset⟩

private lemma reindex {x : Ω F} {S : Finset (Ω F)}
    (hS : ∀ y, y ∈ S ↔ ∃ σ ∈ both a b, σ x = y)
    {σ} (hσ : σ ∈ both a b)
    (f : Ω F → Ω F) : ∏ y ∈ S, f (σ y) = ∏ y ∈ S, f y := by
  have hi {τ} (hτ : τ ∈ both a b) (y : Ω F) (hy : y ∈ S) : τ y ∈ S := by
    obtain ⟨s, hs, rfl⟩ := (hS _).mp hy
    exact (hS _).mpr ⟨τ*s, mul_mem hτ hs, rfl⟩
  exact Finset.prod_nbij' σ (σ⁻¹ : AbsGal F) (hi hσ) (hi (inv_mem hσ)) (by simp) (by simp) (by simp)

private lemma interpolate (ha : a.IsNontrivial) (hb : b.IsNontrivial) (h : ¬ a.IsEquiv b) :
    ∃ t : ℕ → Ω F, (∀ n, ∀ σ ∈ both a b, σ (t n) = t n) ∧
      Tendsto (fun n => a (t n)) atTop (𝓝 0) ∧
      Tendsto (fun n => b (1 - t n)) atTop (𝓝 0) := by
  obtain ⟨x, ax, bx⟩ := AbsoluteValue.exists_one_lt_lt_one_of_not_isEquiv ha hb h
  obtain ⟨S, hS⟩ := orbit a b x
  have sne : S.card ≠ 0 :=
    (Finset.card_pos.mpr ⟨x, (hS x).mpr ⟨1, one_mem _, rfl⟩⟩).ne'
  let u := ∏ y ∈ S, y
  have au : a u = (a x)^S.card := by
    rw [← Finset.prod_const, map_prod]
    refine Finset.prod_congr rfl fun y hy => ?_
    obtain ⟨σ, hσ, rfl⟩ := (hS y).mp hy
    exact hσ.1 x
  have bu : b u = (b x)^S.card := by
    rw [← Finset.prod_const, map_prod]
    refine Finset.prod_congr rfl fun y hy => ?_
    obtain ⟨σ, hσ, rfl⟩ := (hS y).mp hy
    exact hσ.2 x
  refine ⟨fun n => 1 / (1 + u ^ n), fun n σ hσ => ?_, ?_, ?_⟩
  · have : σ u = u := (map_prod ..).trans (reindex hS hσ id)
    rw [map_div₀, map_add, map_pow, map_one, this]
  · exact AbsoluteValue.tendsto_div_one_add_pow_nhds_zero
      (au.symm ▸ one_lt_pow₀ ax sne)
  · have hbu : b u < 1 := bu.trans_lt (pow_lt_one₀ (b.nonneg x) bx sne)
    have ht := (WithAbs.tendsto_one_div_one_add_pow_nhds_one hbu).const_sub 1
    rw [sub_self, tendsto_zero_iff_norm_tendsto_zero] at ht
    exact ht

private lemma testPolynomial
    (ha : a.IsNontrivial) (hb : b.IsNontrivial) (h : ¬ a.IsEquiv b)
    {x : Ω F} {S : Finset (Ω F)} (hs : 1 < S.card)
    (hS : ∀ y, y ∈ S ↔ ∃ σ ∈ both a b, σ x = y)
    {r : ℝ} (hr : 0 < r) :
    ∃ p : Polynomial (Ω F), p.Monic ∧ p.natDegree = S.card ∧
      (∀ σ ∈ both a b, ∀ y, σ (p.eval y) = p.eval (σ y)) ∧
      a (p.eval x) < r ∧ b (p.eval 0) < r ∧ b (p.eval 1) < r := by
  let f := ∏ y ∈ S, (X - C y)
  have fm : f.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
  have fd : f.natDegree = S.card := by
    rw [natDegree_prod_of_monic S _ (fun _ _ => monic_X_sub_C _)]
    simp
  have fx : f.eval x = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero ((hS x).mpr ⟨1, one_mem _, rfl⟩) (by simp)
  have fe (σ) (hσ : σ ∈ both a b) (y) : σ (f.eval y) = f.eval (σ y) := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C, map_prod, map_sub]
    exact reindex hS hσ (fun z => σ y - z)
  obtain ⟨t, ht, ht₀, ht₁⟩ := interpolate ha hb h
  let g := C (f.eval 0) + C (f.eval 1 - f.eval 0) * X
  let p (n) := f - C (t n) * g
  have ax : Tendsto (fun n => a ((p n).eval x)) atTop (𝓝 0) := by
    simpa [p, fx] using ht₀.mul_const (a (g.eval x))
  have by' (y) (hy : g.eval y = f.eval y) :
      Tendsto (fun n => b ((p n).eval y)) atTop (𝓝 0) := by
    simpa only [p, eval_sub, eval_mul, eval_C, hy, ← one_sub_mul, map_mul, zero_mul]
      using ht₁.mul_const (b (f.eval y))
  obtain ⟨n, hn⟩ := ((ax.eventually (gt_mem_nhds hr)).and
    (((by' 0 (by simp [g])).eventually (gt_mem_nhds hr)).and
      ((by' 1 (by simp [g])).eventually (gt_mem_nhds hr)))).exists
  have hd : (C (t n) * g).degree < f.degree := by
    apply degree_lt_degree
    rw [fd]
    refine lt_of_le_of_lt ?_ hs
    unfold g
    compute_degree!
  refine ⟨p n, (leadingCoeff_sub_of_degree_lt hd).trans fm, ?_, fun σ hσ y => ?_, hn⟩
  · exact (natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hd)).trans fd
  · simp only [p, g, eval_sub, eval_mul, eval_add, eval_C, eval_X,
      map_sub, map_mul, map_add, fe σ hσ, map_zero, map_one, ht n σ hσ]

private lemma contradiction
    (ha : a.IsNontrivial) (hb : b.IsNontrivial) (h : ¬ a.IsEquiv b)
    {x : Ω F} {S : Finset (Ω F)} (hs : 1 < S.card)
    (hS : ∀ y, y ∈ S ↔ ∃ σ ∈ both a b, σ x = y) : False := by
  classical
  obtain ⟨d, dpos, dsmall, gap⟩ : ∃ d : ℝ, 0 < d ∧ 2*d ≤ 1 ∧
      ∀ i j : S, a (i.val - j.val) < 2*d → i = j := by
    let nums : Finset ℝ :=
      insert 1 (S.offDiag.image (fun z => a (z.1 - z.2)))
    obtain ⟨m, hm, hmin⟩ := nums.exists_min_image id ⟨1, by simp [nums]⟩
    have hm' : 0 < m := by
      rcases Finset.mem_insert.mp hm with rfl|hm
      · exact one_pos
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hm
      exact a.pos (sub_ne_zero.mpr (Finset.mem_offDiag.mp hz).2.2)
    refine ⟨m/2, by positivity, ?_, fun i j hij => ?_⟩
    · rw [show 2 * (m / 2) = m by ring]
      exact hmin 1 (by simp [nums])
    · by_contra ne
      apply (not_le_of_gt (show a (i.val - j.val) < m by linarith))
      exact hmin _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_offDiag.mpr ⟨i.property, j.property, fun h => ne (Subtype.ext h)⟩,
          rfl⟩))
  obtain ⟨p, pm, pd, pe, ax, b0, b1⟩ := testPolynomial ha hb h hs hS (pow_pos dpos S.card)
  obtain ⟨y, hy, hyx⟩ := near a p x dpos.le (by rwa [pm.leadingCoeff, map_one, one_mul, pd])
  choose σ hσ σx using fun i : S => (hS _).mp i.property
  let R := p.roots.toFinset
  let f (i : S) : R := ⟨σ i y, Multiset.mem_toFinset.mpr ((mem_roots pm.ne_zero).mpr (by
    show p.eval (σ i y) = 0
    rw [← pe _ (hσ i), show p.eval y = 0 from (mem_roots pm.ne_zero).mp hy, map_zero]))⟩
  have close (i : S) : a (i.val - (f i).val) < d := by
    rw [← σx i]
    change a (σ i x - σ i y) < d
    rwa [← map_sub, (hσ i).1]
  have inj : Function.Injective f := by
    intro i j e
    apply gap
    refine (a.sub_le _ (f i) _).trans_lt ?_
    rw [two_mul, a.map_sub (f i)]
    exact add_lt_add (close i) (e.symm ▸ close j)
  have card : Fintype.card R ≤ Fintype.card S := by
    rw [Fintype.card_coe, Fintype.card_coe, ← pd]
    exact (Multiset.toFinset_card_le p.roots).trans (by rw [(IsAlgClosed.splits p).natDegree_eq_card_roots])
  have sur : Function.Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, card.antisymm' (Fintype.card_le_of_injective f inj)⟩).2
  have same (z) (hz : z ∈ p.roots) : b z = b y := by
    obtain ⟨i, e⟩ := sur ⟨z, Multiset.mem_toFinset.mpr hz⟩
    rw [← show σ i y = z from congrArg Subtype.val e, (hσ i).2]
  obtain ⟨v, hv, bv⟩ := near b p 0 dpos.le (by rwa [pm.leadingCoeff, map_one, one_mul, pd])
  obtain ⟨w, hw, bw⟩ := near b p 1 dpos.le (by rwa [pm.leadingCoeff, map_one, one_mul, pd])
  rw [b.map_sub, sub_zero, same v hv] at bv
  have e := b.sub_le 1 w 0
  rw [sub_zero, map_one, sub_zero, same w hw] at e
  linarith

public theorem abv_equiv {a b : AbsoluteValue (AlgClosure F) ℝ}
    (ha : a.IsNontrivial) (hb : b.IsNontrivial)
    {σ : AbsGal F} (hσ : σ ≠ 1)
    (ha' : ∀ x, a (σ x) = a x) (hb' : ∀ x, b (σ x) = b x) :
    a.IsEquiv b := by
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := not_forall.mp fun h => hσ (AlgEquiv.ext h)
  obtain ⟨S, hS⟩ := orbit a b x
  have hs : 1 < S.card := Finset.one_lt_card.mpr
    ⟨σ x, (hS _).mpr ⟨σ, ⟨ha', hb'⟩, rfl⟩, x, (hS _).mpr ⟨1, one_mem _, rfl⟩, hx⟩
  exact not_not.mp fun h => contradiction ha hb h hs hS

/-- A non-identity absolute Galois element preserving a prolongation determines it. -/
public theorem abv_unique [NumberField F] {σ : AbsGal F} (hσ : σ ≠ 1)
    {a b : AbsoluteValue (AlgClosure F) ℝ} {v w : Place F}
    (ha : ∀ x, a (algebraMap F _ x) = v.abv x)
    (hb : ∀ x, b (algebraMap F _ x) = w.abv x)
    (ha' : ∀ x, a (σ x) = a x) (hb' : ∀ x, b (σ x) = b x) : a = b := by
  have nt {a : AbsoluteValue (AlgClosure F) ℝ} {v : Place F}
      (h : ∀ x, a (algebraMap F _ x) = v.abv x) : a.IsNontrivial := by
    obtain ⟨x, hx, hx'⟩ := v.isNontrivial
    exact ⟨_, (_root_.map_ne_zero _).mpr hx, (h x).trans_ne hx'⟩
  have e := abv_equiv (nt ha) (nt hb) hσ ha' hb'
  obtain rfl : v = w := Place.eq_of_isEquiv (by
    intro x y
    rw [← ha, ← ha, ← hb, ← hb]
    exact e ..)
  obtain ⟨c, -, hc⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp e
  obtain ⟨x, hx⟩ := v.exists_one_lt_abv
  obtain rfl : c = 1 := (Real.strictMono_rpow_of_base_gt_one hx).injective
    (by simpa [ha, hb] using congrFun hc (algebraMap _ _ x))
  ext x
  simpa using congrFun hc x

end OAI.NumberTheory.Langlands.AbsGal
