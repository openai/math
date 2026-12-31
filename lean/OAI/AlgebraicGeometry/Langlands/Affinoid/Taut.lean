module

public import OAI.AlgebraicGeometry.Langlands.Affinoid.Hoop
import OAI.AlgebraicGeometry.Langlands.AffinoidQuotients

/-!
# Bounded functions on the unit torus
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.Affinoid

open ArithmeticGeometry.Langlands

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

open MvPolynomial
variable {ι : Type} [Fintype ι]

abbrev plug (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (ι : Type) [Fintype ι] : MvPolynomial ι K →ₐ[K] Hoop K ι :=
  aeval (rim K)

variable (K ι)
lemma exists_flex :
    ∃ x : Berk (Hoop K ι),
      (∀ i, x (rim K i) = 1) ∧
      (∀ p d, ‖p.coeff d‖ ≤ x (plug K ι p)) ∧
      ∀ a (y : HoopPt K ι), ‖y a‖ ≤ x a := by
  let P := hoop K ι
  obtain ⟨x,hx,h⟩ := P.exists_gauss_ineq 1 (memo_hoop.mpr (by intro; simp))
  simp only [Pi.one_apply, norm_one] at hx
  have mon (e) : x (P.mon e) = 1 := by simp [Polybox.mon, aeval_monomial,Finsupp.prod,hx]
  simp only [mon, mul_one] at h
  refine ⟨x,hx,h,fun a y => ?_⟩
  refine (isClosed_le (continuous _).norm (show Continuous x from
    (x.continuous_val K).norm.congr (fun _ => x.norm_val ..))).closure_subset_iff.mpr ?_ (P.dense_laurent a)
  rintro b ⟨d,p,hu,he⟩
  have hy (i) : ‖y (P.X i)‖ = 1 := hoop_norm y i
  have hmon : x (P.mon d) = ‖y (P.mon d)‖ := by
    simp [Polybox.mon,aeval_monomial,Finsupp.prod,hx,hy]
  refine le_of_mul_le_mul_left ?_ ((norm_pos_iff.mpr (hu.map y).ne_zero))
  rw [← norm_mul,← map_mul, ← hmon, ← map_mul, he]
  conv_lhs => rw [p.as_sum,map_sum,map_sum]
  refine NA.sum_le (apply_nonneg _ _) (fun e _ => ?_)
  apply le_trans _ (h p e)
  simp [aeval_monomial,Finsupp.prod,hy]

def flex : Berk (Hoop K ι) := (exists_flex K ι).choose

variable {K ι}

@[simp] lemma flex_rim (i) : flex K ι (rim K i) = 1 :=
  (exists_flex K ι).choose_spec.1 i

lemma flex_coeff (p : MvPolynomial ι K) (d) : ‖p.coeff d‖ ≤ flex K ι (plug K ι p) :=
  (exists_flex K ι).choose_spec.2.1 p d

lemma le_flex (x : HoopPt K ι) (a) : ‖x a‖ ≤ flex K ι a :=
  (exists_flex K ι).choose_spec.2.2 a x

lemma flex_le {a : Hoop K ι} {c} (h : ∀ x : HoopPt K ι, ‖x a‖ ≤ c) :
    flex K ι a ≤ c := pt_bound h _

lemma flex_sub_rim (i : ι) (c : K) :
    1 ≤ flex K ι (rim K i - algebraMap K _ c) := by
  classical
  have e := flex_coeff (X i - C c) (.single i 1)
  rw [coeff_sub, map_sub] at e
  simpa [plug, coeff_C, coeff_X, eq_comm] using e

def Taut (a : Hoop K ι) : Prop := ∀ x : HoopPt K ι, ‖x a‖ ≤ 1

namespace Taut

variable {a b : Hoop K ι}

lemma iff : Taut a ↔ flex K ι a ≤ 1 := ⟨flex_le, fun h x => (le_flex x _).trans h⟩

lemma const {c : K} (h : ‖c‖ ≤ 1) : Taut (algebraMap K (Hoop K ι) c) :=
  fun x => by simpa

lemma rim' (i) : Taut (rim K (ι := ι) i) := fun x => (hoop_norm x i).le

lemma add (ha : Taut a) (hb : Taut b) : Taut (a+b) :=
  fun x => by rw [map_add]; exact NA.add_le (ha x) (hb x)

lemma sub (ha : Taut a) (hb : Taut b) : Taut (a-b) :=
  fun x => by rw [map_sub]; exact NA.sub_le (ha x) (hb x)

lemma mul (ha : Taut a) (hb : Taut b) : Taut (a*b) :=
  fun x => by rw [map_mul,norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha x)).trans (hb x)

lemma comp (ha : Taut a) (f : Hoop K ι →ₐ[K] Hoop K ι) : Taut (f a) :=
  fun x => ha (x.comp f)

lemma divide (ha : Taut a) (x : HoopPt K ι) :
    ∃ f : ι → Hoop K ι, (∀ i, Taut (f i)) ∧
    a - algebraMap K _ (x a) = ∑ i, (rim K i - algebraMap K _ (x (rim K i))) * f i := by
  classical
  let c i := algebraMap K (Hoop K ι) (x (rim K i))
  let t i := rim K i - c i
  let v (s : Finset ι) i := if i ∈ s then rim K i else c i
  have hv (s) (y : HoopPt K ι) (i) : ‖y (v s i)‖ = 1 := by
    by_cases e : i ∈ s <;> simp [v,c,e,hoop_norm]
  choose j hj using fun s => hoop_hom _ (hv s)
  have je : j ∅ = (Algebra.ofId K _).comp x :=
    hoop_ext (fun i => by simp [hj,v,c])
  have ju : j Finset.univ = AlgHom.id K _ :=
    hoop_ext (fun i => by simp [hj,v])
  suffices h : ∀ s, ∃ f : ι → Hoop K ι, (∀ i ∈ s, Taut (f i)) ∧
      j s a - j ∅ a = ∑ i ∈ s, t i * f i by
    simpa [je,ju,t,c] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s hi ih =>
    let I := Ideal.span {t i}
    let π := Ideal.Quotient.mkₐ K I
    have := Affinoid.isClosed K I
    have e : π.comp (j (insert i s)) = π.comp (j s) := by
      apply hoop_ext
      intro k
      simp only [AlgHom.comp_apply,hj,v]
      by_cases hk : k = i
      · subst k
        rw [ite_eq_left (Finset.mem_insert_self ..), ite_eq_right hi,
          ← sub_eq_zero, ← map_sub]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
      simp [hk]
    have ed : t i ∣ j (insert i s) a - j s a := by
      have eq : π (j (insert i s) a - j s a) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact AlgHom.congr_fun e a
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp eq)
    obtain ⟨b,hb⟩ := ed
    have tb : Taut b := by
      have hd := iff.mp ((ha.comp (j (insert i s))).sub (ha.comp (j s)))
      rw [hb,map_mul] at hd
      exact iff.mpr ((le_mul_of_one_le_left (apply_nonneg _ _) (flex_sub_rim i _)).trans hd)
    obtain ⟨f,hf,ef⟩ := ih
    refine ⟨Function.update f i b, fun k hk => ?_, ?_⟩
    · rcases Finset.mem_insert.mp hk with rfl|hk
      · simpa
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
      exact hf _ hk
    · rw [Finset.sum_insert hi, Function.update_self, ← hb,
        sub_add_sub_cancel _ (j s a) _ |>.symm, ef]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]

lemma lipschitz (ha : Taut a) (x y : HoopPt K ι)
    (h : Blur (y ∘ rim K) (x ∘ rim K)) : ‖y a - x a‖ < 1 := by
  obtain ⟨f,hf,e⟩ := ha.divide x
  apply_fun y at e
  simp at e
  rw [e]
  apply NA.sum_lt one_pos
  intro i _
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (hf i y)) (h i)
end Taut

lemma flex_hit (a : Hoop K ι) (h : flex K ι a = 1) :
    ∃ x : HoopPt K ι, ‖x a‖ = 1 := by
  by_contra! hh
  exact (pt_small (fun x => lt_of_le_of_ne ((le_flex x a).trans h.le) (hh x)) _).ne h

private lemma twists {m : ℕ} (hm : 0 < m) :
    ∃ s : Finset K, (∀ z ∈ s, ‖z‖ = 1) ∧
      ∀ x y : K, ‖y‖ = 1 → ‖x^m-y^m‖ < 1 → ∃ z ∈ s, ‖x - z*y‖ < 1 := by
  classical
  let p : Polynomial K := Polynomial.X^m - Polynomial.C 1
  have hp : p.Monic := Polynomial.monic_X_pow_sub_C _ hm.ne'
  refine ⟨p.roots.toFinset, fun z hz => ?_, fun x y hy h => ?_⟩
  · have t := (Polynomial.mem_roots hp.ne_zero).mp (Multiset.mem_toFinset.mp hz)
    simp [Polynomial.IsRoot,p,sub_eq_zero] at t
    refine pow_left_inj₀ (norm_nonneg _) zero_le_one hm.ne' |>.mp ?_
    rw [← norm_pow, t]; simp
  have hy' : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; simp)
  have lt : ‖p.eval (x/y)‖ < 1 := by
    have e : p.eval (x/y) = (x^m-y^m)/y^m := by simp [p, div_pow, sub_div, hy']
    rwa [e, norm_div, norm_pow, hy, one_pow, div_one]
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp] at lt
  by_contra! t
  apply lt.not_ge
  rw [show ∀ z : K, ‖z‖ = normHom z from fun _ => rfl, map_multiset_prod]
  refine Multiset.one_le_prod (by
    simp only [Multiset.map_map, Multiset.mem_map]
    rintro _ ⟨z,hz,rfl⟩
    change 1 ≤ ‖x/y-z‖
    rw [div_sub' hy', norm_div, hy, div_one, mul_comm]
    exact t z (Multiset.mem_toFinset.mpr hz))

lemma flex_dodge (a : Hoop K ι) (h : flex K ι a = 1) {m : ℕ} (hm : 0 < m) :
    ∃ y : HoopPt K ι, ∀ x : HoopPt K ι,
      Blur ((x ∘ rim K)^m) ((y ∘ rim K)^m) → ‖x a‖ = 1 := by
  classical
  have taut := Taut.iff.mpr h.le
  obtain ⟨s,hs,es⟩ := twists (K := K) hm
  choose g hg using fun u : ι → ↥s => hoop_hom (K := K)
    (fun i => (u i).1 • rim K i)
    (fun z i => by rw [map_smul, norm_smul, hs _ (u i).2, hoop_norm, one_mul])
  have rot (x : HoopPt K ι) (u) (i) :
      (x.comp (g u)) (rim K i) = (u i).1 * x (rim K i) := by simp [hg]
  have e (u) : flex K ι (g u a) = 1 := by
    apply le_antisymm (Taut.iff.mp (taut.comp _))
    obtain ⟨x,hx⟩ := flex_hit a h
    obtain ⟨y,hy⟩ := hoop_pt (x := fun i => x (rim K i) / (u i).1)
      (fun i => by simp [hoop_norm, hs _ (u i).2])
    have ec : y.comp (g u) = x := hoop_ext fun i => by
      have : (u i).1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hs _ (u i).2]; simp)
      rw [rot, hy, mul_div_cancel₀ _ this]
    rw [← hx, ← ec]
    exact le_flex y _
  obtain ⟨y,hy⟩ := flex_hit (∏ u, g u a) (by simp [map_prod, e])
  rw [map_prod,norm_prod] at hy
  refine ⟨y, fun x b => ?_⟩
  choose u hu eu using fun i => es (x (rim K i)) _ (hoop_norm y i) (b i)
  let z : ι → ↥s := fun i => ⟨_, hu i⟩
  let w := y.comp (g z)
  have t : ‖w a‖ = 1 := by
    refine le_antisymm (taut w) ?_
    rw [← hy, ← Finset.mul_prod_erase _ _ (Finset.mem_univ z)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ => norm_nonneg _) (fun _ _ => taut.comp _ y))
  have lt := taut.lipschitz w x (fun i => by simpa [w, hg] using eu i)
  rw [← sub_add_cancel (x a) (w a), NA.add_eq_right (lt.trans_eq t.symm), t]

end OAI.AlgebraicGeometry.Langlands.Affinoid
