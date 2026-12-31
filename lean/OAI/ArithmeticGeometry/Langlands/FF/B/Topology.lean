module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Basic

/-!
# Further topology of annuli

Neighborhoods, units and multiplicative elements.
-/

@[expose] public noncomputable section

namespace OAI.ArithmeticGeometry.Langlands.FF.B

open NumberTheory.Langlands

open Filter Topology

variable [Theory] {p : ℕ} [Fact p.Prime]
variable {R : Type} [NormedCommRing R] [NormOneClass R] [NormPowClass R]
  [IsUltrametricDist R] [CharP R p] [PerfectRing R p]
variable {I J : Region}

variable {x y : B p R I}

/-- Nonzero, and multiplication scales each Gauss norm. -/
structure MulStrict (x : B p R I) : Prop where
  ne : x ≠ 0
  eq {s : ℝ} : s ∈ I → ∀ y, gauss s (x*y) = gauss s x * gauss s y

namespace MulStrict

lemma of_ne [NormMulClass R] (hx : x ≠ 0) : MulStrict x :=
  ⟨hx, fun _ _ => gauss_mul ..⟩

lemma inducing (hx : MulStrict x) : IsUniformInducing (fun y => x*y) := by
  apply AddMonoidHom.isUniformInducing_of_isInducing (f := AddMonoidHom.mulLeft x)
  refine isInducing_iff_nhds.mpr fun y => le_antisymm (map_le_iff_le_comap.mp
    ((continuous_const.mul continuous_id).tendsto y)) ?_
  let l := comap (x * ·) (𝓝 (x*y))
  have ht : Tendsto (x * ·) l (𝓝 (x*y)) := tendsto_comap
  refine tendsto_id'.mp ((tendsto_iff _).mpr fun s hs => ?_)
  have hn : gauss s x ≠ 0 := (gauss_pos s hx.ne).ne'
  simpa only [← mul_sub, hx.eq hs, zero_div, mul_div_cancel_left₀ _ hn] using!
    ((tendsto_iff _).mp ht s hs).div_const (gauss s x)

lemma regular (hx : MulStrict x) : IsRegular x :=
  isLeftRegular_iff_isRegular.mp hx.inducing.isInducing.injective

lemma isClosed_dvd (hx : MulStrict x) : IsClosed {y | x ∣ y} := by
  have he : {y | x ∣ y} = Set.range (x * ·) :=
    Set.ext fun _ => exists_congr fun _ => eq_comm
  rw [he]
  exact hx.inducing.isComplete_range.isClosed

lemma one : MulStrict (1 : B p R I) := ⟨one_ne_zero, by simp⟩

lemma mul (hx : MulStrict x) (hy : MulStrict y) : MulStrict (x*y) :=
  ⟨(hx.regular.mul hy.regular).ne_zero, fun hs z => by
    rw [mul_assoc, hx.eq hs, hx.eq hs, hy.eq hs, mul_assoc]⟩

lemma pow (hx : MulStrict x) (n : ℕ) : MulStrict (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ _ ih => rw [pow_succ]; exact ih.mul hx

end MulStrict

lemma isUnit_of_gauss_sub_one (h : ∀ s ∈ I, gauss s (x-1) < 1) : IsUnit x := by
  have sum : Summable (fun n : ℕ => (1-x)^n) :=
    summable_iff.mpr fun s hs => by
      rw [Nat.cofinite_eq_atTop]
      simpa only [gauss_pow, ← gauss_neg s (1-x), neg_sub] using
        tendsto_pow_atTop_nhds_zero_of_lt_one (gauss_nonneg ..) (h s hs)
  exact IsUnit.of_mul_eq_one _ (by simpa using sum.one_sub_mul_tsum_pow)

lemma isUnit_of_gauss_sub_lt (hy : IsUnit y) (mul : MulStrict y)
    (h : ∀ s ∈ I, gauss s (x-y) < gauss s y) : IsUnit x := by
  obtain ⟨z, rfl⟩ := hy.dvd (a := x)
  refine hy.mul (isUnit_of_gauss_sub_one fun s hs => ?_)
  have hs' : gauss s y * gauss s (z-1) < gauss s y * 1 := by
    rw [← mul.eq hs, mul_sub, mul_one, mul_one]
    exact h s hs
  exact lt_of_mul_lt_mul_left hs' (gauss_nonneg ..)

lemma exists_gauss_base (x : B p R I) {U : Set (B p R I)} (h : U ∈ 𝓝 x) :
    ∃ a ∈ I, ∃ b ∈ I, ∃ ε > 0, ∀ y,
      max (gauss a (y-x)) (gauss b (y-x)) < ε → y ∈ U := by
  let P := I.carrier × I.carrier × {ε : ℝ // 0 < ε}
  let V (t : P) := {y | max (gauss t.1 (y-x)) (gauss t.2.1 (y-x)) < (t.2.2 : ℝ)}
  have hi : (⨅ t, 𝓟 (V t)) ≤ 𝓝 x := by
    refine tendsto_id'.mp <| (tendsto_iff _).mpr fun s hs =>
      Metric.tendsto_nhds.mpr fun ε he => mem_iInf_of_mem
        (⟨⟨s, hs⟩, ⟨s, hs⟩, ⟨ε, he⟩⟩ : P) (fun y hy => ?_)
    change dist (gauss s (y-x)) _ < _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (gauss_nonneg ..)]
    exact (max_lt_iff.mp hy).1
  have sub (a b : I.carrier) (δ : {x : ℝ // 0 < x}) (t : P)
      (h₁ : t.1 ∈ Set.Icc a b) (h₂ : t.2.1 ∈ Set.Icc a b) (hd : δ ≤ t.2.2) :
      𝓟 (V (a, b, δ)) ≤ 𝓟 (V t) :=
    principal_mono.mpr fun _ hy =>
      (max_le (gauss_le_max _ a.2 b.2 h₁) (gauss_le_max _ a.2 b.2 h₂)).trans_lt
        (lt_of_lt_of_le hy hd)
  have hd : Directed (· ≥ ·) (fun t => 𝓟 (V t)) := by
    rintro ⟨a, b, e⟩ ⟨c, d, f⟩
    refine ⟨⟨min (min a b) (min c d), max (max a b) (max c d), min e f⟩,
      sub _ _ _ _ ?_ ?_ (min_le_left ..), sub _ _ _ _ ?_ ?_ (min_le_right ..)⟩ <;> simp
  have : Nonempty P :=
    let s := I.nonempty.coe_sort.some
    ⟨⟨s, s, ⟨1, one_pos⟩⟩⟩
  obtain ⟨⟨a, b, e⟩, ht⟩ := (mem_iInf_of_directed hd _).mp (hi h)
  exact ⟨a, a.2, b, b.2, e, e.2, fun _ h => ht h⟩

lemma mem_of_approx {K : Set (B p R I)} (hK : IsClosed K)
    (h : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → ∀ ε > 0, ∃ y ∈ K,
      max (gauss a (y-x)) (gauss b (y-x)) < ε) : x ∈ K := by
  by_contra hx
  obtain ⟨a, ha, b, hb, e, he, base⟩ := exists_gauss_base x (hK.isOpen_compl.mem_nhds hx)
  rcases le_total a b with h' | h'
  · obtain ⟨y, hy, hy'⟩ := h a ha b hb h' e he
    exact base y hy' hy
  · obtain ⟨y, hy, hy'⟩ := h b hb a ha h' e he
    exact base y (by rwa [max_comm]) hy

lemma exists_approx {S : Set (B p R I)} (h : x ∈ closure S)
    (a b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ y ∈ S, max (gauss a (y-x)) (gauss b (y-x)) < ε := by
  let U := {y | max (gauss a (y-x)) (gauss b (y-x)) < ε}
  have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  obtain ⟨y, hy, hy'⟩ := mem_closure_iff.mp h U hu (by simpa [U])
  exact ⟨y, hy', hy⟩

lemma denseRange_res (h : J ≤ I) (hp : I.plus → J.plus) : DenseRange (res p R h) := by
  refine dense_teich.mono ?_
  change Submodule.span _ _ ≤ (res p R h).range.toSubmodule
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, res_teich x (hx ∘ hp)⟩

/-- If the radii are unchanged and only the plus condition differs,
restriction has closed range. -/
lemma isClosed_range_res (h : J ≤ I) (hall : I.carrier ⊆ J.carrier) :
    IsClosed (Set.range (res p R h)) := by
  suffices IsInducing (res p R h) from
    (AddMonoidHom.isUniformInducing_of_isInducing this).isComplete_range.isClosed
  refine isInducing_iff_nhds.mpr fun x => le_antisymm
    (map_le_iff_le_comap.mp (continuous_res.tendsto x)) ?_
  have ht : Tendsto (res p R h) _ (𝓝 (res p R h x)) := tendsto_comap
  refine tendsto_id'.mp ((tendsto_iff x).mpr fun s hs => ?_)
  simpa only [← map_sub, gauss_res (show s ∈ J from hall hs)] using!
    (tendsto_iff _).mp ht s (hall hs)

/-- Gluing for principal ideals. -/
lemma dvd_of_dvd_restrict (hp : ¬ I.plus) (hy : MulStrict y)
    (h : ∀ a, ∀ ha : a ∈ I, ∀ b, ∀ hb : b ∈ I, ∀ hab : a ≤ b,
      let r := res p R (show Region.Icc a b (I.pos ha) hab ≤ I from Region.icc_le ha hb)
      r y ∣ r x) : y ∣ x := by
  refine mem_of_approx hy.isClosed_dvd fun a ha b hb hab ε he => ?_
  let J := Region.Icc a b (I.pos ha) hab
  have hj : J ≤ I := Region.icc_le ha hb
  have hja : a ∈ J := ⟨le_rfl, hab⟩
  have hjb : b ∈ J := ⟨hab, le_rfl⟩
  let r := res p R hj
  obtain ⟨z, hz⟩ := h a ha b hb hab
  change B p R J at z
  change r x = r y * z at hz
  let U := {w | max (gauss a (r y * w - r x)) (gauss b (r y * w - r x)) < ε}
  have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have huz : z ∈ U := by simpa [U, hz]
  obtain ⟨w, hw⟩ := (denseRange_res hj hp).exists_mem_open hu ⟨z, huz⟩
  refine ⟨y*w, ⟨w, rfl⟩, ?_⟩
  rw [← gauss_res (h := hj) hja, ← gauss_res (h := hj) hjb, map_sub, map_mul]
  exact hw

end OAI.ArithmeticGeometry.Langlands.FF.B
