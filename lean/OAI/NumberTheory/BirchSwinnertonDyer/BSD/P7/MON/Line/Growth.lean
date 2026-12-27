module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Hecke
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line.Rank.Format
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.ProductImpl
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Gal
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.FieldProduct

/-!
# Sparse arithmetic degree growth

We control character values on integral boxes by principal ideles and
the outer character. For any fixed test moment, make the small-prime
factors trivial by choice of box. At remaining places a local degree
cost to that power is at most the norm; combine by the product formula.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line

open Filter Topology
open Nat (Primes)

variable {K : Type} [Field K] [NumberField K] [Places K]

open Rank CFT

section Boxes

private abbrev dim (K : Type) [Field K] [NumberField K] := Module.finrank ℚ K

open NumberField

variable (K) in
private def vectors : Module.Basis (Fin (dim K)) ℚ K :=
  (integralBasis K).reindex ((integralBasis K).indexEquiv (Module.finBasis ℚ K))

omit [Places K] in
private lemma vectors_integral (i) : IsIntegral ℤ (vectors K i) := by
  rw [vectors, Module.Basis.reindex_apply, integralBasis_apply]
  exact (RingOfIntegers.basis K _).property

variable (K) in
private def moves (n : ℕ) (i : Fin (dim K)) : K :=
  (n.factorial : K) * vectors K i

omit [Places K] in
private lemma span (n : ℕ) :
    Submodule.span ℚ (Set.range (moves K n)) = ⊤ := by
  apply top_unique
  rw [← (vectors K).span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  have e : vectors K i = (n.factorial : ℚ)⁻¹ • moves K n i := by
    simp [moves, Rat.smul_def, n.factorial_ne_zero]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [Places K] in
private lemma grid_factor (n : ℕ) (t) :
    ∃ z, IsIntegral ℤ z ∧ grid (moves K n) t = 1 + (n.factorial : K) * z := by
  refine ⟨∑ i, (t i : K) * vectors K i, IsIntegral.sum _ (fun i _ =>
    IsIntegral.mul (isIntegral_natCast (R := ℤ) _) (vectors_integral _)), ?_⟩
  rw [grid, Finset.mul_sum]
  simp [moves, mul_left_comm]

omit [Places K] in
private lemma grid_integral (n : ℕ) (t) : IsIntegral ℤ (grid (moves K n) t) := by
  obtain ⟨z, hz, e⟩ := grid_factor (K := K) n t
  rw [e]
  exact isIntegral_one.add ((isIntegral_natCast (R := ℤ) _).mul hz)

private lemma local_le {x : K} (hx : IsIntegral ℤ x) (v : FPlace K) :
    ‖algebraMap K v.Completion x‖ ≤ 1 :=
  norm_le_one_of_integral_int (hx.map (Algebra.ofId K v.Completion))

private lemma small_factor (v : FPlace K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖(n.factorial : v.Completion)‖ < ε := by
  have h : ‖(v.p.val : v.Completion)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[v.p] v.Completion), norm_algebraMap']
    exact Padic.norm_p_lt_one
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε h
  filter_upwards [eventually_ge_atTop (v.p.val ^ k)] with n hn
  obtain ⟨d, hd⟩ := Nat.dvd_factorial (pow_pos v.p.property.pos k) hn
  rw [hd, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity)
    (norm_le_one_of_integral_int (isIntegral_natCast (R := ℤ) d))) hk

private lemma moves_small (ℓ : Primes) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, ‖diag ℓ (moves K n i)‖ ≤ ε := by
  filter_upwards [eventually_all.mpr (fun w : Focus K ℓ => small_factor w.1 hε)] with n h i
  refine (pi_norm_le_iff_of_nonneg hε.le).mpr (fun w => ?_)
  rw [diag_apply, moves, map_mul, map_natCast, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (local_le (vectors_integral _) _)).trans
    (h w).le

private lemma grid_small (v : FPlace K) {s : Set v.Completion} (hs : s ∈ 𝓝 1) :
    ∀ᶠ n in atTop, ∀ t, algebraMap K _ (grid (moves K n) t) ∈ s := by
  obtain ⟨ε, he, hb⟩ := Metric.mem_nhds_iff.mp hs
  filter_upwards [small_factor v he] with n hn t
  obtain ⟨z, hz, e⟩ := grid_factor (K := K) n t
  apply hb
  rw [Metric.mem_ball, dist_eq_norm, e, map_add, map_one, add_sub_cancel_left, map_mul,
    map_natCast, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (local_le hz v)) hn

private lemma grid_nz : ∀ᶠ n in atTop, ∀ t, grid (moves K n) t ≠ 0 := by
  let v : FPlace K := Classical.ofNonempty
  filter_upwards [grid_small v (isOpen_ne.mem_nhds one_ne_zero)] with n hn t
  exact (map_ne_zero (algebraMap K _)).mp (hn t)

end Boxes

omit [Places K] in
private lemma grid_complex (n : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ σ : Tag K, ∀ t, (∀ i, t i ≤ T) →
      ‖σ (grid (moves K n) t)‖ ≤ (T : ℝ)^2 := by
  refine eventually_all.mpr (fun σ => ?_)
  let B := ∑ i, ‖σ (moves K n i)‖
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1+B)),
    eventually_ge_atTop 1] with T h h1 t ht
  rw [grid, map_add, map_one, map_sum]
  apply (norm_add_le _ _).trans
  rw [norm_one]
  calc
    _ ≤ 1 + T*B := by
      gcongr
      apply (norm_sum_le _ _).trans
      rw [show B = ∑ i, ‖σ (moves K n i)‖ from rfl, Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast]
      gcongr
      exact ht i
    _ ≤ T * (1 + B) := by rw [mul_add, mul_one]; gcongr; exact_mod_cast h1
    _ ≤ _ := by rw [sq]; gcongr

section Stamp

open IntermediateField

private def Stamp (m c : ℕ) (y : ℂ) (D : ℝ) : Prop :=
  Rank.Bounded y (D^c) ∧
  ∃ E : IntermediateField ℚ ℂ, FiniteDimensional ℚ E ∧
    (Module.finrank ℚ E : ℝ)^m ≤ D ∧ y ∈ E

variable {m c : ℕ}

private lemma Stamp.one : Stamp m c 1 1 :=
  ⟨⟨isIntegral_one, fun _ => by simp⟩, ⊥, inferInstance, by simp, one_mem _⟩

private lemma sup_moment (E F : IntermediateField ℚ ℂ) {D D' : ℝ}
    (h : (Module.finrank ℚ E : ℝ)^m ≤ D)
    (h' : (Module.finrank ℚ F : ℝ)^m ≤ D') :
    (Module.finrank ℚ ↥(E ⊔ F) : ℝ)^m ≤ D * D' := by
  apply le_trans _ (mul_le_mul h h' (by positivity) (le_trans (by positivity) h))
  rw [← mul_pow]
  gcongr
  exact_mod_cast finrank_sup_le E F

private lemma Stamp.mul {x y : ℂ} {D D' : ℝ}
    (hx : Stamp m c x D) (hy : Stamp m c y D') :
    Stamp m c (x*y) (D*D') := by
  obtain ⟨⟨ix, bx⟩, E, d, hd, ex⟩ := hx
  obtain ⟨⟨iy, by'⟩, F, d', hd', fy⟩ := hy
  exact ⟨⟨ix.mul iy, fun σ => by
    rw [map_mul, norm_mul, mul_pow]
    exact mul_le_mul (bx σ) (by' σ) (norm_nonneg _) ((norm_nonneg _).trans (bx σ))⟩,
    E ⊔ F, inferInstance, sup_moment E F hd hd',
    (E ⊔ F).mul_mem ((le_sup_left : E ≤ _) ex) ((le_sup_right : F ≤ _) fy)⟩

private lemma Stamp.pow {x : ℂ} {D : ℝ} (hx : Stamp m c x D) (n : ℕ) :
    Stamp m c (x^n) (D^n) := by
  induction n with
  | zero => simpa using Stamp.one
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul hx

private lemma Stamp.prod {ι : Type} (s : Finset ι) {x : ι → ℂ} {D : ι → ℝ}
    (hx : ∀ i, Stamp m c (x i) (D i)) :
    Stamp m c (∏ i ∈ s, x i) (∏ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Stamp.one
  | @insert i s hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi]; exact (hx i).mul ih

private lemma Stamp.mono {x : ℂ} {D D' : ℝ} (hx : Stamp m c x D) (e : D ≤ D') :
    Stamp m c x D' := by
  obtain ⟨⟨i, b⟩, E, d, hd, ex⟩ := hx
  exact ⟨⟨i, fun σ => (b σ).trans (pow_le_pow_left₀ (le_trans (by positivity) hd) e c)⟩,
    E, d, hd.trans e, ex⟩

end Stamp

variable {ℓ : Primes} [Algebra ℚ_[ℓ] ℂ]
  {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F]
  {h : F →ₐ[ℚ_[ℓ]] ℂ} {A : Ide K →* Fˣ} {θ : GalAbs K →* ℂ}

private lemma grows : Tendsto (fun v : FPlace K => v.q) cofinite atTop := by
  have t : Tendsto (fun v : FPlace K => v.p.val) cofinite cofinite :=
    Subtype.val_injective.tendsto_cofinite.comp FPlace.tendsto_p
  rw [Nat.cofinite_eq_atTop] at t
  refine tendsto_atTop_mono (fun v => Nat.le_of_dvd v.q_pos ?_) t
  rw [← v.natCast_mem, v.q_eq]
  exact Ideal.absNorm_mem _

open IntermediateField in
private lemma stamp_height (hh : Height θ) (m : ℕ) :
    ∃ c, ∀ᶠ v : FPlace K in cofinite, Stamp m c (θ v.arithFrob ^ 2) v.q := by
  obtain ⟨b, hb⟩ := hh
  refine ⟨b*2, ?_⟩
  filter_upwards [hb, grows.eventually (eventually_ge_atTop (b^m))] with v hv he
  have hi : IsIntegral ℚ (θ v.arithFrob) := hv.1.tower_top
  refine ⟨⟨hv.1.pow _, fun σ => ?_⟩, _, adjoin.finiteDimensional hi,
    ?_, pow_mem (mem_adjoin_simple_self _ _) _⟩
  · rw [map_pow, norm_pow, pow_mul]
    gcongr
    exact hv.2.2 σ
  · rw [adjoin.finrank hi]
    exact_mod_cast (Nat.pow_le_pow_left hv.2.1 m).trans he

private def LocalTest (m c : ℕ) (h : F →ₐ[ℚ_[ℓ]] ℂ) (A : Ide K →* Fˣ)
    (v : FPlace K) (x : v.Completionˣ) : Prop :=
  Stamp m c (h (outer ℓ A (inject (.finite v) x)) ^ 2)
    ((‖(x : v.Completion)‖ ^ v.localDegree)⁻¹)

private lemma good_local (pa : Packet h θ A) (ht : Thin θ) (hh : Height θ) (m : ℕ) :
    ∃ c, ∀ᶠ v : FPlace K in cofinite, ∀ x : v.Completionˣ,
      ‖(x : v.Completion)‖ ≤ 1 → LocalTest m c h A v x := by
  obtain ⟨c, hc⟩ := stamp_height hh m
  refine ⟨c, ?_⟩
  filter_upwards [hc, ht, FPlace.tendsto_p.eventually (eventually_cofinite_ne ℓ)]
    with v hc hi hv x hx
  let d := (LocalFld.ord v.Completion x).toAdd
  have e : ‖(x : v.Completion)‖ ^ v.localDegree = (v.q : ℝ)^(-d) := v.modulus_eq _
  have hq : (1 : ℝ) < v.q := by exact_mod_cast v.one_lt_q
  have hd : 0 ≤ d := by
    apply neg_nonpos.mp
    apply (zpow_right_strictMono₀ hq).le_iff_le.mp
    rw [← e, zpow_zero]
    exact pow_le_one₀ (norm_nonneg _) hx
  rw [LocalTest, outer_other _ _ hv, pa.frob _ hi _ d e, e, zpow_neg, inv_inv,
    ← Int.toNat_of_nonneg hd, zpow_natCast, zpow_natCast, pow_right_comm]
  exact hc.pow _

variable [LocalFld F]

private lemma near_local (pa : Base A) (v : FPlace K) (m c : ℕ) :
    ∀ᶠ x in 𝓝 1, LocalTest m c h A v x := by
  have he : ∀ᶠ x : v.Completionˣ in 𝓝 1, ‖(x : v.Completion)‖ = 1 := by
    have o := IsUltrametricDist.isOpen_sphere (0 : v.Completion) one_ne_zero
    filter_upwards [(Units.continuous_val.tendsto 1) (o.mem_nhds (by simp))] with x hx
    simpa using hx
  filter_upwards [outer_local_finite ℓ pa.cont v, he] with x e hx
  simpa [LocalTest, e, hx] using (Stamp.one (m := m) (c := c))

private def GlobalTest (m c : ℕ) (h : F →ₐ[ℚ_[ℓ]] ℂ) (A : Ide K →* Fˣ) (x : Kˣ) : Prop :=
  ∀ v, LocalTest m c h A v (CFT.principal K x (.finite v))

private lemma test_boxes (pa : Packet h θ A) (ht : Thin θ) (hh : Height θ) (m : ℕ) :
    ∃ c, ∀ᶠ n in atTop, ∀ t, ∀ x : Kˣ,
      (x : K) = grid (moves K n) t → GlobalTest m c h A x := by
  obtain ⟨c, hc⟩ := good_local pa ht hh m
  refine ⟨c, ?_⟩
  let P (v : FPlace K) :=
    ∀ x : v.Completionˣ, ‖(x : v.Completion)‖ ≤ 1 → LocalTest m c h A v x
  have hb : {v | ¬ P v}.Finite := hc
  have he (v : FPlace K) : ∀ᶠ n in atTop, ∀ t, ∀ x : Kˣ,
      (x : K) = grid (moves K n) t →
      LocalTest m c h A v (CFT.principal K x (.finite v)) := by
    have u := near_local (h := h) pa.toBase v m c
    rw [Units.isOpenEmbedding_val.isInducing.nhds_eq_comap] at u
    obtain ⟨s, hs, hs'⟩ := u
    filter_upwards [grid_small v hs] with n hn t x hx
    apply hs'
    change algebraMap K v.Completion (x : K) ∈ s
    exact hx.symm ▸ hn t
  filter_upwards [(eventually_all_finite hb).mpr (fun v _ => he v)] with n hn t x hx v
  by_cases hv : P v
  · exact hv _ (local_le (x := (x : K)) (hx.symm ▸ grid_integral n t) v)
  · exact hn v hv t x hx

private local instance : Fintype (IPlace K) := Fintype.ofFinite _

private def mass (x : Kˣ) : ℝ :=
  ∏ v : IPlace K, ‖algebraMap K v.Completion (x : K)‖ ^ v.localDegree

private lemma product_stamp (pa : Packet h θ A) (ht : Thin θ)
    {x : Kˣ} {m c} (hx : GlobalTest m c h A x) :
    Stamp m c (h (localPart ℓ A (diagU ℓ x)) ^ 2) (mass x) := by
  let y := CFT.principal K x
  let P (v : FPlace K) :=
    ‖algebraMap K v.Completion (x : K)‖ = 1 ∧
      outer ℓ A (inject (.finite v) (y (.finite v))) = 1
  have he : ∀ᶠ v in cofinite, P v := by
    filter_upwards [FPlace.eventually_norm_eq_one x.ne_zero, pa.eventually_calm ht]
      with v hv hc
    exact ⟨hv, calm_outer A v hc _ hv⟩
  have hf : {v | ¬ P v}.Finite := he
  let s := hf.toFinset
  have hs : ∀ v ∉ s, P v := fun v hv => by_contra fun hn => hv (hf.mem_toFinset.mpr hn)
  have hm : mass x = ∏ v ∈ s, (‖algebraMap K v.Completion (x : K)‖ ^ v.localDegree)⁻¹ := by
    have e := Place.product_formula_modulus x.ne_zero
    rw [Place.finprod_split _ (Place.eventually_modulus_eq_one x.ne_zero),
      finprod_eq_prod_of_mulSupport_subset _ (s := s) (by
        intro v hv
        exact by_contra fun hn => hv (by
          change ‖algebraMap _ v.Completion _‖ ^ v.localDegree = 1
          rw [(hs v hn).1, one_pow])),
      finprod_eq_prod_of_fintype] at e
    rw [Finset.prod_inv_distrib]
    exact eq_inv_of_mul_eq_one_right e
  rw [← outer_principal A pa.principal, ← map_pow, ← Units.val_pow_eq_pow_val,
    idele_square (continuous_outer pa.cont) y s (fun v hv => (hs v hv).2),
    Units.coe_prod, map_prod, hm]
  simp_rw [Units.val_pow_eq_pow_val, map_pow]
  exact Stamp.prod s hx

variable (K) in
private def scale : ℕ := ∑ v : IPlace K, 2*v.localDegree

private lemma mass_le (x : Kˣ) (T : ℝ) (hx : ∀ σ : Tag K, ‖σ x‖ ≤ T^2) :
    mass x ≤ T ^ scale K := by
  rw [mass, scale, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (norm_nonneg _) _) (fun v _ => ?_)
  rw [pow_mul, ← v.norm_complexCompletion]
  gcongr
  exact hx ((v.complexCompletion.toRingHom.comp (algebraMap K _)).toRatAlgHom)

/-- The d+1 characters on a d-dimensional grid. -/
def rows (L : Labels K h) (A : Ide K →* Fˣ) : Option (Tag K) → (Table K ℓ)ˣ →* Fˣ
  | none => localPart ℓ A ^ 2
  | some σ => L.tag σ

omit [LocalFld F] in
lemma continuous_rows (L : Labels K h) (ca : Continuous A) :
    ∀ i, Continuous (rows L A i)
  | none => (continuous_localPart ca).pow 2
  | some σ => L.continuous σ

private lemma batch_rows (L : Labels K h) (pa : Packet h θ A) (ht : Thin θ)
    (x : Kˣ) (m T c : ℕ) (hx : GlobalTest (m * (scale K + 1)) c h A x)
    (hi : IsIntegral ℤ (x : K)) (hb : ∀ σ : Tag K, ‖σ x‖ ≤ (T : ℝ)^2)
    (hd : Module.finrank ℚ (center K) ^ (m * (scale K + 1)) ≤ T) (hT : 1 ≤ (T : ℝ)) :
    Batch (fun i => h (rows L A i (diagU ℓ x))) m T (2 + scale K * c) := by
  obtain ⟨⟨iy, by'⟩, E, d, he, ey⟩ :=
    (product_stamp pa ht hx).mono (mass_le x _ hb)
  refine ⟨E ⊔ center K, inferInstance, ?_, ?_⟩
  · have hd' : (Module.finrank ℚ (center K) : ℝ) ^ (m * (scale K + 1)) ≤ T := by
      exact_mod_cast hd
    have e := sup_moment _ _ he hd'
    rw [← pow_succ, pow_mul, pow_le_pow_iff_left₀ (by positivity) (by positivity)
      (by simp)] at e
    exact_mod_cast e
  · rintro (_ | σ)
    · simp only [rows]
      rw [MonoidHom.pow_apply, Units.val_pow_eq_pow_val, map_pow]
      refine ⟨(le_sup_left : E ≤ _) ey, iy, fun τ => (by' τ).trans ?_⟩
      rw [← pow_mul]
      exact pow_le_pow_right₀ hT (by omega)
    · simp only [rows]
      rw [L.global]
      exact ⟨(le_sup_right : center K ≤ _) (mem_center σ _), hi.map σ,
        fun τ => (hb (τ.toAlgHom.comp σ)).trans (pow_le_pow_right₀ hT (by omega))⟩

lemma Packet.testing [NormedAlgebra ℚ_[ℓ] (Table K ℓ)] (L : Labels K h)
    (pa : Packet h θ A) (ht : Thin θ) (hh : Height θ) :
    Testing ℓ h.toRingHom (rows L A) (Module.finrank ℚ K) := by
  intro m ε he
  obtain ⟨c, hc⟩ := test_boxes pa ht hh (m * (scale K + 1))
  obtain ⟨n, hn, hne, hsmall⟩ :=
    (hc.and ((grid_nz (K := K)).and (moves_small (K := K) ℓ he))).exists
  refine ⟨_, 2 + scale K * c, table_span _ (span n), hsmall, ?_⟩
  filter_upwards [grid_complex (K := K) n,
    eventually_ge_atTop (Module.finrank ℚ (center K) ^ (m * (scale K + 1))),
    eventually_ge_atTop 1]
    with T hb hd hT t ht'
  let x := Units.mk0 _ (hne t)
  exact ⟨diagU ℓ x,
    by rw [val_diagU]; simp [x, grid],
    batch_rows L pa ht x m T c (hn t x rfl) (grid_integral _ _)
      (fun σ => hb σ t ht') hd (by exact_mod_cast hT)⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P7.MON.Line
