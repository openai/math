module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve.Axes
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomOver
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.HomDescent
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.RationalHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.AnalyticHom
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.LatticeComplex

/-!
# Multiplier description of homomorphisms

For complex curves in our coordinates, algebraic Hom is fully captured
by its action on the period lattice, a multiplier. Rationalized Hom is
likewise given by the rational period lattices.

For complexifications of real curves we can also read conjugation this way.
We make this transfer once by a Galois lemma that will also be used later
for twists.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve

open BSD.Common Abelian CategoryTheory ComplexConjugate

variable {K L M : Type} [Field K] [Field L] [Field M]
variable (A B : Curve K) (X Y : Curve ℂ)

/-- Extensionality on points over an algebraically closed field. -/
lemma pts_ext [IsAlgClosed K] {u v : A.toGS ⟶ B.toGS}
    (h : ∀ x, u.app (.id K) x = v.app (.id K) x) :
    u = v :=
  GS.ext_onPts h

lemma ex_surjective : Function.Surjective X.ex := fun z => by
  obtain ⟨y,rfl⟩ := X.surjective_exp_complex z
  obtain ⟨x,rfl⟩ := X.vec.surjective y
  exact ⟨x,rfl⟩

lemma multiplier_injective : Function.Injective (X.multiplier Y) := by
  intro u v h
  refine X.pts_ext Y (fun z => ?_)
  obtain ⟨x,rfl⟩ := X.ex_surjective z
  rw [app_ex X Y, app_ex X Y, h]

lemma nonzero_iff (u : X.toGS ⟶ Y.toGS) :
    (∃ x, u.app (.id ℂ) x ≠ 0) ↔ X.multiplier Y u ≠ 0 := by
  rw [← multiplier_zero X Y, (X.multiplier_injective Y).ne_iff]
  refine ⟨?_,?_⟩
  · rintro ⟨x,hx⟩ rfl
    exact hx rfl
  · intro h
    by_contra! hz
    exact h (X.pts_ext Y hz)

/-- All period-compatible multipliers occur by algebraicity. -/
lemma exists_multiplier (k : ℂ) (h : ∀ z ∈ X.grid, k * z ∈ Y.grid) :
    ∃ u, X.multiplier Y u = k := by
  let m := Y.vec.toLinearMap ∘ₗ (k • X.vec.symm.toLinearMap)
  have e (z) : m (X.vec z) = Y.vec (k * z) := by simp [m]
  have mp : ∀ z ∈ X.lattice, m z ∈ Y.lattice := by
    intro v hv
    obtain ⟨z,rfl⟩ := X.vec.surjective v
    rw [e]
    exact h z hv
  obtain ⟨u,hu⟩ := X.hom_of_lattice Y.toAV m mp
  exact ⟨u, by rw [multiplier, hu, e, mul_one, LinearEquiv.symm_apply_apply]⟩

/-- Rational version: all multipliers sending rational periods to rational
periods occur up to a denominator, and no others. -/
lemma exists_rat_multiplier (k : ℂ) :
    (∃ (n : ℕ) (u : X.toGS ⟶ Y.toGS), 0 < n ∧ X.multiplier Y u = n * k) ↔
    ∀ z ∈ hull X.grid, k * z ∈ hull Y.grid := by
  constructor
  · rintro ⟨n,u,hn,hu⟩ z hz
    obtain ⟨m,hm,hz⟩ := mem_hull.mp hz
    have h := X.maps_grid Y u hz
    rw [hu, show (n : ℂ) * k * (m * z) = (↑(n*m : ℕ) : ℂ) * (k * z) by push_cast; ring] at h
    exact mem_hull.mpr ⟨n*m, Nat.mul_pos hn hm, h⟩
  · intro h
    obtain ⟨n,hn,hh⟩ := X.clear Y.grid k (fun z hz => h z (Submodule.subset_span hz))
    obtain ⟨u,hu⟩ := X.exists_multiplier Y _ hh
    exact ⟨n,u,hn,hu⟩

/-! ## Conjugation -/

private lemma multiplier_bcMap (f : K →+* L) (g : K →+* M) (i : L →+* M)
    (h : i.comp f = g) (u : (A.toGS.bc f) ⟶ (B.toGS.bc f)) :
    (A.bc g).multiplier (B.bc g) (u.bcMap i h) =
      i ((A.bc f).multiplier (B.bc f) u) := by
  subst g
  exact multiplier_bc_bc ..

variable [Algebra K L] [IsAlgClosed L]

omit [IsAlgClosed L] in
private lemma multiplier_gal (u : A.toGS.HomOver B.toGS L) (σ : Gal(L/K)) :
    (A.bc (algebraMap K L)).multiplier (B.bc (algebraMap K L)) (u.gal σ) =
      σ ((A.bc (algebraMap K L)).multiplier (B.bc (algebraMap K L)) u) :=
  A.multiplier_bcMap B _ _ _ σ.toAlgHom.comp_algebraMap u

private lemma pts_eigen_iff (u : A.toGS.HomOver B.toGS L) (σ : Gal(L/K)) (e : ℤ) :
    (∀ x, σ • u.onBase x = e • u.onBase (σ • x)) ↔
    u.gal σ = e • u := by
  constructor
  · intro h
    apply (A.bc (algebraMap K L)).pts_ext (B.bc (algebraMap K L))
    intro x
    change (u.gal σ).onBase x = e • u.onBase x
    rw [u.gal_onBase, h, smul_inv_smul]
  · intro h x
    rw [← u.gal_naturality, h]
    rfl

/-- Transfer an eigen-condition to the multiplier. -/
lemma multiplier_eigen (u : A.toGS.HomOver B.toGS L) (σ : Gal(L/K)) (e : ℤ)
    (h : ∀ x, σ • u.onBase x = e • u.onBase (σ • x)) :
    σ ((A.bc (algebraMap K L)).multiplier (B.bc (algebraMap K L)) u) =
      e * (A.bc (algebraMap K L)).multiplier (B.bc (algebraMap K L)) u := by
  rw [← multiplier_gal, (A.pts_eigen_iff B u σ e).mp h, multiplier_zsmul]

/-! ## Real curves and complex Hom -/

variable (R S : Curve ℝ)

abbrev homEquiv : HomC R.spec S.spec ≃ R.toGS.HomOver S.toGS ℂ :=
  Points.homEquiv R.c.toGS S.c.toGS

/-- Multiplier on the specification-side Hom. -/
def factor (f : HomC R.spec S.spec) : ℂ :=
  R.c.multiplier S.c (R.homEquiv S f)

lemma factor_injective : Function.Injective (R.factor S) :=
  (R.c.multiplier_injective S.c).comp (R.homEquiv S).injective

lemma nonzero_iff_factor (f : HomC R.spec S.spec) :
    Nonzero f ↔ R.factor S f ≠ 0 :=
  R.c.nonzero_iff S.c (R.homEquiv S f)

lemma mult_iff (f : HomC R.spec S.spec) (z : ℂ) :
    Mult R.basis S.basis f z ↔ R.factor S f = z := by
  let u := R.homEquiv S f
  rw [Mult]
  simp_rw [lincomb_c]
  constructor
  · intro h
    have hu : u.lie (R.c.vec 1) = S.c.vec (z * 1) :=
      GS.Lie.ext (h 1)
    change R.c.multiplier S.c u = z
    simpa only [mul_one] using S.c.vec.injective ((R.c.lie_vec S.c u 1).symm.trans hu)
  · rintro rfl v
    exact congrArg (fun x : S.c.Lie => x.val) (R.c.lie_vec S.c u v)

lemma mult_unique (f : HomC R.spec S.spec) :
    ∃! z, Mult R.basis S.basis f z :=
  ⟨R.factor S f, (R.mult_iff ..).mpr rfl, fun _ h => ((R.mult_iff ..).mp h).symm⟩

lemma mult_faithful (f g : HomC R.spec S.spec) (z) :
    Mult R.basis S.basis f z → Mult R.basis S.basis g z → f = g := by
  rw [mult_iff, mult_iff]
  exact fun hf hg => R.factor_injective S (hf.trans hg.symm)

lemma rationalMult_factor (f : HomC R.spec S.spec) :
    RationalMult R.basis S.basis (R.factor S f) :=
  ⟨1, f, by decide, by rw [mult_iff, Nat.cast_one, one_mul]⟩

lemma rationalMult_iff (k : ℂ) :
    RationalMult R.basis S.basis k ↔
    ∀ z ∈ hull R.c.grid, k * z ∈ hull S.c.grid := by
  rw [← exists_rat_multiplier]
  constructor
  · rintro ⟨n,f,hn,hf⟩
    exact ⟨n, R.homEquiv S f, hn, (R.mult_iff ..).mp hf⟩
  · rintro ⟨n,u,hn,hu⟩
    obtain ⟨f,rfl⟩ := (R.homEquiv S).surjective u
    exact ⟨n, f, hn, (R.mult_iff ..).mpr hu⟩

lemma eigen_gal (f : HomC R.spec S.spec) (e : ℤ) :
    Eigen f e ↔ (R.homEquiv S f).gal Complex.conjAe = e • R.homEquiv S f :=
  R.pts_eigen_iff S (R.homEquiv S f) Complex.conjAe e

lemma eigen_iff (f : HomC R.spec S.spec) (e : ℤ) :
    Eigen f e ↔ conj (R.factor S f) = e * R.factor S f := by
  rw [eigen_gal, ← (R.c.multiplier_injective S.c).eq_iff, multiplier_zsmul]
  rw [show R.c.multiplier S.c ((R.homEquiv S f).gal Complex.conjAe) =
    conj (R.factor S f) from R.multiplier_gal S _ _]
  rfl

lemma mult_eigen (f : HomC R.spec S.spec) (z) (h : Mult R.basis S.basis f z)
    (e : ℤ) : Eigen f e ↔ Complex.conjAe z = e * z := by
  rw [← (R.mult_iff ..).mp h]
  exact R.eigen_iff ..


lemma hasEigen_of_multiplier (k : ℂ) (hk : RationalMult R.basis S.basis k) (hne : k ≠ 0)
    (e : ℤ) (he : conj k = e * k) : HasEigen R.spec S.spec e := by
  obtain ⟨n,f,hn,hf⟩ := hk
  rw [mult_iff] at hf
  refine ⟨f, ?_, ?_⟩
  · rw [nonzero_iff_factor R S, hf]
    exact mul_ne_zero (by exact_mod_cast hn.ne') hne
  · rw [eigen_iff R S, hf, map_mul, map_natCast, he]
    ring

lemma self_eigen : HasEigen R.spec R.spec 1 := by
  apply R.hasEigen_of_multiplier R 1 _ one_ne_zero 1 (by simp)
  rw [rationalMult_iff]
  simp

lemma relatedReal (h : HasEigen R.spec S.spec 1) :
    RelatedReal R.spec S.spec := by
  obtain ⟨f,⟨x,hx⟩,he⟩ := h
  rw [eigen_gal R S, one_smul] at he
  have hu (σ : Gal(ℂ/ℝ)) : (R.homEquiv S f).gal σ = R.homEquiv S f := by
    unfold GS.NatHom.gal
    rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with hσ | hσ <;> rw [hσ]
    · rfl
    · exact he
  have : IsAlgClosure ℝ ℂ := ⟨inferInstance,inferInstance⟩
  have : IsGalois ℝ ℂ := ⟨⟩
  obtain ⟨u,hf⟩ := GS.hom_descent _ hu
  refine ⟨(Points.homEquiv _ _).symm u,x,?_⟩
  change (u.baseChange ℂ).onBase x ≠ 0
  rw [hf]
  exact hx

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Curve
