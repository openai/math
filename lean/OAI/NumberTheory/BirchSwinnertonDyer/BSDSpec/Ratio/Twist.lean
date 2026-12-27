module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio.Calibration
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.WeilTrace
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.KummerPolynomial

/-!
# Twisting

For existence we realize a nonsplit quadratic twist as the trace kernel
in restriction of scalars.

To calculate periods we work with any twist, not this construction. The
geometric isomorphism has multiplier proportional to the root by Galois
descent. By a change of global Lie basis we can arrange the multiplier
is precisely the inverse root.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio

open BSD.Common Abelian CategoryTheory Module

variable {K L : Type} [Field K] [Field L]

structure RootField (a : K) [Algebra K L] (t : L) : Prop where
  sq : t ^ 2 = algebraMap K L a
  degree : finrank K L = 2
  lift {M : Type} [Field M] [Algebra K M] (r : M) :
    r ^ 2 = algebraMap K M a → ∃ i : L →ₐ[K] M, i t = r
  ext {M : Type} [Field M] [Algebra K M] (i j : L →ₐ[K] M) :
    i t = j t → i = j

open Polynomial in
lemma rootField_exists (a : K) (ha : ∀ b : K, b ^ 2 ≠ a) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (t : L), RootField a t := by
  let p := X ^ 2 - C a
  have hp : Irreducible p := X_pow_sub_C_irreducible_of_prime Nat.prime_two ha
  let : Fact (Irreducible p) := ⟨hp⟩
  refine ⟨AdjoinRoot p,inferInstance,inferInstance,AdjoinRoot.root p, ?_,?_,?_,?_⟩
  · exact sub_eq_zero.mp (by simpa [p] using AdjoinRoot.eval₂_root p)
  · rw [(AdjoinRoot.powerBasis hp.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  · intro M _ _ r hr
    exact ⟨AdjoinRoot.liftAlgHom p (Algebra.ofId K M) r (by simp [p,hr]),by simp⟩
  · intro _ _ _ _ _
    exact AdjoinRoot.algHom_ext

lemma RootField.finite [Algebra K L] {a : K} {t : L} (h : RootField a t) : FiniteDimensional K L :=
  Module.finite_of_finrank_pos (by rw [h.degree]; decide)

variable {a : K}

/-- The sign on a root. -/
lemma gal_root {r : AlgebraicClosure K} (hr : r ^ 2 = algebraMap K _ a) (σ : Galois K) :
    σ r = r ∨ σ r = -r := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, hr, AlgEquiv.commutes]

lemma root_ne_zero (ha : a ≠ 0) {r : AlgebraicClosure K}
    (hr : r ^ 2 = algebraMap K _ a) : r ≠ 0 := by
  intro h
  exact (map_ne_zero _).mpr ha (hr.symm.trans (by simp [h]))

variable [CharZero K]

lemma sign_root (ha : a ≠ 0) {r : AlgebraicClosure K}
    (hr : r ^ 2 = algebraMap K _ a) {σ : Galois K} {e : ℤ} (h : σ r = e * r) :
    e = 1 ∨ e = -1 := by
  have hne := root_ne_zero ha hr
  rcases gal_root hr σ with g|g <;> rw [h] at g
  · left
    exact_mod_cast mul_right_cancel₀ hne (g.trans (one_mul r).symm)
  · right
    exact_mod_cast mul_right_cancel₀ hne (g.trans (neg_one_mul r).symm)

/-! ## Existence -/

namespace Curve

variable (A : Curve K)

local notation "Ω" => AlgebraicClosure K

abbrev omega (A : Curve K) := A.bc (algebraMap K Ω)

omit [CharZero K] in
private lemma twist_iso (D : AV K) (ha : a ≠ 0) (r : Ω) (hr : r^2 = algebraMap K _ a)
    (f : (D.toGS.bc (algebraMap K Ω)) ≅ A.omega.toGS)
    (hf : ∀ (σ : Galois K) (e : ℤ), σ r = e * r →
      ∀ x : D.pts Ω, f.hom.onBase (σ • x) = e • (σ • f.hom.onBase x)) :
    Twist A.spec D.spec a := by
  have hD : Elliptic D.spec :=
    ⟨D.spec_isAV,(lieBasis_iff D _).mpr
      ((D.dim_bc (algebraMap K Ω)).symm.trans ((GS.dim_iso f).trans A.omega.dim_eq_one))⟩
  refine ⟨hD,ha,r,(Points.homEquiv _ _).symm f.inv,hr,
    fun i => (GS.isoPt f.symm i).bijective, fun σ e h x => ?_⟩
  change A.pts Ω at x
  change σ • f.inv.onBase x = e • f.inv.onBase (σ • x)
  have g (y) : f.hom.onBase (f.inv.onBase y) = y := (GS.isoPt f _).apply_symm_apply _
  have inj : Function.Injective (f.hom.onBase) := (GS.isoPt f _).injective
  apply inj
  rw [hf _ _ h, g, map_zsmul,g]

lemma twist_square (ha : a ≠ 0) {b : K} (hb : b^2 = a) :
    Twist A.spec A.spec a := by
  apply A.twist_iso A.toAV ha (algebraMap K _ b) (by rw [← map_pow,hb]) (.refl _)
  intro σ e h x
  have bn : algebraMap K Ω b ≠ 0 := root_ne_zero ha (by rw [← map_pow,hb])
  rw [AlgEquiv.commutes] at h
  have he : e = 1 := by exact_mod_cast mul_right_cancel₀ bn (h.symm.trans (one_mul _).symm)
  rw [he,one_smul]
  rfl

section Trace

variable [Algebra K L] [FiniteDimensional K L]

local notation "D" => A.toAV.traceKernel L

/-- A split-coordinate map on the trace kernel. -/
private def coord (i : L →ₐ[K] Ω) : (D).toGS.HomOver A.toGS Ω :=
  (A.toAV.traceKernelι L).baseChange Ω ≫ A.resBCoord _ _ i.comp_algebraMap

private lemma coord_gal (i : L →ₐ[K] Ω) (σ : Galois K) (x : (D).pts Ω) :
    σ • (A.coord i).onBase x = (A.coord (σ.toAlgHom.comp i)).onBase (σ • x) := by
  let c (j : L →ₐ[K] Ω) := A.resBCoord _ _ j.comp_algebraMap
  let u := A.toAV.traceKernelι L
  change σ • (c i).onBase (u.onPts Ω x) = (c _).onBase (u.onPts Ω (σ • x))
  rw [u.onPts_smul]
  exact A.map_resBCoord _ σ.toAlgHom.comp_algebraMap rfl _

private lemma coord_split (p : Fin 2 → L →ₐ[K] Ω) (hp : Function.Injective p)
    (hd : finrank K L = 2) :
    IsIso (A.coord (p 0)) ∧ A.coord (p 1) = -(A.coord (p 0)) := by
  have h := RingPushout.of_embeddings p hp (by simp [hd])
  let z : {i : Fin 2 // i ≠ 1} := ⟨0,by decide⟩
  let π := GS.piπ (fun _ => A.toGS.bc (algebraMap K Ω)) z
  have e : A.coord (p 0) = (A.kerTraceSplit h 1).hom ≫ π :=
    (A.kerTraceSplit_π h 1 z).symm
  constructor
  · have : IsIso π := by
      rw [GS.isIso_iff_app]
      intro S _ g
      refine ⟨fun x y hxy => funext fun i => ?_, fun x => ⟨fun _ => x,rfl⟩⟩
      have hi : i = z := Subtype.ext (by rcases i with ⟨i,hi⟩; fin_cases i; rfl; exact (hi rfl).elim)
      rw [hi]
      exact hxy
    rw [e]; infer_instance
  · have k := congrArg (fun u => GS.NatHom.bc u (algebraMap K Ω))
      (GS.kerι_comp (A.resTrace L))
    change (GS.kerι _).bc (algebraMap K Ω) ≫ (A.toGS.resTrace L).bc (algebraMap K Ω) = 0 at k
    rw [A.resTrace_split h, Fin.sum_univ_two, Preadditive.comp_add] at k
    exact eq_neg_of_add_eq_zero_right k

private lemma twist_trace (ha : a ≠ 0) {t : L} (ht : RootField a t) :
    Twist A.spec (D).spec a := by
  let i : L →ₐ[K] Ω := IsAlgClosed.lift
  have hi : (i t)^2 = algebraMap K _ a := by rw [← map_pow, ht.sq, AlgHom.commutes]
  obtain ⟨j,hj⟩ := ht.lift (-i t) (by rw [neg_sq, hi])
  have hne : i ≠ j := by
    intro e
    rw [← e] at hj
    apply root_ne_zero ha hi
    linear_combination hj/2
  obtain ⟨hi', hji⟩ := A.coord_split ![i,j] (by
    intro x y e
    fin_cases x <;> fin_cases y
    · rfl
    · exact (hne e).elim
    · exact (hne e.symm).elim
    · rfl) ht.degree
  change IsIso (A.coord i) at hi'
  change A.coord j = -(A.coord i) at hji
  apply A.twist_iso D ha _ hi (asIso (A.coord i))
  intro σ e he x
  change (A.coord i).onBase (σ • x) = e • (σ • (A.coord i).onBase x)
  rw [A.coord_gal]
  rcases sign_root ha hi he with rfl | rfl
  · have h : σ.toAlgHom.comp i = i := ht.ext _ _ (by simpa using he)
    rw [h,one_smul]
  · have h : σ.toAlgHom.comp i = j := ht.ext _ _ (by rw [hj]; simpa using he)
    rw [h,hji,neg_one_smul]
    exact (neg_neg _).symm

end Trace

lemma twist_exists (a : K) (ha : a ≠ 0) : ∃ D, Twist A.spec D a := by
  by_cases h : ∃ b : K, b ^ 2 = a
  · obtain ⟨b,hb⟩ := h
    exact ⟨_,A.twist_square ha hb⟩
  · push Not at h
    obtain ⟨L,_,_,t,ht⟩ := rootField_exists a h
    have := ht.finite
    exact ⟨_,A.twist_trace ha ht⟩

lemma twist_base (L : Type) [Field L] [Algebra K L] :
    Twist (A.spec.over L) (A.spec.over L) 1 :=
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  (A.bc (algebraMap K L)).twist_square one_ne_zero (one_pow _)


/-! ## Comparing over all embeddings at once -/

/-- In matching coordinates the inverse-root multiplier sends periods
to periods. (Inclusion suffices here.) -/
def Match (B : Curve K) (a : K) : Prop :=
  ∀ σ : K →+* ℂ, ∀ r : ℂ, r^2 = σ a →
    ∀ z ∈ (A.bc σ).grid, r⁻¹ * z ∈ (B.bc σ).grid

variable (B : Curve K)

omit [CharZero K] in
private lemma match_aux (u : A.toGS.HomOver B.toGS Ω)
    (ha : a ≠ 0) (r : Ω) (hr : r^2 = algebraMap K _ a) {b : K} (hb : b ≠ 0)
    (he : algebraMap K _ b = r * A.omega.multiplier B.omega u) :
    A.Match (B.scale hb) a := by
  intro σ w hw z hz
  obtain ⟨i,rfl⟩ := extend_embedding σ
  rw [bc_scale,mem_grid_scale, RingHom.comp_apply, he,map_mul]
  have m := (A.bc (i.comp (algebraMap K _))).maps_grid
    (B.bc (i.comp (algebraMap K _))) (u.bc i) hz
  rw [multiplier_bc_bc] at m
  have g : (i r)⁻¹ * z * (i r * i (A.omega.multiplier B.omega u)) =
      i (A.omega.multiplier B.omega u) * z := by
    have nr := (map_ne_zero i).mpr (root_ne_zero ha hr)
    field_simp
  have hsq : w^2 = (i r)^2 := hw.trans (by rw [← map_pow,hr];rfl)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with rfl|rfl
  · rw [g]; exact m
  · rw [inv_neg,neg_mul,neg_mul,g]
    exact Submodule.neg_mem _ m

private lemma matched (h : Twist A.spec B.spec a) :
    ∃ S : Curve K, S.spec = B.spec ∧ A.Match S a := by
  obtain ⟨_,ha,r,f,hr,hf,hσ⟩ := h
  let u : A.toGS.HomOver B.toGS Ω :=
    Points.homEquiv A.omega.toGS B.omega.toGS f
  let k := A.omega.multiplier B.omega u
  have nk : k ≠ 0 :=
    A.omega.multiplier_ne_zero B.omega (GS.isoOfBijective u hf)
  obtain ⟨b,hb⟩ : r * k ∈ Set.range (algebraMap K Ω) := by
    rw [InfiniteGalois.mem_range_algebraMap_iff_fixed]
    intro σ
    rw [map_mul]
    have aux (e : ℤ) (he : σ r = e * r) : σ k = e * k :=
      A.multiplier_eigen B u σ e (hσ σ e he)
    rcases gal_root hr σ with h|h
    · rw [h,aux 1 (by simpa)]; simp
    · rw [h,aux (-1) (by simpa)]; simp
  have nb : b ≠ 0 :=
    (map_ne_zero (algebraMap K Ω)).mp (hb.symm ▸ mul_ne_zero (root_ne_zero ha hr) nk)
  exact ⟨B.scale nb,rfl,A.match_aux B u ha r hr nb hb⟩

lemma match_twist {D : Points K} (h : Twist A.spec D a) :
    ∃ B : Curve K, B.spec = D ∧ A.Match B a :=
  matched A (Curve.of D h.1.1 h.1.2.some) h

end Curve
end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Ratio
