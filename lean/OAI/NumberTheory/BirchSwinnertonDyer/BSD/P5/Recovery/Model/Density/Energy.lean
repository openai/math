module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density.Chebotarev
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.CompactAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Shape
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Exact
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Rho.Rho
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Eigenspace.Charpoly

/-!
# The character-energy estimate
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density

open BSDSpec.Trace Matrix Set Filter MeasureTheory
open scoped Classical Topology ENNReal

open Module
open Monitor

variable {n : Type} [Fintype n] [DecidableEq n] {M : Subgroup (GL n ℂ)}

section Energy

abbrev fixed (V : Rho M) : Submodule ℂ V :=
  (V.pull (neutral M).subtype).ρ.invariants

@[instance_reducible]
def still (V : Rho M) : Rho M := Rho.of (E := fixed V) {
  toFun x := (V.ρ x).restrict fun y hy g ↦ by
    let a : neutral M := ⟨x⁻¹*g.val*x, (inferInstance : (neutral M).Normal).conj_mem' _ g.prop x⟩
    change V.ρ g.val (V.ρ x y) = _
    rw [← End.mul_apply, ← map_mul, show g.val*x = x*a.val by simp [a,mul_assoc], map_mul, End.mul_apply]
    exact congrArg _ (hy a)
  map_one' := LinearMap.ext fun y ↦ Subtype.ext (show V.ρ 1 y.val = _ by rw [map_one]; rfl)
  map_mul' x g := LinearMap.ext fun y ↦
    Subtype.ext (show V.ρ (x*g) y.val = _ by rw [map_mul]; rfl)
}

variable {V W : Rho M}

lemma still_regular (h : V.Regular) : (still V).Regular :=
  h.of_injective (fixed V).subtype Subtype.val_injective (fun _ _ ↦ rfl)

variable {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] {d : K →* M}

abbrev patch (d : K →* M) := (visit d).ker
abbrev patchMap (d : K →* M) := d.comp (patch d).subtype

omit [IsTopologicalGroup K] in
lemma patchCompact (h : Monitor d) : CompactSpace (patch d) :=
  isCompact_iff_compactSpace.mp (h.clopen {1}).1.isCompact

lemma patch_fixed (h : Monitor d) (r : V.Regular) :
    (V.pull (patchMap d)).ρ.invariants = fixed V := by
  ext v
  constructor
  · intro hv x
    refine eval_apply_injective ℂ (LinearMap.ext fun e ↦ ?_)
    change e (V.ρ x.val v) = e v
    exact h.on_neutral (h.red.zclosed.eq (r v e) (RegFn.const (e v)))
      (fun g hg ↦ congrArg e (hv ⟨g,hg⟩)) x.val x.prop
  · intro hv k
    exact hv ⟨d k.val,(QuotientGroup.eq_one_iff _).mp k.prop⟩

variable [MeasurableSpace K] [BorelSpace K]

lemma patch_trace (h : Monitor d) (c : Continuous d) [CompactSpace (patch d)]
    (r : V.Regular) (k : K) :
    ∫ g : patch d, V.char (d (k*g.val)) ∂haarProb (patch d) = (still V).char (d k) := by
  have hP : ∃ P : V →ₗ[ℂ] fixed V, P ∘ₗ (fixed V).subtype = LinearMap.id ∧
      ∀ (v : V) (e : Dual ℂ V),
        ∫ g : patch d, e (V.ρ (d g.val) v) ∂haarProb (patch d) = e (P v) := by
    rw [← patch_fixed h r]
    exact (V.pull (patchMap d)).exists_haar_projector (haarProb (patch d))
      (fun v e ↦ (r.continuous v e).comp (c.comp continuous_subtype_val))
  obtain ⟨P,hP,eP⟩ := hP
  let b := finBasis ℂ V
  calc
    _ = LinearMap.trace ℂ V (V.ρ (d k) ∘ₗ (fixed V).subtype ∘ₗ P) := by
      have tr (f : End ℂ V) : LinearMap.trace ℂ V (V.ρ (d k) ∘ₗ f) =
          ∑ i, ((b.coord i).comp (V.ρ (d k))) (f (b i)) := by
        rw [LinearMap.trace_eq_matrix_trace ℂ b]
        simp [Matrix.trace, LinearMap.toMatrix_apply, Basis.coord_apply]
      change (∫ g : patch d, LinearMap.trace ℂ V (V.ρ (d (k*g.val))) ∂haarProb (patch d)) = _
      simp_rw [map_mul, End.mul_eq_comp, tr]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ ↦ eP _ _
      exact fun i _ ↦ ((r.continuous _ _).comp
        (c.comp continuous_subtype_val)).integrable_of_hasCompactSupport (.of_compactSpace _)
    _ = _ := by
      change LinearMap.trace ℂ V ((fixed V).subtype ∘ₗ ((still V).ρ (d k) ∘ₗ P)) = _
      rw [LinearMap.trace_comp_comm', LinearMap.comp_assoc, hP]
      rfl

abbrev light (V W : Rho M) (x : M) : ℝ := ((V.dual.tprod W).char x).re

lemma continuous_light (r : V.Regular) (s : W.Regular) : Continuous (light V W) :=
  Complex.continuous_re.comp (continuous_of_mem_reg (r.dual.tprod s).char_mem)

section
omit [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
variable (c : Continuous d)
include c

lemma unit (r : V.Regular) (k) : ∀ z ∈ V.roots (d k), ‖z‖ = 1 :=
  fun _ hz ↦ Rho.norm_root_of_compact (A := V.pull d) (x := k)
    (fun v e ↦ (r.continuous v e).comp c) hz

lemma light_eq (r : V.Regular) (k) :
    light V W (d k) = (V.char (d k)).re * (W.char (d k)).re +
      (V.char (d k)).im * (W.char (d k)).im := by
  have : V.dual.char (d k) = starRingEnd ℂ (V.char (d k)) := by
    rw [← Rho.sum_roots, ← V.sum_roots, Rho.roots_dual, map_multiset_sum]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun z hz ↦
      Complex.inv_eq_conj (unit c r k z hz))
  unfold light
  rw [Rho.char_tprod, this]; simp

end

lemma patch_light (h : Monitor d) (c : Continuous d) [CompactSpace (patch d)]
    (r : V.Regular) (k : K) :
    ∫ g : patch d, light V V (d (k*g.val)) ∂haarProb (patch d)
      ≤ (still (V.dual.tprod V)).dim := by
  have s := r.dual.tprod r
  change (∫ g : patch d, RCLike.re ((V.dual.tprod V).char (d (k*g.val))) ∂_) ≤ _
  rw [integral_re, patch_trace h c s]
  · refine (Complex.re_le_norm _).trans ?_
    simpa using Rho.norm_char_le_mul _ _ (fun z hz ↦ (unit c (still_regular s) k z hz).le)
  exact ((continuous_of_mem_reg s.char_mem).comp (c.comp
    (continuous_const.mul continuous_subtype_val))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

lemma total_light (h : Monitor d) (c : Continuous d) (r : V.Regular) (s : W.Regular) :
    ∫ k, light V W (d k) ∂haarProb K = V.homDim W := by
  have a := r.dual.tprod s
  let Z := (V.dual.tprod W).pull d
  change (∫ k, RCLike.re (Z.char k) ∂_) = _
  rw [integral_re, Rho.integral_char, Rho.homDim_eq_invDim, ← a.invDim_eq h.dense]
  · exact Complex.natCast_re _
  · exact fun v e ↦ (a.continuous v e).comp c
  exact ((continuous_of_mem_reg a.char_mem).comp c).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- Expands to squared character distance on a compact subgroup. -/
def energy (V W : Rho M) (x : M) : ℝ :=
  light V V x + light W W x - (light V W x + light W V x)

lemma continuous_energy (r : V.Regular) (s : W.Regular) : Continuous (energy V W) :=
  ((continuous_light r r).add (continuous_light s s)).sub
    ((continuous_light r s).add (continuous_light s r))

lemma floor_energy (h : Monitor d) (c : Continuous d) (r : V.Regular) (s : W.Regular)
    (hd : V.dim = W.dim) (hne : ¬ V.Iso W) :
    2 ≤ ∫ k, energy V W (d k) ∂haarProb K := by
  have hi {A B : Rho M} (r : A.Regular) (s : B.Regular) :
      Integrable (fun k ↦ light A B (d k)) (haarProb K) :=
    ((continuous_light r s).comp c).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold energy
  rw [integral_sub,
    integral_add (hi r r) (hi s s), integral_add (hi r s) (hi s r),
    total_light h c r r, total_light h c s s, total_light h c r s, total_light h c s r,
    le_sub_iff_add_le']
  · exact_mod_cast V.gap W hd hne (r.semisimple h.red) (s.semisimple h.red)
  · exact (hi r r).add (hi s s)
  exact (hi r s).add (hi s r)

abbrev endSize (V : Rho M) := (still (V.dual.tprod V)).dim

lemma patch_energy (h : Monitor d) (c : Continuous d) [CompactSpace (patch d)]
    (r : V.Regular) (s : W.Regular) (k : K) :
    ∫ g : patch d, energy V W (d (k*g.val)) ∂haarProb (patch d)
      ≤ 2 * ((endSize V : ℝ) + endSize W) := by
  have hi {f : M → ℝ} (hf : Continuous f) :
      Integrable (fun g : patch d ↦ f (d (k*g.val))) (haarProb (patch d)) :=
    (hf.comp (c.comp (continuous_const.mul continuous_subtype_val)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ g : patch d, 2 * (light V V (d (k*g.val)) + light W W (d (k*g.val))) ∂haarProb _ := by
      refine integral_mono (hi (continuous_energy r s))
        (((hi (continuous_light r r)).add (hi (continuous_light s s))).const_mul 2) ?_
      intro g
      simp only [energy,light_eq c r,light_eq c s]
      generalize (V.char _) = x
      generalize (W.char _) = y
      linarith [sq_nonneg (x.re+y.re), sq_nonneg (x.im+y.im)]
    _ ≤ _ := by
      rw [integral_const_mul, integral_add (hi (continuous_light r r)) (hi (continuous_light s s))]
      gcongr
      · exact patch_light h c r k
      exact patch_light h c s k

lemma count_energy [SecondCountableTopology K] (h : Monitor d) (c : Continuous d)
    (r : V.Regular) (s : W.Regular) (hd : V.dim = W.dim) (hne : ¬ V.Iso W)
    (T : Set (Components M)) (ht : ∀ x, sector x ∉ T → V.char x = W.char x) :
    2 ≤ (T.ncard / (Nat.card (Components M) : ℝ)) * (2 * ((endSize V : ℝ) + endSize W)) := by
  have := patchCompact h
  let f (k : K) := energy V W (d k)
  let b := 2 * ((endSize V : ℝ) + endSize W)
  have hi : Integrable (Function.uncurry fun k (g : patch d) ↦ f (k*g.val))
      ((haarProb K).prod (haarProb (patch d))) :=
    (((continuous_energy r s).comp c).comp
      (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))
      |>.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ ≤ ∫ k, f k ∂haarProb K := floor_energy h c r s hd hne
    _ = ∫ k, ∫ g : patch d, f (k*g.val) ∂haarProb (patch d) ∂haarProb K := by
      rw [integral_integral_swap hi]
      simp [integral_mul_right_eq_self]
    _ ≤ ∫ k, (visit d ⁻¹' T).indicator (fun _ ↦ b) k ∂haarProb K := by
      refine integral_mono ?_ ((integrable_const b).indicator (h.open_visit T).measurableSet) ?_
      · exact hi.integral_prod_left
      intro k
      by_cases hk : k ∈ visit d ⁻¹' T
      · rw [indicator_of_mem hk]
        exact patch_energy h c r s k
      have z (g : patch d) : f (k*g.val) = 0 := by
        have : sector (d (k*g.val)) ∉ T := by
          change visit d _ ∉ T
          rw [map_mul, show visit d g.val = 1 from g.prop, mul_one]
          exact hk
        simp only [f,energy,light_eq c r,light_eq c s,ht _ this,sub_self]
      rw [indicator_of_notMem hk]
      simp [z]
    _ = _ := by
      rw [integral_indicator (h.open_visit T).measurableSet, setIntegral_const, h.measure]
      rfl

/-- Energy bound for the count of components needed to contain all character mismatch.
The two end sizes are invariant dimensions on the neutral subgroup for the respective
dual-times-standard modules. -/
theorem components_bound (h : IsReductive M) (r : V.Regular) (s : W.Regular)
    (hd : V.dim = W.dim) (hne : ¬ V.Iso W)
    (T : Set (Components M)) (ht : ∀ x, sector x ∉ T → V.char x = W.char x) :
    2 ≤ (T.ncard / (Nat.card (Components M) : ℝ)) * (2 * ((endSize V : ℝ) + endSize W)) := by
  obtain ⟨U,hU⟩ := h.exists_maxCompact
  borelize ↥U
  have := hU.compactSpace
  have m : Monitor (Subgroup.inclusion hU.le) :=
    ⟨h,h.zdense hU,fun hz ↦ hz.isClosed.preimage continuous_subtype_val⟩
  have a : Continuous (fun x : U ↦ show n → n → ℂ from x.val.val) :=
    (Units.continuous_val (M := Matrix n n ℂ)).comp continuous_subtype_val
  have :=
    (a.isClosedEmbedding (fun _ _ e ↦ Subtype.ext (Units.ext e))).isEmbedding.secondCountableTopology
  exact count_energy m ((RegularMap.inclusion _).continuous) r s hd hne T ht

end Energy

/-! ## Component invariants and compatible spectra -/

open BSDSpec
local notation "G" => GalAbs ℚ

private lemma everywhere {S : Set G} (hc : IsClosed S)
    (he : ∀ᶠ p in cofinite, ∀ g, g * (ratPlace p).arithFrob * g⁻¹ ∈ S) (x : G) :
    x ∈ S := by
  by_contra hx
  borelize G
  obtain ⟨C,hC,hx,hsub⟩ := exists_clopen_of_closed_subset_open isClosed_singleton
    hc.isOpen_compl (Set.singleton_subset_iff.mpr (show x ∈ Sᶜ from hx))
  have den : HasPrimeDensity ∅ ((haarProb G).real C) := by
    refine hasPrimeDensity_of_clopen _ hC ?_
    filter_upwards [he] with p hp g
    exact ⟨fun h ↦ False.elim (hsub h (hp g)),False.elim⟩
  exact den.infinite (ENNReal.toReal_pos
    (hC.2.measure_pos _ ⟨x,hx (Set.mem_singleton x)⟩).ne' (measure_ne_top _ _)).ne'
    Set.finite_empty

variable {V : Rho M}

/-- Characteristic polynomial values are regular. -/
lemma regular_eval (r : V.Regular) (z : ℂ) :
    (fun x ↦ (V.ρ x).charpoly.eval z) ∈ reg M := by
  let b := finBasis ℂ V
  simp_rw [← LinearMap.charpoly_toMatrix _ b, Matrix.eval_charpoly]
  exact RegFn.det fun i j ↦ RegFn.sub (RegFn.const _) (r.entry_mem b i j)

lemma closed_roots (h : IsReductive M) (r : V.Regular) (z : ℂ) :
    ZClosed (Subtype.val '' {x | z ∈ V.roots x}) := by
  simp_rw [Rho.roots, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero]
  exact h.zclosed.zero (regular_eval r z)

lemma still_eq {x y : M} (h : sector x = sector y) :
    (still V).ρ x = (still V).ρ y := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  change V.ρ x v.val = V.ρ y v.val
  have a : x⁻¹*y ∈ neutral M := QuotientGroup.eq.mp h
  have b : V.ρ (x⁻¹*y) v.val = v.val := v.prop ⟨_,a⟩
  calc
    _ = V.ρ x (V.ρ (x⁻¹*y) v.val) := by rw [b]
    _ = _ := by rw [← End.mul_apply, ← map_mul, mul_inv_cancel_left]

private lemma still_semi [Finite (Components M)] (x : M) :
    End.IsSemisimple ((still V).ρ x) := by
  have a : sector (x ^ Nat.card (Components M)) = sector 1 := by
    rw [map_pow,map_one,pow_card_eq_one']
  have b := Polynomial.separable_X_pow_sub_C (1 : ℂ)
    (n := Nat.card (Components M)) (by exact_mod_cast Nat.card_pos.ne') one_ne_zero
  refine End.isSemisimple_of_squarefree_aeval_eq_zero b.squarefree ?_
  simpa [sub_eq_zero] using still_eq (V := V) a

/-- To prove trivial action on the neutral invariants it suffices
to rule out eigenvalues ≠1 recurring across a sector. -/
lemma fixes_of_sector [Finite (Components M)] (x : M)
    (h : ∀ z, (∀ y, sector x = sector y → z ∈ V.roots y) → z = 1)
    (v : V) (hv : v ∈ fixed V) : V.ρ x v = v := by
  let f : End ℂ (still V) := (still V).ρ x
  have t : ⊤ ≤ f.eigenspace 1 := by
    rw [← (still_semi (V := V) x).iSup_eigenspace_eq_top]
    refine iSup_le fun z w hw ↦ ?_
    by_cases hz : w = 0
    · exact hz ▸ Submodule.zero_mem _
    have ez : z = 1 := by
      refine h z fun y hy ↦ ?_
      rw [still_eq hy] at hw
      rw [Rho.roots, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
        ← End.hasEigenvalue_iff_isRoot_charpoly, End.hasEigenvalue_iff]
      refine (Submodule.ne_bot_iff _).mpr ⟨w.val, End.mem_eigenspace_iff.mpr ?_,
        fun he ↦ hz (Subtype.ext he)⟩
      exact congrArg Subtype.val (End.mem_eigenspace_iff.mp hw)
    exact ez ▸ hw
  have a := End.mem_eigenspace_iff.mp (t (show (⟨v,hv⟩ : (still V)) ∈ (⊤ : Submodule ℂ _) from trivial))
  rw [one_smul] at a
  exact congrArg Subtype.val a

variable {n' : Type} [Fintype n'] [DecidableEq n'] {M' : Subgroup (GL n' ℂ)}
  {d : G →* M} {d' : G →* M'} {V' : Rho M'}

/-- A trick allowing us to use Faltings just in the large-ℓ regime:
neutral invariants are fixed over a single finite extension,
specified by an auxiliary prime. -/
lemma fixes (h : Monitor d) (h' : Monitor d') (r' : V'.Regular)
    (he : ∀ᶠ p in cofinite, V.roots (d (ratPlace p).arithFrob)
      = V'.roots (d' (ratPlace p).arithFrob))
    (σ : G) (hσ : visit d' σ = 1)
    (v : V) (hv : v ∈ fixed V) : V.ρ (d σ) v = v := by
  have := h.finite
  refine fixes_of_sector (d σ) ?_ _ hv
  intro z hz
  let U := visit d ⁻¹' {visit d σ}
  have hu : IsOpen U := h.open_visit _
  have hc := closed_roots h'.red r' z
  have hc' := h'.closed hc
  simp_rw [Subtype.val_injective.mem_set_image] at hc'
  have hall := everywhere (hu.isClosed_compl.union hc') (by
    filter_upwards [he] with p hp g
    refine or_iff_not_imp_left.mpr fun hh ↦ ?_
    change z ∈ V'.roots (d' _)
    have h1 := hz _ (show visit d _ = _ from (not_not.mp hh)).symm
    simpa only [map_mul,map_inv,Rho.roots_conj,hp] using h1)
  borelize G
  have hf : ∃ᵐ g ∂haarProb G, g ∈ U ∧ visit d' g = 1 := frequently_ae_iff.mpr
    ((hu.inter (h'.open_visit {1})).measure_pos (haarProb G) ⟨σ,rfl,hσ⟩).ne'
  obtain ⟨g,⟨hg,hg'⟩,ha⟩ := (hf.and_eventually (h'.ae hc)).exists
  have h1 : z ∈ V'.roots 1 :=
    ha ((hall g).resolve_left (not_not.mpr hg)) 1 ((map_one _).trans hg'.symm)
  rw [V'.roots_one] at h1
  exact (Multiset.mem_replicate.mp h1).2

lemma endSize_le (h : Monitor d) (h' : Monitor d') (r' : V'.Regular)
    (he : ∀ᶠ p in cofinite, V.roots (d (ratPlace p).arithFrob)
      = V'.roots (d' (ratPlace p).arithFrob))
    {H : Type} [Group H] (f : H →* G) (hf : ∀ x, visit d' (f x) = 1) :
    endSize V ≤ ((V.pull d).pull f).homDim ((V.pull d).pull f) := by
  rw [Rho.homDim_eq_invDim, ← Rho.pull_dual, ← Rho.pull_tprod,
    ← Rho.pull_dual, ← Rho.pull_tprod]
  have sub : fixed (V.dual.tprod V) ≤ (((V.dual.tprod V).pull d).pull f).ρ.invariants := by
    intro v hv x
    refine fixes h h' (r'.dual.tprod r') ?_ _ (hf x) _ hv
    filter_upwards [he] with p hp
    simp only [Rho.roots_tprod, Rho.roots_dual, hp]
  exact Submodule.finrank_mono sub

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Recovery.Model.Density
