module

public import OAI.Analysis.Nonarchimedean.Saturation.Diagonal
public import OAI.Analysis.Nonarchimedean.Ultraproduct.Map
public import OAI.Analysis.Nonarchimedean.IsometricRingEquiv
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-!
# Embedding a metric ultrapower in an algebraically closed field

Take the metric ultrapower of an algebraic closure of the base field. This field is
algebraically closed, and its diagonal operation preserves the embedded metric
ultrapower of the base field.
-/

open OAI.Analysis.Nonarchimedean Ultraproduct

open Filter
open scoped Topology

namespace OAI.Analysis.Nonarchimedean.Saturation

universe u

local notation "U" => Filter.hyperfilter ℕ

section AlgClosed

open Polynomial

variable {K : Type*} [NormedField K] [IsAlgClosed K]

private lemma root_exists [IsUltrametricDist K]
    (d : ℕ) (hd : 0 < d) (a : ℕ → K) :
    ∃ r, r ^ d + ∑ j ∈ Finset.range d, a j * r ^ j = 0 ∧
      ∀ c : ℝ, 1 ≤ c → (∀ j < d, ‖a j‖ ≤ c) → ‖r‖ ≤ c := by
  let P : K[X] := X ^ d + ∑ j ∈ Finset.range d, C (a j) * X ^ j
  have hp : P.coeff d = 1 := by
    simp [P, finsetSum_coeff]
  have hdeg := le_degree_of_ne_zero (show P.coeff d ≠ 0 by simp [hp])
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P
    (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast hd) hdeg))
  simp only [P, IsRoot.def, eval_add, eval_finsetSum, eval_mul, eval_pow, eval_X, eval_C] at hr
  refine ⟨r, hr, fun c hc ha => le_of_not_gt fun h => ?_⟩
  have hle : ‖r‖ ^ d ≤ c * ‖r‖ ^ (d - 1) := by
    rw [← norm_pow, eq_neg_of_add_eq_zero_left hr, norm_neg]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j hj => ?_
    rw [norm_mul, norm_pow]
    exact mul_le_mul (ha j (Finset.mem_range.mp hj))
      (pow_le_pow_right₀ (hc.trans h.le) (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))
      (by positivity) (by positivity)
  have hpos : 0 < ‖r‖ := zero_lt_one.trans (lt_of_le_of_lt hc h)
  have hlt := hle.trans_lt (mul_lt_mul_of_pos_right h (pow_pos hpos _))
  rw [← pow_succ', Nat.sub_add_cancel hd] at hlt
  exact lt_irrefl _ hlt

private lemma ultrapower_isAlgClosed [IsUltrametricDist K] :
    IsAlgClosed (Ultraproduct U (fun _ => K)) := by
  apply IsAlgClosed.of_exists_root
  intro p hp hi
  let a i j := (p.coeff j).rep i
  let d := p.natDegree
  choose r hr hc using fun i => root_exists d hi.natDegree_pos (a i)
  let c := 1 + ∑ j ∈ Finset.range d, ‖p.coeff j‖
  have h : ∀ᶠ i in U, ∀ j < d, ‖a i j‖ ≤ c := by
    refine (eventually_all_finite (Set.finite_Iio d)).mpr fun j hj =>
      ((p.coeff j).represents.eventually_norm_lt (r := c) ?_).mono fun _ => le_of_lt
    exact (Finset.single_le_sum (f := fun k => ‖p.coeff k‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)).trans_lt
      (lt_add_of_pos_left _ zero_lt_one)
  obtain ⟨x, hx⟩ := EventuallyNormBounded.exists_rep («U» := U) (x := r)
    ⟨c, h.mono fun i => hc i c (le_add_of_nonneg_right (by positivity))⟩
  have hs : Represents (fun i => ∑ j ∈ Finset.range d, a i j * r i ^ j)
      (∑ j ∈ Finset.range d, p.coeff j * x ^ j) := Represents.sum fun j _ =>
    (p.coeff j).represents.mul (hx.pow j)
  refine ⟨x, ?_⟩
  rw [hp.as_sum]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  exact ((hx.pow d).add hs).eq Represents.zero (Eventually.of_forall hr)

end AlgClosed

section Setup

/-- This field extension is (a realization of) the ultrapower. -/
@[expose] public def IsMetricUltrapower {E Ω : Type*} [NormedField E] [NormedField Ω]
    (j : E →+* Ω) : Prop :=
  ∃ g : Ultraproduct U (fun _ => E) ≃+*₁ Ω, ∀ x, g (Ultraproduct.diagonal U E x) = j x

private theorem diagonalStable_range {E K : Type*} [NormedField E] [NormedField K]
    (f : E →+*₁ K) :
    ∃ s : Saturation (Ultraproduct U (fun _ => K)),
      s.DiagonalStable (Ultraproduct.map U (fun _ => f)).toRingHom.fieldRange := by
  apply Saturation.Ultrapower.exists_diagonalStable (· ∈ Set.range f)
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, x.represents.map (fun _ => f), Eventually.of_forall fun _ => ⟨_, rfl⟩⟩
  · rintro ⟨v, hv, hv'⟩
    obtain ⟨x, hx⟩ := Eventually.choice (r := fun n x => f x = v n) hv'
    have hb : EventuallyNormBounded U x := by
      obtain ⟨c, hc⟩ := hv.bounded
      exact ⟨c, (hx.and hc).mono fun n h => by rw [← f.norm_map, h.1]; exact h.2⟩
    obtain ⟨y, hy⟩ := hb.exists_rep
    exact ⟨y, (hy.map (fun _ => f)).eq hv hx⟩

private theorem exists_algClosed_extension (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] :
    ∃ (K : Type u) (_ : NormedField K), IsUltrametricDist K ∧ IsAlgClosed K ∧
      Nonempty (F →+*₁ K) := by
  let := spectralNorm.normedField F (AlgebraicClosure F)
  refine ⟨AlgebraicClosure F, inferInstance, ⟨fun x y z => ?_⟩, inferInstance,
    ⟨algebraMap F _, fun x => (spectralNorm_extends (L := AlgebraicClosure F) x).le⟩⟩
  simp only [dist_eq_norm]
  simpa only [sub_add_sub_cancel] using!
    (isNonarchimedean_spectralNorm (K := F) (x-y) (y-z))

private noncomputable def isoRange {K L : Type*} [NormedField K] [NormedField L]
    (f : K →+*₁ L) : K ≃+*₁ f.toRingHom.fieldRange :=
  ⟨f.toRingHom.rangeRestrictFieldEquiv, f.norm_map⟩

/-- We can embed isometrically into an algebraically closed field with the ultrapower
and saturation setup above it. -/
public theorem exists_metricUltrapower (F : Type u)
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F] :
    ∃ (Z : Type u) (_ : NormedField Z), IsUltrametricDist Z ∧ IsAlgClosed Z ∧
      CompleteSpace Z ∧
      ∃ (E Ω : Subfield Z) (h : E ≤ Ω) (s : Saturation Z), Nonempty (F ≃+*₁ E) ∧
        IsMetricUltrapower (Subfield.inclusion h) ∧ s.DiagonalStable Ω := by
  obtain ⟨K, _, hK, hK', f⟩ := exists_algClosed_extension F
  obtain ⟨f⟩ := f
  let Z := Ultraproduct U (fun _ => K)
  let j := (Ultraproduct.diagonal U K).comp f
  let E := j.toRingHom.fieldRange
  let e : F ≃+*₁ E := isoRange j
  let g : E →+*₁ K := f.comp e.symm.hom
  let G := Ultraproduct.map U (fun _ => g)
  let Ω := G.toRingHom.fieldRange
  obtain ⟨s, hs⟩ := diagonalStable_range g
  have hG (x : E) : G (Ultraproduct.diagonal U E x) = x := by
    have he : Ultraproduct.diagonal U K (g x) = x :=
      congrArg Subtype.val (e.apply_symm_apply x)
    exact (((Ultraproduct.diagonal_represents U x).map fun _ => g).unique
      (Ultraproduct.diagonal_represents U (g x))).trans he
  have hle : E ≤ Ω := fun x hx => ⟨_, hG ⟨x, hx⟩⟩
  have : SphericallyComplete Z := Ultraproduct.sphericallyComplete_of_tendsto _
    (tendsto_id'.mpr Nat.hyperfilter_le_atTop)
  exact ⟨Z, inferInstance, inferInstance, ultrapower_isAlgClosed, inferInstance,
    E, Ω, hle, s, ⟨e⟩, ⟨isoRange G, fun x => Subtype.ext (hG x)⟩, hs⟩

end Setup

/-- Specialization criterion for transferring inequalities on norms. -/
@[expose] public def HasNormApproximation {E : Type u} {Ω : Type*} [NormedField E] [NormedField Ω]
    (j : E →+* Ω) : Prop :=
  ∃ (A : Type u) (_ : CommRing A) (i : E →+* A) (f : ℕ → (A →+* E)) (g : A →+* Ω)
    (F : Filter ℕ),
    (∀ x, g (i x) = j x) ∧ (∀ n x, f n (i x) = x) ∧
      Function.Surjective g ∧ F.NeBot ∧
      ∀ a, Tendsto (fun n => ‖f n a‖) F (𝓝 ‖g a‖)

public theorem IsMetricUltrapower.hasNormApproximation {E Ω : Type*} [NormedField E] [NormedField Ω]
    {j : E →+* Ω} (h : IsMetricUltrapower j) : HasNormApproximation j := by
  obtain ⟨e, he⟩ := h
  let A := Ultraproduct.boundedSubring U (fun _ => E)
  let i : E →+* A := (RingHom.pi fun _ => RingHom.id E).codRestrict _ fun x =>
    (Ultraproduct.diagonal_represents U x).bounded
  refine ⟨A, inferInstance, i, fun n => (Pi.evalRingHom _ n).comp A.subtype,
    e.hom.toRingHom.comp Ultraproduct.mk, U, fun x => ?_, fun _ _ => rfl,
    e.surjective.comp Ultraproduct.mk_surjective, inferInstance, fun a => ?_⟩
  · exact he x
  · change Tendsto _ _ (𝓝 ‖e (Ultraproduct.mk a)‖)
    rw [e.norm_map]
    exact (Represents.mk a).norm

end OAI.Analysis.Nonarchimedean.Saturation
