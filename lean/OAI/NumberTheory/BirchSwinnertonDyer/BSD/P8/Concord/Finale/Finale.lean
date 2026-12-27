module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.PeriodField
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.B
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.AV.PeriodAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P5.Raw.Clock
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Ell.Tuning.Teeth
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord.Chime
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Higher.Stroke
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Plate.Geometric
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Weight.Realize
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Algebraic independence, principally polarized case
-/

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord.Finale

open Plate
open BSDSpec.Periods (tau)

/-! ## Varying the period determinant -/

section
open _root_.Matrix Matrix Polynomial

variable {m n : Type}

def varied (M : Matrix (m ⊕ n) (m ⊕ n) ℂ) (H : Matrix n n ℂ) (z : ℂ) :
    Matrix (m ⊕ n) (m ⊕ n) ℂ :=
  fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁
    (M.toBlocks₂₂ + z • tau • H)

variable [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {M : Matrix (m ⊕ n) (m ⊕ n) ℂ} {H : Matrix n n ℂ}

lemma varied_poly (h : M.toBlocks₁₁.det ≠ 0) :
    ∃ p : ℂ[X], p.natDegree ≤ Fintype.card n ∧
      p.coeff (Fintype.card n) = M.toBlocks₁₁.det * (tau ^ Fintype.card n * H.det) ∧
      ∀ z, (varied M H z).det = p.eval z := by
  let := invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.mpr h)
  let D := M.toBlocks₂₂ - M.toBlocks₂₁ * ⅟(M.toBlocks₁₁) * M.toBlocks₁₂
  refine ⟨C M.toBlocks₁₁.det * ((X : ℂ[X]) • (tau • H).map C + D.map C).det,
    (natDegree_C_mul_le ..).trans (natDegree_det_X_add_C_le ..), ?_, fun z => ?_⟩
  · rw [coeff_C_mul, coeff_det_X_add_C_card, det_smul]
  rw [varied, det_fromBlocks₁₁, add_comm, add_sub_assoc, eval_mul, eval_C,
    ← coe_evalRingHom, RingHom.map_det]
  refine congrArg (_ * ·) (congrArg det ?_)
  ext i j
  simp [D]

lemma varied_surjective (h : M.toBlocks₁₁.det ≠ 0) (hh : H.det ≠ 0)
    (hn : 0 < Fintype.card n) (w : ℂ) : ∃ z, (varied M H z).det = w := by
  obtain ⟨p, _, hp, hp'⟩ := varied_poly (H := H) h
  have ht : tau ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have c : p.coeff (Fintype.card n) ≠ 0 := by
    rw [hp]
    exact mul_ne_zero h (mul_ne_zero (pow_ne_zero _ ht) hh)
  have hd : 0 < p.degree := lt_of_lt_of_le (by exact_mod_cast hn) (le_degree_of_ne_zero c)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (p - C w) (by rw [degree_sub_C hd]; exact hd.ne')
  refine ⟨z, ?_⟩
  rw [hp']
  simpa [IsRoot, sub_eq_zero] using hz

end

open P6.Higher

/-! ## Keeping the coefficient field fixed -/

lemma bell_fixed (t : Impulse) : platePure ≤ t.bell.journey.stationary := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro z (h | ⟨X, s, n, h, hz⟩)
  · exact t.bell.journey.alg_le_stationary h
  · apply t.bell_stationary (X.realizeN_eligible s n) hz
    filter_upwards [Weight.eventually_weight_realizeN X s n (ε := 1/4) (by norm_num)]
      with f hf v w hv hw
    have lo := (hf _ v hv).2.1
    have hi := (hf _ w hw).2.2.2 h
    linarith

open Common CategoryTheory

/-! ## Choosing the two bases -/

lemma setup (A : AV ℚ) (f : A.Hom A.dual) [IsIso f] :
    ∃ _ : A.BlochSetup, ∀ i, A.blochQ i = f.onPts ℚ (A.blochP i) := by
  let e : A.pts ℚ ≃+ A.dual.pts ℚ := GS.isoPt (asIso f) (algebraMap ℚ ℚ)
  let Q := e ∘ A.blochP
  obtain ⟨m, hm, k⟩ := A.exists_isBlochMult Q
  have k := k m hm dvd_rfl
  choose L hL eL using fun i => k.global_lift (A.blochP i)
  obtain ⟨fr⟩ := A.nonempty_archFrame Q k.even L
  exact ⟨⟨A.blochP, Q, A.isMWBasis_blochP, A.isMWBasis_blochP.map e,
    m, k, L, hL, eL, fr⟩, fun _ => rfl⟩

open P5.Raw Impulse
open scoped Dyadic

/-! ## Matrix inputs -/

section

variable (A : AV ℚ) [A.BlochSetup]

def theme : Matrix A.MarkIdx A.MarkIdx ℂ :=
  Complex.ofRealHom.mapMatrix A.perG

lemma theme_det : (theme A).det = A.perG.det := by
  rw [theme, ← RingHom.map_det]; rfl

lemma theme_block : (theme A).toBlocks₁₁.det ≠ 0 := by
  let L := Matrix.of fun i j => (A.basisAbOver ℝ).repr (A.realBasisAb j) i
  have h : A.period = A.realComponents * |L.det| :=
    A.period_eq_det' _ _ A.isNeronBasis_basisAb
  have ne : L.det ≠ 0 := fun e => A.period_ne_zero (by simp [h, e])
  have eq : (theme A).toBlocks₁₁ = Complex.ofRealHom.mapMatrix L :=
    Matrix.ext fun i j => congrArg Complex.ofRealHom (A.perG_inl i j)
  rw [eq, ← RingHom.map_det]
  exact (map_ne_zero _).mpr ne

lemma multiplier : ∃ q : ℚ, (A.B : ℂ) = q * (theme A).det := by
  obtain ⟨q, h⟩ := rational_multiple A
  exact ⟨q, by rw [theme_det, h, Complex.ofReal_mul, Complex.ofReal_ratCast]⟩

def peal : Matrix (Fin A.rank) (Fin A.rank) ℂ := Matrix.of (toneEntry A)

lemma peal_det : (peal A).det ≠ 0 := by
  let H := Matrix.of fun i j => A.height (algebraMap ℚ ℚ) (A.blochP i) (A.blochQ j)
  have h : A.regulator = |H.det| := A.regulator_eq A.isMWBasis_blochP A.isMWBasis_blochQ
  have ne : H.det ≠ 0 := fun e => A.regulator_pos.ne' (by simp [h, e])
  change (Complex.ofRealHom.mapMatrix H.transpose).det ≠ 0
  rw [← RingHom.map_det, Matrix.det_transpose]
  exact (map_ne_zero _).mpr ne

/-! ## Central action on the periods -/

lemma rep : LocalRep (ρU A) := ⟨map_one _, Filter.Eventually.of_forall fun _ => map_mul ..⟩

lemma tuned_bell {t : Impulse} {c : ℂ} (h : Chime A t c) :
    Chime A t.bell c := by
  intro u
  rw [t.bell_preserve (rep A), h u]
  filter_upwards [eventually_good A] with f hf v
  rw [h _, h v, map_smul, smul_comm (f.q : ℂ)]
  congr 1
  simp only [map_sum, map_smul, slot_rhoU, ← into_rhoW, rhoW_tor, hf.cyc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [smul_comm _ (f.q : ℂ), smul_comm _ (f.q : ℂ)]

lemma chime_varies {t : Impulse} {z : ℂ} (h : Chime A t (-z)) :
    t.journey.Travel (theme A).det (varied (theme A) (peal A) z).det := by
  have slot_kick (v) : slot A (kick (ρU A) t v) = 0 := by
    simp [h v, map_sum, slot_into]
  have sq (v) : kick (ρU A) t (kick (ρU A) t v) = 0 := by
    rw [h (kick _ _ v)]
    simp [slot_kick]
  apply Journey.Travel.det
  intro i j
  have h' := t.travel_inv (rep A) _ _ (see_perG A i j) sq
  rw [row_column, h (column _ _), map_smul, neg_smul, sub_neg_eq_add] at h'
  refine (congrArg (t.journey.Travel (theme A i j)) ?_).mpr h'
  rcases j with j | j
  · rcases i with i | i <;> simp [varied, slot_column_inl] <;> rfl
  · simp only [slot_column_inr, map_sum, map_smul, row_tor]
    rcases i with i | i
    · simp [varied]; rfl
    · simp [varied, Pi.single_apply, peal]
      rw [mul_comm tau]; rfl

lemma reach (hr : 0 < A.rank) (hn : A.B ≠ 0) (w : ℂ) :
    ∃ c : ℂ, ∀ t : Impulse, Chime A t c → t.journey.Travel A.B w := by
  obtain ⟨q, hq⟩ := multiplier A
  have hq' : (q : ℂ) ≠ 0 := by
    intro e
    rw [e, zero_mul] at hq
    exact hn (Complex.ofReal_eq_zero.mp hq)
  obtain ⟨z, hz⟩ := varied_surjective (theme_block A) (peal_det A)
    (by simpa using hr) ((q : ℂ)⁻¹ * w)
  refine ⟨-z, fun t h => ?_⟩
  have k := (Journey.Travel.rat q).mul (chime_varies A h)
  rwa [← hq, hz, mul_inv_cancel_left₀ hq'] at k

end

public theorem pp_plate {ι : Type} [Finite ι] (A : ι → AV ℚ)
    (hp : ∀ i, ∃ f : (A i).Hom (A i).dual, AV.IsPolarization f ∧ IsIso f)
    (ho : Pairwise (fun i j => Subsingleton ((A i).Hom (A j))))
    (hr : ∀ i, 0 < (A i).rank)
    (hn : ∀ i, (A i).B ≠ 0) :
    AlgebraicIndependent platePure (fun i => ((A i).B : ℂ)) := by
  have param (i) : ∃ _ : (A i).BlochSetup, Tune (A i) := by
    obtain ⟨f, hf, hf'⟩ := hp i
    obtain ⟨s, hs⟩ := setup _ f
    exact ⟨s, f, hf, hf', hs⟩
  choose S hS using param
  apply Journey.algebraicIndependent
  intro w
  choose c hc using fun i => reach (A i) (hr i) (hn i) (w i)
  obtain ⟨t, ht⟩ := chime A hS ho c
  exact ⟨_, bell_fixed t, fun i => hc i t.bell (tuned_bell _ (ht i))⟩

/-! ## Rank zero -/

variable (A : AV ℚ)

lemma block_pure [A.BlochSetup] (i j : Fin A.dim) :
    (A.perG (.inl i) (.inl j) : ℂ) ∈ platePure := by
  rw [A.perG_inl]
  exact (PurePeriod.variety A.qp (algebraMap ℚ Qbar) 1 A.qp_proj
    (Ell.Tuning.real_period A A.basisAb (A.realBasisAb j) i)).mem

public theorem rank_zero_plate (h : A.rank = 0) : (A.B : ℂ) ∈ platePure := by
  obtain ⟨q, hq⟩ := multiplier A
  rw [hq]
  have hm (i j) : theme A i j ∈ platePure := by
    rcases i with i | i
    · rcases j with j | j
      · exact block_pure A i j
      · have := j.isLt; omega
    · have := i.isLt; omega
  apply platePure.mul_mem (by simp)
  let M := Matrix.of fun i j => (⟨_, hm i j⟩ : platePure)
  change ((algebraMap platePure ℂ).mapMatrix M).det ∈ platePure
  rw [← RingHom.map_det]
  exact M.det.property

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P8.Concord.Finale
