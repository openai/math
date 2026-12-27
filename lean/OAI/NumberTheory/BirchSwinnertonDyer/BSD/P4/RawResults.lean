module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Degrees
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Sign
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Balance
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Adjustment
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basin.Chosen
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.TateEuler
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.More
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Relative.Center
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.InterpolationSupport
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.WeilSha


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Relative

open _root_.CategoryTheory CategoryTheory Common P3 Paired Vol Fold Depth Potential P5
open Filter Set Real MeasureTheory InnerProductSpace
open scoped TensorProduct Topology

/-- A value in planar density, which also gives a harmonic extension in case
of a punctured harmonic representative. -/
structure CentralValue (f : ℂ → ℝ) (v : ℝ) : Prop where
  limit : Tendsto f (ap 0) (𝓝 v)
  extend : ∀ (s : Set ℂ), IsOpen s → 0 ∈ s → ∀ g : ℂ → ℝ,
    HarmonicOnNhd g (s \ {0}) → AEOn f g (s \ {0}) →
      ∃ g', HarmonicOnNhd g' s ∧ AEOn f g' s ∧ EqOn g' g (s \ {0}) ∧ g' 0 = v

lemma CentralValue.of_curvature {f : ℂ → ℝ} {μ : Mass} {v : ℝ}
    (h : HasCurvature f μ) (hv : Tendsto f (ap 0) (𝓝 v)) :
    CentralValue f v where
  limit := hv
  extend s hs h0 g hg he := by
    have hr : HasHarmonicRep f (s \ {0}) := ⟨g,hg,he⟩
    have ht := hs.sdiff (isClosed_singleton (X := ℂ) (x := 0))
    have ha : AtomicOn f s := by
      intro z hz
      by_cases eq : z = 0
      · subst z
        exact (h.mono hs (subset_univ s)).atomicAt h0 hr
      exact hr.atomic ht z ⟨hz,eq⟩
    obtain ⟨hz, hval⟩ := (ha 0 h0).eq_of_tendsto
      (le_inf (ap_le_nhds _) (ap_le_ae _)) (a := 0) (b := v) (by simpa)

    have hh : HarmonicOnNhd (regular f) s := by
      apply ha.harmonic_regular
      intro z hz'
      by_cases eq : z = 0
      · exact eq.symm ▸ hz
      exact hr.residue_zero ht z ⟨hz',eq⟩
    refine ⟨_,hh, ha.ae_regular hs, ?_, hval⟩
    exact AEOn.eqOn (((ha.ae_regular hs).mono sdiff_subset).symm.trans he) ht
      (hh.continuousOn.mono sdiff_subset) hg.continuousOn

lemma CentralValue.linear {ι : Type*} [Fintype ι] {f : ι → ℂ → ℝ} {v : ι → ℝ}
    (h : ∀ i, ∃ μ, HasCurvature (f i) μ)
    (hv : ∀ i, Tendsto (f i) (ap 0) (𝓝 (v i))) (a : ι → ℝ) :
    CentralValue (∑ i, a i • f i) (∑ i, a i * v i) := by
  choose μ hμ using h
  refine .of_curvature (HasCurvature.sum isOpen_univ (fun i _ => (hμ i).smul (a i))) ?_
  refine (tendsto_finsetSum Finset.univ (fun i _ => (hv i).const_mul (a i))).congr ?_
  intro z
  rw [Finset.sum_apply]
  rfl


variable (B : Basin) (A : AV ℚ)
variable {b : ℂ ⊗[ℤ] End A.toGS} {S : Finset Nat.Primes}

/-- The projected regularized value for every admissible puncture set. -/
theorem expansion [A.BlochSetup] (hb : IsIdempotentElem b) (hs : Guarded S)
    (ha : Entry S A.toGS.primary) :
    Expansion B A b S (central B A b S) :=
  let ⟨hg,hac,_⟩ := center_arithmetic_at B A hs ((Entry.av_iff _ _).mp ha)
  expansion_of_acyclic B A hb hs ha hg hac

lemma central_one [A.BlochSetup] :
    central B A 1 S = torsion B A 1 S / 2 - cost A S := by
  rw [central, cost, A.eulerCompatible.proj_one, A.projRank_one_finrank,
    A.finrank_tensor_pts, sub_sub]


lemma center_shifts [A.BlochSetup] (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    ∃ ρ t, Shifts (B.lambda A.G) A S (torsion B A 1 S) ρ t := by
  obtain ⟨hg,hac,h⟩ := center_arithmetic_at B A hs ((Entry.av_iff _ _).mp ha)
  rwa [← torsion_one B A hs hg hac] at h

theorem sha_finite (A : AV ℚ) : Finite A.Sha := by
  let B := Basin.chosen
  have hp : Lambda.Plus (B.lambda A.G) := by
    rw [B.lambda_bloch]
    exact (B.lambda_positive A).add (B.lambda_positive_gm.nsmul _)
  obtain ⟨S,hs,ha⟩ := (eventually_guarded.and (eventually_entry A.toGS.primary)).exists
  obtain ⟨_,_,h⟩ := center_shifts B A hs ha
  exact A.finite_of_selIndex S (favorable A) (h.nonpos hp)

theorem sha_finite_numberField {K : Type} [Field K] [NumberField K] [Places K]
    (A : AV K) : Finite A.Sha :=
  (A.resSha ℚ).toEquiv.finite_iff.mp (sha_finite (A.res ℚ))


/-- Summed shift formula for the Bloch extension. -/
lemma lambda_torsion [A.BlochSetup] (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    B.lambda A.G = Lambda.inc (torsion B A 1 S / 2 - quota A S) := by
  obtain ⟨_,_,h⟩ := center_shifts B A hs ha
  have := sha_finite A
  exact h.volume ((Entry.av_iff _ _).mp ha)

theorem torsion_volume_raw [A.BlochSetup] (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    torsion B A 1 S = 2 * (quota A S + B.fee A) := by
  rw [← B.degree_bloch, Basin.degree, lambda_torsion B A hs ha, Lambda.real_inc]
  ring

theorem marked_central_entry_raw [A.BlochSetup] (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    ∃ hg, Dyad.Acyclic (atCenter B A S hs hg) ∧
      torsion B A 1 S = 2 * (quota A S + B.fee A) ∧
      ∀ b, IsIdempotentElem b →
        Tendsto (marked B A b S) (ap 0) (𝓝 (torsion B A b S)) :=
  let ⟨hg,hac,_⟩ := center_arithmetic_at B A hs ((Entry.av_iff _ _).mp ha)
  ⟨hg,hac,torsion_volume_raw B A hs ha,fun _ hb => marked_center B A hs hg hac hb⟩

theorem regularized_limit_entry_raw (hs : Guarded S) (A : AV ℚ) (ha : Entry S A.toGS.primary) :
    Tendsto (fun z => R B A S z - A.rank * gamma B S z)
      (ap 0) (𝓝 (log A.B + B.fee A)) := by
  have := sha_finite A
  have h : log A.B + B.fee A = central B A 1 S := by
    rw [central_one,torsion_volume_raw B A hs ha,quota_eq]
    ring
  rw [← expansion_one,h]
  exact expansion B A .one hs ha

/-- Curvature exists, also after restoring. -/
lemma curvature_R (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    ∃ μ, HasCurvature (R B A S) μ := by
  obtain ⟨_, h, -⟩ := ((primary_whole B hs ha).2 default).mass
  unfold R
  rw [restore_eq]
  exact ⟨_, (h.smul _).sub
    ((atomicOn_log_norm (fun z _ => (A.euler.analyticAt_DS S z).meromorphicAt)).hasCurvature
      isOpen_univ)⟩

def rankTerm (S : Finset Nat.Primes) (z : ℂ) : ℝ :=
  gamma B S z + B.degree (GS.Gm ℚ)

theorem rank_germ (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    Tendsto (fun z => R B A S z - A.rank * rankTerm B S z)
      (ap 0) (𝓝 (log A.B + B.degree A.toGS)) := by
  simp_rw [rankTerm, mul_add, ← sub_sub]
  convert (regularized_limit_entry_raw B hs A ha).sub_const (A.rank * B.degree (GS.Gm ℚ)) using 2
  rw [Basin.fee, ← add_assoc, add_sub_cancel_right]


variable {I J : Type*} [Fintype I] [Fintype J]

lemma curvature_family (hs : Guarded S) (X : I → AV ℚ)
    (hx : ∀ i, Entry S (X i).toGS.primary) :
    ∃ μ, HasCurvature (∑ i, R B (X i) S) μ := by
  choose μ hμ using fun i => curvature_R B _ hs (hx i)
  exact ⟨_, HasCurvature.sum isOpen_univ (fun i _ => hμ i)⟩

lemma limit_family (hs : Guarded S) (X : I → AV ℚ)
    (hx : ∀ i, Entry S (X i).toGS.primary) :
    Tendsto (fun z => (∑ i, R B (X i) S) z - (↑(∑ i, (X i).rank) : ℝ) * rankTerm B S z)
      (ap 0) (𝓝 (log (∏ i, (X i).B) + ∑ i, B.degree (X i).toGS)) := by
  have : ∀ A : AV ℚ, Finite A.Sha := sha_finite
  rw [log_prod (by intros; apply AV.B_ne_zero), ← Finset.sum_add_distrib]
  apply (tendsto_finsetSum Finset.univ (fun i _ =>
    rank_germ B _ hs (hx i))).congr
  intro z
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Nat.cast_sum, Finset.sum_apply]


theorem relative_entry_raw (hs : Guarded S) (X : I → AV ℚ) (Y : J → AV ℚ)
    (hx : ∀ i, Entry S (X i).toGS.primary)
    (hy : ∀ j, Entry S (Y j).toGS.primary)
    (hr : (∑ i, (X i).rank) = ∑ j, (Y j).rank)
    (hd : (∑ i, B.degree (X i).toGS) = ∑ j, B.degree (Y j).toGS) :
    CentralValue ((∑ i, R B (X i) S) - ∑ j, R B (Y j) S)
      (log ((∏ i, (X i).B) / ∏ j, (Y j).B)) := by
  obtain ⟨_,cX⟩ := curvature_family B hs X hx
  obtain ⟨_,cY⟩ := curvature_family B hs Y hy
  refine .of_curvature (cX.sub cY) ?_
  have : ∀ A : AV ℚ, Finite A.Sha := sha_finite
  rw [log_div (Finset.prod_ne_zero_iff.mpr (fun i _ => (X i).B_ne_zero))
      (Finset.prod_ne_zero_iff.mpr (fun j _ => (Y j).B_ne_zero))]
  have h := (limit_family B hs X hx).sub (limit_family B hs Y hy)
  rw [hd, add_sub_add_right_eq_sub] at h
  apply h.congr
  intro z
  rw [hr, sub_sub_sub_cancel_right, Pi.sub_apply]


theorem relative_geo {ι κ : Type} [Fintype ι] [Fintype κ]
    (hs : Guarded S) (X : ι → AV ℚ) (Y : κ → AV ℚ)
    (hx : ∀ i, Entry S (X i).toGS.primary)
    (hy : ∀ j, Entry S (Y j).toGS.primary)
    (hr : (∑ i, (X i).rank) = ∑ j, (Y j).rank)
    (hg : (AV.pi X).toGS.GeomIsogenous (AV.pi Y).toGS) :
    CentralValue ((∑ i, R B (X i) S) - ∑ j, R B (Y j) S)
      (log ((∏ i, (X i).B) / ∏ j, (Y j).B)) := by
  refine relative_entry_raw B hs X Y hx hy hr ?_
  rw [← B.degree_pi, ← B.degree_pi]
  exact B.degree_eq_of_geom hg


variable {X Y : AV ℚ}

def residual (S : Finset Nat.Primes) (z : ℂ) : ℝ :=
  R B A S z - log A.B

theorem residual_germ (hs : Guarded S) (ha : Entry S A.toGS.primary) :
    Tendsto (fun z => residual B A S z - A.rank * rankTerm B S z)
      (ap 0) (𝓝 (B.degree A.toGS)) := by
  simp_rw [residual, sub_right_comm _ (log A.B)]
  simpa using (rank_germ B A hs ha).sub_const (log A.B)

/-- Among geometric companions the difference of residuals
recovers the rank term (when the two ranks are different). -/
theorem rank_by_pair (hs : Guarded S) (hx : Entry S X.toGS.primary) (hy : Entry S Y.toGS.primary)
    (hg : X.toGS.GeomIsogenous Y.toGS) :
    Tendsto (fun z => residual B X S z - residual B Y S z -
      ((X.rank : ℝ) - Y.rank) * rankTerm B S z) (ap 0) (𝓝 0) := by
  have h := (residual_germ B X hs hx).sub (residual_germ B Y hs hy)
  rw [B.degree_eq_of_geom hg, sub_self] at h
  exact h.congr fun z => by ring

theorem degree_by_pair (hs : Guarded S) (ha : Entry S A.toGS.primary)
    (hx : Entry S X.toGS.primary) (hy : Entry S Y.toGS.primary)
    (hr : X.rank ≠ Y.rank) (hg : X.toGS.GeomIsogenous Y.toGS) :
    Tendsto (fun z => residual B A S z -
      A.rank / ((X.rank : ℝ) - Y.rank) * (residual B X S z - residual B Y S z))
      (ap 0) (𝓝 (B.degree A.toGS)) := by
  have hn : (X.rank : ℝ) - Y.rank ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  have h := (residual_germ B A hs ha).sub ((rank_by_pair B hs hx hy hg).const_mul
    (A.rank / ((X.rank : ℝ) - Y.rank)))
  rw [mul_zero, sub_zero] at h
  exact h.congr fun z => by field_simp; ring

end BSD.P4.Relative

namespace BSD.P4.Basin

open Relative Common

variable (B : Basin)

/-- Bloch summability. -/
theorem lambda_summed_bloch (A : AV ℚ) [A.BlochSetup] :
    B.lambda A.G = Lambda.inc (B.degree A.G) := by
  obtain ⟨_,hs,ha⟩ := (eventually_guarded.and (eventually_entry A.toGS.primary)).exists
  rw [degree, lambda_torsion B A hs ha, Lambda.real_inc]

private def defect : Lambda.Class →ₗ[ℝ] Lambda.Class :=
  LinearMap.id - Lambda.inc.comp Lambda.real

private lemma defect_zero {Y : GS ℚ} [Y.IsSplitSemiAV] :
    defect (B.lambda Y) = 0 ↔ B.lambda Y = Lambda.inc (B.degree Y) :=
  sub_eq_zero

private lemma defect_bloch (A : AV ℚ) :
    defect (B.lambda A.toGS) + (A.rank : ℝ) • defect (B.lambda (GS.Gm ℚ)) = 0 := by
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, ← map_add, ← B.lambda_bloch]
  exact (defect_zero _).mpr (B.lambda_summed_bloch A)

/-- Separate summability in rank zero. -/
theorem lambda_summed_rank_zero (A : AV ℚ) (h : A.rank = 0) :
    B.lambda A.toGS = Lambda.inc (B.degree A.toGS) := by
  apply (defect_zero _).mp
  simpa [h] using defect_bloch B A

theorem lambda_gm_pair {X Y : AV ℚ} (hr : X.rank ≠ Y.rank)
    (hg : X.toGS.GeomIsogenous Y.toGS) :
    B.lambda (GS.Gm ℚ) = Lambda.inc (B.degree (GS.Gm ℚ)) := by
  have hn : (X.rank : ℝ) - Y.rank ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hr)
  apply (defect_zero _).mp
  refine (smul_eq_zero.mp ?_).resolve_left hn
  rw [sub_smul, sub_eq_zero]
  have h := defect_bloch B X
  rw [B.lambda_eq_of_geom hg] at h
  exact add_left_cancel (h.trans (defect_bloch B Y).symm)

/-- All Lie degree families summable if Gm, by Bloch summability. -/
theorem lambda_summed_of_gm
    (hg : B.lambda (GS.Gm ℚ) = Lambda.inc (B.degree (GS.Gm ℚ)))
    (Y : GS ℚ) [Y.IsSplitSemiAV] :
    B.lambda Y = Lambda.inc (B.degree Y) := by
  rw [← defect_zero] at hg ⊢
  obtain ⟨A,r,h⟩ := B.lambda_decomp Y
  rw [h, map_add, map_nsmul, hg, show r • (0 : Lambda.Class) = 0 by simp, add_zero]
  simpa [hg] using defect_bloch B A

end BSD.P4.Basin

end OAI.NumberTheory.BirchSwinnertonDyer
