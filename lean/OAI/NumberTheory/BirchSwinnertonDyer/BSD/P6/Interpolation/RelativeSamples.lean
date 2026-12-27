module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Volume
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.SampleSeed.API
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation.Sampling
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Potential.AtomicLog
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.Euler.Analytic
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.DimFormula
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Common.GS.TorsionImpl


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation

open Filter Set

open Common P4 P5 P3.Potential Real MeasureTheory
open scoped Topology ComplexOrder

open SampleSeed

open scoped Classical

def Paid (B : Basin) (S : Finset Nat.Primes) (A F : EC ℚ) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ratio ((ell A).pot B S) (ell A).euler n =
      ratio ((ell F).pot B S) (ell F).euler n

/-- The relative comparison at the samples n ≥ 2,
for a list of curves and a reference. -/
def RelativeSamples (B : Basin) : Prop :=
  ∀ (S : Finset Nat.Primes) (I : Finset (EC ℚ)),
    Guarded S → (∀ A ∈ I, Entry S A.toGS.primary ∧ A.HasPeer) →
    ∃ E : EC ℚ, Entry S E.toGS.primary ∧
      ∀ A ∈ insert E I, ∀ F ∈ insert E I, Paid B S A F

namespace RelativeSamples

variable (B : Basin) (S : Finset Nat.Primes)

private def discrepancy (A : EC ℚ) : ℂ → ℝ :=
  (fun z => log ‖A.entireL (1+z)‖) - (ell A).pot B S

private lemma bounds (A : EC ℚ) (hs : Guarded S) (he : Entry S A.toGS.primary) :
    Atomic (discrepancy B S A) ∧ Tail (discrepancy B S A) ∧
    ∀ n : ℕ, 2 ≤ n → regular (discrepancy B S A) n =
      log (ratio ((ell A).pot B S) (ell A).euler n) := by
  have r := (ell A).restores_coeff B ⟨hs,(entry_ell _ _).mp he⟩ A.toGS.primary (.refl _)
  have e (z : ℂ) (hz : (ell A).exponent + 1 < z.re) :
      A.entireL (1+z) = (ell A).euler.L z := by
    norm_num [exponent] at hz
    rw [A.entireL_eq_L (by simp; linarith), AV.L, add_sub_cancel_left]
    rfl
  have hat : Atomic (fun z => log ‖A.entireL (1+z)‖) :=
    atomicOn_log_norm (fun z _ => (A.analyticAt_entireL_shift z).meromorphicAt)
  refine ⟨hat.sub r.atomic, Tail.sub ?_ r.tail, fun n hn => ?_⟩
  · apply (Tail.euler r.good r.real).congr
    filter_upwards [eventually_half ((ell A).exponent + 1), eventually_ge_atTop 0] with s hs h0
    exact .of_eqOn (Chart.isOpen_region h0) (fun z hz => by rw [e _ (hs hz)])
  · have hr := r.right (n := n) (by omega)
    have hn := r.good.L_ne_zero hr
    rw [discrepancy, (hat.at_point _).regular_sub (r.atomic.at_point _),
      regular_log_norm_of_ne (A.analyticAt_entireL_shift _) (by rw [e _ hr]; exact hn),
      e _ hr, ratio, log_div (norm_ne_zero_iff.mpr hn) (exp_ne_zero _), log_exp]

variable {B S}

/-- Continuation by sampling on each pair. -/
private lemma pair (hs : Guarded S) {A F : EC ℚ}
    (hA : Entry S A.toGS.primary) (hF : Entry S F.toGS.primary) (h : Paid B S A F) :
    discrepancy B S A =ᵐ[volume] discrepancy B S F := by
  obtain ⟨ha,ta,ra⟩ := bounds B S A hs hA
  obtain ⟨hf,tf,rf⟩ := bounds B S F hs hF
  have hu : AEOn (discrepancy B S A - discrepancy B S F) 0 univ := by
    refine (ta.sub tf).unique isOpen_univ isPreconnected_univ
      (.of_forall fun _ => subset_univ _) (ha.sub hf) (a := 0) (b := 1) one_pos ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [zero_add, one_mul, Complex.ofReal_natCast,
      (ha.at_point _).regular_sub (hf.at_point _), ra n hn, rf n hn, h n hn, sub_self]
  rw [AEOn, Measure.restrict_univ] at hu
  filter_upwards [hu] with z hz using sub_eq_zero.mp hz


variable {ι : Type*} [Fintype ι] {E : ι → EC ℚ} {n : ι → ℤ}

private lemma matching_of_cancel
    (hc : ∀ᵐ z ∂volume, ∑ i, (n i : ℝ) * discrepancy B S (E i) z = 0) :
    Match B S E n := by
  filter_upwards [hc,eventually_all.mpr fun j => ae_nonzero (E j)] with z he hz
  rw [norm_prod, log_prod (fun j _ => norm_ne_zero_iff.mpr (zpow_ne_zero _ (hz j)))]
  symm
  rw [← sub_eq_zero, combo, ← Finset.sum_sub_distrib]
  simp only [norm_zpow, log_zpow, ← mul_sub]
  exact he

/-- Log modulus comparison, by cancellation. -/
lemma matching (h : RelativeSamples B) (hs : Guarded S)
    (he : ∀ i, Entry S (E i).toGS.primary) (hp : ∀ i, (E i).HasPeer)
    (hn : ∑ i, n i = 0) : Match B S E n := by
  obtain ⟨A,ha,t⟩ := h S (Finset.univ.image E) hs (by
    intro F hF
    obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp hF
    exact ⟨he i,hp i⟩)
  apply matching_of_cancel
  filter_upwards [eventually_all.mpr fun j =>
    pair hs (he j) ha (t _ (by simp) _ (by simp))] with z eq
  rw [show (fun j => (n j : ℝ) * discrepancy B S (E j) z) =
    fun j => n j * discrepancy B S A z from funext fun j => congrArg _ (eq j)]
  simp [← Finset.sum_mul, ← Int.cast_sum, hn]

theorem verified (h : RelativeSamples B) (hp : ∀ i, (E i).HasPeer)
    (hn : ∑ i, n i = 0) (hr : gap E n = 0)
    (hd : ∑ i, n i * B.degree (E i).toGS = 0) :
    Verified E n := by
  obtain ⟨_,hs,he⟩ := (eventually_guarded.and
    (eventually_all.mpr fun i => eventually_entry (E i).toGS.primary)).exists
  exact ((h.matching hs he hp hn).verified_iff hs he (.inl hr)).mpr hd

/-- The comparison, given cancellation of degrees. -/
theorem comp (h : RelativeSamples B) (E T F G : EC ℚ) (r : ℕ)
    (pE : E.HasPeer) (pT : T.HasPeer) (pF : F.HasPeer) (pG : G.HasPeer)
    (hd : B.degree E.toGS - B.degree T.toGS + r * (B.degree F.toGS - B.degree G.toGS) = 0)
    (heq : E.rank + r * F.rank = T.rank + r * G.rank) :
    PairComparison E T F G r := by
  have h0 : gap ![E,T,F,G] ![1,-1,r,-(r:ℤ)] = 0 := by
    zify at heq
    simp [gap, Fin.sum_univ_succ]
    linarith
  -- Use the particular pairing E,T; F,G.
  obtain ⟨S,hs,e,t,f,g⟩ := (eventually_guarded.and
    ((eventually_entry E.toGS.primary).and ((eventually_entry T.toGS.primary).and
      ((eventually_entry F.toGS.primary).and (eventually_entry G.toGS.primary))))).exists
  obtain ⟨_,_,paid⟩ := h S {E,T,F,G} hs (by
    simpa using
      And.intro (And.intro e pE) (And.intro (And.intro t pT) (And.intro (And.intro f pF) (And.intro g pG))))
  have m : Match B S ![E,T,F,G] ![1,-1,r,-(r:ℤ)] := by
    apply matching_of_cancel
    filter_upwards [pair hs e t (paid _ (by simp) _ (by simp)),
      pair hs f g (paid _ (by simp) _ (by simp))] with z h1 h2
    simp [Fin.sum_univ_succ,h1,h2]
  refine ⟨h0,(m.verified_iff hs ?_ (.inl h0)).mpr (by simp [Fin.sum_univ_succ]; linarith)⟩
  intro i
  fin_cases i
  · exact e
  · exact t
  · exact f
  · exact g

/-- Applied in particular to the four-term quotients of the calibration
arguments. Multiplicities `(1,−1,r,−r)`; geometry witnesses applied
pairwise. -/
theorem law (h : RelativeSamples B) : PairLaw :=
  ⟨fun E T F G r pE pT pF pG hg hg' =>
    h.comp E T F G r pE pT pF pG (by simp [B.degree_eq_of_geom hg,B.degree_eq_of_geom hg'])⟩

end RelativeSamples

/-! ### General geometric Euler quotient, in product form -/

private theorem rank_pi {ι : Type} [Fintype ι] (A : ι → AV ℚ) :
    (AV.pi A).rank = ∑ i, (A i).rank := by
  classical
  have : ∀ i, Module.Finite ℤ ((A i).pts ℚ) := fun _ => AV.mordellWeil ..
  calc (AV.pi A).rank
    _ = _ := ((AV.pi A).finrank_tensor_pts ℚ).symm
    _ = _ := (TensorProduct.piRight ℤ ℚ ℚ (fun i => (A i).pts ℚ)).finrank_eq
    _ = _ := by rw [Module.finrank_pi_fintype]; simp_rw [AV.finrank_tensor_pts]

variable {ι : Type} [Fintype ι]
variable {E : ι → EC ℚ} {n : ι → ℤ}

/-- Product for positive multiplicities. -/
def posProduct (E : ι → EC ℚ) (n : ι → ℤ) : AV ℚ :=
  AV.pi fun i : (Σ i, Fin (n i).toNat) => E i.1

private lemma weighted {G : Type*} [AddCommGroup G] (f : ι → G)
    (h : (∑ i : (Σ i, Fin (n i).toNat), f i.1) =
      ∑ i : (Σ i, Fin (-n i).toNat), f i.1) :
    ∑ i, n i • f i = 0 := by
  rw [Fintype.sum_sigma, Fintype.sum_sigma] at h
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin] at h
  convert! sub_eq_zero.mpr h using 1
  rw [← Finset.sum_sub_distrib]
  simp only [← natCast_zsmul, ← sub_smul, Int.toNat_sub_toNat_neg]

theorem RelativeSamples.product {B : Basin} (h : RelativeSamples B)
    (hp : ∀ i, (E i).HasPeer)
    (hg : (posProduct E n).GeomIsogenous (posProduct E (-n)).toGS)
    (hr : (posProduct E n).rank = (posProduct E (-n)).rank) :
    gap E n = 0 ∧ Verified E n := by
  have hr : gap E n = 0 := by
    have m := congrArg (Nat.cast : ℕ → ℤ) hr
    simp only [posProduct, rank_pi, Nat.cast_sum] at m
    simpa [gap, mul_comm] using weighted (n := n) (fun i => ((E i).rank : ℤ)) m
  refine ⟨hr,h.verified hp ?_ hr ?_⟩
  · have m := congrArg (Nat.cast : ℕ → ℤ) (GS.Isogenous.dim_eq hg)
    simp only [GS.dim_bc, posProduct, AV.dim_pi, Nat.cast_sum] at m
    simpa [EC.dim_eq_one] using weighted (n := n) (fun i => ((E i).dim : ℤ)) m
  · have m := B.degree_eq_of_geom hg
    simp only [posProduct, Basin.degree_pi] at m
    simpa using weighted (n := n) (fun i => B.degree (E i).toGS) m

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.Interpolation
