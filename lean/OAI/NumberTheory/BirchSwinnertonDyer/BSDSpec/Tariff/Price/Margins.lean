module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Stamp
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Settlement
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Tone
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Abelian.Points.IsAV.Local
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Sonar.Basic

/-!
# Power bounds on the local error; arithmetic averages
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
open Asymptotics
@[expose] def Fee {E : Type} [NormedAddCommGroup E] (a : ℝ) (f : FinitePrime K → E) : Prop :=
  f =O[cofinite] sizeAt a

variable {a b : ℝ}

lemma size_pos (a : ℝ) (v : FinitePrime K) : 0 < sizeAt a v :=
  Real.rpow_pos_of_pos (qp v) _

lemma size_mono (v : FinitePrime K) (h : a ≤ b) : sizeAt a v ≤ sizeAt b v :=
  Real.rpow_le_rpow_of_exponent_le (q_one v).le h

namespace Fee


section
variable {E : Type} [NormedAddCommGroup E] {f g : FinitePrime K → E}

lemma congr (h : Fee a f) (e : f =ᶠ[cofinite] g) : Fee a g :=
  IsBigO.congr' h e .rfl

lemma relax (h : Fee a f) (e : a ≤ b) : Fee b f := by
  refine IsBigO.trans h (.of_bound 1 (.of_forall fun v => ?_))
  rw [one_mul, Real.norm_of_nonneg (size_pos a v).le,Real.norm_of_nonneg (size_pos b v).le]
  exact size_mono _ e

lemma add (h : Fee a f) (j : Fee a g) : Fee a (fun v => f v + g v) :=
  IsBigO.add h j

lemma sub (h : Fee a f) (j : Fee a g) : Fee a (fun v => f v - g v) :=
  IsBigO.sub h j

lemma tends (h : Fee a f) (p : a < 0) : Tendsto f cofinite (𝓝 0) := by
  have t : Tendsto (q : FinitePrime K → ℕ) cofinite atTop := by
    rw [← Nat.cofinite_eq_atTop]
    intro s hs
    exact (goodQ_q K).preimage hs
  apply IsBigO.trans_tendsto h
  unfold sizeAt
  exact (tendsto_rpow_neg_atTop (neg_pos.mpr p) |>.comp
    (tendsto_natCast_atTop_atTop.comp t)) |>.congr fun _ => by simp

end

lemma mul {R : Type} [NormedRing R] {f g : FinitePrime K → R}
    (h : Fee a f) (j : Fee b g) : Fee (a+b) (fun v => f v * g v) :=
  (IsBigO.mul h j).congr' .rfl (.of_forall fun v => (Real.rpow_add (qp v) ..).symm)

lemma ofReal {f : FinitePrime K → ℝ} (h : Fee a f) : Fee a (fun v => (f v : ℂ)) := by
  apply IsBigO.of_norm_left
  simp only [Complex.norm_real]
  exact IsBigO.norm_left h

lemma real {f : FinitePrime K → ℝ} (h : Fee a (fun v => (f v : ℂ))) : Fee a f := by
  apply IsBigO.of_norm_left
  simpa only [Complex.norm_real] using IsBigO.norm_left h

lemma prime : Fee 1 (fun v : FinitePrime K => (q v : ℝ)) := by
  have h : Fee 1 (sizeAt (K:=K) 1) := isBigO_refl _ _
  exact h.congr (.of_forall fun _ => rpow_one _)

lemma primeInv : Fee (-1) (fun v : FinitePrime K => (q v : ℂ)⁻¹) := by
  have h : Fee (-1) (sizeAt (K:=K) (-1)) := isBigO_refl _ _
  refine h.ofReal.congr (.of_forall fun v => ?_)
  simp [sizeAt,rpow_neg (qp v).le]

end Fee

@[expose] def drip (A : Points K) (v : FinitePrime K) : ℝ := A.normalized v 1

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ]
variable {d : ℕ} {δ : FinitePrime K → ℝ} {A : Points K} {W : Invoice K}

lemma drip_fee (ha : A.IsAV) : Fee (-1/2) (fun v => drip A v - 1) := by
  let t v := tones A.euler v 1
  have u : Fee (1/2) t := by
    apply IsBigO.of_bound ((2*A.dim:ℕ):ℝ)
    refine .of_forall fun v => ?_
    rw [Real.norm_of_nonneg (size_pos ..).le,sizeAt, ← sqrt_eq_rpow]
    exact ((ha.wellTuned v).norm_jet 1).trans (by rw [pow_one])
  have s : Fee 0 (fun v => t v - q v * (1 - (drip A v : ℂ))) := by
    obtain ⟨C,c⟩ := ha.count_error
    apply IsBigO.of_bound C
    refine .of_forall fun v => ?_
    rw [norm_sub_rev]
    simpa [sizeAt,t,drip] using c v _ one_pos
  refine (((Fee.primeInv.mul ((s.relax ?_).sub u)).relax ?_).congr ?_).real
  · norm_num
  · norm_num
  · refine .of_forall fun v => ?_
    push_cast
    linear_combination ((drip A v : ℂ)-1) * inv_mul_cancel₀ (qnz v)

@[expose] def toll (W : Invoice K) (v : FinitePrime K) : ℂ := quoteW W v / q v

namespace Valid

variable (h : Valid d δ A ℓ W)
include h

lemma quote_fee : Fee 0 (quoteW W) := h.bounded

lemma toll_fee : Fee (-1) (toll W) :=
  ((h.quote_fee.mul Fee.primeInv).relax (by norm_num)).congr
    (.of_forall fun _ => (div_eq_mul_inv ..).symm)

lemma error_fee :
    Fee (-3/2) (fun v => (δ v : ℂ) - drip A v + toll W v) := by
  let F := canonical K
  have u := h.error.comp_tendsto F.index.symm.injective.tendsto_cofinite
  unfold fine at u
  change (fun v => (δ _ : ℂ) - _ + _ / (F.q _ : ℂ)^2)
    =O[cofinite] (fun v => (F.q _ : ℝ)^(-3/2:ℝ)) at u
  dsimp only [F] at u
  simp_rw [(canonical K).q_eq, (canonical K).index.apply_symm_apply] at u
  refine u.congr' (.of_forall fun v => ?_) .rfl
  unfold drip toll quoteW traceW mark geometric net
  ring

lemma difference : Fee (-1) (fun v => δ v - drip A v) :=
  (((h.error_fee.relax (by norm_num)).sub h.toll_fee).congr (.of_forall fun v => by simp)).real

lemma one : Fee (-1/2) (fun v => δ v - 1) :=
  ((h.difference.relax (by norm_num)).add (drip_fee h.av)).congr
    (.of_forall fun _ => sub_add_sub_cancel ..)

lemma positive : ∀ᶠ v in cofinite, 0 < δ v := by
  filter_upwards [(h.one.tends (by norm_num)).eventually
    (lt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with v hv
  linarith

lemma distance (B : Points K) (hb : B.IsAV) :
    Reads (fun v => gap δ B v) (Moment.distSq A B) := by
  let f v := δ v - drip B v
  let g v := drip A v - drip B v
  have u : Fee (-1/2) f :=
    (h.one.sub (drip_fee hb)).congr (.of_forall fun _ => sub_sub_sub_cancel_right ..)
  have t : Fee (-1/2) g :=
    ((drip_fee h.av).sub (drip_fee hb)).congr (.of_forall fun _ => sub_sub_sub_cancel_right ..)
  refine ((h.distance_quotes hb).close ?_).reads ?_
  · refine ((((Fee.prime.mul (h.difference.mul (u.add t))).ofReal).relax ?_).congr
      (.of_forall fun v => ?_))
    · norm_num
    · dsimp only [f,g,drip,gap,Recognition.distanceCount]
      push_cast
      ring
  · exact (((Fee.prime.mul (u.mul u)).relax (by norm_num)).ofReal).congr
      (.of_forall fun v => by simp [gap,sq,f,drip])

lemma recovery (B : Points K) (hb : B.IsAV) (i : A.Isogenous B) :
    Reads (fun v => shift δ B v) (multiplicity W ℓ) := by
  have u : Fee (-1/2) (fun v => quoteW W v - shift δ B v) := by
    refine ((Fee.prime.ofReal.mul h.error_fee).relax ?_).congr (.of_forall fun v => ?_)
    · norm_num
    · dsimp only [shift,drip,toll]
      rw [norm_iso h.av hb i]
      push_cast
      linear_combination quoteW W v * mul_inv_cancel₀ (qnz v)
  refine (h.fast.quotes.close ?_).reads ?_
  · simpa only [neg_sub] using IsBigO.neg_left u
  · exact (h.quote_fee.sub (u.relax (by norm_num))).congr
      (.of_forall fun v => sub_sub_cancel _ _)

end Valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
