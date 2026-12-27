module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price.Quotation
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Instance
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.TransferAPI
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Moon.Mult
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Sums.Rate
import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Recognition.Goal

/-!
# Tate charges via prime rates
-/

public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price

open Abelian Trace Moon Sonar Real Filter MeasureTheory
open scoped Topology

variable {K : Type} [Field K] [NumberField K]
open Sums

variable {ℓ : Nat.Primes} [Algebra ℚ_[ℓ] ℂ] {V : Rho (Galois K)}

@[expose] def Charged (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (V : Rho (Galois K)) : Prop :=
  IsPure (canonical K) ℓ ⊥ 2 V.dual

@[expose] def EvenPlace (V : Rho (Galois K)) (v : FinitePrime K) : Prop :=
  PureAt ⊥ (q v) 2 (V.roots (geometric (canonical K) v))

lemma even_place (h : Charged ℓ V) : ∀ᶠ v in cofinite, EvenPlace V v := by
  unfold Charged at h
  let F := canonical K
  filter_upwards [F.index.symm.injective.tendsto_cofinite.eventually h.pureAt]
    with v hv
  change PureAt ⊥ (F.q _) 2 _ at hv
  rwa [V.roots_dual, ← V.roots_inv, F.q_eq, F.index.apply_symm_apply] at hv

lemma q_two (v : FinitePrime K) : 2 ≤ (q v : ℝ) := by exact_mod_cast (goodQ_q K).ge v

lemma q_one (v : FinitePrime K) : 1 < (q v : ℝ) := one_lt_two.trans_le (q_two v)

lemma qp (v : FinitePrime K) : 0 < (q v : ℝ) := zero_lt_one.trans (q_one v)

lemma qnz (v : FinitePrime K) : (q v : ℂ) ≠ 0 := by exact_mod_cast (qp v).ne'

namespace Charged

lemma bounded (h : Charged ℓ V) : mark (canonical K) V =O[cofinite] sizeAt 0 := by
  apply Asymptotics.IsBigO.of_bound V.dim
  filter_upwards [even_place h] with v hv
  unfold EvenPlace at hv
  rw [mark,norm_div, Complex.norm_natCast, div_le_iff₀ (qp v)]
  have u := hv.mixedAt.norm_sum_le (.id _)
  rw [V.card_roots, V.sum_roots] at u
  simpa [sizeAt] using u

private lemma raw (h : Charged ℓ V) :
    ∃ Z, Rate (aggregate q (fun v => V.char (geometric (canonical K) v)))
      1 1 (tateDim V ℓ 1) Z := by
  let := choices K
  change IsPure (standard K) _ _ _ _ at h
  have k := h.quality
  norm_num at k
  change ∃ Z, Rate (aggregate q (fun v => V.char (geometric (standard K) v))) _ _ _ Z
  let c (v : (standard K).V) := V.char (geometric (standard K) ((standard K).index v))
  have r := k.rate (c := c) (.of_forall fun v => by
    rw [V.char_dual]
    unfold c geometric
    rw [Equiv.symm_apply_apply])
  have t := tateDual V ℓ 1
  rw [Nat.cast_one] at t
  have a : Transfer.m 1 = 1 := by norm_num [Transfer.m,Transfer.Active]
  rw [a,Nat.cast_one,t] at r
  rw [aggregate_via (standard K)]
  exact ⟨_,r⟩

lemma fast (h : Charged ℓ V) : Fast (mark (canonical K) V) (tateDim V ℓ 1) := by
  obtain ⟨Z,h⟩ := h.raw
  have k := h.rpow (-1) (by norm_num)
  rw [add_neg_cancel] at k
  let b (n : ℕ) := ((n:ℝ) ^ (-1:ℝ) : ℝ)
  have eq : mark (canonical K) V =
      fun v => (b (q v) : ℂ) * V.char (geometric (canonical K) v) := by
    ext v : 1
    simp [b,mark, div_eq_inv_mul,rpow_neg (qp v).le]
  rw [eq]
  exact ⟨Z,k.congr fun n _ => (aggregate_twist _ (fun i => (b i : ℂ)) n).symm⟩

lemma reads (h : Charged ℓ V) : Reads (mark (canonical K) V) (tateDim V ℓ 1) :=
  h.fast.quotes.reads h.bounded

end Charged

@[expose] def quoteW (W : Invoice K) (v : FinitePrime K) : ℂ :=
  net fun i => mark (canonical K) (W i) v

abbrev Valid (d : ℕ) (δ : FinitePrime K → ℝ) (A : Points K)
    (ℓ : Nat.Primes) [Algebra ℚ_[ℓ] ℂ] (W : Invoice K) :=
  Feed (canonical K) d δ A ℓ W

variable {d : ℕ} {δ : FinitePrime K → ℝ} {A : Points K} {W : Invoice K}

namespace Valid

variable (h : Valid d δ A ℓ W)
include h

lemma charged (i) : Charged ℓ (W i) := h.pure i

lemma fast : Fast (quoteW W) (multiplicity W ℓ) := by
  unfold multiplicity quoteW net
  push_cast
  exact ((h.charged _).fast.sub (h.charged _).fast).sub
    ((h.charged _).fast.sub (h.charged _).fast)

lemma bounded : quoteW W =O[cofinite] sizeAt 0 :=
  ((h.charged _).bounded.sub (h.charged _).bounded).sub
    ((h.charged _).bounded.sub (h.charged _).bounded)

private lemma stamp (i) {z} {f} (qf : Quotes (K:=K) f z)
    (g : ∀ᶠ v in cofinite,
      (W i).char ((canonical K).frob v)⁻¹ / (canonical K).q v = f ((canonical K).index v)) :
    (tateDim (W i) ℓ 1 : ℂ) = z := by
  refine (((h.charged i).fast.congr ?_).quotes.unique qf)
  filter_upwards [(canonical K).index.symm.injective.tendsto_cofinite.eventually g]
    with v hv
  rwa [(canonical K).q_eq, Equiv.apply_symm_apply] at hv

lemma curve_charge (hd : d = 1) : tateDim (W .variety) ℓ 1 = 1 := by
  exact_mod_cast h.stamp .variety Quotes.one (h.curve hd)

private lemma accuracy {B : Points K} (hb : B.IsAV) {s} (hs : s ∈ cofinite) :
    Recognition.Accuracy (canonical K) A B (A.dim+B.dim+1) s :=
  Recognition.goal K A B h.av hb _ (by omega) (by omega) (by omega) _ hs

lemma distance_quotes {B : Points K} (hb : B.IsAV) :
    Quotes (fun v => Recognition.distanceCount A B v) (Moment.distSq A B) :=
  quotes_via (canonical K) (fun _ hs => (h.accuracy hb hs).isogeny_test.initial)

lemma alt_charge :
    2 * (tateDim (W .alb) ℓ 1 : ℤ) = A.homDim A + A.tau := by
  have qf : Quotes (Moment.term .alt A A) (Moment.target .alt A A) :=
    quotes_via (canonical K) (fun _ hs => ((h.accuracy h.av hs).whole .alt).1.initial)
  have e := h.stamp .alb qf h.alt
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [e, Moment.target,Moment.combine]
  ring

end Valid

end OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Tariff.Price
