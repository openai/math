module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Registrar
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register.Palette
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Grouping
import OAI.NumberTheory.Langlands.OC.Divisor.DivisorMap
import OAI.NumberTheory.Langlands.NumberField.InfinitePlace.Arch
import OAI.NumberTheory.Langlands.WeightSum
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Coprime
import OAI.NumberTheory.Langlands.PlacesBasic
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective

/-!
# Divisor accounting

Give receipts to tickets by balancing a compact set of places.
For the archimedean part use single-place divisors, averaging expenses
over embeddings per place. For the finite part use divisors pulled from
the rationals at the finitely many measured primes, with uniform coefficients;
take none at the support position. Elsewhere integrality suffices.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register

open ArithmeticGeometry.Langlands Langlands

open Filter Topology

open Langlands.OC Literal _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed
open scoped Langlands.Ac
open Langlands.Tensor (Format)
open Meters (favg)
variable {s : Scale} {f : Oscillator.Frame s}
variable {N I L S : Type} {F : Format S I} {r : Account}
variable {p₀ : Nat.Primes} {K : GField}
open Divisor _root_.NumberField
open scoped PrimeCentral

local notation "L₀" => (⊥ : LField)

lemma p_bot (p) : (botPrime p).p = p :=
  letI := inhabitedFinPlace L₀
  Function.rightInverse_invFun FinPlace.p_surjective p

lemma bot_p (v : FinPlace L₀) : botPrime v.p = v := by
  obtain ⟨u, rfl⟩ := FinPlace.restrict_surjective LField.botEquiv.toRingHom v
  obtain ⟨w,h⟩ := FinPlace.restrict_surjective LField.botEquiv.toRingHom (botPrime u.p)
  dsimp only at h
  rw [FinPlace.p_restrict, ← h]
  have : w.p = u.p := by rw [← w.p_restrict LField.botEquiv.toRingHom, h, p_bot]
  rw [FinPlace.p_injective this]

lemma weight_bot (v : Place L₀) : v.weight = 1 := by
  obtain ⟨u, rfl⟩ := Place.restrict_surjective LField.botEquiv.toRingHom v
  exact le_antisymm (Place.weight_le_one _) (u.weight_rat ▸ u.weight_le_restrict _)

lemma at_fin (v : FinPlace K) :
    ∃ σ : K →+* QpBar v.p, ∀ x, ‖σ x‖ = (Place.finite v).abv x := by
  obtain ⟨τ⟩ : Nonempty (PEmbedding v.p v.Comp) := PEmbedding.nonempty_iff.mpr
    (congrArg Subtype.val v.resChar_comp)
  exact ⟨τ.val.comp (algebraMap _ _), fun x =>
    (τ.property.norm_map_of_map_zero (map_zero _) _).trans ((Place.finite v).norm_algebraMap _)⟩

open scoped Classical

def packet (v : InfinitePlace K) : Finset (K →+* ℂ) :=
  Finset.univ.filter (InfinitePlace.mk · = v)

def amt (f : Oscillator.Frame s) (w : (K →+* ℂ) → ℝ) (v : InfinitePlace K) : ℝ :=
  (∑ σ ∈ packet v, w σ) / v.mult / f.m

lemma weight_infinite (v : InfinitePlace K) :
    (Place.infinite v).weight = (v.mult : ℝ) / Module.finrank ℚ K :=
  congrArg (fun n : ℕ => (n : ℝ) / Module.finrank ℚ K) v.absDegree_comp

lemma amt_total (w : (K →+* ℂ) → ℝ) :
    (f.m : ℝ) * (∑ v, (Place.infinite v).weight * amt f w v) = favg w := by
  rw [Meters.favg, finsum_eq_sum_of_fintype, Nat.card_eq_fintype_card, Embeddings.card,
    ← Finset.sum_fiberwise Finset.univ InfinitePlace.mk w,
    Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [weight_infinite, amt, packet]
  have := f.m_pos
  have : 0 < v.mult := InfinitePlace.mult_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  field_simp

lemma amt_fits (w : (K →+* ℂ) → ℝ) (z : K) {k} (hk : f.m * f.k k = s.K k)
    (h : ∀ σ : K →+* ℂ, ‖σ z‖ ≤ Real.exp (w σ * f.k k)) (v : InfinitePlace K) :
    v z ≤ Real.exp (amt f w v * s.K k) := by
  have hc : (packet v).card = v.mult := v.card_filter_mk_eq
  obtain ⟨σ,hσ,hmin⟩ := Finset.exists_min_image (packet v) w
    (Finset.card_pos.mp (hc.symm ▸ InfinitePlace.mult_pos))
  have hm : w σ ≤ (∑ τ ∈ packet v, w τ) / v.mult := by
    have hmul : 0 < v.mult := InfinitePlace.mult_pos
    apply (le_div_iff₀ (by positivity)).mpr
    simpa [hc,mul_comm] using Finset.sum_le_sum hmin
  have hv := (Finset.mem_filter.mp hσ).2
  subst v
  refine (h σ).trans (Real.exp_le_exp.mpr
    ((mul_le_mul_of_nonneg_right hm (by positivity)).trans ?_))
  rw [amt, ← hk, Nat.cast_mul, ← mul_assoc, div_mul_cancel₀]
  · have := f.m_pos; positivity

abbrev fplace (p : Nat.Primes) : Place L₀ := .finite (botPrime p)
abbrev ratIncl (K : GField) : L₀ →+* K := LField.incl bot_le

section
variable (s : Scale) (r : Account) (u : InfinitePlace K → ℝ) (b : Nat.Primes → ℝ)

def charge : Divisor s K :=
  (∑ v, single s (.infinite v) (u v)) +
    ∑ p ∈ r.E, (single s (fplace p) (b p)).pull bot_le

def raw : Raw s K :=
  (∑ v, singleRaw s (.infinite v) (u v)) +
    ∑ p ∈ r.E, rawMap (ratIncl K) (singleRaw s (fplace p) (b p))

theorem rep_charge : (charge s r u b).Rep (raw s r u b) :=
  (rep_sum _ (fun _ _ => rep_single ..)).add (rep_sum _ (fun _ _ => (rep_single ..).map _))

theorem deg_charge :
    (charge s r u b).deg - ∑ p ∈ r.E, b p = ∑ v, (Place.infinite v).weight * u v := by
  simp [charge, Divisor.pull, weight_bot]

theorem raw_arch (i) (v) : u v ≤ raw s r u b i (.infinite v) := by
  simp only [raw, Pi.add_apply, Finset.sum_apply]
  rw [Finset.sum_eq_single v, singleRaw_here, Finset.sum_eq_zero, add_zero]
  · exact le_ceil _ (s.K_pos i) _
  · exact fun p _ => singleRaw_there _ _ _ _ _ (by simp [fplace])
  · exact fun w _ h => singleRaw_there _ _ _ _ _ (by simpa using Ne.symm h)
  · simp

theorem raw_fin (hb : ∀ p ∉ r.E, b p = 0) (i) (v : FinPlace K) :
    b v.p ≤ raw s r u b i (.finite v) := by
  simp only [raw, Pi.add_apply, Finset.sum_apply, rawMap, Place.restrict_finite]
  rw [Finset.sum_eq_zero (fun _ _ => singleRaw_there _ _ _ _ _ (by simp)), zero_add]
  have van (p) (h : p ≠ v.p) := singleRaw_there (fplace p) s (b p) i
    (.finite (v.restrict (ratIncl K))) (fun e =>
      h (by rw [← p_bot p, ← Place.finite.inj e, FinPlace.p_restrict]))
  by_cases hp : v.p ∈ r.E
  · have e := bot_p (v.restrict (ratIncl K))
    rw [FinPlace.p_restrict] at e
    rw [Finset.sum_eq_single_of_mem v.p hp (fun p _ => van p), ← e]
    change b v.p ≤ singleRaw _ _ _ _ (fplace v.p)
    rw [singleRaw_here]
    exact le_ceil _ (s.K_pos i) _
  · rw [Finset.sum_eq_zero (fun p h => van p (ne_of_mem_of_not_mem h hp)), hb _ hp]

end

variable {B : Base}

abbrev tHom (d : Realization s B) : Divisor s K →+ B.R.Twist :=
  AddMonoidHom.mk' d.twist (d.good K).twistLaw.add

open Arith.Twist

lemma split_sum (v : B.R.Place) {ι : Type} (S : Finset ι) (t : ι → B.R.Twist) (a : ι → ℝ)
    (h : ∀ i, (t i).Split v (a i)) : (∑ i ∈ S, t i).Split v (∑ i ∈ S, a i) := by
  induction S using Finset.induction_on with
  | empty => simpa using split_zero (v := v)
  | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

lemma coprime_arch [B.Regular] (p) (v : InfinitePlace K) :
    (B.prime p).Coprime (B.place K (.infinite v)) := by
  let P := B.place K (.infinite v)
  let P₀ := B.place L₀ ((Place.infinite v).restrict (ratIncl K))
  have g : P.Under P₀ := Base.Regular.under _ _
  have h : P₀.Coprime (B.prime p) := Base.Regular.coprime _ (by simp)
  exact Arith.Place.Coprime.symm fun a b c d => h.reduce (g.isLocal (P.isLocal_window a b)) c d

lemma split_charge [B.Regular] (d : Realization s B) (u : InfinitePlace K → ℝ)
    (b : Nat.Primes → ℝ) (hb : ∀ p ∉ r.E, b p = 0) (p) :
    (tHom d (charge s r u b)).Split (B.prime p) (b p) := by
  have eq : (∑ _v : InfinitePlace K, (0 : ℝ)) +
      ∑ q ∈ r.E, (if p = q then b q else 0) = b p := by
    by_cases hp : p ∈ r.E
    · simp [hp]
    · simp [hp, hb p hp]
  rw [charge, map_add, map_sum, map_sum, ← eq]
  refine Split.add (split_sum _ _ _ _ fun v => ?_) (split_sum _ _ _ _ fun q => ?_)
  · change (d.twist _).Split _ _
    rw [d.path]
    exact (coprime_arch p v).twist_split _
  · change (d.twist _).Split _ _
    rw [d.full.pull, d.path]
    split
    · next h => subst q; exact split_path _
    · next h =>
      have g : (B.prime p).Coprime (B.prime q) := Base.Regular.coprime _ (fun e =>
        h (by rw [← p_bot p, Place.finite.inj e, p_bot]))
      exact g.twist_split _

variable [Arith.SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {X : Roster B N}
variable {M H : Space X.s} {x : L → I → Mat M H K}
variable {w : (K →+* ℂ) → I → ℝ} {P : Seat F} {Q : Nat.Primes → Seat F}
variable (t : Ticket X.f r p₀ K x w P Q)

include t

lemma uniform_fin :
    ∃ b : Nat.Primes → ℝ, (∀ p ∉ r.E, b p = 0) ∧ b p₀ = 0 ∧
      ∀ᶠ k in X.s.U, ∀ (v : FinPlace K) l i a c,
        (Place.finite v).abv (x l i k a c) ≤ Real.exp (b v.p * X.s.K k) := by
  choose c hc using t.growth
  choose d hd using fun p => (Set.finite_range (c p)).bddAbove
  refine ⟨fun p => if p ∉ r.E ∨ p = p₀ then 0 else d p, fun p h => ite_eq_left (.inl h),
    ite_eq_left (.inr rfl), ?_⟩
  filter_upwards [eventually_all.mpr fun p : r.E => eventually_all.mpr (hc p.val)]
    with k hk v l i a m
  obtain ⟨σ,he⟩ := at_fin v
  rw [← he]
  split
  · next h => rw [zero_mul, Real.exp_zero]; exact t.integral _ h σ l i k a m
  · next h =>
    push Not at h
    exact (hk ⟨v.p,h.left⟩ σ l i a m).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (hd v.p (Set.mem_range_self σ)) (by positivity)))

open Langlands.Tensor.Format

lemma symm_amt (v) :
    F.Symmetric (fun i => amt X.f (fun σ => w σ i) v) :=
  (Symmetric.sum (packet v) w fun σ _ => (t.ok σ).symmetric).map
    (AddMonoidHom.mk' (fun a : ℝ => a / v.mult / X.f.m) (by simp [add_div]))

lemma receipt_exists [B.Regular] : Nonempty (Receipt (X := X) t) := by
  obtain ⟨b,hb,h0,hfin⟩ := uniform_fin t
  let u := fun i => amt X.f (fun σ => w σ i)
  refine ⟨{
    d := fun i => charge _ r (u i) b
    b := b
    symmetric := ?_
    budget := fun l i => ⟨t.grade, _, rep_charge .., ?_⟩
    split := fun i => split_charge _ _ _ hb
    support := h0
    rate := fun i => ?_
  }⟩
  · exact (Symmetric.add
      (Symmetric.sum _ _ fun v _ => (symm_amt t v).map (singleHom X.s (.infinite v)))
      (Symmetric.const _)).map (tHom X.d)
  · filter_upwards [eventually_all.mpr t.arch, X.f.mul_k, hfin] with k ha hk hf v a c
    cases v with
    | finite v =>
      exact (hf v l i a c).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (raw_fin _ _ _ _ hb k v) (by positivity)))
    | infinite v =>
      exact (amt_fits _ _ hk (fun σ => ha σ l i a c) v).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (raw_arch ..) (by positivity)))
  · rw [(X.d.good K).twistLaw.deg, deg_charge]
    exact amt_total _

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Register

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open Register

public theorem registrar : Registrar where
  transfer {_} _ _ _ _ {_} _ {X S _} _ h :=
    all_transfer {
      draw i a := fun t => Receipt.draw S a h i (receipt_exists (X := X) t).some
    }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
