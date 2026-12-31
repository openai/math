module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Losses
public import OAI.NumberTheory.Langlands.Mean.Upper
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Price arithmetic for regular packs

Upper means at primes converge to the generic price. In particular
independent products of regular packs have additive generic price.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF

open Filter
open scoped Topology

variable {N L K J : Type} [Finite L] [Finite K] [Finite J]
variable {ι : Type*} {I : ι → Type} [∀ i, Finite (I i)]

namespace Samples

variable (B : Samples N) (p : Nat.Primes)

lemma upper_eq (f) : B.upper p f = (B.mean p).upper f := rfl

lemma av_eq (x : B.Pack L) : B.av p x = (B.mean p).upper (fun i => (x p i).price) := rfl

@[simp] lemma av_shift (x : B.Pack L) (c : ℝ) :
    B.av p (B.shift x c) = B.av p x + c := by
  simp [av_eq, shift, Mean.upper_add_const]

lemma av_le_av {x : B.Pack L} {y : B.Pack K}
    (h : ∀ i, (x p i).price ≤ (y p i).price) : B.av p x ≤ B.av p y :=
  (B.mean p).upper_mono h

lemma av_mono {x y : B.Pack L} (h : x p ≤ y p) : B.av p x ≤ B.av p y :=
  B.av_le_av p fun i => Probe.price_mono (h i)

lemma av_add {x : B.Pack L} {y : B.Pack K} {z : B.Pack J}
    (hx : B.av p x ≠ ⊤) (hy : B.av p y ≠ ⊤)
    (h : ∀ i, (z p i).price = (x p i).price + (y p i).price) :
    B.av p z = B.av p x + B.av p y := by
  simp only [av_eq, h]
  exact (B.mean p).upper_add hx hy

lemma av_sum {s : Finset ι} {x : ∀ j, B.Pack (I j)} {y : B.Pack L}
    (hx : ∀ j ∈ s, B.av p (x j) ≠ ⊤)
    (h : ∀ i, (y p i).price = ∑ j ∈ s, (x j p i).price) :
    B.av p y = ∑ j ∈ s, B.av p (x j) := by
  simp only [av_eq, h]
  exact (B.mean p).upper_sum _ _ hx

lemma av_prod {x : B.Pack L} {y : B.Pack K}
    (hx : B.av p x ≠ ⊤) (hy : B.av p y ≠ ⊤) :
    B.av p (B.pull Prod.fst x * B.pull Prod.snd y) = B.av p x + B.av p y :=
  B.av_add p hx hy fun _ => Probe.price_prod ..

end Samples

namespace Market

variable [VerticalSystem] [Nontrivial N] {B : Samples N} {M : Market B} [M.Law]
variable {x : B.Pack L} {y : B.Pack K}

namespace Regular

lemma tendsto_av (hx : M.Regular x) :
    Tendsto (fun p => B.av p x) cofinite (𝓝 (B.price x)) := by
  refine tendsto_order.mpr ⟨fun q hq => ?_,
    fun _ hq => Eventually.of_forall fun _ => (B.av_le_price ..).trans_lt hq⟩
  rw [eventually_iff, mem_cofinite]
  by_contra hi
  obtain ⟨c, hc⟩ := hx.losses
  refine hq.not_ge (of_many (c := c) hi fun E _ he => (hc E).trans (add_le_add ?_ le_rfl))
  rw [← EReal.nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun _ hp => le_of_not_gt (he hp)

lemma av_lt_top (hx : M.Regular x) (p) :
    B.av p x < ⊤ :=
  (B.av_le_price ..).trans_lt hx.lt_top

lemma av_prod (hx : M.Regular x) (hy : M.Regular y) (p) :
    B.av p (B.pull Prod.fst x * B.pull Prod.snd y) = B.av p x + B.av p y :=
  B.av_prod p (hx.av_lt_top p).ne (hy.av_lt_top p).ne

lemma price_add (hx : M.Regular x) (hy : M.Regular y) {z : B.Pack J}
    (h : ∀ p i, (z p i).price = (x p i).price + (y p i).price) :
    B.price z = B.price x + B.price y := by
  refine le_antisymm (B.price_le fun p i => (h p i).trans_le
    (add_le_add (B.le_price ..) (B.le_price ..))) ?_
  have ht : Tendsto (fun p => B.av p x + B.av p y) cofinite (𝓝 (B.price x + B.price y)) :=
    (EReal.continuousAt_add (.inl hx.lt_top.ne) (.inr hy.lt_top.ne)).tendsto.comp
      (hx.tendsto_av.prodMk_nhds hy.tendsto_av)
  apply le_of_tendsto' ht
  intro p
  rw [← B.av_add p (hx.av_lt_top p).ne (hy.av_lt_top p).ne (h p)]
  exact B.av_le_price ..

lemma price_prod (hx : M.Regular x) (hy : M.Regular y) :
    B.price (B.pull Prod.fst x * B.pull Prod.snd y) = B.price x + B.price y :=
  hx.price_add hy fun _ _ => Probe.price_prod ..

lemma price_sum (s : Finset ι) {u : ∀ j, B.Pack (I j)}
    (hu : ∀ j ∈ s, M.Regular (u j))
    (h : ∀ p i, (x p i).price = ∑ j ∈ s, (u j p i).price) :
    B.price x = ∑ j ∈ s, B.price (u j) := by
  classical
  have ht : Tendsto (fun p => ∑ j ∈ s, B.av p (u j)) cofinite (𝓝 (∑ j ∈ s, B.price (u j))) ∧
      (∑ j ∈ s, B.price (u j)) ≠ ⊤ := by
    clear h
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.mem_insert, forall_eq_or_imp] at hu
      obtain ⟨ht, hn⟩ := ih hu.2
      simp only [Finset.sum_insert hj]
      exact ⟨(EReal.continuousAt_add (.inl hu.1.lt_top.ne) (.inr hn)).tendsto.comp
        (hu.1.tendsto_av.prodMk_nhds ht), EReal.add_ne_top hu.1.lt_top.ne hn⟩
  refine le_antisymm (B.price_le fun p i =>
    (h p i).trans_le (Finset.sum_le_sum fun _ _ => B.le_price ..)) ?_
  apply le_of_tendsto' ht.1
  intro p
  rw [← B.av_sum p (fun j hj => ((hu j hj).av_lt_top p).ne) (h p)]
  exact B.av_le_price ..

lemma price_le (hx : M.Regular x) {q : EReal} {F : Set Nat.Primes} (hF : F.Infinite)
    (h : ∀ p ∈ F, ∀ i, (x p i).price ≤ q) :
    B.price x ≤ q := B.price_le_of_losses hx.losses hF h

end Regular

lemma Compare.bound_const {E : Finset Nat.Primes} {z : B.Pack L} {c : ℝ}
    (h : M.Compare E (fun _ => x) z c) (he : E.Nonempty) :
    E.card * B.price x ≤ (∑ p ∈ E, B.av p z) + c := by
  rw [← EReal.coe_natCast]
  exact cancel_secant (h.regular_zero he).lt_top
    (Nat.cast_pos.mpr (Finset.card_pos.mpr he)) (fun _ => h.bound he)

end Market
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF
