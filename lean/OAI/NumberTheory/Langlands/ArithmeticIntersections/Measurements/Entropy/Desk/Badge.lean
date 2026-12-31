module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Stack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Market.MarketBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Samples.Pack

/-!
# Cap certificate

The control motion is to compare at the little positive displacements δ.
We budget for this with a drop certificate on the *negative* ray. This
allows a particularly simple invariant without tracking subgradients
of the entropy-generating pads. Scores belonging to surrounding
comparisons (N:stat) can be subdifferentiated independently of the
control.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Filter
open scoped Topology

set_option autoImplicit false


open PF

variable [VerticalSystem] {V : Venue} {L X : Type} [Finite L] [Finite X]

lemma compare_bound {E : Finset Nat.Primes} (hE : E.Nonempty)
    {x : ℝ → V.B.Pack L} {y : V.B.Pack L} {fee r d : ℝ}
    (hc : V.M.Compare E x y fee)
    (hz : V.B.price (x 0) = r)
    (hx : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ((r + δ * d : ℝ) : EReal) ≤ V.B.price (x δ))
    {f : Nat.Primes → ℝ} (hy : ∀ p ∈ E, V.B.av p y ≤ f p) :
    E.card * r + d ≤ (∑ p ∈ E, f p) + fee := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨δ,hl,hu,hδ⟩ := (hx.and ((hc.bound hE he).and self_mem_nhdsWithin)).exists
  change 0 < δ at hδ
  have hfy : ∑ p ∈ E, V.B.av p y ≤ ((∑ p ∈ E, f p : ℝ) : EReal) := by
    let g : ℝ →+ EReal := ⟨⟨(↑),rfl⟩,fun _ _ => rfl⟩
    exact (Finset.sum_le_sum hy).trans_eq (map_sum g f E).symm
  rw [hz] at hu
  have k := (hl.trans hu).trans (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hfy le_rfl) le_rfl)
      (EReal.coe_nonneg.mpr hδ.le)) le_rfl)
  simp only [← EReal.coe_add, ← EReal.coe_mul, EReal.coe_le_coe_iff] at k
  apply le_of_mul_le_mul_left _ hδ
  linarith

/-- Extrapolate a comparison direction against a negative control. -/
lemma against {x y z : V.B.Pack L} {δ e d r t : ℝ} (hδ : 0 < δ)
    (ht : t ∈ Set.Icc 0 1) (eq : t = 1/(1+δ))
    (h : V.B.Blend (.pair t ht) z (fun i => if i then x else y))
    (hy : V.B.price y ≤ ((r-e : ℝ) : EReal))
    (hz : ((r + t*δ*d : ℝ) : EReal) ≤ V.B.price z) :
    ((r + δ*(e+d) : ℝ) : EReal) ≤ V.B.price x := by
  by_contra! bad
  obtain ⟨b,lo,hi⟩ := EReal.exists_between_coe_real bad
  have hp : 0 < t := eq.symm ▸ by positivity
  have k := hz.trans h.price
  rw [Weight.pair_ebary] at k
  have k' := k.trans (add_le_add
    (mul_le_mul_of_nonneg_left hy (EReal.coe_nonneg.mpr (sub_nonneg.mpr ht.2)))
    (mul_le_mul_of_nonneg_left lo.le (EReal.coe_nonneg.mpr hp.le)))
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at k'
  have et : t * δ = 1 - t := by rw [eq]; field_simp; ring
  apply (EReal.coe_lt_coe_iff.mp hi).not_ge
  apply le_of_mul_le_mul_left _ hp
  linear_combination k' + e * et

def bill (E : Finset Nat.Primes) (a : Pad V L) : ℝ := ∑ p ∈ E, a.loss p

lemma bill_bound {E : Finset Nat.Primes} (hE : E.Nonempty)
    {A : Stack V L} (ha : Sound A) {σ fee}
    (hc : V.M.Compare E (fun t => (A σ t).pack) (A σ 0).pack fee) :
    bill E (A σ 0) + ((A σ 0).rate - (A σ (-1)).rate) ≤ fee := by
  let e := (A σ 0).rate - (A σ (-1)).rate
  have h := compare_bound (d := e+0) hE hc (ha.base σ).price_eq
    (f := (A σ 0).avg) ?_ (fun p _ => ((ha.base σ).av_eq p).le)
  · rw [bill]; simp_rw [Pad.loss, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    unfold e at h
    linarith
  · filter_upwards [self_mem_nhdsWithin] with δ hδ
    change 0 < δ at hδ
    let t := 1/(1+δ)
    have ht : t ∈ Set.Icc 0 1 :=
      ⟨by unfold t; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    have aa := ha.arc σ t (-1) δ
    rw [show (1-t)*(-1)+t*δ=0 by unfold t; field_simp; ring] at aa
    apply against hδ ht rfl (aa.diagonal ht)
    · simpa [e] using (ha.nice σ (-1) (by norm_num)).price_eq.le
    · simpa using (ha.base σ).price_eq.ge

/-- Control fee r, cap H, asking budget c.
Intuitively, cap minus total losses over all places ≤ c. -/
structure Badge (A : Stack V L) (r H c : ℝ) : Prop extends Sound A where
  drop (D : ℝ) (hD : 0 < D) :
    Reaches through (fun σ => (A σ 0).rate - (A σ (-D)).rate) (D*r)
  comparison : ∀ᶠ E in atTop, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ σ in through, V.M.Compare E (fun t => (A σ t).pack) (A σ 0).pack (H+r+ε)
  paid : ∀ᶠ E in atTop, Reaches through (fun σ => bill E (A σ 0)) (H - c)

def Budget (A : Stack V L) (c : ℝ) : Prop := ∃ r H, Badge A r H c

namespace Badge
variable {A : Stack V L} {r H c : ℝ}

lemma cost (h : Badge A r H c) {c'} (k : c ≤ c') : Badge A r H c' :=
  { h with paid := h.paid.mono (fun _ he => he.lower (by linarith)) }

lemma cap (h : Badge A r H c) :
    ∀ᶠ E in atTop, Reaches through (fun σ => -(bill E (A σ 0))) (-H) := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  filter_upwards [h.comparison, eventually_ge_atTop ({p} : Finset _)] with E hc hp
  intro ε he
  filter_upwards [hc _ (half_pos he), h.drop 1 one_pos _ (half_pos he)] with σ hc hd
  have b := bill_bound ⟨p,hp (by simp)⟩ h.toSound hc
  linarith

lemma nonneg (h : Badge A r H c) : 0 ≤ c := by
  obtain ⟨E,hp,hc⟩ := (h.paid.and h.cap).exists
  have := hp.add hc
  simp only [add_neg_cancel] at this
  linarith [this.le_of_const]

lemma loss (h : Badge A r H c) (p) :
    ∀ᶠ σ in through, (A σ 0).loss p ≤ H + 1 := by
  obtain ⟨E,hc,hp⟩ := (h.cap.and (eventually_ge_atTop ({p} : Finset _))).exists
  filter_upwards [hc 1 one_pos] with σ k
  have le : (A σ 0).loss p ≤ bill E (A σ 0) :=
    Finset.single_le_sum (f := (A σ 0).loss) (fun _ _ => (h.base σ).loss_nonneg _)
      (hp (Finset.mem_singleton_self p))
  linarith

lemma lift (h : Badge A r H c) (d : Clock) : Badge (liftBy d A) r H c where
  toSound := h.toSound.lift d
  drop := by simpa [liftBy] using h.drop
  paid := by simpa [liftBy, bill] using h.paid
  comparison := h.comparison.mono fun E he ε hε =>
    (he ε hε).mono (fun σ k => k.vert (d.read σ))

lemma both (h : Badge A r H c) {B : Stack V X} {r' H' c'}
    (k : Badge B r' H' c') :
    Badge (stacksBoth A B) (r+r') (H+H') (c+c') where
  toSound := h.toSound.both k.toSound
  drop D hD := by
    rw [mul_add]
    apply ((h.drop D hD).add (k.drop D hD)).mono
    filter_upwards with σ
    rw [stacksBoth,stacksBoth, (h.base σ).rate_both (k.base σ),
      (h.nice σ (-D) (by linarith)).rate_both (k.nice σ (-D) (by linarith))]
    linarith
  paid := by
    filter_upwards [h.paid,k.paid] with E he ke
    rw [add_sub_add_comm]
    apply (he.add ke).mono
    filter_upwards with σ
    simp [bill,stacksBoth,(h.base σ).loss_both (k.base σ),Finset.sum_add_distrib]
  comparison := by
    filter_upwards [h.comparison,k.comparison] with E he ke
    intro ε hε
    filter_upwards [he _ (half_pos hε), ke _ (half_pos hε)] with σ hσ kσ
    exact ((hσ.pull Prod.fst).mul (kσ.pull Prod.snd)).cost (by linarith)

end Badge

namespace Budget

lemma unit : Budget (⊥ : Stack V Unit) 0 := by
  refine ⟨0,0,sound_unit,?_,?_,?_⟩
  · intro _ _
    simp only [Pi.bot_apply, sub_self, mul_zero]
    exact Reaches.const
  · exact Eventually.of_forall (fun E ε he => Eventually.of_forall fun _ =>
      (V.M.compare_one E).cost (by linarith))
  · apply Eventually.of_forall; intro E
    simp only [Pi.bot_apply, bill, Pad.loss_unit, Finset.sum_const_zero, sub_self]
    exact Reaches.const

variable {A : Stack V L} {c : ℝ} (h : Budget A c)
include h

lemma nonneg : 0 ≤ c := by obtain ⟨_,_,k⟩ := h; exact k.nonneg

lemma cost {c'} (k : c ≤ c') : Budget A c' := by
  obtain ⟨_,_,hc⟩ := h; exact ⟨_,_,hc.cost k⟩

lemma sound : Sound A := by obtain ⟨_,_,k⟩ := h; exact k.toSound

lemma loss (p) : ∃ b, ∀ᶠ σ in through, (A σ 0).loss p ≤ b := by
  obtain ⟨_,_,k⟩ := h; exact ⟨_, k.loss p⟩

lemma lift (d : Clock) : Budget (liftBy d A) c := by
  obtain ⟨_,_,k⟩ := h; exact ⟨_,_,k.lift d⟩

lemma both {B : Stack V X} {c'} (k : Budget B c') :
    Budget (stacksBoth A B) (c+c') := by
  obtain ⟨_,_,a⟩ := h; obtain ⟨_,_,b⟩ := k
  exact ⟨_,_,a.both b⟩

end Budget


end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
