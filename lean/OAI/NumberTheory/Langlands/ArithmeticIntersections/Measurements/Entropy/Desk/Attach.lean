module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Badge
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Lever
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MarketPrices

/-!
# Attachment on a fresh scale

Operations after initialization will extend the pad at the user's
station (usually attached to an actor). For budgeting, this is
nothing but attaching a shape:

* neutral at the current station;
* uniformly bounded cost (at fixed distance, even on
  negative excursions of existing control);
* depending on the old scales only, so the distance
  parameter can be set on a fresh scale;
* with a fixed comparison fee (no additional response).

Under these conditions the fresh attachment gets a new budget,
adding the comparison fee. The drop bound persists (leverage
arbitrarily large excursions). At each prime the deficit cannot
decrease, by the cold stripping lemma and convexity. We can
take a tighter budget by claiming a rebate from extra deficit
estimates.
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

variable [VerticalSystem] {V : Venue} {L : Type} [Finite L]

abbrev Piece (V : Venue) (L : Type) [Finite L] := Scale × ℝ → Pad V L

/-- The base after attaching a piece (at displacement t). -/
def fitted (A : Stack V L) (P : Piece V L) (σ : Scale) (t : ℝ) : Pad V L :=
  A σ 0 ⊔ P (σ,t)

/-- Attach at the indicated scale. -/
def attach (A : Stack V L) (P : Piece V L) (n : ℕ) : Stack V L :=
  fun σ d => A σ d ⊔ P (σ,σ n)

structure Fits (A : Stack V L) (P : Piece V L) (n : ℕ) : Prop where
  shape : Shape P
  old : Scale.Uses n A
  uses : Scale.Uses n (fun σ t => P (σ,t))
  zero (σ) : fitted A P σ 0 = A σ 0

structure Affordable (A : Stack V L) (P : Piece V L) (n : ℕ) (fee : ℝ) : Prop
    extends Fits A P n where
  bound (x : ℝ) (hx : 0 ≤ x) : ∃ C, ∀ d ≤ 0, ∀ᶠ σ in through,
    (A σ d ⊔ P (σ,x)).rate ≤ (A σ d).rate + C
  compare : ∀ᶠ E in atTop, ∀ᶠ σ in through,
    V.M.Compare E (fun _ => (P (σ,σ n)).pack) (P (σ,σ n)).pack fee

variable {A : Stack V L} {P : Piece V L} {n : ℕ}

namespace Fits
variable (h : Fits A P n)
include h

lemma stable : Stable (fun σ _ => P (σ,σ n)) := by
  have k : Sparse (fun σ t => P (σ,t)) :=
    (eventually_ge_atTop n).mono fun _ hm => h.uses.mono hm
  exact (h.shape.pre (fun σ => (σ,σ n)) (by intros; rfl) (by intros; rfl)).stable
    (k.map₂ (Sparse.coord n) (fun x t => x t))

lemma sound (a : Sound A) : Sound (attach A P n) :=
  a.sup h.stable

lemma nice (a : Sound A) (σ t) : (fitted A P σ t).Nice :=
  (a.base σ).sup (h.shape.ok _)

lemma fitted_uses : Scale.Uses n (fitted A P) := by
  intro σ δ e; funext t
  rw [fitted, fitted, h.old e, show P (σ,t) = P (δ,t) from congrFun (h.uses e) t]

lemma fitted_shape (a : Sound A) : Shape (fun x : Scale × ℝ => fitted A P x.1 x.2) :=
  (a.shape.pre Prod.fst (by intros; rfl) (by intros; rfl)).sup h.shape

lemma exists_slope (a : Sound A) :
    ∃ e : ℝ, ∀ t, 0 ≤ t →
      Tendsto (fun σ => (fitted A P σ t).rate - (A σ 0).rate) through (𝓝 (t*e)) := by
  simpa only [h.zero] using (h.fitted_shape a).exists_slope (fun _ => h.nice a ..)
    ((eventually_ge_atTop n).mono fun _ hm => h.fitted_uses.mono hm)

lemma arc (σ t x y) :
    Pad.Arc t (fitted A P σ ((1-t)*x + t*y)) (fitted A P σ x) (fitted A P σ y) := by
  have k := h.shape.arc t (σ,x) (σ,y)
  have eq : (1-t) • σ + t • σ = σ := by rw [← add_smul, sub_add_cancel, one_smul]
  rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, eq] at k
  exact (Pad.arc_const _ _).sup k

lemma deficit {c : ℝ} (a : Budget A c) (p) {x y} (hx : 0 ≤ x) (hy : x ≤ y) :
    Reaches through
      (fun σ => (fitted A P σ y).loss p - (fitted A P σ x).loss p) 0 := by
  obtain ⟨e,he⟩ := h.exists_slope a.sound
  obtain ⟨C,hC⟩ := a.loss p
  apply deficit_advance through (fun σ t => (fitted A P σ t).rate)
    (fun σ t => (fitted A P σ t).avg p) e C (by simpa [h.zero])
    (fun _ _ => Eventually.of_forall fun _ => (h.nice a.sound ..).avg_le p)
    (fun _ _ _ ht => Eventually.of_forall fun σ =>
      (h.arc σ _ _ _).avg_bound ht (h.nice a.sound ..) (h.nice a.sound ..)
        (h.nice a.sound ..) p) hx hy
  filter_upwards [hC] with σ hs
  rw [h.zero]
  apply le_trans _ hs
  apply sub_le_sub_left
  rw [← EReal.coe_le_coe_iff, ← (a.sound.base σ).av_eq, ← (h.nice a.sound ..).av_eq]
  exact V.B.av_mono _ (Pad.pack_mono le_sup_left p)

lemma loss_gain {c : ℝ} (a : Budget A c) (p) {x} (hx : 0 ≤ x) :
    Reaches through
      (fun σ => (attach A P n σ 0).loss p - (fitted A P σ x).loss p) 0 :=
  Reaches.fresh (F := fun σ y => (fitted A P σ y).loss p - (fitted A P σ x).loss p)
    n (fun σ δ hd => by dsimp; rw [h.fitted_uses hd])
    ((eventually_ge_atTop x).mono fun _ hy => h.deficit a p hx hy)

lemma loss_mono {c : ℝ} (a : Budget A c) (p) :
    Reaches through (fun σ => (attach A P n σ 0).loss p - (A σ 0).loss p) 0 := by
  simpa only [h.zero] using h.loss_gain a p (le_refl 0)

end Fits

namespace Affordable

variable {fee r H c : ℝ} (k : Affordable A P n fee)
include k

lemma drop (h : Badge A r H c) (D : ℝ) (hD : 0 < D) :
    Reaches through
      (fun σ => (attach A P n σ 0).rate - (attach A P n σ (-D)).rate) (D*r) := by
  apply Reaches.fresh (F := fun σ x =>
    (A σ 0 ⊔ P (σ,x)).rate - (A σ (-D) ⊔ P (σ,x)).rate) n
  · intro σ δ he; funext x
    dsimp
    rw [k.old he, show P (σ,x) = P (δ,x) from congrFun (k.uses he) x]
  filter_upwards [eventually_ge_atTop 0] with x hx
  obtain ⟨C,hC⟩ := k.bound x hx
  have hn (σ) (d) (hd : d ≤ 0) : (A σ d ⊔ P (σ,x)).Nice :=
    (h.nice _ _ hd).sup (k.shape.ok _)
  have low (b : ℝ) (hb : 0 < b) :
      Reaches through
        (fun σ => (A σ 0 ⊔ P (σ,x)).rate - (A σ (-b) ⊔ P (σ,x)).rate) (b*r-C) := by
    intro ε he
    filter_upwards [h.drop b hb ε he, hC (-b) (by linarith)] with σ hs hc
    linarith [(h.base σ).rate_mono (hn σ _ le_rfl) le_sup_left]
  let f (σ) (t : ℝ) := (A σ (-(t*D)) ⊔ P (σ,x)).rate
  have u := credit_at_one through f (D*r) C
    (fun b hb => by simpa [f,mul_assoc] using low _ (mul_pos hb hD))
    (fun t b ht hb => Eventually.of_forall fun σ => by
      have ha := (h.arc σ t 0 (-(b*D))).sup (Pad.arc_const t (P (σ,x)))
      rw [show (1-t)*0+t*(-(b*D))=-(t*b*D) by ring] at ha
      dsimp only [f]
      rw [zero_mul,neg_zero]
      have ht' := ht.1
      exact ha.rate_bound ht (hn _ _ (neg_nonpos.mpr (by positivity))) (hn _ _ le_rfl)
        (hn _ _ (neg_nonpos.mpr (by positivity))))
  simpa [f] using u

lemma badge_gain (a : Badge A r H c) (F : Finset Nat.Primes) (g : Nat.Primes → ℝ)
    (hg : ∀ p ∈ F, Reaches through
      (fun σ => (attach A P n σ 0).loss p - (A σ 0).loss p) (g p)) :
    Badge (attach A P n) r (H+fee) (c + fee - ∑ p ∈ F, g p) := by
  classical
  refine ⟨k.toFits.sound a.toSound, k.drop a, ?_, ?_⟩
  · filter_upwards [a.comparison,k.compare] with E ha hk
    intro ε he
    filter_upwards [ha _ he,hk] with σ a' k'
    exact (a'.mul k').cost (by linarith)
  · filter_upwards [a.paid, eventually_ge_atTop F] with E ha hf
    have net := Reaches.sum (l := through)
      (F := fun p σ => (attach A P n σ 0).loss p - (A σ 0).loss p)
      (c := fun p => if p ∈ F then g p else 0) E (fun p _ => by
        split
        · apply hg; assumption
        · exact k.toFits.loss_mono ⟨_,_,a⟩ p)
    have eq : {p ∈ E | p ∈ F} = F := by
      ext p; exact Finset.mem_filter.trans (and_iff_right_of_imp (@hf p))
    rw [← Finset.sum_filter, eq] at net
    rw [show H+fee-(c+fee-∑ p ∈ F, g p) = H-c+∑ p ∈ F, g p by ring]
    simpa [Finset.sum_sub_distrib,bill] using ha.add net

lemma badge (a : Badge A r H c) : Badge (attach A P n) r (H+fee) (c+fee) := by
  simpa using k.badge_gain a ∅ 0 (by simp)

lemma budget_gain (h : Budget A c) (F : Finset Nat.Primes) (g : Nat.Primes → ℝ)
    (hg : ∀ p ∈ F, Reaches through
      (fun σ => (attach A P n σ 0).loss p - (A σ 0).loss p) (g p)) :
    Budget (attach A P n) (c + fee - ∑ p ∈ F, g p) := by
  obtain ⟨_,_,a⟩ := h
  exact ⟨_,_,k.badge_gain a F g hg⟩

lemma budget (h : Budget A c) : Budget (attach A P n) (c+fee) := by
  simpa using k.budget_gain h ∅ 0 (by simp)

end Affordable

end Desk

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
