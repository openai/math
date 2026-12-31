module

public import OAI.MathematicalPhysics.NewtonianGravity.One.EntropyBasic
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic
import OAI.MathematicalPhysics.NewtonianGravity.Trop.VectorRules.TropVector

public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.One

open Ul Set Cloud Module
open scoped Gauge FastEntropy FastNormed

section Pricing

variable [World]

variable {E F G : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- Pricing an observable with a pointwise volume cost. On any cloud
in the range space × a residual space, with first coordinates in the
observable range, there's a vertical fiber so large that its mass times
the prescribed cost on the base (at *any* state with the witnessing
observation) covers the whole mass. As with `Cost`, only absolute
values matter. -/
structure Code {α : Type*} (g : Gauge (Ul ℝ)) (s : Set α) (f : α → Ul E) (ρ : α → Ul ℝ) : Prop where
  run : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    (C : Cloud (E × Z)), (∀ p ∈ C.set, p.fst ∈ f '' s) →
    ∃ a ∈ s, ∃ D : Cloud Z, (∀ z ∈ D.set, pair (f a) z ∈ C.set) ∧
      ∀ x ∈ s, f x = f a → C.mass ≼⟦g⟧ ρ x * D.mass

variable {α β : Type*} {g : Gauge (Ul ℝ)} {s t : Set α}
  {f : α → Ul E} {k : α → Ul F} {ρ σ : α → Ul ℝ} {r : Ul ℝ}

namespace Code

theorem pull {u : Set β} {j : β → Ul E} {τ : β → Ul ℝ}
    (h : Code g s f ρ)
    (h' : ∀ x ∈ u, ∃ y ∈ s, f y = j x ∧ ρ y ≼⟦g⟧ τ x) :
    Code g u j τ := by
  constructor
  intro _ _ _ _ C hc
  have hs : j '' u ⊆ f '' s := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, e, _⟩ := h' x hx
    exact ⟨y, hy, e⟩
  obtain ⟨a, _, D, hd, hm⟩ := h.run C (fun p hp => hs (hc p hp))
  obtain ⟨z, hz⟩ := D.nonempty
  have : f a ∈ j '' u := fst_pair (f a) z ▸ hc _ (hd z hz)
  obtain ⟨b, hb, e⟩ := this
  refine ⟨b, hb, D, e.symm ▸ hd, fun x hx he => ?_⟩
  obtain ⟨y, hy, e', hτ⟩ := h' x hx
  exact (hm y hy (e'.trans (he.trans e))).trans (hτ.mul (by rfl))

theorem subset (h : Code g s f ρ) (h' : t ⊆ s) : Code g t f ρ :=
  h.pull fun x hx => ⟨x, h' hx, rfl, by rfl⟩

theorem mono (h : Code g s f ρ) (h' : ∀ x ∈ s, ρ x ≼⟦g⟧ σ x) :
    Code g s f σ :=
  h.pull fun x hx => ⟨x, hx, rfl, h' x hx⟩

theorem congr (h : Code g s f ρ) {f' : α → Ul E}
    (h' : ∀ x ∈ s, f x = f' x) : Code g s f' ρ :=
  h.pull fun x hx => ⟨x, hx, h' x hx, by rfl⟩

theorem of_nonempty (h : s.Nonempty → Code g s f ρ) : Code g s f ρ := by
  constructor
  intro _ _ _ _ C hc
  obtain ⟨p, hp⟩ := C.nonempty
  obtain ⟨x, hx, _⟩ := hc p hp
  exact (h ⟨x, hx⟩).run C hc

theorem empty : Code g ∅ f ρ :=
  of_nonempty fun ⟨_, h⟩ => h.elim

theorem of_cost_at (h : ∀ x ∈ s, Cost g (f '' s) (ρ x)) :
    Code g s f ρ := by
  constructor
  intro _ _ _ _ C hc
  obtain ⟨P, hp, x, hx, D, hd, hm⟩ := C.slice
  have hs : P.set ⊆ f '' s := by
    intro x hx
    obtain ⟨y, hy⟩ := hp x hx
    exact fst_pair x y ▸ hc _ hy
  obtain ⟨a, ha, rfl⟩ := hs hx
  exact ⟨a, ha, D, hd, fun x hx _ => by trop [hm, h x hx P hs]⟩

theorem of_cost (h : Cost g (f '' s) r) : Code g s f (fun _ => r) :=
  of_cost_at fun _ _ => h

/-- Use when there are no residual spaces left to peel. -/
theorem witness (h : Code g s f ρ) (C : Cloud E) (hc : C.set ⊆ f '' s) :
    ∃ a ∈ s, f a ∈ C.set ∧ ∀ x ∈ s, f x = f a → C.mass ≼⟦g⟧ ρ x := by
  -- insert a zero-dimensional residual coordinate
  have push := Change.linear (g := g) (s := C.set)
    (LinearEquiv.prodUnique (M := E) (M₂ := Empty → ℝ) (R := ℝ)).symm
  obtain ⟨P, hp, hm⟩ := push.push C subset_rfl
  have hs (x) (hx : x ∈ P.set) : x.fst ∈ C.set := by
    obtain ⟨_, hy, rfl⟩ := hp hx
    -- the first coordinate is unchanged
    exact Set.mem_of_eq_of_mem (by transfer; rfl) hy
  obtain ⟨a, ha, D, hd, hm'⟩ := h.run P fun x hx => hc (hs x hx)
  obtain ⟨z, hz⟩ := D.nonempty
  have h1 : D.mass ≼⟦g⟧ 1 := Cost.dim_zero finrank_zero_of_subsingleton D subset_rfl
  exact ⟨a, ha, fst_pair (f a) z ▸ hs _ (hd z hz), fun x hx e => by trop [hm, hm' x hx e, h1]⟩

theorem cost (h : Code g s f (fun _ => r)) : Cost g (f '' s) r := by
  intro C hc
  obtain ⟨a, ha, _, hm⟩ := h.witness C hc
  exact hm a ha rfl

theorem const_iff : Code g s f (fun _ => r) ↔ Cost g (f '' s) r := ⟨cost, of_cost⟩

/-- Pay rate ρ for f; for each possible value of f, it suffices to
price k on the fiber with target rate divided by ρ. Cases in which ρ
vanishes (even somewhere on the fiber) can be discarded. -/
theorem peel_strong (h : Code g s f ρ)
    (h' : ∀ a ∈ s, (∀ x ∈ s, f x = f a → ρ x ≠ 0) →
      Code g {x ∈ s | f x = f a} k (fun x => σ x / ρ x)) :
    Code g s (fun x => pair (f x) (k x)) σ := by
  constructor
  intro Z _ _ _ C hc
  obtain ⟨P, hp, hm₀⟩ := (Change.assoc (g := g)).push C subset_rfl
  have unassoc (x y z) (h : pair x (pair y z) ∈ P.set) :
      pair (pair x y) z ∈ C.set := by
    obtain ⟨p, h, e⟩ := hp h
    obtain ⟨rfl, rfl, rfl⟩ : p.fst.fst = x ∧ p.fst.snd = y ∧ p.snd = z := by
      simpa only [pair_inj] using e
    rwa [pair_fst_snd, pair_fst_snd]
  have represented (x y z) (h : pair x (pair y z) ∈ P.set) :
      ∃ a ∈ s, f a = x ∧ k a = y := by
    obtain ⟨a, ha, e⟩ := hc _ (unassoc _ _ _ h)
    exact ⟨a, ha, pair_inj.mp (e.trans (fst_pair ..))⟩
  have hf (p) (h : p ∈ P.set) : p.fst ∈ f '' s := by
    obtain ⟨a, ha, e, _⟩ := represented p.fst p.snd.fst p.snd.snd
      (by simpa only [pair_fst_snd] using h)
    exact ⟨a, ha, e⟩
  obtain ⟨a, ha, Q, hq, hm₁⟩ := h.run P hf
  have hk (q) (h : q ∈ Q.set) : q.fst ∈ k '' {x ∈ s | f x = f a} := by
    obtain ⟨x, hx, e, e'⟩ := represented (f a) q.fst q.snd (by rw [pair_fst_snd]; exact hq q h)
    exact ⟨x, ⟨hx, e⟩, e'⟩
  have hn (x) (hx : x ∈ s) (e : f x = f a) : ρ x ≠ 0 := by trop [hm₁ x hx e, P.pos]
  obtain ⟨b, ⟨hb, e⟩, D, hd, hm₂⟩ := (h' a ha hn).run Q hk
  refine ⟨b, hb, D, fun z hz => unassoc _ _ _ ?_, ?_⟩
  · rw [e]
    exact hq _ (hd z hz)
  · intro x hx he
    obtain ⟨ef, ek⟩ := pair_inj.mp he
    trop [hm₀, hm₁ x hx (ef.trans e), hm₂ x ⟨hx, ef.trans e⟩ ek]

theorem peel (h : Code g s f ρ)
    (h' : ∀ a ∈ s, ρ a ≠ 0 →
      Code g {x ∈ s | f x = f a} k (fun x => σ x / ρ x)) :
    Code g s (fun x => pair (f x) (k x)) σ :=
  h.peel_strong fun a ha hn => h' a ha (hn a ha rfl)

/-- Like `peel`, but writes the hypothesis with an abstract subset,
rather than the explicit fiber set. -/
theorem slice (h : Code g s f ρ)
    (h' : ∀ t ⊆ s, ∀ a ∈ t, (∀ x ∈ t, f x = f a) → (∀ x ∈ t, ρ x ≠ 0) →
      Code g t k (fun x => σ x / ρ x)) :
    Code g s (fun x => pair (f x) (k x)) σ :=
  h.peel_strong fun a ha hn => h' _ (fun _ hx => hx.1) a ⟨ha, rfl⟩ (fun _ hx => hx.2)
    (fun x hx => hn x hx.1 hx.2)

theorem prod (h : Code g s f ρ)
    (h' : ∀ a ∈ s, Code g {x ∈ s | f x = f a} k σ) :
    Code g s (fun x => pair (f x) (k x)) (fun x => ρ x * σ x) :=
  h.peel_strong fun a ha hn => (h' a ha).mono fun x hx => by trop [hn x hx.1 hx.2]

theorem prod_of (h : Code g s f ρ) (h' : Code g s k σ) :
    Code g s (fun x => pair (f x) (k x)) (fun x => ρ x * σ x) :=
  h.prod fun _ _ => h'.subset (fun _ hx => hx.1)

/-- Push a Code goal through a change of coordinates. -/
theorem change {m : Ul E → Ul F} (h : Change g (f '' s) m)
    (h' : Code g s (fun x => m (f x)) ρ) :
    Code g s f ρ := by
  constructor
  intro _ _ _ _ C hc
  obtain ⟨P, hp, hm⟩ := (h.subset (image_subset_iff.mpr hc)).on_fst.push C subset_rfl
  have hs (p) (hpp : p ∈ P.set) : p.fst ∈ (fun x => m (f x)) '' s := by
    obtain ⟨q, hq, rfl⟩ := hp hpp
    obtain ⟨x, hx, e⟩ := hc q hq
    exact ⟨x, hx, (congrArg m e).trans (fst_pair ..).symm⟩
  obtain ⟨a, ha, D, hd, hm'⟩ := h'.run P hs
  refine ⟨a, ha, D, fun z hz => ?_, fun x hx e => hm.trans (hm' x hx (congrArg m e))⟩
  obtain ⟨q, hq, e⟩ := hp (hd z hz)
  obtain ⟨ee, rfl⟩ := pair_inj.mp e
  rwa [← h.inj (hc q hq) ⟨a, ha, rfl⟩ ee, pair_fst_snd]

theorem via {m : Ul E → Ul F} (h' : Code g s k ρ)
    (h : Change g (f '' s) m) (he : ∀ x ∈ s, k x = m (f x)) :
    Code g s f ρ :=
  change h (h'.congr he)

theorem swap (h : Code g s (fun x => pair (f x) (k x)) ρ) :
    Code g s (fun x => pair (k x) (f x)) ρ :=
  h.via Change.swap (fun _ _ => by rw [fst_pair, snd_pair])

theorem assoc {l : α → Ul G}
    (h : Code g s (fun x => pair (pair (f x) (k x)) (l x)) ρ) :
    Code g s (fun x => pair (f x) (pair (k x) (l x))) ρ :=
  h.via Change.unassoc (fun _ _ => by simp only [fst_pair, snd_pair])

theorem unassoc {l : α → Ul G}
    (h : Code g s (fun x => pair (f x) (pair (k x) (l x))) ρ) :
    Code g s (fun x => pair (pair (f x) (k x)) (l x)) ρ :=
  h.via Change.assoc (fun _ _ => by simp only [fst_pair, snd_pair])

/-! ### Basic bounds -/

theorem ball (z : Ul E) (h : ∀ x ∈ s, un (f x - z) ≼⟦g⟧ r) :
    Code g s f (fun _ => r ^ finrank ℝ E) :=
  of_cost (Cost.ball z (forall_mem_image.mpr h))

theorem norm (h : ∀ x ∈ s, un (f x) ≼⟦g⟧ r) :
    Code g s f (fun _ => r ^ finrank ℝ E) :=
  of_cost (Cost.norm (forall_mem_image.mpr h))

theorem diam (h : ∀ x ∈ s, ∀ y ∈ s, un (f x - f y) ≼⟦g⟧ r) :
    Code g s f (fun _ => r ^ finrank ℝ E) :=
  of_cost (Cost.diam (by simpa only [forall_mem_image] using h))

theorem diam_at (h : ∀ x ∈ s, ∀ y ∈ s, un (f y - f x) ≼⟦g⟧ ρ x) :
    Code g s f (fun x => ρ x ^ finrank ℝ E) :=
  of_cost_at fun x hx => Cost.ball (f x) (forall_mem_image.mpr (h x hx))

theorem unit (h : ∀ x ∈ s, un (f x) ≼⟦g⟧ 1) :
    Code g s f (fun _ => 1) := by simpa only [one_pow] using norm h

theorem dim_zero (hd : finrank ℝ E = 0) : Code g s f (fun _ => 1) :=
  of_cost (Cost.dim_zero hd)

theorem real {u : α → Ul ℝ} (h : ∀ x ∈ s, u x ≼⟦g⟧ r) :
    Code g s u (fun _ => r) := by
  have h' := norm (r := r) (f := u) (g := g) (s := s)
  rw [finrank_self, pow_one] at h'
  exact h' fun x hx => by trop [h x hx]

theorem real_diam_at {u : α → Ul ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, u y - u x ≼⟦g⟧ ρ x) :
    Code g s u ρ := by
  simpa only [finrank_self, pow_one] using diam_at (g := g) (s := s) (ρ := ρ)
    (f := u) (fun x hx y hy => by trop [h x hx y hy])

theorem real_diam {u : α → Ul ℝ} (h : ∀ x ∈ s, ∀ y ∈ s, u x - u y ≼⟦g⟧ r) :
    Code g s u (fun _ => r) :=
  real_diam_at fun x hx y hy => h y hy x hx

end Code

/-! ### Cost via identity observable -/

variable {u : Set (Ul E)} {η : Ul E → Ul ℝ}

theorem Code.cost_id (h : Code g u id (fun _ => r)) : Cost g u r := by
  simpa only [image_id] using h.cost

theorem Cost.code (h : Cost g u r) : Code g u id (fun _ => r) :=
  Code.of_cost (by rwa [image_id])

theorem Cost.peel {s : Set (Ul (E × F))}
    (h : Code g (fst '' s) id η)
    (h' : ∀ x ∈ fst '' s, η x ≠ 0 → Cost g {y | pair x y ∈ s} (r / η x)) :
    Cost g s r := by
  intro C hc
  obtain ⟨x, hx, D, hd, hm⟩ := h.run C (by rw [image_id]; exact fun p hp => ⟨_, hc hp, rfl⟩)
  have hm := hm x hx rfl
  have hn : η x ≠ 0 := by trop [hm, C.pos]
  trop [hm, h' x hx hn D (fun y hy => hc (hd y hy))]

end Pricing

/-!
## Splitting clouds

Pigeonholing for volume estimates. Ignoring standard factors:

* `Cloud.finite_split`: given a finite internally Borel cover, restrict
  to one piece with no loss.
* `Cloud.dyadic`: split according to the magnitude of an internally
  Borel observable. With range ratio W ≻ 1 we can restrict to points
  of one magnitude with a loss log W.
* `Cloud.geometric`: with no range-ratio restriction, we can restrict
  to one magnitude r retaining at least a fraction r/R of the cloud's
  mass, where R is an upper bound.
* `Code.radial`, `Code.log_radial`: volume rates for a vector in
  a ball (the log rate is useful for borderline integrals).
-/

open MeasureTheory
open scoped ENNReal

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

namespace Cloud

section Standard

variable {ι : Type} [Countable ι]

/-- Given a countable measurable cover and summable nonnegative weights,
we can restrict to one piece while retaining at least the corresponding
fraction (weight divided by (sum plus one)) of the mass. -/
private theorem weighted {c : Set E} (hc : IsCompact c) (hp : 0 < volR c)
    {s : ι → Set E} (hs : ∀ i, SetB (s i))
    (hcover : ∀ x ∈ c, ∃ i, x ∈ s i)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {a : ℝ} (ha : HasSum w a) :
    ∃ i d, IsCompact d ∧ 0 < volR d ∧ (∀ x ∈ d, x ∈ c ∧ x ∈ s i) ∧
      volR c * w i ≤ volR d * (a + 1) := by
  borelize E
  have na : 0 ≤ a := ha.tsum_eq ▸ tsum_nonneg hw
  have pa := add_pos_of_nonneg_of_pos na zero_lt_one
  let k := volR c / (a + 1)
  have pk : 0 < k := div_pos hp pa
  have hs' : c ⊆ ⋃ i, c ∩ s i := by
    intro x hx
    obtain ⟨i, hi⟩ := hcover x hx
    exact mem_iUnion.mpr ⟨i, hx, hi⟩
  have : ∃ i, ENNReal.ofReal (k * w i) < Measure.addHaar (c ∩ s i) := by
    by_contra! h
    have h₁ := ((measure_mono hs').trans (measure_iUnion_le _)).trans (ENNReal.tsum_le_tsum h)
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun i => mul_nonneg pk.le (hw i)) (ha.mul_left k).summable, (ha.mul_left k).tsum_eq,
      ← vol_eq] at h₁
    refine h₁.not_gt ((ENNReal.ofReal_lt_iff_lt_toReal
      (mul_nonneg pk.le na) (vol_lt_top hc).ne).mpr ?_)
    change k * a < volR c
    have hlt := mul_lt_mul_of_pos_left (lt_add_one a) pk
    exact hlt.trans_eq (div_mul_cancel₀ _ pa.ne')
  obtain ⟨i, hi⟩ := this
  obtain ⟨d, hd, kd, pd⟩ := (hc.measurableSet.inter (setB_iff.mp (hs i))).exists_lt_isCompact hi
  have nl := mul_nonneg pk.le (hw i)
  rw [← vol_eq, ENNReal.ofReal_lt_iff_lt_toReal nl (vol_lt_top kd).ne] at pd
  refine ⟨i, d, kd, nl.trans_lt pd, fun _ hx => hd hx, (div_le_iff₀ pa).mp ?_⟩
  rw [mul_div_right_comm]
  exact pd.le

private theorem finite_std {α : Type} [Fintype α]
    {c : Set E} (hc : IsCompact c) (hp : 0 < volR c)
    {s : α → Set E} (hs : ∀ i, SetB (s i))
    (hcover : ∀ x ∈ c, ∃ i, x ∈ s i) :
    ∃ i d, IsCompact d ∧ 0 < volR d ∧ (∀ x ∈ d, x ∈ c ∧ x ∈ s i) ∧
      volR c ≤ volR d * (Fintype.card α + 1) := by
  simpa only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    weighted hc hp hs hcover (fun _ => zero_le_one) (hasSum_fintype _)

/- We actually take geometric steps of ratio e. -/
private def q : ℝ := Real.exp (-1)

private theorem q_pos : 0 < q := Real.exp_pos _
private theorem q_lt : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr zero_lt_one)

/-- A positive value belongs to one of the geometric intervals. -/
private theorem layer {x r : ℝ} (hx : 0 < x) (h : x ≤ r) :
    ∃ n : ℕ, x ∈ Icc (q * (q ^ n * r)) (q ^ n * r) := by
  have hr := hx.trans_le h
  obtain ⟨n, h₁, h₂⟩ := exists_nat_pow_near_of_lt_one (div_pos hx hr)
    ((div_le_one hr).mpr h) q_pos q_lt
  rw [pow_succ', lt_div_iff₀ hr, mul_assoc] at h₁
  exact ⟨n, h₁.le, (div_le_iff₀ hr).mp h₂⟩

private theorem geometric_std {c : Set E} (hc : IsCompact c) (hp : 0 < volR c)
    {f : E → ℝ} (hf : MapB f) {r : ℝ} (hr : ∀ x ∈ c, |f x| ≤ r) :
    ∃ d, IsCompact d ∧ 0 < volR d ∧ (∀ x ∈ d, x ∈ c) ∧
      (∀ x ∈ d, ∀ y ∈ d, q * |f x| ≤ |f y|) ∧
      ∃ w, 0 < w ∧ (∀ x ∈ d, q * |f x| ≤ w * r) ∧
        volR c * w ≤ volR d * ((1 - q)⁻¹ + 1) := by
  -- Weights q^n. Reserve n=0 for points with f=0.
  let b : ℕ → ℝ
    | 0 => 0
    | n+1 => q ^ n * r
  let s n := (fun x => |f x|) ⁻¹' Icc (q * b n) (b n)
  have hs (n) : SetB (s n) := by
    borelize E
    exact setB_iff.mpr (measurableSet_Icc.preimage (mapB_iff.mp hf).norm)
  have h (x) (hx : x ∈ c) : ∃ n, x ∈ s n := by
    rcases (abs_nonneg (f x)).eq_or_lt with hz | hz
    · use 0
      change |f x| ∈ Icc (q * 0) 0
      rw [← hz, mul_zero]; exact ⟨le_rfl, le_rfl⟩
    · obtain ⟨n, hn⟩ := layer hz (hr x hx)
      exact ⟨n+1, hn⟩
  obtain ⟨n, d, kd, pd, hd, hm⟩ := weighted hc hp hs h
    (fun n => (pow_pos q_pos n).le) (hasSum_geometric_of_lt_one q_pos.le q_lt)
  have h₁ (x) (hx : x ∈ d) : q * |f x| ≤ q * b n :=
    mul_le_mul_of_nonneg_left (hd x hx).2.2 q_pos.le
  refine ⟨d, kd, pd, fun x hx => (hd x hx).1,
    fun x hx y hy => (h₁ x hx).trans (hd y hy).2.1,
    _, pow_pos q_pos n, fun x hx => (h₁ x hx).trans ?_, hm⟩
  cases n with
  | zero =>
    rw [show b 0 = 0 from rfl, mul_zero, pow_zero, one_mul]
    exact (abs_nonneg _).trans (hr x (hd x hx).1)
  | succ n => rw [pow_succ', mul_assoc]

private theorem log_std {c : Set E} (hc : IsCompact c) (hp : 0 < volR c)
    {f : E → ℝ} (hf : MapB f) {W : ℝ} (hW : 1 ≤ W)
    (hr : ∀ x ∈ c, ∀ y ∈ c, |f x| ≤ W * |f y|) :
    ∃ d, IsCompact d ∧ 0 < volR d ∧ (∀ x ∈ d, x ∈ c) ∧
      (∀ x ∈ d, ∀ y ∈ d, q * |f x| ≤ |f y|) ∧
      volR c ≤ volR d * (2 * Real.log W + 1 + 1) := by
  obtain ⟨z, hz⟩ := nonempty_of_pos hp
  -- Unit weights; W² ratio covers the window around a sample point.
  let b (n : Fin (⌊2 * Real.log W⌋₊+1)) := q ^ n.val * (W * |f z|)
  let s n := (fun x => |f x|) ⁻¹' Icc (q * b n) (b n)
  have hs (n) : SetB (s n) := by
    borelize E
    exact setB_iff.mpr (measurableSet_Icc.preimage (mapB_iff.mp hf).norm)
  have wp := zero_lt_one.trans_le hW
  have h (x) (hx : x ∈ c) : ∃ n, x ∈ s n := by
    rcases (abs_nonneg (f x)).eq_or_lt with he | he
    · have he' : |f z| = 0 := by trop [he, hr z hz x hx]
      refine ⟨0, ?_⟩
      change |f x| ∈ Icc (q * b 0) (b 0)
      simp only [← he, b, he', mul_zero, mem_Icc, le_rfl, and_self]
    obtain ⟨n, hn⟩ := layer he (hr x hx z hz)
    have : (n : ℝ) ≤ 2 * Real.log W := by
      have e : q ^ n = (Real.exp n)⁻¹ := by rw [q, ← Real.exp_nat_mul, mul_neg_one, Real.exp_neg]
      rw [two_mul, ← Real.log_mul wp.ne' wp.ne', Real.le_log_iff_exp_le (mul_pos wp wp)]
      trop [he, hn.2, e, Real.exp_pos n, hr z hz x hx, wp]
    exact ⟨⟨n, Nat.lt_succ_of_le (Nat.le_floor this)⟩, hn⟩
  obtain ⟨n, d, kd, pd, hd, hm⟩ := finite_std hc hp hs h
  refine ⟨d, kd, pd, fun x hx => (hd x hx).1,
    fun x hx y hy => le_trans (mul_le_mul_of_nonneg_left (hd x hx).2.2 q_pos.le) (hd y hy).2.1,
    hm.trans (mul_le_mul_of_nonneg_left ?_ pd.le)⟩
  rw [Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  gcongr
  exact Nat.floor_le (mul_nonneg zero_le_two (Real.log_nonneg hW))

end Standard

variable [World]

theorem finite_split {ι : Type} [Finite ι] (C : Cloud E) {s : ι → Ul (Set E)}
    (hs : ∀ i, std SetB (s i)) (h : ∀ x ∈ C.set, ∃ i, x ∈ s i) :
    ∃ i, ∃ D : Cloud E, D.set ⊆ C.set ∧ (∀ x ∈ D.set, x ∈ s i) ∧
      C.mass ≼⟦⊥⟧ D.mass := by
  let := Fintype.ofFinite ι
  have : ∃ i d, std IsCompact d ∧ 0 < std volR d ∧
      (∀ x ∈ d, x ∈ C.box ∧ x ∈ s i) ∧
      C.mass ≤ std volR d * std (Fintype.card ι + 1 : ℝ) := by
    simp only [mem_set] at h
    transfer [C.compact, C.positive, hs, h]
    intro hc hp hs h
    exact finite_std (α := ι) hc hp hs h
  obtain ⟨i, d, kd, pd, hd, hm⟩ := this
  exact ⟨i, ⟨d, kd, pd⟩, fun x hx => (hd x hx).1, fun x hx => (hd x hx).2,
    show C.mass ≼⟦⊥⟧ std volR d from by trop [C.pos, hm]⟩

theorem split_set (C : Cloud E) {s : Ul (Set E)} (hs : std SetB s) :
    ∃ D : Cloud E, D.set ⊆ C.set ∧ C.mass ≼⟦⊥⟧ D.mass ∧
      ((∀ x ∈ D.set, x ∈ s) ∨ (∀ x ∈ D.set, x ∉ s)) := by
  let t := std (fun u : Set E => uᶜ) s
  have ht : std SetB t := by unfold t; transfer [hs]; exact fun h => h.compl
  have mem (x) : x ∈ t ↔ x ∉ s := by unfold t; transfer; rfl
  obtain ⟨b, D, hd, h, m⟩ := C.finite_split (ι := Bool) (s := fun b => cond b s t)
    (by rintro (_|_); exact ht; exact hs) (fun x _ => by
      by_cases h : x ∈ s
      · exact ⟨true, h⟩
      · exact ⟨false, (mem x).mpr h⟩)
  refine ⟨D, hd, m, ?_⟩
  cases b
  · exact .inr fun x hx => (mem x).mp (h x hx)
  · exact .inl h

variable {f : Ul E → Ul ℝ}

/-- Restrict to one magnitude r, retaining mass fraction at least r/R
(up to standard factors). More precisely we give a positive weight
at least r/R up to such factors when R ≠ 0, with bounds via cross
multiplication. -/
theorem geometric (C : Cloud E) (hf : Borel f) {R : Ul ℝ}
    (h : ∀ x ∈ C.set, |f x| ≤ R) :
    ∃ D : Cloud E, D.set ⊆ C.set ∧
      (∀ x ∈ D.set, ∀ y ∈ D.set, f x ≼⟦⊥⟧ f y) ∧
      ∃ w, 0 < w ∧ (∀ x ∈ D.set, f x ≼⟦⊥⟧ w * R) ∧
        C.mass * w ≼⟦⊥⟧ D.mass := by
  have : ∃ d, std IsCompact d ∧ 0 < std volR d ∧ (∀ x ∈ d, x ∈ C.box) ∧
      (∀ x ∈ d, ∀ y ∈ d, std q * |f x| ≤ |f y|) ∧
      ∃ w, 0 < w ∧ (∀ x ∈ d, std q * |f x| ≤ w * R) ∧
        C.mass * w ≤ std volR d * std ((1 - q)⁻¹ + 1) := by
    obtain ⟨f, rfl⟩ := hf.1
    simp only [mem_set] at h
    transfer [C.compact, C.positive, hf.2, h]
    exact fun hc hp hf h => geometric_std hc hp hf h
  obtain ⟨d, kd, pd, hd, hf, w, wp, hw, hm⟩ := this
  have hq : 0 < std q := by transfer; exact q_pos
  refine ⟨⟨d, kd, pd⟩, fun x => hd x, fun x hx y hy => by trop [hq, hf x hx y hy],
    w, wp, fun x hx => by trop [hq, hw x hx], ?_⟩
  change _ ≼⟦⊥⟧ std volR d
  trop [hm, C.pos, wp]

variable {g : Gauge (Ul ℝ)} {W : Ul ℝ}

theorem one_le_log (h : 1 ≺⟦g⟧ W) : 1 ≤ log W := by
  have : std (Real.exp 1) ≤ |W| := by trop [h]
  transfer [this]
  intro h
  rw [← Real.log_abs]
  exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h)).mpr h

/-- Restrict a cloud to one magnitude, paying a log loss. -/
theorem dyadic (C : Cloud E) (hf : Borel f) (hW : 1 ≺⟦g⟧ W) (n : ℕ)
    (h : ∀ x ∈ C.set, ∀ y ∈ C.set, f x ≼⟦g⟧ W ^ n * f y) :
    ∃ D : Cloud E, D.set ⊆ C.set ∧
      (∀ x ∈ D.set, ∀ y ∈ D.set, f x ≼⟦⊥⟧ f y) ∧
      C.mass ≼⟦⊥⟧ D.mass * log W := by
  have hb (x) (hx : x ∈ C.box) (y) (hy : y ∈ C.box) :
      |f x| ≤ |W| ^ (n+1) * |f y| := by
    rw [pow_succ, ← abs_pow]
    trop [h x hx y hy, hW]
  have hp : 1 ≤ |W| ^ (n+1) := one_le_pow₀ (by trop [hW])
  have : ∃ d, std IsCompact d ∧ 0 < std volR d ∧ (∀ x ∈ d, x ∈ C.box) ∧
      (∀ x ∈ d, ∀ y ∈ d, std q * |f x| ≤ |f y|) ∧
      C.mass ≤ std volR d * (2 * log (|W| ^ (n+1)) + 1 + 1) := by
    obtain ⟨f, rfl⟩ := hf.1
    transfer [C.compact, C.positive, hf.2, hp, hb]
    exact fun hc hp hf hw h => log_std hc hp hf hw h
  obtain ⟨d, kd, pd, hd, hf, hm⟩ := this
  have hq : 0 < std q := by transfer; exact q_pos
  have e : log (|W| ^ (n+1)) = std ((n+1 : ℕ) : ℝ) * log W := by
    transfer; rw [Real.log_pow, Real.log_abs]
  refine ⟨⟨d, kd, pd⟩, fun x => hd x, fun x hx y hy => by trop [hq, hf x hx y hy], ?_⟩
  change _ ≼⟦⊥⟧ std volR d * _
  trop [hm, C.pos, e, one_le_log hW]

end Cloud

/-! ## Splitting a code problem -/

namespace Code

variable [World] {α : Type*} {g : Gauge (Ul ℝ)}
variable {s : Set α} {f : α → Ul E} {ρ : α → Ul ℝ}

/-- To give a volume rate, one may restrict the cloud of observables.
Pay for the restriction by giving a cheaper rate there. -/
theorem restrict
    (h : ∀ {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
      (C : Cloud (E × Z)), (∀ p ∈ C.set, p.fst ∈ f '' s) →
        ∃ D : Cloud (E × Z), D.set ⊆ C.set ∧
          Code g {x ∈ s | f x ∈ fst '' D.set} f (fun x => ρ x * (D.mass / C.mass))) :
    Code g s f ρ := by
  constructor
  intro _ _ _ _ C hc
  obtain ⟨D, hd, hD⟩ := h C hc
  obtain ⟨a, ⟨ha, ha'⟩, A, hA, hm⟩ := hD.run D (by
    intro p hp
    obtain ⟨x, hx, he⟩ := hc p (hd hp)
    exact ⟨x, ⟨hx, p, hp, he.symm⟩, he⟩)
  exact ⟨a, ha, A, fun y hy => hd (hA y hy),
    fun x hx e => by trop [hm x ⟨hx, e.symm ▸ ha'⟩ e, C.pos, D.pos]⟩

variable {W : Ul ℝ}

/-- To give a rate, one may split by magnitude; paying for a polynomial
range by a log loss. -/
theorem dyadic {b : Ul E → Ul ℝ} (hb : Borel b)
    (hW : 1 ≺⟦g⟧ W) (n : ℕ)
    (hr : ∀ x ∈ s, ∀ y ∈ s, b (f x) ≼⟦g⟧ W ^ n * b (f y))
    (h : ∀ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, b (f x) ≼⟦g⟧ b (f y)) → Code g t f ρ) :
    Code g s f (fun x => log W * ρ x) := by
  apply restrict
  intro _ _ _ _ C hc
  obtain ⟨D, hd, hD, hm⟩ := C.dyadic (hb.comp Borel.fst) hW n (by
    intro p hp q hq
    obtain ⟨x, hx, e⟩ := hc p hp
    obtain ⟨y, hy, e'⟩ := hc q hq
    exact e ▸ e' ▸ hr x hx y hy)
  refine ⟨D, hd, (h _ (fun _ hx => hx.1) ?_).mono (fun x _ => by trop [hm, C.pos])⟩
  rintro x ⟨-, p, hp, e⟩ y ⟨-, q, hq, e'⟩
  rw [← e, ← e']
  trop [hD p hp q hq]

/-! ## Radial rates -/

variable {R : Ul ℝ}

theorem ball_at (z : Ul E) (h : ∀ x ∈ s, ∀ y ∈ s, un (f y - z) ≼⟦g⟧ ρ x) :
    Code g s f (fun x => ρ x ^ finrank ℝ E) :=
  of_cost_at fun x hx => Cost.ball z (forall_mem_image.mpr (h x hx))

/-- Log-loss radial rate: the radius can be any internally Borel
observable which bounds the distance to a center, with polynomial
range ratio. -/
theorem log_radial (z : Ul E) {b : Ul E → Ul ℝ} (hb : Borel b)
    (hW : 1 ≺⟦g⟧ W) (n : ℕ)
    (hr : ∀ x ∈ s, ∀ y ∈ s, b (f x) ≼⟦g⟧ W ^ n * b (f y))
    (h : ∀ x ∈ s, un (f x - z) ≼⟦g⟧ b (f x)) :
    Code g s f (fun x => log W * b (f x) ^ finrank ℝ E) :=
  dyadic hb hW n hr fun _ ht hh =>
    ball_at z fun x hx y hy => (h y (ht hy)).trans (hh y hy x hx)

theorem log_trunc (hW : 1 ≺⟦g⟧ W) (n : ℕ) (z : Ul E) (hR : 0 ≤ R)
    (h : ∀ x ∈ s, un (f x - z) ≼⟦g⟧ W ^ n * R) :
    Code g s f (fun x => log W * (un (f x - z) + R) ^ finrank ℝ E) := by
  refine log_radial z (b := fun p => un (p - z) + R) ?_ hW n ?_ (fun _ _ => by trop [hR])
  · transfer
    borelize E
    rw [mapB_iff]
    exact ⟨trivial, ((continuous_id.sub continuous_const).norm.add continuous_const).measurable⟩
  · have hw := pow_mono (show 1 ≼⟦g⟧ W from by trop [hW]) n
    rw [one_pow] at hw
    exact fun x hx _ _ => by trop [hw, hR, h x hx]

/-- Log-loss radial rate with external radii, given polynomial
control of their ratios. -/
theorem log_ball (hW : 1 ≺⟦g⟧ W) (n : ℕ) (z : Ul E)
    (h : ∀ x ∈ s, un (f x - z) ≼⟦g⟧ ρ x)
    (hr : ∀ x ∈ s, ∀ y ∈ s, ρ x ≼⟦g⟧ W ^ n * ρ y) :
    Code g s f (fun x => log W * ρ x ^ finrank ℝ E) := by
  apply of_nonempty
  rintro ⟨a, ha⟩
  let R := |ρ a / W ^ n|
  have hn : W ^ n ≠ 0 := pow_ne_zero _ (by trop [hW])
  refine (log_trunc hW (n+n) z (show 0 ≤ R from abs_nonneg _) ?_).mono ?_
  · intro x hx
    rw [pow_add]
    unfold R
    trop [hn, hr x hx a ha, h x hx]
  · intro x hx
    unfold R
    exact Gauge.LE.mul (by rfl) (pow_mono (by trop [hr a ha x hx, h x hx]) _)

theorem log_real {u : α → Ul ℝ} (hW : 1 ≺⟦g⟧ W) (n : ℕ) (c : Ul ℝ)
    (h : ∀ x ∈ s, u x - c ≼⟦g⟧ ρ x)
    (hr : ∀ x ∈ s, ∀ y ∈ s, ρ x ≼⟦g⟧ W ^ n * ρ y) :
    Code g s u (fun x => log W * ρ x) := by
  simpa only [finrank_self, pow_one] using
    log_ball (f := u) hW n c (fun x hx => by trop [h x hx]) hr

/-- Geometric shell principle. To show a rate Rρ in a ball of radius R,
it suffices to show shell-wise rates rρ at each magnitude r. -/
theorem shells (z : Ul E) (hr : ∀ x ∈ s, un (f x - z) ≼⟦g⟧ R)
    (hs : ∀ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, un (f x - z) ≼⟦g⟧ un (f y - z)) →
      Code g t f (fun x => un (f x - z) * ρ x)) :
    Code g s f (fun x => R * ρ x) := by
  apply restrict
  intro Z _ _ _ C hc
  let b (p : Ul (E × Z)) := un (p.fst - z)
  have hb : Borel b := by
    unfold b
    transfer
    borelize E Z
    rw [mapB_iff]
    exact ⟨trivial, (continuous_fst.sub continuous_const).norm.measurable⟩
  obtain ⟨p, hp⟩ := C.nonempty
  have : ∃ q ∈ C.box, ∀ p ∈ C.box, b p ≤ b q := by
    unfold b
    transfer [C.compact, mem_set.mp hp]
    exact fun hc hp => hc.exists_isMaxOn ⟨_, hp⟩
      (continuous_fst.sub continuous_const).norm.continuousOn
  obtain ⟨q, hq, h⟩ := this
  have hq' : b q ≼⟦g⟧ R := by
    obtain ⟨x, hx, e⟩ := hc q hq
    unfold b
    rw [← e]
    exact hr x hx
  obtain ⟨D, hD, hb', w, _, hw, hm⟩ := C.geometric hb (R := b q) (fun p hp => by
    rw [abs_of_nonneg (un_nonneg _)]
    exact h p hp)
  refine ⟨D, hD, (hs _ (fun _ hx => hx.1) ?_).mono ?_⟩
  · rintro x ⟨-, u, hu, e⟩ y ⟨-, v, hv, e'⟩
    rw [← e, ← e']
    change b u ≼⟦g⟧ b v
    trop [hb' u hu v hv]
  · rintro x ⟨-, u, hu, e⟩
    rw [← e]
    change b u * _ ≼⟦g⟧ _
    trop [hw u hu, hq', hm, C.pos]

/-- Lossless radial rate in a ball. -/
theorem radial (hd : 0 < finrank ℝ E) (z : Ul E)
    (hr : ∀ x ∈ s, un (f x - z) ≼⟦g⟧ R) :
    Code g s f (fun x => R * un (f x - z) ^ (finrank ℝ E - 1)) := by
  refine shells z hr fun t _ h =>
    (ball_at z (ρ := fun x => un (f x - z)) (fun x hx y hy => h y hy x hx)).mono fun x _ => ?_
  rw [← pow_succ', Nat.sub_add_cancel hd]

/-- Diameter version, with arbitrary center. -/
theorem radial_diam (hd : 0 < finrank ℝ E) (z : Ul E)
    (hr : ∀ x ∈ s, ∀ y ∈ s, un (f x - f y) ≼⟦g⟧ R) :
    Code g s f (fun x => R * un (f x - z) ^ (finrank ℝ E - 1)) := by
  by_cases h : ∃ x ∈ s, un (f x - z) ≼⟦g⟧ R
  · obtain ⟨x, hx, hz⟩ := h
    refine radial hd z fun y hy => ?_
    rw [← sub_add_sub_cancel (f y) (f x) z]
    trop [hr y hy x hx, hz]
  · refine (diam hr).mono fun x hx => ?_
    have h' : ¬ un (f x - z) ≼⟦g⟧ R := fun he => h ⟨x, hx, he⟩
    nth_rw 1 [← Nat.sub_add_cancel (show 1 ≤ finrank ℝ E from hd)]
    rw [pow_succ']
    exact Gauge.LE.mul (by rfl) (pow_mono (by trop [h']) _)

theorem radial_norm (hd : 0 < finrank ℝ E)
    (hr : ∀ x ∈ s, un (f x) ≼⟦g⟧ R) :
    Code g s f (fun x => R * un (f x) ^ (finrank ℝ E - 1)) := by
  simpa only [sub_zero] using radial hd 0 (f := f) (s := s) (g := g) (R := R)
    (by simpa only [sub_zero] using hr)

end Code

end OAI.MathematicalPhysics.NewtonianGravity.One
