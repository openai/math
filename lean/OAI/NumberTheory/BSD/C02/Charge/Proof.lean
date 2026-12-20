module

public import OAI.NumberTheory.BSD.C02.Charge.Charge
public import OAI.NumberTheory.BSD.C02.Charge.RectStock
import OAI.NumberTheory.BSD.C02.Charge.Pad

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Cart.Engine

open RankCircuits Spectrum Momentum
open Sampler Bell
open Filter MeasureTheory
open scoped Topology Pointwise NumberField RealInnerProductSpace

local notation "μ" => Λ Plane

variable {p : Nat.Primes} {α β σ : Type} {x y : Plane}
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

/-! ## Evaluation -/

variable [Timbre]

lemma run_single (a : Action p α) : (single a).run = action a :=
  (run_def _).trans (eval_single ..)

lemma run_hold (p : Nat.Primes) (x : Plane) (f : α → σ) :
    (hold p x f).run = record p f (loc x) :=
  run_single _

lemma run_digit (x : Plane) (f : α → Ainf p) (k u) :
    (digit x f k u).run = (digits x f k).consume u :=
  run_single _

lemma run_branch (x : Plane) (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m u) :
    (branch x v j f m u).run = (branches x v j f m).consume u :=
  run_single _

lemma run_zero : (0 : Cart p α).run = 1 :=
  (run_def _).trans (eval_zero ..)

variable [Finite α] [Finite β]

omit [Timbre] [Finite α] [Finite β] in
lemma consume_map (φ : Bell p (α → Cp p) →*o Bell p (β → Cp p))
    (hf : ∀ d, φ (cash d) = cash d)
    {r r' k} (h : Rung.Valid r k) (h' : Rung.Valid r' k)
    (e : ∀ U d, φ (r.atCell U d) = r'.atCell U d)
    (u) :
    r'.consume u = φ (r.consume u) :=
  (((h.quotes u).map φ hf).eq (h'.quotes u) (fun U _ => e U _)).symm

section Run

variable [LegacyPrism] [BoxFacts]

lemma stock_action (a : Action p α) : (action a).Stock := by
  cases a with
  | hold => exact stock_record ..
  | digit => exact (valid_digits ..).stock_consume _
  | branch => exact (valid_branches ..).stock_consume _

lemma run_stock (C : Cart p α) : C.run.Stock := by
  rw [run_def]
  exact Stock.prod (fun _ _ => stock_action _)

lemma run_add (C D : Cart p α) : (C + D).run = C.run * D.run := by
  simp only [run_def]
  exact eval_add (fun a => (stock_action a).idem) C D

lemma run_sum {ι : Type} (s : Finset ι) (C : ι → Cart p α) :
    (∑ i ∈ s, C i).run = ∏ i ∈ s, (C i).run := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,run_zero,Finset.prod_empty]
  | insert _ _ h ih => rw [Finset.sum_insert h,run_add,ih,Finset.prod_insert h]

lemma run_pull (g : β → α) (C : Cart p α) :
    (C.pull g).run = Bell.pull p g C.run := by
  induction C using Cart.induction with
  | zero => rw [pull_zero, run_zero, run_zero, map_one]
  | add _ _ i j => rw [pull_add, run_add, i, j, run_add, map_mul]
  | hold => rw [pull_hold, run_hold, run_hold, pull_record]
  | digit =>
    rw [pull_digit, run_digit, run_digit]
    exact consume_map _ (pull_cash _ _) (valid_digits ..) (valid_digits ..)
      (fun _ _ => pull_dc ..) _
  | branch =>
    rw [pull_branch, run_branch, run_branch]
    exact consume_map _ (pull_cash _ _) (valid_branches ..) (valid_branches ..)
      (fun _ _ => pull_bc ..) _

lemma run_shift (d : Plane) (C : Cart p α) :
    (C.shift d).run = slide d C.run := by
  have h (t) : (slide d (cash t) : Bell p (α → Cp p)) = cash t := move_cash ..
  induction C using Cart.induction with
  | zero => rw [shift_zero, run_zero, map_one]
  | add _ _ i j => rw [shift_add, run_add, i, j, run_add, map_mul]
  | hold => rw [shift_hold, run_hold, run_hold, slide_record, shift_loc]
  | digit =>
    rw [shift_digit, run_digit, run_digit]
    exact consume_map _ h (valid_digits ..) (valid_digits ..)
      (fun _ _ => slide_dc ..) _
  | branch =>
    rw [shift_branch, run_branch, run_branch]
    exact consume_map _ h (valid_branches ..) (valid_branches ..)
      (fun _ _ => slide_bc ..) _

public theorem runFacts : RunFacts where
  run_zero := run_zero
  run_hold := run_hold
  run_add := run_add
  stock := run_stock
  run_pull := run_pull
  run_shift := run_shift

end Run

/-! ## Semantic correctness and persistence -/

variable {u u' : Plane → ℝ}

lemma digit_cell {A : Type} [CommRing A] [Algebra (Cp p) A]
    {b : Bell p A} {φ : (α → Cp p) →ₐ[Cp p] A} (h : b.Retains x φ)
    (f : α → Ainf p) (k : ℕ) (U : Pane) (d : ℝ) :
    b.Absorbs (send φ (digit x f k (U.U.indicator fun _ => d)).run) ↔
      W.Deep k d ((b.world x φ h).proj baseFrame U.U f) := by
  rw [run_digit, (valid_digits ..).consume_indicator]
  exact absorbs_digits h

lemma digit_persists (x : Plane) (w : World scene p α)
    (f : α → Ainf p) (k : ℕ) (hu : Costed u)
    (h : Germinal u (fun U d => W.Deep k d (w.proj baseFrame U f))) :
    (digit x f k u).Persists x w := by
  apply (valid_digits ..).persists hu (run_digit ..) (fun _ _ e => e.obs f) h
  intro U c d _ cd n
  filter_upwards [eventually_deep (U:=U) n cd] with N H A _ _ b φ e eq
  exact (absorbs_digits e).mpr (H _ eq)

lemma digit_continuous {A : Type} [CommRing A] [Algebra (Cp p) A]
    {b : Bell p A} {φ : (α → Cp p) →ₐ[Cp p] A} (h : b.Retains x φ)
    (f : α → Ainf p) (k : ℕ)
    (hu : Costed u) (hc : ∀ q, q ≠ 0 → ContinuousAt u q) :
    b.Absorbs (send φ (digit x f k u).run) ↔
      ∀ U : Set Plane, IsCell U → 0 ∉ U → Bornology.IsBounded U →
        ∀ d : ℝ, 0 ≤ d → (∀ q ∈ U, d ≤ u q) →
          W.Deep k d ((b.world x φ h).proj baseFrame U f) := by
  constructor
  · intro a U u₁ u₂ _ d _ e
    let V : Pane := ⟨U,u₁,u₂⟩
    apply (digit_cell h f k V d).mp
    refine a.mono ((send φ).monotone' ?_)
    rw [run_digit, run_digit]
    apply (valid_digits ..).consume_mono (V.costed d) hu
    filter_upwards with q
    by_cases i : q ∈ V.U
    · rw [Set.indicator_of_mem i]
      exact (e q i).trans (le_posPart _)
    · rw [Set.indicator_of_notMem i]
      exact posPart_nonneg _
  · intro a
    refine (digit_persists x (b.world x φ h) f k hu ?_).absorbs
    filter_upwards [Sampler.ae_ne] with q hq d hd
    obtain ⟨r,rpos,hr⟩ := Metric.mem_nhds_iff.mp ((hc q hq) (le_mem_nhds hd.2))
    exact ⟨_, Metric.ball_mem_nhds q rpos,
      fun U i z s => a U i z (Metric.isBounded_ball.subset s)
        d hd.1.le (fun _ h => hr (s h))⟩

public theorem senseFacts [LegacyPrism] [BoxFacts] : SenseFacts where
  costed_cell hU h0 d := Pane.costed ⟨_,hU,h0⟩ d
  digit_cell h f k _ hU h0 d := digit_cell h f k ⟨_,hU,h0⟩ d
  branch_cell h _ _ _ _ v j f m U hU h0 d := by
    let V : Pane := ⟨U,hU,h0⟩
    rw [run_branch, (valid_branches ..).consume_indicator V d]
    exact absorbs_bc h
  digit_persists x w f k _ := digit_persists x w f k
  branch_persists x w _ _ _ _ v j f m _ hu h := by
    apply (valid_branches ..).persists hu (run_branch ..) (fun _ _ e => e.obs f) h
    intro U c d _ cd n
    filter_upwards [eventually_branch (U:=U) n cd] with N H A _ _ b φ e eq
    exact (absorbs_bc e).mpr (H _ eq)
  digit_continuous h f k _ := digit_continuous h f k

/-! ## Charge rules -/

/-- Quote a Cart by sample prices. -/
def Plan (C : Cart p α) (a : Pane → Plane → Bell p (α → Cp p)) : Prop :=
  Quotes a C.run

namespace Plan

variable {C D : Cart p α} {a b : Pane → Plane → Bell p (α → Cp p)}

lemma keep (p : Nat.Primes) (x : Plane) (f : α → σ) :
    Plan (hold p x f) (fun _ _ => record p f (loc x)) := by
  rw [Plan, run_hold]
  exact .const (stock_record ..)

omit [Finite α] in
lemma quotes (c : Plan C a) : Quotes a C.run := c

omit [Finite α] in
lemma gives (c : Plan C a) (d : Plan D b)
    (h : ∀ U q, b U q ≤ a U q) :
    C.Gives D :=
  d.quotes.le c.quotes h

omit [Finite α] in
lemma equiv (c : Plan C a) (d : Plan D b)
    (h : ∀ U q, a U q = b U q) :
    C.Equiv D :=
  c.quotes.eq d.quotes h

variable [LegacyPrism] [BoxFacts]

lemma add (c : Plan C a) (d : Plan D b) :
    Plan (C+D) (fun U q => a U q * b U q) := by
  rw [Plan, run_add]
  exact c.quotes.mul d.quotes

lemma total {ι : Type} [Fintype ι]
    {C : ι → Cart p α} {a : ι → Pane → Plane → Bell p (α → Cp p)}
    (c : ∀ i, Plan (C i) (a i)) :
    Plan (∑ i, C i) (fun U q => ∏ i, a i U q) := by
  rw [Plan, run_sum]
  exact Quotes.prod (fun _ _ => (c _).quotes)

lemma of_budget {d} (h : Budget C.run D.run d) : C.Pays D d := by
  rw [Pays, run_add]
  exact h.adjoin (run_stock C)

lemma pays (c : Plan C a) (d : Plan D b)
    {g : Plane → ℝ} (hg : Integrable g μ)
    (h : ∀ U q, Budget (a U q) (b U q) (g q * U.mass)) :
    C.Pays D (∫ q, g q ∂μ) :=
  of_budget (c.quotes.budget d.quotes hg h)

end Plan

structure Service (C : (Plane → ℝ) → Cart p α) (base : Cart p α)
    (r : Rung p (α → Cp p)) (k : ℝ) : Prop where
  valid : r.Valid k
  run (u : Plane → ℝ) : (C u).run = r.consume u
  shelf : base.run = r.base

lemma srvD (x : Plane) (f : α → Ainf p) (k) :
    Service (digit x f k) (hold p x f) (digits x f k) k :=
  ⟨valid_digits .., run_digit x f k, run_hold ..⟩

lemma srvB [LegacyPrism] [BoxFacts]
    (x : Plane) (v : FinEmb K p) (j : ℤ) (f : α → 𝓞 K) (m) :
    Service (branch x v j f m) (hold p x f) (branches x v j f m) m :=
  ⟨valid_branches .., run_branch x v j f m, run_hold ..⟩

namespace Service

variable {C D : (Plane → ℝ) → Cart p α} {B B' : Cart p α}
  {r r' : Rung p (α → Cp p)} {k : ℝ}

variable (s : Service C B r k)

include s

section
omit [Finite α]

lemma gives (u) : (C u).Gives B := by
  rw [Gives, s.shelf, s.run]
  exact s.valid.base_le_consume u

lemma zero : (C 0).Equiv B := (s.run 0).trans (s.valid.consume_zero.trans s.shelf.symm)

lemma default_eq (h : ¬ Costed u) : (C u).Equiv B :=
  (s.run u).trans ((s.valid.consume_default h).trans s.shelf.symm)

lemma mono (hu : Costed u) (hu' : Costed u')
    (h : ∀ᵐ q ∂μ, u' q ≤ (u q)⁺) :
    (C u).Gives (C u') := by
  rw [Gives, s.run, s.run]
  exact s.valid.consume_mono hu' hu h

lemma plan (u) : Plan (C u) (fun U q => r.atCell U (Rung.funded u q)) := by
  rw [Plan,s.run]
  exact s.valid.quotes u

lemma plan_of (hu : Costed u) : Plan (C u) (fun U q => r.atCell U (u q)) := by
  rw [Plan,s.run]
  exact s.valid.quotes_of hu

lemma plan_base : Plan B (fun _ _ => r.base) := by
  rw [Plan,s.shelf]
  exact Quotes.const s.valid.stock_base

lemma free (u) (h : ∀ U d, r.atCell U d = r.base) : (C u).Equiv B :=
  (s.plan u).equiv s.plan_base (fun U _ => h U _)

end

variable [LegacyPrism] [BoxFacts]

lemma sup (hu : Costed u) (hu' : Costed u') :
    (C (u ⊔ u')).Equiv (C u + C u') := by
  rw [Cart.Equiv, run_add, s.run, s.run, s.run]
  exact s.valid.consume_sup hu hu'

lemma pays (hu : Costed u) (hu' : Costed u') :
    (C u).Pays (C u') (k * ∫ q, ((u' q)⁺ - (u q)⁺)⁺ ∂μ) := by
  apply Plan.of_budget
  rw [s.run, s.run]
  exact s.valid.consume_cost hu hu'

/-- Move a profile paying only for the record at the target. -/
lemma transport (t : Service D B' r' k)
    (step : ∀ (U : Pane) (d d' : ℝ),
      (∀ q ∈ U.U, d' ≤ d + ⟪x-y,q⟫) →
      r'.atCell U d' ≤ r.atCell U d * r'.base)
    (hu : Costed u) (hu' : Costed u')
    (h : ∀ᵐ q ∂μ, u' q ≤ ((u q)⁺ + ⟪x-y,q⟫)⁺) :
    (C u + B').Gives (D u') := by
  apply (t.plan_of hu').quotes.le_local ((s.plan_of hu).add t.plan_base).quotes
  filter_upwards [h] with q eq
  intro ε e
  have kpos := add_pos_of_nonneg_of_pos s.valid.nonneg zero_lt_one
  let δ := ε / (k+1)
  have pos : 0 < δ := div_pos e kpos
  let f (q' : Plane) := (u q)⁺ + ⟪x-y,q'⟫

  have cont : Continuous f := continuous_const.add (continuous_const.inner continuous_id')
  let d := f q - δ
  have lt : d < f q := sub_lt_self _ pos
  refine ⟨{q' | d ≤ f q'}, cont.continuousAt (le_mem_nhds lt), ?_⟩
  intro U sub
  rw [← s.valid.posPart U]
  refine ((t.valid.cost U d (u' q)).left (step U _ d (fun _ i => sub i))).mono
    (mul_le_mul_of_nonneg_right ?_ U.mass_nonneg)
  have gap : ((u' q)⁺ - d⁺)⁺ ≤ δ := by
    refine sup_le (sub_le_iff_le_add'.mpr ?_) pos.le
    refine (sup_le eq (posPart_nonneg _)).trans ?_
    exact sup_le (sub_le_iff_le_add.mp (le_posPart d)) (add_nonneg (posPart_nonneg _) pos.le)
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) gap (posPart_nonneg _) kpos.le).trans
    (mul_div_cancel₀ _ kpos.ne').le

end Service

section Frobenius

def warp (p : Nat.Primes) (i : ℤ) (u : Plane → ℝ) (q : Plane) : ℝ :=
  (p.val : ℝ)^(-i) * u ((p.val : ℝ)^i • q)

omit [Timbre] in
lemma costed_warp (p : Nat.Primes) (i : ℤ) (h : Costed u) :
    Costed (warp p i u) := by
  simp only [Costed,warp,posPart]
  have pos := (Model.scale_pos p (-i)).le
  refine ((integrable_scale (Model.scale_pos p i) h).const_mul ((p.val : ℝ)^(-i))).congr ?_
  exact Eventually.of_forall fun q => by
    simp only [posPart,mul_max_of_nonneg _ _ pos,mul_zero]

omit [Timbre] in
lemma costed_warp_iff (p : Nat.Primes) (i : ℤ) :
    Costed (warp p i u) ↔ Costed u := by
  refine ⟨fun h => ?_, costed_warp p i⟩
  have e : warp p (-i) (warp p i u) = u := by
    funext q
    rw [warp, warp, neg_neg, ← mul_assoc, smul_smul, zpow_neg,
      mul_inv_cancel₀ (Model.scale_pos p i).ne', one_mul, one_smul]
  rw [← e]
  exact costed_warp _ _ h

omit [Timbre] in
lemma funded_warp (p : Nat.Primes) (i : ℤ) (u) :
    Rung.funded (warp p i u) = warp p i (Rung.funded u) := by
  by_cases h : Costed u
  · rw [Rung.funded_eq (costed_warp p i h), Rung.funded_eq h]
  · rw [Rung.funded, ite_eq_right ((costed_warp_iff p i).not.mpr h), Rung.funded, ite_eq_right h]
    funext q
    rw [warp, Pi.zero_apply, Pi.zero_apply, mul_zero]

omit [Finite α] in
lemma Service.frob {C D : (Plane → ℝ) → Cart p α} {B B' : Cart p α}
    {r r' : Rung p (α → Cp p)} {k : ℝ}
    (s : Service C B r k) (t : Service D B' r' k) (i : ℤ)
    (h : ∀ U d, r.atCell (U.scale (Model.scale_pos p i)) d =
      r'.atCell U ((p.val : ℝ)^(-i) * d)) :
    (C u).Equiv (D (warp p i u)) := by
  apply ((s.plan u).quotes.scale (Model.scale_pos p i)).eq (t.plan _).quotes
  intro U q
  rw [funded_warp,warp,h]

end Frobenius

variable [LegacyPrism] [BoxFacts]

lemma digit_pays_tail (x : Plane) (f : α → Ainf p) (k l : ℕ)
    (hu : Costed u) (hu' : Costed u') :
    (digit x f l u + digit x f k u').Pays (digit x f l u')
      (((l - k : ℕ) : ℝ) * ∫ q, ((u' q)⁺ - (u q)⁺)⁺ ∂μ) := by
  rw [← integral_const_mul]
  apply (((srvD ..).plan_of hu).add ((srvD ..).plan_of hu')).pays
    ((srvD ..).plan_of hu') ((hu'.sub hu).pos_part.const_mul _)
  intro U q
  have a := carries_dc x f l U (u q)
  have b := carries_dc x f k U (u' q)
  exact dc_tail (a.stock.mul b.stock) (le_mul_of_one_le_left' a.pos)
    (le_mul_of_one_le_right' b.pos)

lemma digit_pays_row (x : Plane) (P : RingPrism p)
    {M : Type} [AddCommGroup M] [Module P.R M] (f : α → M)
    {ι ι' : Type} [Fintype ι] [Fintype ι']
    (r : ι → P.Row M) (r' : ι' → P.Row M)
    (d : Plane → ι → ℝ) (d' : Plane → ι' → ℝ)
    (hd : ∀ i, Costed (fun q => d q i))
    (hd' : ∀ i, Costed (fun q => d' q i)) :
    (hold p x f +
      ∑ i, digit x (fun a => P.map ((r i).y (f a))) (r i).k (fun q => d q i)).Pays
      (∑ i, digit x (fun a => P.map ((r' i).y (f a))) (r' i).k (fun q => d' q i))
      (∫ q, P.col (Sum.elim r r') (Sum.elim (d q) (d' q)) - P.col r (d q) ∂μ) := by
  apply ((Plan.keep p x f).add (.total fun i => (srvD ..).plan_of (hd i))).pays
    (.total fun i => (srvD ..).plan_of (hd' i))
  · refine Integrable.sub (P.integrable_col_pos _ _ ?_) (P.integrable_col_pos _ _ hd)
    rintro (i|i)
    · exact hd i
    · exact hd' i
  · intro U q
    apply (budget_extend P x f id U r (d q) r' (d' q)).right
    exact le_trans (le_mul_of_one_le_left' (stock_record ..).pos)
      (le_mul_of_one_le_left' (carries_basket ..).pos)

omit [NumberField K] [IsGalois ℚ K] in
lemma plan_coords (p : Nat.Primes) (x : Plane) (f : α → 𝓞 K) (m : ℕ)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
    (hu : Costed u) :
    Plan (coords p x b f m u) (fun U q => digitCoords b p m x f U (u q)) :=
  (Plan.keep p x f).add (.total (fun l => (srvD x (fun a => ↑(b.repr (f a) l)) m).plan_of hu))

omit [Timbre] [BoxFacts] [LegacyPrism] in
lemma tail_integrable (h : Costed u) {r : ℝ} (hr : 0 ≤ r) :
    Integrable (fun q => ((u q)⁺ - r)⁺) μ := by
  refine h.mono' ((h.1.sub aestronglyMeasurable_const).sup aestronglyMeasurable_const) ?_
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_of_nonneg (posPart_nonneg _)]
  exact sup_le (sub_le_self _ hr) (posPart_nonneg _)

lemma branch_discount (x : Plane) (v : FinEmb K p) (j : ℤ)
    (f : α → 𝓞 K) (m : ℕ)
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
    (hu : Costed u) (hu' : Costed u') :
    (branch x v j f m u' + coords p x b f m u).Pays (coords p x b f m u')
      (((Nat.card ι : ℝ) * m - m) * (∫ q, ((u' q)⁺ - (u q)⁺)⁺ ∂μ)
        + m * ∫ q, ((u' q)⁺ - (p.val : ℝ)^(-j) * Real.log p.val)⁺ ∂μ) := by
  have g : Integrable (fun q => (Nat.card ι * (m : ℝ) - m) * ((u' q)⁺ - (u q)⁺)⁺) μ :=
    (hu'.sub hu).pos_part.const_mul _
  have c : 0 ≤ Real.log p.val := Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)
  have h := (tail_integrable hu' (mul_nonneg (Model.scale_pos p (-j)).le c)).const_mul (m : ℝ)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add g h]
  exact (((srvB ..).plan_of hu').add (plan_coords p x f m b hu)).pays
    (plan_coords p x f m b hu') (g.add h) (fun _ _ => bc_discount b)

lemma branch_rect (x : Plane) {v : FinEmb K p} {P : RingPrism p}
    (B : BranchPacket P v) {i : WPrism.Node K P.J} {m k N : ℕ} {c : P.T K}
    (hc : B.RectComp i m k c N)
    (f : α → 𝓞 K) {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ (𝓞 K))
    (u : Plane → ℝ) (h : ∀ᵐ q ∂μ, u q ≤ N * P.μ) :
    (branch x (PrismRaw.changeColor v i.2) i.1.val f m u).Equiv
      (hold p x f +
        ∑ l, digit x
          (fun a => P.map (Over.coord b l (c * Over.ofR P.R (f a)))) k u) := by
  apply ((srvB ..).plan u).quotes.eq_ae
    ((Plan.keep p x f).add (.total fun _ => (srvD ..).plan u)).quotes
  filter_upwards [h] with q hq U
  apply bc_eq_rect hc b
  unfold Rung.funded
  split
  · exact hq
  · exact mul_nonneg (Nat.cast_nonneg _) P.μ_pos.le

public theorem charge : Charge where
  digit_hold x f k u := (srvD x f k).gives u
  digit_zero x f k := (srvD x f k).zero
  digit_zero_order x f u := (srvD x f 0).free u (fun _ _ => dc_zero_order)
  digit_default x f k _ h := (srvD x f k).default_eq h
  digit_const x r k u := (srvD x _ k).free u (fun _ _ => dc_const r)
  digit_dvd x f k h u := (srvD x f k).free u (fun _ _ => dc_dvd h)
  digit_weaken x f k l e u :=
    ((srvD x f k).plan u).gives ((srvD x f l).plan u)
      (fun _ _ => dc_weaken e)
  digit_mono x f k _ _ hu hu' h := (srvD x f k).mono hu hu' h
  digit_sup x f k _ _ hu hu' := (srvD x f k).sup hu hu'
  digit_pays x f k _ _ hu hu' := (srvD x f k).pays hu hu'
  digit_add x f g k u :=
    (((srvD x f k).plan u).add ((srvD x g k).plan u)).gives ((srvD x (f+g) k).plan u)
      (fun _ _ => dc_add)
  digit_mul x c f k u :=
    ((srvD x f k).plan u).gives ((srvD x _ k).plan u)
      (fun _ _ => dc_mul c)
  digit_frob x f k _ i :=
    (srvD x f k).frob (srvD x _ k) i (fun _ _ => dc_frob i)
  digit_transport x y f k _ _ hu hu' h :=
    (srvD x f k).transport (srvD y f k)
      (fun _ _ _ => dc_transport) hu hu' h

  digit_pays_tail x f k l _ _ hu hu' := digit_pays_tail x f k l hu hu'
  digit_pays_row x P _ _ _ f _ _ _ _ := digit_pays_row x P f
  integrable_col P _ _ _ _ _ r d := P.integrable_col_pos r d
  costed_frob p _ i := costed_warp_iff p i

  branch_hold x _ _ _ _ v j f m u := (srvB x v j f m).gives u
  branch_zero x _ _ _ _ v j f m := (srvB x v j f m).zero
  branch_zero_order x _ _ _ _ v j f u :=
    (srvB x v j f 0).free u (fun _ _ => bc_zero_order)
  branch_default x _ _ _ _ v j f m _ h := (srvB x v j f m).default_eq h
  branch_const x _ _ _ _ v j c m u :=
    (srvB x v j _ m).free u (fun _ _ => bc_const c)
  branch_weaken x _ _ _ _ v j f m l e u :=
    ((srvB x v j f m).plan u).gives ((srvB x v j f l).plan u)
      (fun _ _ => bc_weaken e)
  branch_mono x _ _ _ _ v j f m _ _ hu hu' h := (srvB x v j f m).mono hu hu' h
  branch_sup x _ _ _ _ v j f m _ _ hu hu' := (srvB x v j f m).sup hu hu'
  branch_pays x _ _ _ _ v j f m _ _ hu hu' := (srvB x v j f m).pays hu hu'
  branch_add x _ _ _ _ v j f g m u :=
    (((srvB x v j f m).plan u).add ((srvB x v j g m).plan u)).gives
      ((srvB x v j (f+g) m).plan u) (fun _ _ => bc_add)

  branch_mul x _ _ _ _ v j c f m u :=
    ((srvB x v j f m).plan u).gives ((srvB x v j _ m).plan u)
      (fun _ _ => bc_mul c)
  branch_frob x _ _ _ _ v j f m _ i :=
    (srvB x v j f m).frob (srvB x v (j+i) f m) i (fun _ _ => bc_frob i)
  branch_transport x _ _ _ _ v j y f m _ _ hu hu' h :=
    (srvB x v j f m).transport (srvB y v j f m)
      (fun _ _ _ => bc_transport) hu hu' h
  branch_discount x _ _ _ _ v j f m _ _ b _ _ hu hu' :=
    branch_discount x v j f m b hu hu'
  branch_rect x _ _ _ _ _ _ B _ _ _ _ _ hc f _ _ b :=
    branch_rect x B hc f b

end OAI.NumberTheory.BSD.C02.Cart.Engine
