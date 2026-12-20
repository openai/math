module
public import OAI.NumberTheory.BSD.C02.Rot.Inside.Basic
public import OAI.NumberTheory.EllipticRank.Inv.Quote.Expect

/-!
# PF closure with vanishing defects
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.C02.Rot.Extract
open Inside Transcendence.Tensor RankCircuits HeckeWeil.T Filter Topology
open scoped Classical BigOperators

universe u

lemma avg_expect {Ω A : Type*} [Fintype A] (m : Mean Ω) (f : A → Ω → ℝ) :
    m.avg (fun i => 𝔼 a, f a i) = 𝔼 a, m.avg (f a) := by
  simp [Finset.expect_eq_sum_div_card]

variable {F : NF} {X Y : Type} {d : X → X → ℝ} {d' : Y → Y → ℝ}
  [SMul ℝ X] [SMul ℝ Y]

abbrev Schedule (F : NF) (X : Type) :=
  ℕ+ → Spot F → X → X → Prop

abbrev Paired (d : X → X → ℝ) (R : Schedule F X) : Spec F X :=
  fun t v => Pairs d (R t v) t v

/-- A global book with compatible markets. -/
structure Trial (d : X → X → ℝ) (R : Schedule F X) where
  h : Book X F
  hg : Global d h
  market (t : ℕ+) : Market d h (Paired d R) t

variable {R : Schedule F X} {S : Schedule F Y}

abbrev Quotes (F : NF) (X : Type) := (v : Spot F) → Book X v.K

def Trial.quotes (b : Trial d R) (t : ℕ+) (i : (b.market t).Ω) : Quotes F X :=
  fun v => (b.market t).price v i

def Trial.map (b : Trial d R) (f : Y → X)
    (hf : ∀ a b, d (f a) (f b) = d' a b)
    (hs : ∀ t v a b, S t v a b → R t v (f a) (f b))
    (hg : Global d' (b.h.map f)) :
    Trial d' S where
  h := b.h.map f
  hg := hg
  market t := {
    Ω := (b.market t).Ω
    mean := (b.market t).mean
    price v i := ((b.market t).price v i).map f
    thermal v i := ((b.market t).thermal v i).map hf
    extra v i := Pairs.map ((b.market t).extra v i)
      ((b.market t).thermal v i) hf (hs t v)
    test := by intro _ hz _ _ L _ ht hi; exact (b.market t).test hz (L.map f) ht hi
  }

lemma trial_exists (o : X) (h : Book X F) (hg : Global d h)
    (hc : Criterion d h (Paired d R)) :
    Nonempty (Trial d R) :=
  ⟨⟨h,hg,fun t => (hc.market hg.perfect o t).some⟩⟩

structure Defects (d : X → X → ℝ) (R : Schedule F X) (D : Type u) where
  cost : D → Book X F → Quotes F X → ℝ
  nonneg (k : D) (b : Trial d R) (t i) : 0 ≤ cost k b.h (b.quotes t i)
  bounded (k : D) (b : Trial d R) (t) : Mean.Bounded (fun i => cost k b.h (b.quotes t i))
  continuous (k : D) {A : Type u} {l : Filter A} [l.NeBot] {t : ℕ+}
      {H : A → Book X F} {h : Book X F} {P : A → Quotes F X} {p : Quotes F X} :
    Tendsto H l (𝓝 h) →
    (∀ v, Tendsto (fun a => P a v) l (𝓝 (p v))) →
    (∀ᶠ a in l, General d (Tariff.cold F) (H a)) →
    (∀ v, ∀ᶠ a in l, General d (v.rate t) (P a v)) →
    Tendsto (fun a => cost k (H a) (P a)) l (𝓝 (cost k h p))

namespace Defects

variable {D : Type u} (c : Defects d R D)

def loss (b : Trial d R) (t : ℕ+) (k : D) : ℝ :=
  (b.market t).mean.avg (fun i => c.cost k b.h (b.quotes t i))

lemma loss_nonneg (b : Trial d R) (t : ℕ+) (k : D) : 0 ≤ c.loss b t k :=
  (b.market t).mean.ge_const (c.bounded k b t) (c.nonneg k b t)

/-- The approximation goal; ensemble of trials. -/
def SmallLoss : Prop :=
  ∀ (s : Finset D) (ε : ℝ), 0 < ε →
    ∃ (N : Type) (_ : Fintype N) (_ : Nonempty N) (b : N → Trial d R),
      ∀ k ∈ s, ∀ t, 𝔼 n, c.loss (b n) t k ≤ ε

private lemma pick_trial (hc : c.SmallLoss) (s : Finset D) (u : Finset ℕ+) (ε : ℝ) (he : 0 < ε) :
    ∃ b : Trial d R, ∀ t ∈ u, ∑ k ∈ s, c.loss b t k ≤ ε := by
  let δ := ε / (1 + u.card * s.card)
  have hd : 0 < δ := by positivity
  obtain ⟨N, _, _, b, hb⟩ := hc s δ hd
  have h : 𝔼 n, ∑ t ∈ u, ∑ k ∈ s, c.loss (b n) t k ≤ ε := by
    rw [Finset.expect_sum_comm]
    simp_rw [Finset.expect_sum_comm]
    refine le_trans (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun k hk => hb k hk t) ?_
    simp only [Finset.sum_const, nsmul_eq_mul]
    have : δ * (1 + u.card * s.card) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨n,_,hn⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty h
  exact ⟨b n, fun _ ht =>
    le_trans (Finset.single_le_sum (f := fun t => ∑ k ∈ s, c.loss (b n) t k)
      (fun _ _ => Finset.sum_nonneg fun _ _ => c.loss_nonneg ..) ht) hn⟩

/-- For a given test, pick an individual sample with both good test result
and controlled defects, using a large penalty on the defects. -/
private lemma pick_sample (o : X) (s : Finset D) (b : Trial d R) (t : ℕ+)
    (δ : ℝ) (hd : 0 < δ)
    {z : Finset (Spot F)} (hz : Enough z)
    {I : Type} [Finite I] (L : Layout X I) {T : I → F} (ht : T ≠ 0) (hi : Integral T) :
    ∃ i, (∑ k ∈ s, c.loss b t k ≤ δ^2) →
      -(2*δ) ≤ ∑ v ∈ z, gap b.h v (b.quotes t i v) L T ∧
      ∀ k ∈ s, c.cost k b.h (b.quotes t i) ≤
        δ * (2*δ + ∑ v ∈ z, gap b.h v (b.quotes t i v) L T) := by
  let m := (b.market t).mean
  by_cases h : ∑ k ∈ s, c.loss b t k ≤ δ^2
  case neg => exact ⟨m.nonempty.some, fun h' => (h h').elim⟩
  let g i := ∑ v ∈ z, gap b.h v (b.quotes t i v) L T
  have gb : Mean.Bounded g := .sum fun v _ => bounded_gap o ((b.market t).thermal v) L T
  have ga : 0 ≤ m.avg g := by unfold g; rw [Mean.sum]; exact (b.market t).test hz L ht hi
  let f i := ∑ k ∈ s, c.cost k b.h (b.quotes t i)
  have fb : Mean.Bounded f := .sum fun k _ => c.bounded k b t
  have fa : m.avg f ≤ δ^2 := by unfold f; rw [Mean.sum]; exact h
  obtain ⟨i,hi⟩ : ∃ i, f i ≤ δ * (2*δ + g i) := by
    by_contra! bad
    have := m.mono (((Mean.Bounded.const _).add gb).const_mul δ) fb (fun i => (bad i).le)
    rw [Mean.const_mul, Mean.add, Mean.const] at this
    nlinarith only [this, fa, mul_nonneg hd.le ga, mul_pos hd hd]
  refine ⟨i, fun _ => ⟨?_, fun k hk => le_trans ?_ hi⟩⟩
  · have : 0 ≤ f i := Finset.sum_nonneg fun _ _ => c.nonneg ..
    exact neg_le_iff_add_nonneg'.mpr (by
      simpa [add_comm] using nonneg_of_mul_nonneg_right (this.trans hi) hd)
  · exact Finset.single_le_sum (fun k _ => c.nonneg k b t i) hk

/-- Closure with zero defects. The global book is common for all tests,
and at each test all defects are zero on the witnessing tuple of local books. -/
theorem close (o : X) (hc : c.SmallLoss) :
    ∃ h : Book X F, Global d h ∧
      ∀ (t : ℕ+) (z : Finset (Spot F)), Enough z →
        ∀ {I : Type} [Finite I] (L : Layout X I) (T : I → F), T ≠ 0 → Integral T →
          ∃ p : Quotes F X,
            (∀ v, Thermal d h t v (p v) ∧ Paired d R t v (p v)) ∧
            (0 ≤ ∑ v ∈ z, gap h v (p v) L T) ∧
            ∀ k, c.cost k h p = 0 := by
  let A := ℕ × Finset ℕ+ × Finset D
  let U : Ultrafilter A := Ultrafilter.of atTop
  have above (a : A) : ∀ᶠ b in (U : Filter A), a ≤ b :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  let δ (a : A) : ℝ := 1/(a.1 + 1)
  have hd a : 0 < δ a := by positivity
  have dl : Tendsto δ U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (g := _) (f := fun a : A => a.1)
      (tendsto_atTop.2 fun n => (above (n,∅,∅)).mono fun _ hb => hb.1)
  choose b hb using fun a : A => c.pick_trial hc a.2.2 a.2.1 (δ a ^ 2) (pow_pos (hd a) _)
  let H a := (b a).h
  have ph : ∀ᶠ a in U, Perfect d (Tariff.cold F) (H a) :=
    .of_forall fun a => (b a).hg.perfect
  obtain ⟨h,-,hl⟩ := Perfect.subseq o U ph
  refine ⟨h, Global.of_limit hl (.of_forall fun a => (b a).hg), ?_⟩
  intro t z hz I _ L T ht hi
  choose i hs using fun a =>
    c.pick_sample o a.2.2 (b a) t (δ a) (hd a) hz L ht hi
  let P a := (b a).quotes t (i a)
  have th v : ∀ᶠ a in U, Thermal d (H a) t v (P a v) :=
    .of_forall fun a => ((b a).market t).thermal v (i a)
  have pp v : ∀ᶠ a in U, Perfect d (v.rate t) (P a v) :=
    (th v).mono fun _ hv => hv.perfect
  choose p _ pl using fun v => Perfect.subseq o U (pp v)
  refine ⟨p, fun v => ⟨Thermal.of_limit hl (pl v) (th v), Pairs.of_limit (pl v) (pp v)
    (.of_forall fun a => ((b a).market t).extra v (i a))⟩, ?_⟩
  have test := tendsto_finsetSum z fun v _ => tendsto_gap hl (pl v) ph (pp v) L T
  have low : ∀ᶠ a in U, (∑ k ∈ a.2.2, c.loss (b a) t k) ≤ δ a ^ 2 :=
    (above (0,{t},∅)).mono fun a ha => hb a t (ha.2.1 (Finset.mem_singleton_self t))
  constructor
  · simpa only [mul_zero,neg_zero] using le_of_tendsto_of_tendsto
      (dl.const_mul 2).neg test (low.mono fun a ha => (hs a ha).1)
  intro k
  have cc := c.continuous k hl pl (ph.mono fun _ hp => hp.toGeneral)
    (fun v => (pp v).mono fun _ hp => hp.toGeneral)
  apply le_antisymm _ (ge_of_tendsto cc (.of_forall fun a => c.nonneg k (b a) t (i a)))
  have le := le_of_tendsto_of_tendsto cc (dl.mul ((dl.const_mul 2).add test))
    ((low.and (above (0,∅,{k}))).mono fun a ha =>
      (hs a ha.1).2 k (ha.2.2.2 (Finset.mem_singleton_self k)))
  simpa only [zero_mul] using le

end Defects
end OAI.NumberTheory.BSD.C02.Rot.Extract

namespace OAI.NumberTheory.BSD.C02.Rot.Extract
open scoped BigOperators
open Function
open EllipticRank.Inv.Palette

/-! ## Shared resampling inequality -/

def Quad {X : Type} (f : X → X → ℝ) : Prop :=
  ∀ a b c d, f a d + f b c ≤ (f a b + f c d) + (f a c + f b d)

lemma expect_comp {X : Type} [Fintype X] (h : X → ℝ) (p : Equiv.Perm X) :
    (𝔼 x, h (p x)) = 𝔼 x, h x :=
  Fintype.expect_equiv p _ _ fun _ => rfl

private theorem quad_cost {X : Type} [Fintype X] (f : X → X → ℝ) (hf : Quad f)
    (p q : Equiv.Perm X) (hp : Involutive p) (comm : ∀ x, p (q x) = q (p x)) :
    (𝔼 x, f x (q (p x))) ≤ (𝔼 x, f x (p x)) + (𝔼 x, f x (q x)) := by
  have h := Finset.expect_le_expect (s := Finset.univ) (fun x _ => hf x (p x) (q x) (q (p x)))
  have h1 := expect_comp (fun x => f x (q (p x))) p
  simp only [hp _] at h1
  have h2 := expect_comp (fun x => f x (p x)) q
  simp only [comm] at h2
  simp only [Finset.expect_add_distrib, h1, h2, expect_comp (fun x => f x (q x)) p] at h
  linarith only [h]

variable {A J : Type} [DecidableEq J]


local notation "X" => (J → A)

private def exchange (s : Finset J) (p : X × X) : X × X :=
  (fun i => if i ∈ s then p.2 i else p.1 i, fun i => if i ∈ s then p.1 i else p.2 i)

private lemma exchange_inv (s : Finset J) : Involutive (exchange (A := A) s) := by
  intro p; ext i <;> by_cases h : i ∈ s <;> simp [exchange,h]

variable [Fintype A] [Fintype J]

/-- Whole-string cost of resampling. -/
def full (f : X → X → ℝ) : ℝ :=
  𝔼 x, 𝔼 y, f x y

/-- Single-coordinate cost of resampling. -/
def part (f : X → X → ℝ) (i : J) : ℝ :=
  𝔼 x, 𝔼 y : X, f x (update x i (y i))
  -- second string y

theorem resample (f : X → X → ℝ) (hq : Quad f) (h0 : ∀ x, f x x = 0) :
    full f ≤ ∑ i, part f i := by
  let cost s := 𝔼 p : X × X, f p.1 (exchange s p).1
  have single i : cost {i} = part f i := by
    rw [show cost {i} = _ from expect_prod _]
    refine Finset.expect_congr rfl fun x _ => Finset.expect_congr rfl fun y _ =>
      congrArg (f x) (funext fun k => ?_)
    by_cases h : k = i <;> simp [exchange,h]
  suffices ∀ s : Finset J, cost s ≤ ∑ i ∈ s, part f i by
    simpa [cost, expect_prod, exchange, full] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [cost, exchange, h0]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← single i]
    apply le_trans _ (add_le_add le_rfl ih)
    have mul (p : X × X) :
        exchange (insert i s) p = exchange s (exchange {i} p) := by
      ext j <;> by_cases h : j = i
      all_goals simp [exchange, h, hi]
    unfold cost
    simp_rw [mul]
    apply quad_cost (fun p q => f p.1 q.1) (fun _ _ _ _ => hq ..)
      (exchange_inv {i}).toPerm (exchange_inv s).toPerm (exchange_inv {i})
    intro p
    change exchange {i} (exchange s p) = exchange s (exchange {i} p)
    ext j <;> by_cases h : j = i
    all_goals simp [exchange, h, hi]

lemma fixed_le (f : X → X → ℝ) (hf : ∀ x y, 0 ≤ f x y) (i : J) (a b : A) :
    (𝔼 x, f (update x i a) (update x i b)) ≤
      (Fintype.card A : ℝ)^2 * part f i := by
  have : Nonempty A := ⟨a⟩
  unfold part
  simp_rw [fun x => expect_coord («X» := fun _ => A) i (fun b => f x (update x i b))]
  conv => rhs; arg 2; rw [expect_update _ i]
  simp only [update_idem]
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro x _
  rw [sq, mul_assoc]
  conv => rhs; arg 2; rw [Finset.mul_expect]
  simp only [Fintype.card_mul_expect]
  apply le_trans _ (Finset.single_le_sum
    (fun _ _ => Finset.sum_nonneg fun _ _ => hf ..) (Finset.mem_univ a))
  exact Finset.single_le_sum (fun _ _ => hf ..) (Finset.mem_univ b)

lemma resample_defect (d f : X → X → ℝ)
    (hoff : ∀ x y, d x y = ∑ i, d x (update x i (y i)))
    (hq : Quad f) (h0 : ∀ x, f x x = 0) :
    (∑ i, part (fun x y => d x y - f x y) i) ≤ full (fun x y => d x y - f x y) := by
  simp only [part, full, Finset.expect_sub_distrib, Finset.sum_sub_distrib]
  refine sub_le_sub (le_of_eq ?_) (resample f hq h0)
  conv => rhs; arg 2; ext x; arg 2; ext y; rw [hoff x y]
  simp only [Finset.expect_sum_comm]

end OAI.NumberTheory.BSD.C02.Rot.Extract
