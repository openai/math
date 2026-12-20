module

public import OAI.NumberTheory.BSD.C02.Courier.API
public import OAI.NumberTheory.BSD.C02.Charge.RowFacts
public import OAI.NumberTheory.BSD.C02.Chime.Echo
public import OAI.NumberTheory.BSD.C02.Courier.Copy
public import OAI.NumberTheory.BSD.C02.Chime.API
import OAI.NumberTheory.BSD.C02.Courier.Pack
import OAI.NumberTheory.BSD.C02.Courier.Ledger
import OAI.NumberTheory.BSD.C02.Courier.Shell

noncomputable section

namespace OAI.NumberTheory.BSD.C02.Courier

open Cart RankCircuits Momentum MeasureTheory Filter Topology
open scoped NumberField RealInnerProductSpace

/-! ## Arithmetic of the value function -/

section Debt

variable {p : Nat.Primes} {S : Set Plane} {g j f : Plane → ℝ} {x y z : Plane}

/-- Increment to buy depth f given g. -/
def debt (g f : Plane → ℝ) : ℝ := ∫ q, ((f q)⁺ - (g q)⁺)⁺ ∂Λ Plane

lemma debt_nonneg : 0 ≤ debt g f := integral_nonneg fun _ => posPart_nonneg _

lemma debt_indicator (hs : MeasurableSet S) (g f : Plane → ℝ) :
    debt g (S.indicator f) = ∫ q in S, (f q - (g q)⁺)⁺ ∂Λ Plane := by
  rw [← integral_indicator hs]
  exact integral_congr_ae (.of_forall fun q => by
    beta_reduce
    by_cases h : q ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      rcases le_total 0 (f q) with s|s
      · rw [posPart_of_nonneg s]
      rw [posPart_eq_zero.mpr s, posPart_eq_zero.mpr (sub_nonpos.mpr (posPart_nonneg _)),
        posPart_eq_zero.mpr (sub_nonpos.mpr (s.trans (posPart_nonneg _)))]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, posPart_zero,
        posPart_eq_zero.mpr (sub_nonpos.mpr (posPart_nonneg _))])

/-- Copy price, from depth g available for all coordinates
and j available on the selected branch. -/
def toll (γ : ℝ) (m : ℕ) (g j f : Plane → ℝ) : ℝ :=
  γ * debt g f + m * debt j f

lemma toll_add (γ δ : ℝ) (m : ℕ) (g j f : Plane → ℝ) :
    toll (γ+δ) m g j f = toll γ m g j f + δ * debt g f := by
  unfold toll; ring

lemma toll_indicator (hs : MeasurableSet S) (γ : ℝ) (m : ℕ)
    (hg : Costed g) (hj : Costed j) (hf : IntegrableOn f S (Λ Plane)) :
    toll γ m g j (S.indicator f) =
      ∫ q in S, γ * (f q - (g q)⁺)⁺ + m * (f q - (j q)⁺)⁺ ∂Λ Plane := by
  have i {g} (h : Costed g) (c : ℝ) :
      IntegrableOn (fun q => c * (f q - (g q)⁺)⁺) S (Λ Plane) :=
    (hf.integrable.sub h.integrable.integrableOn).pos_part.const_mul _
  rw [integral_add (i hg γ) (i hj m), integral_const_mul, integral_const_mul, toll,
    debt_indicator hs, debt_indicator hs]

/-- Displacement profile. -/
def route (S : Set Plane) (x y : Plane) : Plane → ℝ :=
  S.indicator fun q => ⟪y-x,q⟫

lemma costed_indicator (hs : MeasurableSet S) (hf : IntegrableOn f S (Λ Plane)) :
    Costed (S.indicator f) :=
  ((integrable_indicator_iff hs).mpr hf).pos_part

lemma costed_route (hS : Shell p S) (x y : Plane) : Costed (route S x y) :=
  costed_indicator hS.measurableSet (hS.integrableOn_inner _)

/-! ### Subdivision -/

def leftover (S : Set Plane) (x y : Plane) (g : Plane → ℝ) : Plane → ℝ :=
  S.indicator fun q => (g q)⁺ + ⟪x-y,q⟫

lemma costed_leftover (hS : Shell p S) (hg : Costed g) (x y : Plane) :
    Costed (leftover S x y g) :=
  costed_indicator hS.measurableSet <|
    (hg.integrable.integrableOn.integrable.add (hS.integrableOn_inner _))

lemma le_leftover : ∀ᵐ q ∂Λ Plane,
    leftover S x y g q ≤ ((g q)⁺ + ⟪x-y,q⟫)⁺ :=
  .of_forall fun _ =>
    Set.indicator_apply_le' (fun _ => le_posPart _) (fun _ => posPart_nonneg _)

lemma debt_mid (hS : Shell p S) (hg : Costed g) (h : z - x = y - z) :
    debt g (route S x z) + debt (leftover S x z g) (route S z y) =
      debt g (route S x y) := by
  have i {g} (hg : Costed g) (x : Plane) :
      IntegrableOn (fun q => (⟪x,q⟫ - (g q)⁺)⁺) S (Λ Plane) :=
    ((hS.integrableOn_inner _).integrable.sub hg.integrable.integrableOn).pos_part
  simp only [route, debt_indicator hS.measurableSet]
  rw [← integral_add (i hg _) (i (costed_leftover hS hg x z) _)]
  refine setIntegral_congr_fun hS.measurableSet fun q hq => ?_
  rw [leftover, Set.indicator_of_mem hq, ← neg_sub z x, inner_neg_left,
    ← sub_add_sub_cancel y z x, inner_add_left, h]
  simp only [posPart_def]
  grind


lemma toll_mid (hS : Shell p S) (hg : Costed g) (hj : Costed j)
    (γ : ℝ) (m : ℕ) (h : z - x = y - z) :
    toll γ m g j (route S x z) +
      toll γ m (leftover S x z g) (leftover S x z j) (route S z y) =
    toll γ m g j (route S x y) := by
  rw [toll,toll,toll, add_add_add_comm, ← mul_add, ← mul_add,
    debt_mid hS hg h, debt_mid hS hj h]

/-- Excess due to missed saving when f > 2^n log p. -/
def excess (p : Nat.Primes) (n m : ℕ) (f : Plane → ℝ) : ℝ :=
  m * ∫ q, ((f q)⁺ - 2^n * Real.log p.val)⁺ ∂Λ Plane

lemma excess_mid (p : Nat.Primes) (S : Set Plane) (n m : ℕ) (h : z - x = y - z) :
    excess p n m (route S x z) + excess p n m (route S z y) =
      excess p (n+1) m (route S x y) := by
  rw [excess, excess, excess, route, route, route, h, ← mul_add, ← two_mul,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun q => ?_)
  have eq (r : ℝ) : 2 * r⁺ = (2*r)⁺ := by
    simp only [posPart_def]; grind
  beta_reduce
  rw [eq, mul_sub, eq,
    pow_succ', ← mul_assoc]
  rw [← sub_add_sub_cancel y z x, h]
  by_cases hq : q ∈ S <;> simp [hq, two_mul, inner_add_left]


lemma excess_tendsto (p : Nat.Primes) (m : ℕ) (hf : Costed f) :
    Tendsto (fun n => excess p n m f) atTop (𝓝 0) := by
  have p0 : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have t := tail hf (w := fun n _ => 2^n * Real.log p.val)
    (fun _ => aestronglyMeasurable_const) (fun _ _ => by positivity)
    (.of_forall fun _ =>
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const p0)
  simpa [excess] using t.const_mul (m:ℝ)

end Debt

/-! ## Power cancellation -/

variable {p : Nat.Primes} {S : Set Plane} {x y : Plane} {n k m M B : ℕ} {γ : ℝ}
variable [Timbre] [RunFacts]
variable {α : Type} [Finite α] {C : Cart p α}

private lemma cancel [Chime.API] [Nonempty α] {D : Cart p α} {t : ℝ}
    (hn : 0 < n)
    (h : (∑ i, C.pull (fun a : Fin n → α => a i)).Pays
      (∑ i, D.pull (fun a => a i)) (n * t)) : C.Pays D t := by
  have := Fin.pos_iff_nonempty.mp hn
  rw [pays_iff] at h ⊢
  have cash (X : Type) :
      (∏ _ : Fin n, Bell.cash t) = (Bell.cash (n*t) : Bell p (X → Cp p)) := by
    rw [← Bell.cash_sum]
    simp
  simp only [run_sum, run_pull] at h
  apply Bell.cancel_pi (ι := Fin n)
  simpa only [map_mul, Finset.prod_mul_distrib, Bell.pull_cash, cash]

variable [Charge]
variable {g j : Plane → ℝ}

/-! ## Pack many copies into a single residue test -/

section Pack

private def code (x : Plane) (p : Nat.Primes) (f : α → ℤ)
    (k : ℕ) (g : Plane → ℝ) : Cart p α :=
  digit x (fun a => (f a : Ainf p)) k g

private lemma code_sum {ι : Type} (s : Finset ι) (f : ι → α → ℤ) (c : ι → ℤ)
    (h : ∀ i, C.Gives (code x p (f i) k g)) :
    C.Gives (code x p (fun a => ∑ i ∈ s, c i * f i a) k g) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, code, Int.cast_zero]
    exact .trans (.held_const (fun _ _ => rfl)) (Charge.digit_const ..).given
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, code, Int.cast_add, Int.cast_mul]
    exact .trans (.join ((h i).trans (Charge.digit_mul _ (c i) ..)) ih) (Charge.digit_add ..)

variable [SenseFacts] [Bell.Charges]

private lemma copyZ (hS : Shell p S) {f : α → ℤ}
    (hx : C.Gives (hold p x f))
    (hc : C.Gives (code x p f k (route S x y))) :
    C.Gives (hold p y (fun a => (f a : ZMod (p.val^k)))) :=
  (hx.join hc).trans (copy hS x y f k).gives.snd

private lemma packed_copy (hS : Shell p S) (hg : Costed g)
    (hB : 0 < B) (hk : B^n ≤ p.val^k)
    (f : α → Fin n → ℤ)
    (small : ∀ a b i, |f b i - f a i| < (p.val : ℤ)^m * B)
    (hx : C.Gives (hold p x f))
    (lo : ∀ i, C.Gives (code x p (fun a => f a i) m (route S x y)))
    (hi : ∀ i, C.Gives (code x p (fun a => f a i) (m+k) g)) :
    C.Pays (hold p y f) ((↑(m+k) : ℝ) * debt g (route S x y)) := by
  have localEq : C.Gives (hold p y (fun a i => (f a i : ZMod (p.val^m)))) :=
    .held_pi fun i => copyZ hS (hx.held fun _ _ e => congrFun e i) (lo i)
  let z a := packed B (f a)
  have test : C.Gives (code x p z (m+k) g) :=
    code_sum _ _ _ hi
  refine ((Charge.digit_pays x _ (m+k) hg (costed_route hS x y)).of_gives test).then_gives ?_
  refine (localEq.inl.held_pair (copyZ hS (f := z)
    (hx.inl.held fun _ _ => congrArg (packed B)) .right)).held fun a b e => ?_
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  exact funext (unpacked hB hk _ _ (small a b) (congrFun e₁) e₂)

end Pack

/-! ## Buy branch and low coordinates -/

variable {K ι : Type} [Field K] [Fintype ι]
  {b : Module.Basis ι ℤ (𝓞 K)} {z : α → 𝓞 K}

omit [Charge] in
private lemma get (h : C.Gives (coords p x b z k g)) (i : ι) :
    C.Gives (code x p (fun a => b.repr (z a) i) k g) :=
  h.snd.pick (Finset.mem_univ i)

private lemma weaken (h : m ≤ k) :
    (coords p x b z k g).Gives (coords p x b z m g) :=
  .add .refl (.sum (fun _ _ => Charge.digit_weaken _ _ h _))

variable [NumberField K] [IsGalois ℚ K] {v : FinEmb K p}

private def purse (v : FinEmb K p) (b : Module.Basis ι ℤ (𝓞 K))
    (k m : ℕ) (x : Plane) (z : α → 𝓞 K) (g j : Plane → ℝ) : Cart p α :=
  coords p x b z k g + branch x v 0 z m j

omit [Timbre] [RunFacts] [Finite α] [Charge] in
private lemma pull {β : Type} (f : β → α) :
    (purse v b k m x z g j).pull f = purse v b k m x (z ∘ f) g j := by
  simp only [purse, coords, pull_add, pull_hold, pull_sum, pull_digit, pull_branch, Function.comp_def]

private lemma discount (hg : Costed g) (hj : Costed j) {f} (hf : Costed f)
    (h : m ≤ k) :
    (purse v b k m x z g j).Pays (coords p x b z m f)
      (toll (Module.finrank ℚ K * (m : ℝ) - m) m g j f + excess p 0 m f) := by
  rw [toll, add_comm (_ * debt g f), add_assoc]
  refine (Charge.branch_pays x v 0 z m hj hf).inr.step ?_
  have H := Charge.branch_discount x v 0 z m b hg hf
  rw [Nat.card_eq_fintype_card, box_degree b, neg_zero, zpow_zero] at H
  rw [excess, pow_zero]
  exact H.of_gives (.join .right (weaken h).inl.inl)

/-- Transport all tests to a new holding, for subdivision. -/
private lemma move (hS : Shell p S) (hg : Costed g) (hj : Costed j) :
    (purse v b k m x z g j + hold p y z).Gives
      (purse v b k m y z (leftover S x y g) (leftover S x y j)) := by
  refine .join (.join .right (.collect fun i _ => ?_)) ?_
  · refine Gives.trans (.join (get (.inl .left) i) ?_)
      (Charge.digit_transport x y _ k hg (costed_leftover hS hg ..) le_leftover)
    exact .held .right (fun _ _ e => by simp only [e])
  · exact .trans (.add .right .refl)
      (Charge.branch_transport x v 0 y z m hj (costed_leftover hS hj ..) le_leftover)

/-! ## Combined payment on parallel boxes -/

variable [SenseFacts] [Bell.Charges]

omit [IsGalois ℚ K] in
private lemma parallel (hS : Shell p S) (hg : Costed g)
    (hB : 0 < B) (hk : B^n ≤ p.val^k)
    (z : Fin n → α → 𝓞 K) (hz : ∀ i, BoxFits b (p.val^m * B) (z i))
    (lo : ∀ i, C.Gives (coords p x b (z i) m (route S x y)))
    (hi : ∀ i, C.Gives (coords p x b (z i) (m+k) g)) :
    C.Pays (∑ i, hold p y (z i))
      (Module.finrank ℚ K * ((m : ℝ) + k) * debt g (route S x y)) := by
  let f (j : ι) (a : α) (i : Fin n) := b.repr (z i a) j
  have small (j) (a a' : α) (i) :
      |f j a' i - f j a i| < (p.val : ℤ)^m * B := by
    obtain ⟨c, h⟩ := hz i j
    simp only [Set.mem_Ico, Nat.cast_mul, Nat.cast_pow] at h
    obtain ⟨_, _⟩ := h a
    obtain ⟨_, _⟩ := h a'
    unfold f; rw [abs_lt]; omega

  have buy (j) : C.Pays (hold p y (f j)) ((↑(m+k) : ℝ) * debt g (route S x y)) :=
    packed_copy hS hg hB hk (f j) (small j)
      (.held_pi fun i => (lo i).fst.held (fun _ _ e => congrArg (fun a => b.repr a j) e))
      (fun i => get (lo i) j)
      (fun i => get (hi i) j)

  have H := Pays.collect (s := Finset.univ) fun j _ => buy j
  rw [Finset.sum_const, Finset.card_univ, box_degree b, nsmul_eq_mul, Nat.cast_add,
    ← mul_assoc] at H
  refine H.gives (.collect fun i _ =>
    (hold_pi p y (fun a j => f j a)).given.held (fun a a' e => ?_))
  exact b.repr.injective (Finsupp.ext fun j => congrFun (congrFun e j) i)

/-! ## Single step and subdivision -/

omit [Timbre] [RunFacts] [Charge] [SenseFacts] [Bell.Charges] in
private lemma expense {d : ℕ} {f : Plane → ℝ} {a : ℝ}
    (bound : n * (d * (m : ℝ) - m) + d * ((m : ℝ) + k) ≤ n * γ) :
    n * (toll (d * (m : ℝ) - m) m g j f + a) + d * ((m : ℝ) + k) * debt g f ≤
      n * (toll γ m g j f + a) := by
  unfold toll
  rw [add_assoc, add_assoc (_ * debt g f), mul_add, add_right_comm, ← mul_assoc,
    ← add_mul, mul_add _ (γ * _), ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right bound debt_nonneg) le_rfl

variable [Chime.API]

section Step
variable [Nonempty α]
variable (hS : Shell p S)
  (hn : 0 < n) (hB : 0 < B) (hk : B^n ≤ p.val^k)
  (bound : n * (Module.finrank ℚ K * (m : ℝ) - m) +
    Module.finrank ℚ K * ((m : ℝ) + k) ≤ n * γ)
  (hz : BoxFits b (p.val^m * B) z)
include hS hn hB hk bound hz

private lemma single (hg : Costed g) (hj : Costed j) :
    (purse v b (m+k) m x z g j).Pays (hold p y z)
      (toll γ m g j (route S x y) + excess p 0 m (route S x y)) := by
  let e (i : Fin n) (a : Fin n → α) := a i
  apply cancel hn
  simp only [pull, pull_hold]
  have H := Pays.sum (s := Finset.univ) (fun i _ =>
    discount (b := b) (v := v) (x := x) (z := z ∘ e i) hg hj (costed_route hS x y)
      (Nat.le_add_right m k))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
  refine Pays.mono (H.step (parallel (m := m) (x := x) hS hg hB hk (fun i => z ∘ e i)
    (fun i => hz.comp (e i)) ?_ ?_)) (expense bound)
  · exact fun i => Gives.right.pick (Finset.mem_univ i)
  · exact fun i => (Gives.left.pick (Finset.mem_univ i)).fst

private lemma subdivide (hg : Costed g) (hj : Costed j) (r : ℕ) :
    (purse v b (m+k) m x z g j).Pays (hold p y z)
      (toll γ m g j (route S x y) + excess p r m (route S x y)) := by
  induction r generalizing x y g j with
  | zero => exact single hS hn hB hk bound hz hg hj
  | succ r ih =>
    let u := midpoint ℝ x y
    have e : u - x = y - u := by
      simp [u, midpoint_sub_left, right_sub_midpoint]
    rw [← toll_mid hS hg hj γ m e, ← excess_mid p S r m e, add_add_add_comm]
    exact (ih hg hj).step
      ((ih (costed_leftover hS hg x u) (costed_leftover hS hj x u)).of_gives
        (move hS hg hj))

private lemma send (hg : Costed g) (hj : Costed j) :
    (purse v b (m+k) m x z g j).Pays (hold p y z)
      (toll γ m g j (route S x y)) := by
  rw [← add_zero (toll ..)]
  exact .of_tendsto ((excess_tendsto p m (costed_route hS x y)).const_add _)
    (.of_forall (subdivide hS hn hB hk bound hz hg hj))

end Step

lemma wallet (hS : Shell p S) (v : FinEmb K p)
    (b : Module.Basis ι ℤ (𝓞 K)) (hM : 0 < M) (dvd : p.val ^ m ∣ M)
    (x y : Plane) (hg : Costed g) (hj : Costed j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ k, ∀ {α : Type} [Finite α] [Nonempty α] {z : α → 𝓞 K}, BoxFits b M z →
      (coords p x b z k g + branch x v 0 z m j).Pays (hold p y z)
        (ε + ∫ q in S,
          boxWeight p (Module.finrank ℚ K) M m * (⟪y - x, q⟫ - (g q)⁺)⁺ +
          m * (⟪y - x, q⟫ - (j q)⁺)⁺ ∂Λ Plane) := by
  let cost := debt g (route S x y)
  have c : 0 < cost + 1 := add_pos_of_nonneg_of_pos debt_nonneg zero_lt_one
  have d := div_pos hε c
  obtain ⟨B,n,k,hn,hB,rfl,hk,bound⟩ := pack_params (Module.finrank ℚ K) hM dvd d
  refine ⟨m+k, fun hz => Pays.mono (send hS hn hB hk bound hz hg hj) ?_⟩
  rw [← toll_indicator hS.measurableSet _ m hg hj (hS.integrableOn_inner _),
    toll_add, add_comm]
  exact add_le_add ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) d.le).trans
    (div_mul_cancel₀ ε c.ne').le) le_rfl

end OAI.NumberTheory.BSD.C02.Courier

namespace OAI.NumberTheory.BSD.C02.Courier

open RankCircuits Momentum MeasureTheory Filter Cart
open scoped NumberField RealInnerProductSpace

variable {p : Nat.Primes} {S : Set Plane}
variable {α : Type} [Finite α] {x y : Plane}

/-! ## Market costs -/

lemma dist_antipode (x : Plane) : dist x (-x) = 2 * ‖x‖ := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ x, norm_smul]
  norm_num

section Safety
variable [Timbre] [RunFacts] [Chime.API]

lemma upper [Charge] (C : Cart p α) : C.run.Upper := by
  have h (x) {X : Type} (f : α → X) : (hold p x f).run.Upper := by
    rw [run_hold]; exact Bell.upper_record ..
  induction C using Cart.induction with
  | zero => rw [run_zero]; exact Bell.upper_one
  | add _ _ h i => rw [run_add]; exact h.mul i
  | hold x f => exact h x f
  | digit x f k u =>
    by_cases hu : Costed u
    · exact (h x f).of_pays ⟨_, ((Charge.digit_pays x f k Costed.zero hu).of_gives
        (Charge.digit_zero ..).given).run_le⟩
    · rw [(Charge.digit_default x f k hu).eq]; exact h x f
  | branch x v j f k u =>
    by_cases hu : Costed u
    · exact (h x f).of_pays ⟨_, ((Charge.branch_pays x v j f k Costed.zero hu).of_gives
        (Charge.branch_zero ..).given).run_le⟩
    · rw [(Charge.branch_default x v j f k hu).eq]; exact h x f

variable {X : Type} {f : α → X}

lemma safe [Charge] (hf : Function.Injective f) {C : Cart p α}
    (h : C.Gives (hold p x f)) : C.run.Safe := by
  have h' := h.trans (hold_id hf).gives
  rw [Gives, run_hold] at h'
  exact ⟨(Bell.safe_id_record ..).lower.mono h', upper C⟩

variable [Nonempty α]

lemma cost_hold (μ : Bell.Market p) (hf : Function.Injective f) (x : Plane) :
    μ.cost (hold p x f).run = 0 := by
  rw [(hold_id hf).eq, run_hold, μ.cost_record]

lemma cost_pair (μ : Bell.Market p) (hf : Function.Injective f) (x y : Plane) :
    μ.cost (hold p x f + hold p y f).run = dist x y * Real.log (Nat.card α) := by
  rw [run_add, (hold_id hf).eq, (hold_id hf).eq, run_hold, run_hold, μ.cost_pair, rho_loc]

end Safety

variable {P Q : Mail} {m : ℕ} {g : Plane → ℝ}

/-! ## Relative supports -/

private def relative (S : Set Plane) (x : Plane) (f : Plane → ℝ) : Plane → ℝ :=
  S.indicator fun q => f q - ⟪x, q⟫

private lemma relative_sup {a b c : Plane → ℝ} (h : ∀ q, c q = max (a q) (b q)) :
    relative S x c = relative S x a ⊔ relative S x b := by
  ext q
  rw [Pi.sup_apply]
  by_cases hq : q ∈ S <;> simp [relative, hq, h, max_sub_sub_right]

private lemma relative_le {f g : Plane → ℝ} (h : ∀ q, f q = ⟪y, q⟫ + (g q)⁺) :
    ∀ᵐ q ∂Λ Plane, relative S x f q ≤ ((g q)⁺ + ⟪y-x, q⟫)⁺ :=
  .of_forall fun q => Set.indicator_apply_le'
    (fun _ => by rw [h, add_comm, add_sub_assoc, inner_sub_left]; exact le_posPart _)
    (fun _ => posPart_nonneg _)

variable (hS : Shell p S)
include hS

private lemma costed_low (P : Mail) : Costed (relative S x P.low) :=
  costed_indicator hS.measurableSet
    ((P.integrableOn_low hS).integrable.sub (hS.integrableOn_inner _))

private lemma costed_high (hp : P.On S) : Costed (relative S x P.high) :=
  costed_indicator hS.measurableSet
    ((hp.integrableOn_high hS).integrable.sub (hS.integrableOn_inner _))

/-! ## Increment calculations -/

private lemma inc_hold (hp : P.On S) (y : Plane) (γ : ℝ) (m : ℕ) :
    (P.join (.hold y)).bill S γ m - P.bill S γ m =
      ∫ q in S,
        γ * (⟪y - P.anchor, q⟫ - (relative S P.anchor P.low q)⁺)⁺ +
        m * (⟪y - P.anchor, q⟫ - (relative S P.anchor P.high q)⁺)⁺ ∂Λ Plane := by
  rw [Mail.bill_join hS hp (Mail.on_hold y)]
  refine setIntegral_congr_fun hS.measurableSet fun q hq => ?_
  simp only [Mail.low, Mail.high, relative, Set.indicator_of_mem hq, inner_sub_left,
    posPart_of_nonneg (sub_nonneg.mpr (P.anchor_low q)),
    posPart_of_nonneg (sub_nonneg.mpr (P.anchor_high q)),
    sub_sub_sub_cancel_right]

private lemma inc_mark (hp : P.On S) (hq : (Mail.mark y g).On S) (γ : ℝ) (m : ℕ) :
    (P.join (.mark y g)).bill S γ m - (P.join (.hold y)).bill S γ m =
      m * (∫ q, ((g q)⁺ - (relative S y P.high q)⁺)⁺ ∂Λ Plane) := by
  rw [Mail.bill_sub hS (hp.join hq) (hp.join (Mail.on_hold y))]
  simp only [Mail.low, Mail.high, sub_self, mul_zero, zero_add]
  rw [integral_const_mul, ← integral_indicator hS.measurableSet]
  have id (a b c : ℝ) : max a (b + c⁺) - max a b = (c⁺ - (a-b)⁺)⁺ := by
    simp only [posPart_def]
    grind
  congr 1
  refine integral_congr_ae (.of_forall fun q => ?_)
  beta_reduce
  by_cases h : q ∈ S
  · rw [relative, Set.indicator_of_mem h, Set.indicator_of_mem h, id]
  · simp [relative, h, posPart_eq_zero.mpr (((Mail.on_mark ..).mp hq).1 q h)]

omit hS

/-! ## Obtaining probes on relative supports -/

variable [Timbre] [RunFacts] [Charge]
variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {v : FinEmb K p} {z : α → 𝓞 K} {C : Cart p α}

private lemma anchor (P : Mail) : (P.cart v z m).Gives (hold p P.anchor z) := by
  induction P with
  | hold => rw [Mail.anchor, Mail.cart]; exact .refl
  | mark => rw [Mail.anchor, Mail.cart]; exact Charge.branch_hold ..
  | join _ _ ih => rw [Mail.anchor, Mail.cart]; exact ih.inl

include hS

private lemma gives_low (f : 𝓞 K → Ainf p) (k : ℕ)
    (h : C.Gives (P.cart v z m)) (hx : C.Gives (hold p x z)) :
    C.Gives (digit x (f ∘ z) k (relative S x P.low)) := by
  have digit (R : Mail) (r : C.Gives (R.cart v z m))
      (e : ∀ q, R.low q = ⟪R.anchor, q⟫) :
      C.Gives (digit x (f ∘ z) k (relative S x R.low)) := by
    refine Gives.trans (.join ?_ (hx.held (fun _ _ => congrArg f)))
      (Charge.digit_transport R.anchor x (f ∘ z) k Costed.zero (costed_low hS R)
        (relative_le (by simp [e])))
    exact ((r.trans (anchor R)).held (fun _ _ => congrArg f)).trans
      (Charge.digit_zero ..).given
  induction P with
  | hold | mark => exact digit _ h (by simp [Mail.low, Mail.anchor])
  | join P Q i j =>
    rw [relative_sup (a := P.low) (b := Q.low) (by intro; rw [Mail.low])]
    rw [Mail.cart] at h
    exact ((i h.fst).join (j h.snd)).trans (Charge.digit_sup x _ k
      (costed_low hS P) (costed_low hS Q)).given

private lemma gives_high (hp : P.On S)
    (h : C.Gives (P.cart v z m)) (hx : C.Gives (hold p x z)) :
    C.Gives (branch x v 0 z m (relative S x P.high)) := by
  induction P with
  | hold y =>
    rw [Mail.cart] at h
    exact ((h.trans (Charge.branch_zero ..).given).join hx).trans
      (Charge.branch_transport y v 0 x z m Costed.zero (costed_high hS hp)
        (relative_le (by simp [Mail.high])))
  | mark y g =>
    rw [Mail.cart] at h
    exact (h.join hx).trans (Charge.branch_transport y v 0 x z m
      ((Mail.on_mark ..).mp hp).2 (costed_high hS hp)
      (relative_le (by simp [Mail.high])))
  | join P Q i j =>
    rw [relative_sup (a := P.high) (b := Q.high) (by intro; rw [Mail.high])]
    rw [Mail.cart] at h
    obtain ⟨p₁, p₂⟩ := Mail.on_join.mp hp
    exact ((i p₁ h.fst).join (j p₂ h.snd)).trans (Charge.branch_sup x v 0 z m
      (costed_high hS p₁) (costed_high hS p₂)).given

/-! ## Contextual payments -/

variable [SenseFacts] [Bell.Charges] [Chime.API] [Nonempty α]
variable (v) {ι : Type} {b : Module.Basis ι ℤ (𝓞 K)}
variable {M : ℕ} (hM : 0 < M) (dvd : p.val ^ m ∣ M)
include hM dvd

local notation "γ" => boxWeight p (Module.finrank ℚ K) M m

section Fits
variable (hz : BoxFits b M z)
include hz

private lemma pay_hold (hp : P.On S) (y : Plane) :
    (P.cart v z m).Pays (hold p y z)
      ((P.join (.hold y)).bill S γ m - P.bill S γ m) := by
  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  rw [inc_hold hS hp]
  refine .of_eps fun ε he => ?_
  obtain ⟨k, h⟩ := wallet hS v b hM dvd P.anchor y (costed_low hS (x := P.anchor) P)
    (costed_high hS (x := P.anchor) hp) he
  rw [add_comm]
  have hx := anchor (v := v) (z := z) (m := m) P
  exact (h hz).of_gives (.join (.join hx (.collect fun i _ =>
    gives_low hS (fun a => (b.repr a i : Ainf p)) k .refl hx)) (gives_high hS hp .refl hx))

lemma mail_pays (hp : P.On S) (hq : Q.On S) :
    (P.cart v z m).Pays (Q.cart v z m)
      ((P.join Q).bill S γ m - P.bill S γ m) := by
  induction Q generalizing P with
  | hold y => rw [Mail.cart]; exact pay_hold hS v hM dvd hz hp y
  | mark y g =>
    rw [Mail.cart,
      ← sub_add_sub_cancel _ ((P.join (.hold y)).bill S γ m), add_comm, inc_mark hS hp hq]
    exact (pay_hold hS v hM dvd hz hp y).step
      ((Charge.branch_pays y v 0 z m (costed_high hS hp) ((Mail.on_mark ..).mp hq).2).of_gives
        (gives_high hS hp .left .right))
  | join Q R i j =>
    obtain ⟨hq', hr⟩ := Mail.on_join.mp hq
    rw [Mail.cart, ← Mail.bill_join_assoc,
      ← sub_add_sub_cancel _ ((P.join Q).bill S γ m), add_comm (_ - _)]
    have h := j (hp.join hq') hr
    rw [Mail.cart] at h
    exact (i hp hq').step_join h

end Fits

/-! ## Exact cost -/

variable (μ : Bell.Market p) (hz : BoxFull b M z)
include hz

private lemma cost_inc (hp : P.On S) (hq : Q.On S) :
    μ.cost (Q.cart v z m).run ≤ μ.cost (P.cart v z m).run +
      ((P.join Q).bill S γ m - P.bill S γ m) :=
  μ.cost_bound (safe hz.inj (anchor Q)) (safe hz.inj (anchor P))
    (mail_pays hS v hM dvd hz.fits hp hq).run_le

lemma cost_mail (hp : P.On S) :
    μ.cost (P.cart v z m).run = P.bill S γ m := by
  apply le_antisymm
  · have h := cost_inc hS v hM dvd μ hz (Mail.on_hold P.anchor) hp
    rwa [Mail.cart, cost_hold μ hz.inj, Mail.bill_join_anchor,
      Mail.bill_hold hS, sub_zero, zero_add] at h

  have : Finite ι := Module.Finite.finite_basis b
  let := Fintype.ofFinite ι
  have card : Real.log (Nat.card α) = (γ + m) * Real.log p.val := by
    have lp : 0 < Real.log p.val := Real.log_pos (by exact_mod_cast p.property.one_lt)
    rw [hz.card, Nat.card_eq_fintype_card, box_degree b, Nat.cast_pow, Real.log_pow,
      boxWeight, sub_add_cancel, div_mul_cancel₀ _ lp.ne']
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨x, hx⟩ := Mail.exists_saturated hS hp γ m he
  have h := cost_inc hS v hM dvd μ hz hp ((Mail.on_hold x).join (Mail.on_hold (-x)))
  rw [Mail.cart, Mail.cart, Mail.cart, cost_pair μ hz.inj, card,
    dist_antipode, mul_comm, mul_assoc] at h
  exact close h hx
where
  close {a b c d e : ℝ} (h : a ≤ b + (c-d)) (i : c ≤ a + e) : d ≤ b + e := by
    linarith

end OAI.NumberTheory.BSD.C02.Courier

namespace OAI.NumberTheory.BSD.C02.Courier
open RankCircuits Momentum MeasureTheory Filter Topology
open scoped RealInnerProductSpace
open Cart RingPrism

variable {p : Nat.Primes} {S : Set Plane} {x y : Plane} {k : ℕ}
variable {α X ι ι' : Type} {f : α → X → ℤ}
variable {P : RingPrism p}
variable {r : ι → P.Row (X → P.R)} {r' : ι' → P.Row (X → P.R)}
  {d : Plane → ι → ℝ} {d' : Plane → ι' → ℝ}

private def res (p : Nat.Primes) (k : ℕ) (f : α → X → ℤ) (a : α) (i : X) :
    ZMod (p.val^k) := f a i

private lemma injective (hf : Function.Bijective (res p k f)) :
    Function.Injective f := fun _ _ e => hf.1 <| by ext i; simp [res, e]

/-! ## Profiles on one shell -/

private def OK (S : Set Plane) (d : Plane → ι → ℝ) : Prop :=
  ∀ i, IntegrableOn (fun q => d q i) S (Λ Plane)

private def extn (S : Set Plane) (d : Plane → ι → ℝ) (q : Plane) (i : ι) : ℝ :=
  S.indicator (fun v => d v i) q

private lemma extn_mem {q} (h : q ∈ S) : extn S d q = d q :=
  funext fun _ => Set.indicator_of_mem h _

private lemma extn_zero {q} (h : q ∉ S) : extn S d q = 0 :=
  funext fun _ => Set.indicator_of_notMem h _

private lemma OK.const {a : Plane → ℝ} (ha : IntegrableOn a S (Λ Plane)) :
    OK S (fun q (_ : ι) => a q) := fun _ => ha

private lemma OK.add (hd : OK S d) {a : Plane → ℝ} (ha : IntegrableOn a S (Λ Plane)) :
    OK S (fun q i => d q i + a q) :=
  fun _ => (hd _).integrable.add ha

private lemma OK.elim (hd : OK S d) (hd' : OK S d') :
    OK S (fun q => Sum.elim (d q) (d' q)) := by
  rintro (i | i)
  · exact hd i
  · exact hd' i

private lemma col_empty (a : Empty → P.Row (X → P.R)) (b : Empty → ℝ)
    (r : ι → P.Row (X → P.R)) (d : ι → ℝ) :
    P.col (Sum.elim a r) (Sum.elim b d) = P.col r d := by
  have e t : P.snapKer (Sum.elim a r) (Sum.elim b d) t = P.snapKer r d t := by
    ext
    simp [snapKer, mem_rowKer]
  simp only [col, e]

variable (hS : Shell p S)
include hS

private lemma OK.costed (hd : OK S d) (i) :
    Costed (fun q => extn S d q i) :=
  costed_indicator hS.measurableSet (hd i)

variable [Timbre]

private lemma OK.col [Charge] [Finite ι] (hd : OK S d) (r : ι → P.Row (X → P.R)) :
    IntegrableOn (fun q => P.col r (d q)) S (Λ Plane) :=
  (Charge.integrable_col P r (extn S d) (hd.costed hS)).integrableOn.integrable.congr
    ((ae_restrict_mem hS.measurableSet).mono fun _ h => congrArg _ (extn_mem h))

private lemma OK.col2 [Charge] [Finite X] [Finite ι] [Finite ι']
    (hd : OK S d) (hd' : OK S d') {w} (hw : IntegrableOn w S (Λ Plane)) :
    IntegrableOn (fun q => P.col2 k r (d q) r' (d' q) (w q)) S (Λ Plane) :=
  (hd.elim ((hd'.add hw).elim (.const hw))).col hS _

/-! ## Row increment and transport -/

variable [Fintype ι] [Fintype ι']

omit hS [Timbre] in
private lemma cartRows_elim :
    P.cartRows S x f (Sum.elim r r') (fun q => Sum.elim (d q) (d' q)) =
      P.cartRows S x f r d + P.cartRows S x f r' d' := by
  rw [cartRows, cartRows, cartRows, Fintype.sum_sum_type]
  conv_rhs => rw [add_add_add_comm, Cart.add_self]
  rfl

variable [RunFacts] [Charge] [Finite α]

private lemma transport {C : Cart p α} {e : Plane → ι → ℝ}
    (hd : OK S d) (he : OK S e)
    (le : ∀ q i, e q i ≤ d q i + ⟪x-y,q⟫)
    (hx : C.Gives (P.cartRows S x f r d)) (hy : C.Gives (hold p y f)) :
    C.Gives (P.cartRows S y f r e) := by
  refine .join hy (.collect fun i _ => ?_)
  refine Gives.trans (.join (hx.snd.pick (Finset.mem_univ i)) ?_)
    (Charge.digit_transport x y _ _ (hd.costed hS i) (he.costed hS i) ?_)
  · exact hy.held fun _ _ h => by simp only [h]
  · refine .of_forall fun q => ?_
    by_cases h : q ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact (le q i).trans ((add_le_add (le_posPart _) le_rfl).trans (le_posPart _))
    · rw [Set.indicator_of_notMem h]
      exact posPart_nonneg _

private lemma inc [RowFacts] (hd : OK S d) (hd' : OK S d') :
    (P.cartRows S x f r d).Pays (P.cartRows S x f r' d')
      (∫ q in S, P.col (Sum.elim r r') (Sum.elim (d q) (d' q)) - P.col r (d q) ∂Λ Plane) := by
  have pay := Charge.digit_pays_row x P (fun a i => (f a i : P.R)) r r'
    (extn S d) (extn S d') (hd.costed hS) (hd'.costed hS)
  refine Pays.mono ((pay.of_gives (.add (.record (fun _ _ e => by simp only [e])) .refl)).then_gives
    (.add .left .refl)) (le_of_eq ?_)
  rw [← integral_indicator hS.measurableSet]
  refine integral_congr_ae (.of_forall fun q => ?_)
  beta_reduce
  by_cases h : q ∈ S
  · rw [Set.indicator_of_mem h, extn_mem h, extn_mem h]
  · rw [Set.indicator_of_notMem h, extn_zero h, extn_zero h, P.col_zero, P.col_zero, sub_zero]
    · exact fun _ => le_rfl
    · rintro (i|i) <;> exact le_rfl

private lemma cost_le [RowFacts] [Chime.API] [Nonempty α]
    (hf : Function.Injective f) (hd : OK S d) (μ : Bell.Market p) :
    μ.cost (P.cartRows S x f r d).run ≤ ∫ q in S, P.col r (d q) ∂Λ Plane := by
  let a : Empty → P.Row (X → P.R) := Empty.elim
  have ha : OK S (0 : Plane → Empty → ℝ) := fun i => i.elim
  have pay := inc (x := x) (f := f) (r := a) (r' := r) hS ha hd
  have z : P.cartRows S x f a 0 = hold p x f := by simp [cartRows]
  have ze (b) : P.col a b = 0 := P.col_zero a b (fun i => i.elim)
  simp only [col_empty, ze, sub_zero, z] at pay
  simpa only [cost_hold μ hf, zero_add] using!
    μ.cost_bound (safe hf .left) (safe hf .refl) pay.run_le

/-! ## Full copy as identity rows -/

variable [SenseFacts] [Bell.Charges]

private lemma copy_rows [Fintype X] :
    (P.cartRows S x f (P.unitRows k) (fun q _ => ⟪y-x,q⟫)).Equiv
      (hold p x f + hold p y (res p k f)) := by
  rw [cartRows]
  simp only [unitRows, LinearMap.proj_apply, map_intCast]
  -- Both sides are sums indexed by X, splitting the holdings too
  refine .trans (.add (hold_pi p x f) .refl)
    (.trans ?_ (.add (hold_pi p x f).symm (hold_pi p y _).symm))
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact .sum fun i _ => copy hS x y _ k

private lemma full [Fintype X] (hf : Function.Bijective (res p k f)) :
    (P.cartRows S x f (P.unitRows k) (fun q _ => ⟪y-x,q⟫)).Equiv
      (hold p x f + hold p y f) :=
  (copy_rows hS).trans (.add .refl
    ((hold_id hf.1).trans (hold_id (injective hf)).symm))

private lemma both_aux [Fintype X] (hf : Function.Bijective (res p k f))
    (u v : Plane) (le : ∀ q, ⟪v,q⟫ ≤ |⟪u,q⟫|) :
    (P.cartRows S x f (P.unitRows k) (fun q _ => |⟪u,q⟫|)).Gives (hold p (v+x) f) :=
  Gives.trans (transport hS (.const (hS.integrableOn_abs_inner u))
    (.const (hS.integrableOn_inner _)) (fun q _ => by
      rw [add_sub_cancel_right, sub_self, inner_zero_left, add_zero]; exact le q) .refl .left)
    (full hS hf).gives.snd

private lemma both [Fintype X] (hf : Function.Bijective (res p k f))
    (u : Plane) :
    (P.cartRows S x f (P.unitRows k) (fun q _ => |⟪u,q⟫|)).Gives
      (hold p (u+x) f + hold p (-u+x) f) :=
  .join (both_aux hS hf u u (fun _ => le_abs_self _))
    (both_aux hS hf u (-u) (fun _ => by rw [inner_neg_left]; exact neg_le_abs _))

/-! ## Saturation with a high absolute roof -/

variable [RowFacts]

private def residual (P : RingPrism p) (S : Set Plane) (r : ι → P.Row (X → P.R))
    (d : Plane → ι → ℝ) (u : Plane) : ℝ :=
  ∫ q in S, P.col r (fun i => d q i - |⟪u,q⟫|) ∂Λ Plane

omit [SenseFacts] [RunFacts] [Bell.Charges] in
private lemma small (hd : OK S d) (r : ι → P.Row (X → P.R)) {ε : ℝ} (he : 0 < ε) :
    ∃ u : Plane, residual P S r d u < ε := by
  obtain ⟨u, hu⟩ := hS.saturate
  have t : Tendsto (fun n => residual P S r d (u n)) atTop (𝓝 0) := by
    rw [← integral_zero _ _ (μ := (Λ Plane).restrict S)]
    refine tendsto_integral_of_dominated_convergence _
      (fun n => ?_) (hd.col hS r) ?_ ?_
    · exact ((hd.add ((hS.integrableOn_abs_inner (u n)).integrable.neg)).col hS r).integrable.aestronglyMeasurable
    · refine fun n => .of_forall fun q => ?_
      rw [Real.norm_of_nonneg (P.col_nonneg ..)]
      exact P.col_mono r _ _ (fun _ => max_le_max (sub_le_self _ (abs_nonneg _)) le_rfl)
    · filter_upwards [ae_restrict_mem hS.measurableSet] with q hq
      have h : ∀ᶠ n in atTop, ∀ i, d q i ≤ |⟪u n,q⟫| :=
        eventually_all.mpr fun i => (hu q hq).eventually (eventually_ge_atTop (d q i))
      exact tendsto_const_nhds.congr' (h.mono fun _ hn =>
        (P.col_zero r _ (fun i => sub_nonpos.mpr (hn i))).symm)
  obtain ⟨n, hn⟩ := (t.eventually (gt_mem_nhds he)).exists
  exact ⟨_, hn⟩

variable [Finite X]

omit hS [Timbre] [RunFacts] [Charge] [SenseFacts] [Bell.Charges] [RowFacts] [Finite α] in
private lemma card (hf : Function.Bijective (res p k f)) :
    Real.log (Nat.card α) = Nat.card X * k * Real.log p.val := by
  rw [Nat.card_congr (_root_.Equiv.ofBijective _ hf), Nat.card_fun, Nat.card_zmod,
    Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow, mul_assoc]

omit [SenseFacts] [RunFacts] [Bell.Charges] [Finite α] in
private lemma roof_inc
    (hf : Function.Bijective (res p k f)) (hr : P.RowsBound r k)
    (hd : OK S d) (u : Plane) :
    (∫ q in S,
      P.col (Sum.elim r (P.unitRows k)) (Sum.elim (d q) (fun _ => |⟪u,q⟫|)) -
        P.col r (d q) ∂Λ Plane) =
    residual P S r d u + 2 * ‖u‖ * Real.log (Nat.card α)
      - ∫ q in S, P.col r (d q) ∂Λ Plane := by
  have e (q : Plane) :
      P.col (Sum.elim r (P.unitRows k)) (Sum.elim (d q) (fun _ => |⟪u,q⟫|)) =
        P.col r (fun i => d q i - |⟪u,q⟫|) + (Nat.card X * (k : ℝ)) * |⟪u,q⟫| := by
    rw [← P.col_shift k r _ hr (abs_nonneg _)]
    simp only [sub_add_cancel]

  have iu := hS.integrableOn_abs_inner u
  have i := (hd.elim (.const iu)).col hS (Sum.elim r (P.unitRows k))
  have j : OK S (fun q i => d q i - |⟪u,q⟫|) := hd.add iu.integrable.neg
  rw [integral_sub i (hd.col hS r)]
  simp only [e]
  rw [integral_add (j.col hS r) (iu.integrable.const_mul _), integral_const_mul,
    hS.integral_abs_inner, card hf, ← mul_assoc, mul_comm _ (2 * ‖u‖)]
  rfl

variable [Chime.API] [Nonempty α]

private lemma cost_cartRows (μ : Bell.Market p)
    (hf : Function.Bijective (res p k f)) (hr : P.RowsBound r k)
    (hd : OK S d) :
    μ.cost (P.cartRows S x f r d).run = ∫ q in S, P.col r (d q) ∂Λ Plane := by
  have inj := injective hf
  refine (cost_le hS inj hd μ).antisymm (le_of_forall_pos_le_add fun ε he => ?_)
  obtain ⟨u, hu⟩ := small hS hd r he
  let := Fintype.ofFinite X
  have pay := (inc hS (r := r) hd (.const (hS.integrableOn_abs_inner u))).gives
    (both (x := x) hS hf u)
  have s : (P.cartRows S x f r d).run.Safe := safe inj .left
  have h := μ.cost_bound (safe inj .left) s pay.run_le
  rw [cost_pair μ inj, dist_add_right, dist_antipode, roof_inc hS hf hr hd u] at h
  exact close h hu.le
where
  close {a b c d e : ℝ} (h : a ≤ b + (c+a-d)) (i : c ≤ e) : d ≤ b + e := by
    linarith

private lemma cost_cartRows₂ (μ : Bell.Market p)
    (hf : Function.Bijective (res p k f)) (hr : P.RowsBound r k)
    (hr' : P.RowsBound r' k) (hd : OK S d) (hd' : OK S d') :
    μ.cost (P.cartRows S x f r d + P.cartRows S y f r' d').run =
      ∫ q in S, P.col2 k r (d q) r' (d' q) ⟪y-x,q⟫ ∂Λ Plane := by
  let := Fintype.ofFinite X
  have hw := hS.integrableOn_inner (y-x)
  have b : P.RowsBound (Sum.elim r (Sum.elim r' (P.unitRows k))) k := by
    rintro (i|i|i)
    · exact hr i
    · exact hr' i
    · exact le_rfl
  have j := hd'.add hw
  refine Eq.trans (congrArg μ.cost (Cart.Equiv.eq ?_)) <|
    cost_cartRows (x := x) hS μ hf b (hd.elim (j.elim (.const hw)))
  rw [cartRows_elim, cartRows_elim]
  apply Cart.Equiv.of
  · exact .join .left (.join
      (transport hS hd' j (fun _ _ => le_rfl) .right Gives.left.fst)
      ((Gives.left.fst.join Gives.right.fst).trans (full hS hf).given))
  · refine .join .left (transport hS j hd' (fun q i => ?_) Gives.right.fst
      (Gives.right.snd.trans (full hS hf).gives.snd))
    rw [← neg_sub y x, inner_neg_left, add_neg_cancel_right]

end OAI.NumberTheory.BSD.C02.Courier

namespace OAI.NumberTheory.BSD.C02.Courier
open Cart

public theorem complete [Timbre] [Chime.API] [Chime.Repeats] [Bell.Charges]
    [RunFacts] [SenseFacts] [Charge] [RingPrism.RowFacts] : CourierAPI where
  upper C := upper C
  copy hS x y := fun f k => copy hS x y f k
  copyRows hS _ _ _ := fun _ _ => copy_rows hS
  cost_cartRows hS _ _ μ := fun _ => fun hf => fun hr => fun hd =>
    cost_cartRows hS μ hf hr hd
  integrableOn_col hS _ := fun r => fun hd => OK.col hS hd r
  cost_cartRows₂ hS _ _ _ μ :=
    fun _ => fun hf => fun hr => fun hr' => fun hd => fun hd' =>
      cost_cartRows₂ hS μ hf hr hr' hd hd'
  integrableOn_col2 hS _ := fun _ _ _ => fun hd => fun hd' => fun hw =>
    OK.col2 hS hd hd' hw
  wallet hS := fun v => fun b => fun hM dvd x y => fun hg hj => fun he =>
    wallet hS v b hM dvd x y hg hj he
  mail_pays hS := fun v => fun hM dvd => fun hz => fun hp hq =>
    mail_pays hS v hM dvd hz hp hq
  cost_mail hS μ := fun v => fun hM dvd => fun hz => fun hp =>
    cost_mail hS v hM dvd μ hz hp
  cost_records μ := fun hs => fun hf => by
    simp only [run_sum, (hold_id hf).eq]
    simp only [run_hold]
    exact μ.cost_records rho_loc hs _

end OAI.NumberTheory.BSD.C02.Courier
