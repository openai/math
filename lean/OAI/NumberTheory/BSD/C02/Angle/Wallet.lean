module
public import OAI.NumberTheory.BSD.C02.Angle.Selector
public import OAI.NumberTheory.BSD.C02.Courier.API
public import OAI.NumberTheory.BSD.C02.Charge.Charge

import OAI.NumberTheory.BSD.C02.Courier.Ledger
import OAI.NumberTheory.BSD.C02.Courier.Shell

/-!
# Substitution at one occurrence

With packet tags, replace the branch test of a middle box by an
ordinary record of the sum of box and packet symbols:

* the new record gives the branch test for free;
* conversely, the new record can be purchased under the branch
  test for the `quoteCap` per unit length (using the wallet rule).

All statements uniform in the underlying alphabet, with a fixed
finite stock of tags.
-/

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.BSD.C02.Angle

open Packet RankCircuits Momentum MeasureTheory Filter Set
open scoped RealInnerProductSpace NumberField

variable {K : NF} {L : Slot} {α : Type}

@[expose] public section

def Midbox.holds (m : Midbox) (p : Nat.Primes) {X : Type} (x : α → X) : Cart p α :=
  hold p m.far x + hold p m.near x + hold p 0 x

def Midbox.test (m : Midbox) (r : Request K) (v : K.Pl)
    (x : α → 𝓞 r.F) : Cart v.1 α :=
  branch 0 (r.color v) 0 x r.order m.u

end

private lemma vert_inner (t : ℝ) (q : Plane) :
    ⟪vert t, q⟫ = t * q.fst := by
  simp [mul_comm]

/-! ### Depth supplied by two holdings -/

private lemma split_low {m : Midbox} {u : Plane → ℝ}
    (hu : Costed u) (pos : ∀ q, 0 ≤ u q)
    (bd : ∀ q, u q ≤ (m.low q)⁺) :
    ∃ f g, Costed f ∧ Costed g ∧ u = f ⊔ g ∧
      (∀ q, f q ≤ ⟪m.far, q⟫⁺) ∧ ∀ q, g q ≤ ⟪m.near, q⟫⁺ := by
  let s := {q : Plane | ⟪m.near, q⟫ ≤ ⟪m.far, q⟫}
  have ms : MeasurableSet s := isClosed_le (by fun_prop) (by fun_prop) |>.measurableSet
  refine ⟨_, _, Costed.indicator hu ms, Costed.indicator hu ms.compl, ?_, ?_, ?_⟩
  · funext q
    by_cases h : q ∈ s <;> simp [h, pos q]
  · intro q
    apply indicator_apply_le' _ (fun _ => posPart_nonneg _)
    intro h
    simp only [s, mem_ofPred] at h
    simpa only [Midbox.low, max_eq_left h] using bd q
  · intro q
    apply indicator_apply_le' _ (fun _ => posPart_nonneg _)
    intro h
    simp only [s, mem_ofPred, mem_compl_iff] at h
    simpa only [Midbox.low, max_eq_right (le_of_not_ge h)] using bd q

variable {m : Midbox} {r : Request K} {v : K.Pl}

section
variable [Timbre] [RunFacts] [Charge] [Finite α]

private lemma branch_transport {C : Cart v.1 α} {x : α → 𝓞 r.F} {a : Plane}
    (ha : C.Gives (hold v.1 a x)) (h : C.Gives (hold v.1 0 x))
    {u} (hu : Costed u) (bd : ∀ q, u q ≤ ⟪a,q⟫⁺) :
    C.Gives (branch 0 (r.color v) 0 x r.order u) :=
  ((ha.trans (Charge.branch_zero a _ _ _ _).given).join h).trans
    (Charge.branch_transport _ _ _ _ _ _ Costed.zero hu (.of_forall (by simpa using bd)))

private lemma branch_low {C : Cart v.1 α} {x : α → 𝓞 r.F}
    (h : C.Gives (m.holds v.1 x)) {u} (hu : Costed u)
    (pos : ∀ q, 0 ≤ u q) (bd : ∀ q, u q ≤ (m.low q)⁺) :
    C.Gives (branch 0 (r.color v) 0 x r.order u) := by
  obtain ⟨_, _, cf, cg, rfl, bf, bg⟩ := split_low hu pos bd
  unfold Midbox.holds at h
  refine Cart.Gives.trans (.join ?_ ?_) (Charge.branch_sup _ _ _ _ _ cf cg).given
  · exact branch_transport h.fst.fst h.snd cf bf
  · exact branch_transport h.fst.snd h.snd cg bg

private lemma digit_low {p : Nat.Primes} {C : Cart p α} {X : Type} {x : α → X}
    (h : C.Gives (m.holds p x)) (F : X → Ainf p) (k : ℕ) {u} (hu : Costed u)
    (pos : ∀ q, 0 ≤ u q) (bd : ∀ q, u q ≤ (m.low q)⁺) :
    C.Gives (digit 0 (F ∘ x) k u) := by
  unfold Midbox.holds at h
  have one {a w} (hx : C.Gives (hold p a x)) (cost : Costed w)
      (b : ∀ q, w q ≤ ⟪a,q⟫⁺) : C.Gives (digit 0 (F ∘ x) k w) := by
    refine Cart.Gives.trans (.join ?_ ?_)
      (Charge.digit_transport a _ _ _ Costed.zero cost (.of_forall (by simpa using b)))
    · exact .trans (hx.held fun _ _ => congrArg F) (Charge.digit_zero _ _ _).given
    · exact h.snd.held fun _ _ => congrArg F
  obtain ⟨_, _, cf, cg, rfl, bf, bg⟩ := split_low hu pos bd
  exact .trans (.join (one h.fst.fst cf bf) (one h.fst.snd cg bg))
    (Charge.digit_sup _ _ _ cf cg).given

private lemma branch_from_sum {C : Cart v.1 α} {x y : α → 𝓞 r.F} {u} {a : Plane}
    (hx : C.Gives (hold v.1 0 x))
    (hy : C.Gives (branch 0 (r.color v) 0 y r.order u))
    (hs : C.Gives (hold v.1 a (x+y)))
    (hu : Costed u) (bd : ∀ q, u q ≤ ⟪a,q⟫⁺) :
    C.Gives (branch 0 (r.color v) 0 x r.order u) := by
  have holdy := hy.trans (Charge.branch_hold ..)
  have both : C.Gives (hold v.1 0 (x+y)) :=
    (hx.held_pair holdy).held fun _ _ h =>
      congrArg (fun z => z.1 + z.2) h
  have sum := branch_transport (r := r) (v := v) hs both hu bd
  have neg := hy.trans (Charge.branch_mul _ _ _ (-1) ..)
  have h := (sum.join neg).trans (Charge.branch_add ..)
  rw [show x+y+(fun a => -1 * y a) = x by funext a; simp] at h
  exact h

end

variable {t : ℝ} {free : Freedoms K}

/-- Substitution lower bound in cart form: the sum record gives the test. -/
public theorem recover_test [Timbre] [RunFacts] [Charge]
    (v : K.Pl) {S : Slice r.band} (serve : m.Served S t)
    {Y : Batch L r} (tag : Y.Tagged free S.B) (i : L) :
    ∃ T, free Y.toSlip v T ∧
      ∀ {α : Type} [Finite α] (π : α → Y.X) (x : α → 𝓞 r.F),
        (m.holds v.1 x + hold v.1 (vert t) (x + Y.y i ∘ π) + T.pull π).Gives
          (m.test r v x) := by
  let u (q) := (m.u q)⁺
  let f := S.B.region.indicator u
  let g := S.B.regionᶜ.indicator u
  have cu : Costed m.u := serve.ok.pos_part
  have cf : Costed f := Costed.indicator (Costed.posPart cu) S.B.measurableSet_region
  have cg : Costed g := Costed.indicator (Costed.posPart cu) S.B.measurableSet_region.compl
  have bf q : f q ≤ ⟪vert t,q⟫⁺ := by
    rw [vert_inner]
    exact indicator_apply_le' (fun h => sup_le_sup_right (serve.inside q h) _) (fun _ => posPart_nonneg _)
  have bg q : g q ≤ (m.low q)⁺ :=
    indicator_apply_le' (fun h => sup_le_sup_right ((le_max_left ..).trans (serve.outside q h)) _)
      (fun _ => posPart_nonneg _)
  refine ⟨_, tag.branch i v cf ?_, ?_⟩
  · intro q h h'
    rw [show f q = (m.u q)⁺ by simp [f,u,h]]
    exact sup_le (not_lt.mp fun p => h' (serve.support q h p)) le_rfl
  intro α inst π x
  rw [Cart.pull_branch]
  have mono : ∀ᵐ q ∂Λ Plane, m.u q ≤ ((f ⊔ g) q)⁺ := by
    refine .of_forall fun q => le_trans ?_ (le_posPart _)
    by_cases h : q ∈ S.B.region <;> simp [f,g,h,u,le_posPart]
  apply Cart.Gives.trans _ (Charge.branch_mono _ _ _ _ _ (Costed.sup cf cg) cu mono)
  refine Cart.Gives.trans (.join ?_ ?_) (Charge.branch_sup _ _ _ _ _ cf cg).given
  · exact branch_from_sum (.inl (.inl .right)) .right (.inl .right) cf bf
  · exact branch_low (.inl .left) cg (indicator_nonneg (fun _ _ => posPart_nonneg _)) bg

/-! ### Wallet depth profiles -/

namespace Slice

variable {O : RankCircuits.Band} (S : Slice O) (p : Nat.Primes)

private def inner := S.B.region ∩ {q | q.fst ∈ S.I}
private def full := S.B.region ∩ shell p O.a

private lemma measurable_inner : MeasurableSet S.inner := by
  refine S.B.measurableSet_region.inter ?_
  change MeasurableSet ((fun q : Plane => q.fst) ⁻¹' Ioo S.I.a S.I.b)
  exact measurableSet_Ioo.preimage (by fun_prop)

private lemma inner_subset (ratio : O.b ≤ 2 * O.a) :
    S.inner ⊆ shell p O.a := by
  rintro q ⟨hq,hi⟩
  have h := S.subset hi
  rw [mem_shell, abs_of_pos hq.1]
  exact ⟨h.1, h.2.trans_le (ratio.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast p.prop.two_le) O.pos.le))⟩

private lemma fst_int (O : RankCircuits.Band) :
    IntegrableOn (fun q => q.fst) (shell p O.a) (Λ Plane) := by
  simpa only [vert_inner, one_mul] using
    (Shell.of_shell (p := p) O.pos).integrableOn_inner (vert 1)

private def g (t : ℝ) :=
  (shell p O.a \ S.B.region).indicator fun q => (t*q.fst)⁺

private def saved (t : ℝ) :=
  S.inner.indicator fun q => S.s * (t*q.fst)

private def j (t : ℝ) := S.g p t + S.saved t

private lemma g_nonneg (q) : 0 ≤ S.g p t q :=
  indicator_nonneg (fun _ _ => posPart_nonneg _) q

private lemma g_int : Integrable (S.g p t) (Λ Plane) := by
  refine (integrable_indicator_iff
    (measurableSet_shell.diff S.B.measurableSet_region)).mpr ?_
  exact IntegrableOn.mono_set
    (Integrable.pos_part ((fst_int p O).const_mul t)) sdiff_subset

private lemma j_int (ratio : O.b ≤ 2 * O.a) :
    Integrable (S.j p t) (Λ Plane) := by
  refine (S.g_int p).add ((integrable_indicator_iff S.measurable_inner).mpr ?_)
  exact (((fst_int p O).mono_set (S.inner_subset p ratio)).const_mul t).const_mul S.s

private lemma g_zero (q) (h : q ∈ S.B.region) : S.g p t q = 0 :=
  indicator_of_notMem (fun hx => hx.2 h) _

private lemma j_support (q) (h : q ∈ S.B.region) (h' : q.fst ∉ O) :
    S.j p t q ≤ 0 := by
  have hn : q ∉ S.inner := fun hq => h' (S.subset hq.2)
  rw [j, Pi.add_apply, S.g_zero p q h, saved, indicator_of_notMem hn, add_zero]

private lemma g_bd (serve : m.Served S t) (q) :
    S.g p t q ≤ (m.low q)⁺ :=
  indicator_apply_le'
    (fun h => sup_le_sup_right ((le_max_right ..).trans (serve.outside q h.2)) _)
    (fun _ => posPart_nonneg _)

private lemma j_bd (serve : m.Served S t) (q) :
    S.j p t q ≤ ((S.g p t ⊔ m.u) q)⁺ := by
  apply le_trans _ (le_posPart _)
  rw [j, Pi.add_apply, saved, Pi.sup_apply]
  by_cases h : q ∈ S.inner
  · rw [indicator_of_mem h, S.g_zero p q h.1, zero_add]
    exact (serve.saved q h.1 h.2).trans le_sup_right
  rw [indicator_of_notMem h, add_zero]
  exact le_sup_left

/-! #### Price integral the wallet will charge -/

private lemma integral_full :
    ∫ q in S.full p, q.fst ∂Λ Plane = S.B.mass * Real.log p.val := by
  have set : S.full p =
      S.B.region ∩ {q | q.fst ∈ Ioo O.a (p.val * O.a)} := by
    ext q
    refine and_congr_right fun h => ?_
    rw [mem_shell, abs_of_pos h.1]
    rfl
  rw [set, S.B.integral_fst_band O.pos, mul_div_cancel_right₀ _ O.pos.ne']
  exact le_mul_of_one_le_left O.pos.le (by exact_mod_cast p.prop.one_lt.le)

private lemma indicator_int {s e : Set Plane} (me : MeasurableSet e) (h : e ⊆ s) :
    ∫ q in s, e.indicator (fun q => q.fst) q ∂Λ Plane =
    ∫ q in e, q.fst ∂Λ Plane := by
  rw [setIntegral_indicator me, inter_eq_self_of_subset_right h]

private lemma charge_eq (ht : 0 ≤ t) (q) (hq : q ∈ shell p O.a) (γ n : ℝ) :
    γ * (⟪vert t - 0, q⟫ - (S.g p t q)⁺)⁺ +
      n * (⟪vert t - 0, q⟫ - (S.j p t q)⁺)⁺ =
      ((γ+n)*t) * (S.full p).indicator (fun q => q.fst) q -
        (n*S.s*t) * S.inner.indicator (fun q => q.fst) q := by
  rw [sub_zero, vert_inner, j, Pi.add_apply, saved]
  by_cases h : q ∈ S.B.region
  · have pos := mul_nonneg ht h.1.le
    rw [S.g_zero p q h, zero_add, posPart_zero, sub_zero, posPart_of_nonneg pos,
      indicator_of_mem (show q ∈ S.full p from ⟨h,hq⟩)]
    by_cases hi : q ∈ S.inner
    · rw [indicator_of_mem hi, indicator_of_mem hi,
        posPart_of_nonneg (mul_nonneg S.bounds.1 pos),
        posPart_of_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left pos S.bounds.2))]
      ring
    rw [indicator_of_notMem hi, indicator_of_notMem hi, posPart_zero, sub_zero,
      posPart_of_nonneg pos]
    ring
  · have hi : q ∉ S.inner := fun hx => h hx.1
    have hf : q ∉ S.full p := fun hx => h hx.1
    rw [indicator_of_notMem hi, indicator_of_notMem hi, indicator_of_notMem hf,
      add_zero, g, indicator_of_mem (mem_sdiff_of_mem hq h),
      posPart_of_nonneg (posPart_nonneg _),
      posPart_eq_zero.mpr (sub_nonpos.mpr (le_posPart _))]
    simp

private lemma integral_charge (r : Request K) (S : Slice r.band) (ht : 0 ≤ t) :
    ∫ q in shell p r.band.a,
      boxWeight p (Module.finrank ℚ r.F) (2*r.side) r.order *
        (⟪vert t - 0, q⟫ - (S.g p t q)⁺)⁺ +
      r.order * (⟪vert t - 0, q⟫ - (S.j p t q)⁺)⁺ ∂Λ Plane =
      t * quoteCap r S := by
  have mf : MeasurableSet (S.full p) :=
    S.B.measurableSet_region.inter measurableSet_shell
  have inner : ∫ q in S.inner, q.fst ∂Λ Plane = S.B.mass * S.I.ell :=
    S.B.integral_fst_band S.I.pos S.I.lt.le
  have int := fst_int p r.band
  have log : Real.log p.val ≠ 0 :=
    (Real.log_pos (by exact_mod_cast p.prop.one_lt)).ne'
  rw [setIntegral_congr_fun measurableSet_shell (fun q h => S.charge_eq p ht q h _ _),
    integral_sub ((int.indicator mf).const_mul _) ((int.indicator S.measurable_inner).const_mul _),
    integral_const_mul, integral_const_mul, indicator_int mf inter_subset_right,
    indicator_int S.measurable_inner (S.inner_subset p r.ratio), S.integral_full, inner]
  unfold boxWeight quoteCap gross NF.deg
  push_cast
  field_simp
  ring

end Slice

/-! ### Fuel supplied by tags and the middle pattern -/

namespace Wallet

variable (r : Request K) (v : K.Pl) (S : Slice r.band) (t : ℝ) (k : ℕ)

private def coord (j : r.basis.I) (x : 𝓞 r.F) : Ainf v.1 :=
  (r.basis.basis.repr x j : Ainf v.1)

private def fuel (x : α → 𝓞 r.F) : Cart v.1 α :=
  branch 0 (r.color v) 0 x r.order (S.j v.1 t) +
    ∑ j, digit 0 (coord r v j ∘ x) k (S.g v.1 t)

private lemma pull_fuel {β : Type} (x : α → 𝓞 r.F) (π : β → α) :
    (fuel r v S t k x).pull π = fuel r v S t k (x ∘ π) := by
  simp only [fuel, Cart.pull_add, Cart.pull_branch, Cart.pull_sum, Cart.pull_digit]
  rfl

private lemma fuel_free {Y : Batch L r}
    (add : ∀ A B, free Y.toSlip v A → free Y.toSlip v B → free Y.toSlip v (A+B))
    (tag : Y.Tagged free S.B) (i : L) :
    free Y.toSlip v (fuel r v S t k (Y.y i)) := by
  classical
  unfold fuel
  induction Finset.univ (α := r.basis.I) using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero]
    exact tag.branch i v (S.j_int _ r.ratio).pos_part (S.j_support _)
  | insert j _ h ih =>
    rw [Finset.sum_insert h, add_left_comm]
    exact add _ _ (tag.digit i v _ _ (S.g_int _).pos_part
      (fun q h => (S.g_zero _ q h).le)) ih

variable [Timbre] [RunFacts] [Charge]

private lemma fuel_add [Finite α] (x y : α → 𝓞 r.F) :
    (fuel r v S t k x + fuel r v S t k y).Gives (fuel r v S t k (x + y)) := by
  unfold fuel
  refine .join (.trans (.add .left .left) (Charge.branch_add ..))
    (.collect (fun j hj => ?_))
  rw [show coord r v j ∘ (x+y) = coord r v j ∘ x + coord r v j ∘ y by
      funext a; simp [coord]]
  exact .trans (.add (.pick .right hj) (.pick .right hj)) (Charge.digit_add ..)

private lemma fuel_supplied [Finite α] (x : α → 𝓞 r.F) (serve : m.Served S t) :
    (m.holds v.1 x + m.test r v x).Gives (fuel r v S t k x) := by
  have g : Costed (S.g v.1 t) := (S.g_int _).pos_part
  have u : Costed m.u := serve.ok.pos_part
  refine .join ?_ (.collect fun j _ =>
    digit_low .left _ _ g (S.g_nonneg _) (S.g_bd _ serve))
  apply Cart.Gives.trans _ (Charge.branch_mono _ _ _ _ _ (Costed.sup g u)
    (S.j_int _ r.ratio).pos_part (.of_forall (S.j_bd _ serve)))
  exact .trans (.join (branch_low .left g (S.g_nonneg _) (S.g_bd _ serve)) .right)
    (Charge.branch_sup _ _ _ _ _ g u).given

private lemma buy [CourierAPI] (clear : Cleared r v) (ht : 0 ≤ t) {ε : ℝ} (he : 0 < ε) :
    ∃ k, ∀ {α : Type} [Finite α] [Nonempty α] (x : α → 𝓞 r.F),
      BoxFits r.basis.basis (2*r.side) x →
      (fuel r v S t k x).Pays (hold v.1 (vert t) x) (t * quoteCap r S + ε) := by
  obtain ⟨k,pay⟩ := CourierAPI.wallet (Shell.of_shell r.band.pos) (r.color v)
    r.basis.basis (show 0 < 2 * (r.side : ℕ) by positivity)
    (dvd_mul_of_dvd_right clear _) 0 (vert t)
    (S.g_int v.1 (t := t)).pos_part (S.j_int v.1 (t := t) r.ratio).pos_part he
  refine ⟨k, ?_⟩
  intro α _ _ x hx
  rw [add_comm, ← S.integral_charge v.1 r ht]
  apply (pay hx).of_gives
  unfold fuel coords
  exact .join (.join (.trans .left (Charge.branch_hold ..)) .right) .left

end Wallet

open Wallet

private lemma y_fits (Y : Batch L r) (i : L) :
    BoxFits r.basis.basis (2*r.side) (Y.y i) := by
  refine fun j => ⟨0, fun a => ?_⟩
  obtain ⟨lo,hi⟩ := Y.mem i a j
  exact ⟨lo, hi.trans_le (by push_cast; omega)⟩

private lemma sum_fits (Y : Batch L r) (i : L) (π : α → Y.X) {x : α → 𝓞 r.F}
    (hx : BoxFits r.basis.basis r.side x) :
    BoxFits r.basis.basis (2*r.side) (x + Y.y i ∘ π) := by
  intro j
  obtain ⟨c,h⟩ := hx j
  refine ⟨c, fun a => ?_⟩
  obtain ⟨lo,hi⟩ := Y.mem i (π a) j
  rw [Pi.add_apply, Function.comp_apply, map_add, Finsupp.add_apply]
  exact ⟨add_le_add (h a).1 lo |>.trans_eq' (add_zero _),
    (add_lt_add (h a).2 hi).trans_eq (by push_cast; ring)⟩

variable [Timbre] [RunFacts] [Charge] [CourierAPI]

/-- Substitution upper bound in cart form. -/
public theorem buy_sum (clear : Cleared r v) {S : Slice r.band} (serve : m.Served S t)
    {Y : Batch L r}
    (add : ∀ A B, free Y.toSlip v A → free Y.toSlip v B → free Y.toSlip v (A+B))
    (tag : Y.Tagged free S.B) (i : L) {ε} (he : 0 < ε) :
    ∃ T, free Y.toSlip v T ∧
      ∀ {α : Type} [Finite α] [Nonempty α] (π : α → Y.X) (x : α → 𝓞 r.F),
        BoxFits r.basis.basis r.side x →
        (m.holds v.1 x + m.test r v x + T.pull π).Pays
          (hold v.1 (vert t) (x + Y.y i ∘ π)) (t * quoteCap r S + ε) := by
  obtain ⟨k,pay⟩ := buy _ _ S _ clear serve.nonneg he
  refine ⟨_, fuel_free _ _ S t k add tag i, ?_⟩
  intro α _ _ π x hx
  rw [pull_fuel]
  exact (pay _ (sum_fits Y i π hx)).of_gives (.trans
    (.add (fuel_supplied _ _ _ _ _ x serve) .refl) (fuel_add ..))

/-- The pure packet copy has the same upper bound; here no box needed. -/
public theorem buy_copy (clear : Cleared r v) (S : Slice r.band) (ht : 0 ≤ t)
    {Y : Batch L r}
    (add : ∀ A B, free Y.toSlip v A → free Y.toSlip v B → free Y.toSlip v (A+B))
    (tag : Y.Tagged free S.B) (i : L) {ε} (he : 0 < ε) :
    ∃ T : Cart v.1 Y.X, free Y.toSlip v T ∧
      T.Pays (hold v.1 (vert t) (Y.y i)) (t * quoteCap r S + ε) := by
  obtain ⟨k,pay⟩ := buy _ _ S _ clear ht he
  exact ⟨_, fuel_free _ _ S t k add tag i, pay _ (y_fits Y i)⟩

end OAI.NumberTheory.BSD.C02.Angle
