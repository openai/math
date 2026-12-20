module

public import OAI.NumberTheory.BSD.C02.Charge.Dicing
public import OAI.NumberTheory.BSD.C02.Charge.Run
import OAI.NumberTheory.RankCircuits.Cash

/-!
# Bell-valued product integrals

Convergence and price rules for the `Rung.consume` construction used for
profile semantics in `Run`. Given cut multiplicativity and a cell mass
Lipschitz bound (see `Rung.Valid`), sampled products are comparable within
the L¹ distance of step profiles, by dicing the cells. Hence convergence in
the cash uniformity. `Quotes.le` gives an especially simple way to patch up
price inequalities proved on small cells.
-/

public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.BSD.C02.Sampler

open RankCircuits Spectrum Momentum
open Filter Set MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

local notation "μ" => Λ Plane

open Bell

variable {p : Nat.Primes} {A B : Type} [CommRing A] [Algebra (Cp p) A]
    [CommRing B] [Algebra (Cp p) B]

variable {x y z w : Bell p A} {a b : ℝ}

/-- y costs at most x plus a. -/
@[expose] def Budget (x y : Bell p A) (a : ℝ) : Prop := y ≤ x * cash a

namespace Budget

lemma mono (h : Budget x y a) (e : a ≤ b) : Budget x y b :=
  le_trans h (mul_le_mul_right (cash_le e) _)

lemma left (h : Budget x y a) (e : x ≤ z) : Budget z y a :=
  le_trans h (mul_le_mul_left e _)

lemma right (h : Budget x y a) (e : z ≤ y) : Budget x z a :=
  le_trans e h

lemma zero : Budget x y 0 ↔ y ≤ x := by simp [Budget]

lemma of_le (h : y ≤ x) (ha : 0 ≤ a) : Budget x y a :=
  (zero.mpr h).mono ha

lemma refl (x : Bell p A) (ha : 0 ≤ a) : Budget x x a :=
  of_le le_rfl ha

lemma trans (h : Budget x y a) (g : Budget y z b) : Budget x z (a+b) := by
  rw [Budget,cash_add,← mul_assoc]
  exact le_trans g (mul_le_mul_left h _)

lemma mul (h : Budget x y a) (g : Budget z w b) : Budget (x*z) (y*w) (a+b) := by
  rw [Budget,cash_add,mul_mul_mul_comm]
  exact mul_le_mul' h g

lemma mul_left (h : Budget x y a) (z) : Budget (z*x) (z*y) a := by
  rw [Budget,mul_assoc]
  exact mul_le_mul_right h _

/-- For a stock, paying to reach y already pays for adjoining y. -/
lemma adjoin (h : Budget x y a) (s : x.Stock) : Budget x (x*y) a :=
  (h.mul_left x).left s.idem.le

lemma map (h : Budget x y a) (f : Bell p A →*o Bell p B)
    (hf : ∀ c, f (cash c) = cash c) :
    Budget (f x) (f y) a := by
  rw [Budget, ← hf, ← map_mul]
  exact f.monotone' h

lemma of_add (h : ∀ ε, 0 < ε → Budget x y (a+ε)) : Budget x y a := by
  apply le_of_cash
  intro e he
  rw [mul_assoc, ← cash_add]
  exact h e he

end Budget

lemma stock_cap (hx : x.Stock) {ι : Type*} {s : Finset ι} {f : ι → Bell p A}
    (h : ∀ i ∈ s, f i ≤ x) : ∏ i ∈ s, f i ≤ x := by
  have : x.Absorbs (∏ i ∈ s, f i) :=
    .prod fun i hi => hx.absorbs.mono (h i hi)
  exact (le_mul_of_one_le_left' hx.pos).trans this

lemma prod_const (ι : Type*) [Fintype ι] [Nonempty ι] (hx : x.Stock) :
    (∏ _ : ι, x) = x :=
  (stock_cap hx (fun _ _ => le_rfl)).antisymm
    (Finset.single_le_prod (fun _ _ => hx.pos) (Finset.mem_univ (Classical.ofNonempty : ι)))

/-! ## Cash limits -/

namespace Resolves

variable {ι : Type*} {l : Filter ι} {X Y : ι → Bell p A}

private lemma test : Resolves l X x ↔ ∀ ε, 0 < ε → ∀ᶠ i in l, Budget x (X i) ε ∧ Budget (X i) x ε :=
  Iff.rfl

private lemma of_eq (h : ∀ᶠ i in l, X i = x) : Resolves l X x :=
  test.mpr fun _ he => h.mono fun _ e => ⟨.of_le e.le he.le, .of_le e.ge he.le⟩

private lemma mul (h : Resolves l X x) (g : Resolves l Y y) :
    Resolves l (fun i => X i * Y i) (x*y) := by
  apply test.mpr
  intro e he
  filter_upwards [test.mp h _ (half_pos he),test.mp g _ (half_pos he)] with i hx hy
  rw [← add_halves e]
  exact ⟨hx.1.mul hy.1,hx.2.mul hy.2⟩

private lemma le [l.NeBot] (h : Resolves l X x) (g : Resolves l Y y)
    (b : ∀ᶠ i in l, X i ≤ Y i) : x ≤ y := by
  apply le_of_cash
  intro e he
  obtain ⟨i,hi,hy,hx⟩ :=
    (b.and ((test.mp g _ (half_pos he)).and (test.mp h _ (half_pos he)))).exists
  rw [← add_halves e]
  exact hy.1.trans (hx.2.left hi)

private lemma complete [l.NeBot] (c : ∀ ε : ℝ, 0 < ε → ∃ z,
    ∀ᶠ i in l, Budget z (X i) ε ∧ Budget (X i) z ε) : ∃ x, Resolves l X x := by
  let d (n : ℕ) : ℝ := 1 / (n + 1)
  have tends : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose z hz using fun n => c (d n) (by unfold d; positivity)
  have hc : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, z i ≤ z j * cash ε := by
    intro e he
    obtain ⟨N,hN⟩ := eventually_atTop.mp (tends.eventually (ge_mem_nhds (half_pos he)))
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨_,a,b⟩ := ((hz i).and (hz j)).exists
    rw [← add_halves e]
    exact (b.1.mono (hN _ hj)).trans (a.2.mono (hN _ hi))
  obtain ⟨x,hx⟩ := exists_limit z hc
  refine ⟨x,test.mpr fun e he => ?_⟩
  obtain ⟨n,hn,le⟩ := ((test.mp hx _ (half_pos he)).and
    (tends.eventually (ge_mem_nhds (half_pos he)))).exists
  filter_upwards [hz n] with i hi
  rw [← add_halves e]
  exact ⟨hn.1.trans (hi.1.mono le),(hi.2.mono le).trans hn.2⟩

end Resolves

/-! ## Patching estimates -/

namespace Quotes

variable {X Y : Pane → Plane → Bell p A}

lemma const (h : x.Stock) : Quotes (fun _ _ => x) x :=
  Resolves.of_eq (gauge_nonempty.mono fun s _ => prod_const s.ι h)

lemma mul (h : Quotes X x) (g : Quotes Y y) :
    Quotes (fun U q => X U q * Y U q) (x*y) := by
  unfold Quotes Sample.toll
  simp_rw [Finset.prod_mul_distrib]
  exact Resolves.mul h g

lemma map (h : Quotes X x) (f : Bell p A →*o Bell p B)
    (hf : ∀ c, f (cash c) = cash c) :
    Quotes (fun U q => f (X U q)) (f x) := by
  apply Resolves.test.mpr
  intro e he
  filter_upwards [Resolves.test.mp h _ he] with s hs
  rw [Sample.toll, ← map_prod]
  exact ⟨hs.1.map f hf,hs.2.map f hf⟩

lemma scale (h : Quotes X x) {r : ℝ} (hr : 0 < r) :
    Quotes (fun U q => X (U.scale hr) (r • q)) x :=
  fun e he => (gauge_scale hr).eventually (h e he)

lemma prod {ι : Type*} {s : Finset ι}
    {X : ι → Pane → Plane → Bell p A} {x : ι → Bell p A}
    (h : ∀ i ∈ s, Quotes (X i) (x i)) :
    Quotes (fun U q => ∏ i ∈ s, X i U q) (∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const stock_one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun _ m => h _ (Finset.mem_insert_of_mem m))

lemma money {f : Plane → ℝ} (hf : Integrable f μ) :
    Quotes (p := p) (A := A) (fun U q => cash (f q * U.mass)) (cash (∫ q, f q ∂μ)) := by
  intro e he
  filter_upwards [gauge_integral hf he] with s h
  rw [Sample.toll, ← cash_sum, ← s.integral_step, ← cash_add, ← cash_add]
  exact ⟨cash_le (by cash), cash_le (by cash)⟩

lemma le_fine (h : Quotes X x) (g : Quotes Y y)
    (b : Fine (fun U q => X U q ≤ Y U q)) : x ≤ y :=
  Resolves.le h g (b.eventually.mono fun _ hs => Finset.prod_le_prod fun i _ => hs i)

lemma le_ae (h : Quotes X x) (g : Quotes Y y)
    (b : ∀ᵐ q ∂μ, ∀ U, X U q ≤ Y U q) : x ≤ y :=
  h.le_fine g (.of_ae b)

lemma le (h : Quotes X x) (g : Quotes Y y)
    (b : ∀ U q, X U q ≤ Y U q) : x ≤ y :=
  h.le_ae g (Eventually.of_forall fun q U => b U q)

lemma eq_ae (h : Quotes X x) (g : Quotes Y y)
    (b : ∀ᵐ q ∂μ, ∀ U, X U q = Y U q) : x = y :=
  le_antisymm (h.le_ae g (b.mono fun _ e U => (e U).le)) (g.le_ae h (b.mono fun _ e U => (e U).ge))

lemma eq (h : Quotes X x) (g : Quotes Y y)
    (b : ∀ U q, X U q = Y U q) : x = y :=
  h.eq_ae g (Eventually.of_forall fun q U => b U q)

lemma stock (h : Quotes X x) (b : ∀ U q, (X U q).Stock) : x.Stock :=
  ⟨(const stock_one).le h (fun U q => (b U q).pos),
    (h.mul h).eq h (fun U q => (b U q).idem)⟩

lemma budget (h : Quotes X x) (g : Quotes Y y)
    {f : Plane → ℝ} (hf : Integrable f μ)
    (b : ∀ U q, Budget (X U q) (Y U q) (f q * U.mass)) :
    Budget x y (∫ q, f q ∂μ) :=
  g.le (h.mul (money hf)) b

lemma le_local (h : Quotes X x) (g : Quotes Y y)
    (b : ∀ᵐ q ∂μ, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 q, ∀ U : Pane, U.U ⊆ V →
      Budget (Y U q) (X U q) (ε * U.mass)) :
    x ≤ y := by
  apply le_of_cash
  intro e he
  obtain ⟨f,hf,cost,pos,_⟩ := envelope (integrable_zero Plane ℝ μ) he
  simp only [Pi.zero_apply, integral_zero, zero_add] at cost
  have : Budget y x (∫ q, f q ∂μ) :=
    h.le_fine (g.mul (money hf)) (by
      filter_upwards [b,pos] with q hq hq'
      exact hq _ hq')
  exact this.mono cost.le

end Quotes

/-! ## Valid rungs -/

@[expose] def Pane.left (U : Pane) (d : Plane) (c : ℝ) : Pane where
  U := U.U ∩ half d c
  cell := U.cell.inter_half _ _ (fun h => (U.away h).elim)
  away := fun h => U.away h.1

namespace Rung

structure Valid (r : Rung p A) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  stock (U d) : (r.atCell U d).Stock
  zero (U) : r.atCell U 0 = r.base
  empty (d) : r.atCell .empty d = r.base
  cut (U) {v : Plane} (hv : v ≠ 0) (c d) :
    r.atCell U d = r.atCell (U.left v c) d * r.atCell (U.left (-v) (-c)) d
  cost (U a b) : Budget (r.atCell U a) (r.atCell U b) (K * (b⁺ - a⁺)⁺ * U.mass)

lemma funded_eq {u} (hu : Costed u) : funded u = u := ite_eq_left hu

lemma costed_funded (u) : Costed (funded u) := by
  unfold funded
  split
  · assumption
  · exact Costed.zero

namespace Valid

variable {r : Rung p A} {K : ℝ} (h : r.Valid K)
include h

lemma stock_base : r.base.Stock := h.zero .empty ▸ h.stock .empty 0

lemma mono (U) (e : a ≤ b⁺) : r.atCell U a ≤ r.atCell U b := by
  apply Budget.zero.mp
  have n : (a⁺ - b⁺)⁺ = 0 :=
    posPart_eq_zero.mpr (sub_nonpos.mpr (sup_le e (posPart_nonneg _)))
  simpa [n] using h.cost U b a

lemma base_le (U d) : r.base ≤ r.atCell U d :=
  (h.zero U).ge.trans (h.mono U (posPart_nonneg d))

lemma of_nonpos (U) (e : a ≤ 0) : r.atCell U a = r.base :=
  (le_antisymm (h.mono U (e.trans (posPart_nonneg 0))) (h.mono U (posPart_nonneg _))).trans
    (h.zero U)

lemma posPart (U a) : r.atCell U a⁺ = r.atCell U a :=
  le_antisymm (h.mono U le_rfl) (h.mono U ((le_posPart a).trans (le_posPart _)))

lemma sup (U a b) : r.atCell U (a ⊔ b) = r.atCell U a * r.atCell U b := by
  rcases le_total b a with e|e
  · rw [sup_eq_left.mpr e]
    exact (((h.stock U a).absorbs.mono (h.mono U (e.trans (le_posPart _)))).eq
      (h.stock U b).pos).symm
  · rw [sup_eq_right.mpr e, mul_comm]
    exact (((h.stock U b).absorbs.mono (h.mono U (e.trans (le_posPart _)))).eq
      (h.stock U a).pos).symm

end Valid

/-! ## Dicing comparison -/

private def clip (U : Pane) {V : Set Plane} (v : IsCell V) : Pane :=
  ⟨U.U ∩ V, U.cell.inter v, fun h => U.away h.1⟩

/-- Contribution on a subcell, so the contribution on `univ` is
exactly the sampled product. -/
private def amount (r : Rung p A) (s : Sample) (f : Plane → ℝ) {V : Set Plane} (v : IsCell V) : Bell p A :=
  ∏ i, r.atCell (clip (s.tile i) v) (f (s.tag i))

private lemma amount_univ (r : Rung p A) (s : Sample) (f : Plane → ℝ) :
    r.amount s f .univ = s.toll (fun U q => r.atCell U (f q)) := by
  have e (U) : clip U .univ = U := Pane.ext (inter_univ _)
  simp [amount, Sample.toll, e]

private lemma integral_cut {f : Plane → ℝ} (hf : Integrable f μ)
    {V d c} (k : IsCut V d c) :
    (∫ q in V, f q ∂μ) =
      (∫ q in V ∩ half d c, f q ∂μ) + (∫ q in V ∩ half (-d) (-c), f q ∂μ) := by
  rw [← setIntegral_union ((disjoint_half d c).mono inter_subset_right inter_subset_right)
    k.flip.left.isOpen.measurableSet hf.integrableOn hf.integrableOn, ← inter_union_distrib_left]
  apply setIntegral_congr_set
  filter_upwards [ae_cut k.dir c] with q h
  exact propext (and_iff_left h).symm

open scoped Classical in
private def view {V : Set Plane} (v : IsCell V) : Pane :=
  if h : 0 ∉ V then ⟨V,v,h⟩ else .empty

private lemma mass_view_le {V : Set Plane} (v : IsCell V) :
    (view v).mass ≤ (μ).real V := by
  unfold view
  split
  · exact le_rfl
  · simp [Pane.empty, Pane.mass]

namespace Valid

variable {r : Rung p A} {K : ℝ} (h : r.Valid K)
include h

private lemma amount_cut (s : Sample) (f) {V d c} (k : IsCut V d c) :
    r.amount s f k.cell = r.amount s f k.left * r.amount s f k.flip.left := by
  have e (U) {d c} (g : IsCut V d c) :
      clip U g.left = (clip U g.cell).left d c :=
    Pane.ext (inter_assoc ..).symm
  rw [amount, amount, amount, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [e _ k, e _ k.flip]
  exact h.cut _ k.dir _ _

private lemma amount_disjoint (s : Sample) [Nonempty s.ι] (f)
    {V} (v : IsCell V) (d : ∀ i, Disjoint V (s.tile i).U) :
    r.amount s f v = r.base := by
  have e (i) : clip (s.tile i) v = .empty :=
    Pane.ext (disjoint_iff_inter_eq_empty.mp (d i).symm)
  simp only [amount, e, h.empty]
  exact prod_const _ h.stock_base

-- On sufficiently diced subcells, the step profile is constant;
-- contribution = rung at that level (base on central cells).
private lemma diced_step (s : Sample) [Nonempty s.ι] (f) :
    ∀ᶠ V in diced, ∀ v : IsCell V, ∃ d, (∀ q ∈ V, s.step f q = d) ∧
      r.amount s f v = r.atCell (view v) d := by
  filter_upwards [diced_decides_all s.tile] with V chooseSide v
  by_cases inside : ∃ i, V ⊆ (s.tile i).U
  · obtain ⟨i,sub⟩ := inside
    have e : clip (s.tile i) v = view v := by
      have n : 0 ∉ V := fun z => (s.tile i).away (sub z)
      rw [view, dite_eq_left n]
      exact Pane.ext (inter_eq_self_of_subset_right sub)
    refine ⟨f (s.tag i),fun q m => s.step_in f (sub m),?_⟩
    rw [← e]
    apply le_antisymm
    · apply stock_cap (h.stock ..)
      intro j _
      by_cases n : j = i
      · exact le_of_eq (by rw [n])
      have empty : clip (s.tile j) v = .empty :=
        Pane.ext (disjoint_iff_inter_eq_empty.mp ((s.disj n).mono_right sub))
      rw [empty, h.empty]
      exact h.base_le ..
    · exact Finset.single_le_prod (fun _ _ => (h.stock ..).pos) (Finset.mem_univ i)
  · have dis (i) := (chooseSide i).resolve_left (fun s => inside ⟨i,s⟩)
    refine ⟨0,fun q m => s.step_out f ?_, by rw [h.amount_disjoint _ _ v dis, h.zero]⟩
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact disjoint_left.mp (dis i) m hi

private lemma compare (s t : Sample) [Nonempty s.ι] [Nonempty t.ι] (f g : Plane → ℝ) :
    Budget (s.toll (fun U q => r.atCell U (f q))) (t.toll (fun U q => r.atCell U (g q)))
      (K * ∫ q, |s.step f q - t.step g q| ∂μ) := by
  let cost (q) := |s.step f q - t.step g q|
  have ic : Integrable cost μ :=
    ((s.integrable_step f).sub (t.integrable_step g)).abs
  let Q (V) := ∀ v : IsCell V, Budget (r.amount s f v) (r.amount t g v)
    (K * ∫ q in V, cost q ∂μ)
  suffices u : Q univ by
    simpa only [amount_univ, setIntegral_univ] using u .univ
  have glue : Glues Q := by
    constructor
    · intro v
      rw [setIntegral_empty, mul_zero, Budget.zero,
        h.amount_disjoint s f v (by simp), h.amount_disjoint t g v (by simp)]
    · intro V d c k l a v
      rw [integral_cut ic k, mul_add, h.amount_cut s f k, h.amount_cut t g k]
      exact (l k.left).mul (a k.flip.left)
  refine glue.of_diced ?_ univ .univ
  filter_upwards [h.diced_step s f,h.diced_step t g] with V l z v
  obtain ⟨d,cd,ed⟩ := l v
  obtain ⟨e,ce,ee⟩ := z v
  have c : EqOn cost (fun _ => |d-e|) V := by
    intro q hq
    simp [cost,cd q hq,ce q hq]
  rw [ed, ee, setIntegral_congr_fun v.isOpen.measurableSet c,
    setIntegral_const, smul_eq_mul]
  apply (h.cost _ d e).mono
  rw [mul_assoc, mul_comm (e⁺ - d⁺)⁺]
  have : (e⁺ - d⁺)⁺ ≤ |d-e| := by
    change max (max e 0 - max d 0) 0 ≤ _
    cash
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (mass_view_le v) this (posPart_nonneg _) measureReal_nonneg) h.nonneg

/-- Two partial partitions accurately sampling f yield nearby products. -/
private lemma pair {f : Plane → ℝ} (hf : Integrable f μ)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (s t : Sample) [Nonempty s.ι] [Nonempty t.ι] (g g' : Plane → ℝ),
      (∫ q, |s.step g q - f q| ∂μ) < δ →
      (∫ q, |t.step g' q - f q| ∂μ) < δ →
      Budget (s.toll (fun U q => r.atCell U (g q))) (t.toll (fun U q => r.atCell U (g' q))) ε := by
  let δ := ε / 2 / (K+1)
  have pK := add_pos_of_nonneg_of_pos h.nonneg zero_lt_one
  have d : 0 < δ := div_pos (half_pos he) pK
  refine ⟨δ,d,?_⟩
  intro s t _ _ g g' hs ht
  apply (h.compare ..).mono
  calc
    _ ≤ K * ((∫ q, |s.step g q - f q| ∂μ) + (∫ q, |t.step g' q - f q| ∂μ)) := by
      apply mul_le_mul_of_nonneg_left _ h.nonneg
      have is : Integrable (fun q => |s.step g q - f q|) μ := ((s.integrable_step g).sub hf).abs
      have it : Integrable (fun q => |t.step g' q - f q|) μ := ((t.integrable_step g').sub hf).abs
      rw [← integral_add is it]
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (is.add it)
      filter_upwards with q
      rw [Pi.add_apply]
      cash
    _ ≤ K * (δ + δ) := mul_le_mul_of_nonneg_left (add_le_add hs.le ht.le) h.nonneg
    _ ≤ ε := by
      have hδ : δ * (K+1) = ε/2 := div_mul_cancel₀ _ pK.ne'
      cash

/-! ## Convergence -/

private lemma exists_quotes {f : Plane → ℝ} (hf : Integrable f μ) :
    ∃ x, Quotes (fun U q => r.atCell U (f q)) x := by
  apply Resolves.complete
  intro ε he
  obtain ⟨δ,d,e⟩ := h.pair hf he
  have g := gauge_nonempty.and (gauge_accurate hf d)
  obtain ⟨s,n,hs⟩ := g.exists
  refine ⟨s.toll (fun U q => r.atCell U (f q)),?_⟩
  filter_upwards [g]
  rintro t ⟨nt,ht⟩
  exact ⟨e s t _ _ hs ht,e t s _ _ ht hs⟩

lemma quotes (u : Plane → ℝ) : Quotes (r.bill u) (r.consume u) := by
  have ex : ∃ x, Quotes (r.bill u) x := by
    have e : r.bill u = fun U q => r.atCell U (funded u q)⁺ :=
      funext fun U => funext fun _ => (h.posPart U _).symm
    rw [e]
    exact h.exists_quotes (costed_funded u)
  rw [consume, dite_eq_left ex]
  exact ex.choose_spec

lemma quotes_of {u} (hu : Costed u) :
    Quotes (fun U q => r.atCell U (u q)) (r.consume u) := by
  have q := h.quotes u
  unfold bill at q
  rwa [funded_eq hu] at q

lemma consume_indicator (U : Pane) (d : ℝ) :
    r.consume (U.U.indicator (fun _ => d)) = r.atCell U d := by
  apply (h.quotes_of (U.costed d)).eq _ (fun _ _ => rfl)
  apply Resolves.test.mpr
  intro ε he
  obtain ⟨δ,dpos,a⟩ := h.pair (U.integrable d) he
  let t := Sample.unit U 0
  have : Nonempty t.ι := ⟨()⟩
  have et : t.step (fun _ => d) = U.U.indicator (fun _ => d) := by
    change (∑ _ : Unit, U.U.indicator (fun _ => d)) = _
    simp
  have ht : (∫ q, |t.step (fun _ => d) q - U.U.indicator (fun _ => d) q| ∂μ) < δ := by
    simpa [et] using dpos
  have e : t.toll (fun V _ => r.atCell V d) = r.atCell U d := by
    change (∏ _ : Unit, r.atCell U d) = _
    simp
  filter_upwards [gauge_nonempty,gauge_accurate (U.integrable d) dpos] with s n hs
  rw [← e]
  exact ⟨a t s _ _ ht hs,a s t _ _ hs ht⟩

/-! ## Price and order -/

lemma stock_consume (u) : (r.consume u).Stock :=
  (h.quotes u).stock (fun U _ => h.stock U _)

lemma base_le_consume (u) : r.base ≤ r.consume u :=
  (Quotes.const h.stock_base).le (h.quotes u) (fun U _ => h.base_le U _)

lemma consume_zero : r.consume 0 = r.base :=
  (h.quotes_of Costed.zero).eq (.const h.stock_base) (fun U _ => h.zero U)

lemma consume_default {u} (hu : ¬ Costed u) : r.consume u = r.base := by
  apply (h.quotes u).eq (.const h.stock_base)
  intro U q
  rw [bill, funded, ite_eq_right hu, Pi.zero_apply, h.zero]

lemma consume_mono {u v} (hu : Costed u) (hv : Costed v)
    (e : ∀ᵐ q ∂μ, u q ≤ (v q)⁺) :
    r.consume u ≤ r.consume v :=
  (h.quotes_of hu).le_ae (h.quotes_of hv) (e.mono fun _ i U => h.mono U i)

lemma consume_sup {u v} (hu : Costed u) (hv : Costed v) :
    r.consume (u ⊔ v) = r.consume u * r.consume v :=
  (h.quotes_of (Costed.sup hu hv)).eq ((h.quotes_of hu).mul (h.quotes_of hv))
    (fun U _ => h.sup U _ _)

lemma consume_cost {u v} (hu : Costed u) (hv : Costed v) :
    Budget (r.consume u) (r.consume v)
      (K * ∫ q, ((v q)⁺ - (u q)⁺)⁺ ∂μ) := by
  rw [← integral_const_mul]
  apply (h.quotes_of hu).budget (h.quotes_of hv)
  · exact (hv.sub hu).pos_part.const_mul _
  · exact fun U _ => h.cost U _ _

end Valid
end Rung

/-! ## Uniform persistence -/

variable [Timbre] {α : Type} [Finite α]

/-- It suffices to check germinality, absorption being guaranteed in
nearby worlds at any slightly smaller positive threshold. The world
neighborhood can depend on the individual pane (and threshold). -/
theorem Rung.Valid.persists
    {r : Rung p (α → Cp p)} {K : ℝ} (h : r.Valid K)
    {C : Cart p α} {u} (hu : Costed u) (run : C.run = r.consume u)
    {z : Plane} {w : World scene p α}
    (base : ∀ {A : Type} [CommRing A] [Algebra (Cp p) A] (b : Bell p A)
      (φ : (α → Cp p) →ₐ[Cp p] A), b.Retains z φ → b.Absorbs (send φ r.base))
    {ok} (germ : Germinal u ok)
    (step : ∀ (U : Pane) (c d : ℝ), 0 < c → c < d → ok U.U d →
      ∀ᶠ N in 𝓝 w.N,
        ∀ {A : Type} [CommRing A] [Algebra (Cp p) A] (b : Bell p A)
          (φ : (α → Cp p) →ₐ[Cp p] A) (e : b.Retains z φ), (b.world z φ e).N = N →
          b.Absorbs (send φ (r.atCell U c))) :
    C.Persists z w := by
  intro ε he
  have kp := add_pos_of_nonneg_of_pos h.nonneg zero_lt_one
  obtain ⟨f,hf,cost,pos,_⟩ :=
    envelope (integrable_zero Plane ℝ μ) (div_pos (half_pos he) kp)
  simp only [Pi.zero_apply, integral_zero, zero_add] at cost pos
  let v (q) := (u q)⁺ - f q
  have hv : Costed v := (hu.sub hf).pos_part
  have cost' : Budget (r.consume v) C.run (ε / 2) := by
    rw [run]
    apply (h.consume_cost hv hu).mono
    have i : (∫ q, ((u q)⁺ - (v q)⁺)⁺ ∂μ) ≤ ε / 2 / (K+1) := by
      refine le_trans (integral_mono_ae ((hu.sub hv).pos_part) hf ?_) cost.le
      filter_upwards [pos] with q p
      exact sup_le (sub_le_comm.mp (le_posPart (v q))) p.le
    refine le_trans (mul_le_mul_of_nonneg_left i h.nonneg) ?_
    rw [← mul_div_assoc, div_le_iff₀ kp]
    cash
  -- For the slightly lowered profile v, the absorption of a cell action
  -- holds locally, uniformly in all nearby realizations.
  have fine : Fine (fun U q => ∀ᶠ N in 𝓝 w.N,
      ∀ {A : Type} [CommRing A] [Algebra (Cp p) A] (b : Bell p A)
        (φ : (α → Cp p) →ₐ[Cp p] A) (e : b.Retains z φ), (b.world z φ e).N = N →
        b.Absorbs (send φ (r.atCell U (v q)))) := by
    filter_upwards [germ,pos] with q g p
    by_cases n : v q ≤ 0
    · refine ⟨univ, univ_mem, fun U _ => Eventually.of_forall ?_⟩
      intro _ A _ _ b φ e _
      rw [h.of_nonpos U n]
      exact base b φ e
    have lt : v q < u q := by
      change ¬ max (u q) 0 - f q ≤ 0 at n
      change max (u q) 0 - f q < _
      cash
    obtain ⟨d,l,t⟩ := exists_between lt
    obtain ⟨V,m,a⟩ := g d ⟨(not_le.mp n).trans l,t⟩
    exact ⟨V,m,fun U s => step U _ _ (not_le.mp n) l (a _ U.cell U.away s)⟩
  -- Choose a single sufficiently local sample, whose product pays for
  -- the entire profile within ε; then send it to the various realizations.
  obtain ⟨s,g,_,cheap⟩ :=
    (fine.eventually.and (Resolves.test.mp (h.quotes_of hv) _ (half_pos he))).exists
  have pay := cheap.trans cost'
  rw [add_halves] at pay
  filter_upwards [eventually_all.mpr g] with N n
  intro A _ _ b φ e w
  refine ((pay.map (send φ) (send_cash φ)).mul_left b).left ?_
  rw [Sample.toll, map_prod]
  exact Absorbs.prod (fun i _ => n i b φ e w)

end OAI.NumberTheory.BSD.C02.Sampler
