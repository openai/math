module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI

/-!
# Perturbations in carrier space: small roots and plank avoidance

At several steps of the junction construction one wants to move carriers by a small
amount, preserving constraints while arranging nondegeneracy of a *table* of tests.

* A form of Bang's method for avoiding planks (slabs), with output bounds in
  each coordinate separately. Works on tables.
* For the quadratic constraints: a root near a simple root; and a move on two
  legs, preserving both charges as well as total transverse momentum.

See ADS, `jfabric`, “Separation of divisors and lifting to integral labels”
and the preceding simultaneous-choice arguments.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Motion

set_option autoImplicit false

public section
noncomputable section

open ZoomCalc

/-! ## Small steps -/

section Step
variable [Zoom] {a b c : K} {r s t : ℝ}

/-- Small root of `a x² + 2 b x = c` near a simple zero. -/
@[expose] def step (a b c : K) : K :=
  c / b / (1 + K.sqrt (1 + a*c/b^2))

private theorem low_one_add {x : K} (hx : 0 ≤ x) : Low 0 (1+x) :=
  ExactPrice.one.low.of_abs_le (by
    simpa using (le_add_of_nonneg_right (a := 1) hx).trans (le_abs_self _))

theorem price_step (hb : Low s b) (hc : Price t c) : Price (t-s) (step a b c) := by
  simpa only [step, sub_zero] using (hc.div hb).div (low_one_add <| K.sqrt_nonneg (1 + a*c/b^2))

theorem step_spec (ha : Price r a) (hb : Low s b) (hc : Price t c) (h : 2*s < r+t) :
    a*(step a b c)^2 + 2*b*step a b c = c := by
  have hlt := ((ha.mul hc).div (hb.pow 2)).high (q := 0) (by push_cast; linarith)
  have hu := hlt.abs_lt ExactPrice.one.low
  rw [abs_one, abs_lt] at hu
  let x := K.sqrt (1 + a*c/b^2)
  have hx : x^2 = 1 + a*c/b^2 := K.sq_sqrt (by linarith [hu.1])
  have hd : 1+x ≠ 0 := (low_one_add (K.sqrt_nonneg _)).ne_zero
  have he : b ≠ 0 := hb.ne_zero
  dsimp only [step]
  change a*(c/b/(1+x))^2 + 2*b*(c/b/(1+x)) = c
  field_simp at hx ⊢
  linear_combination -c * hx

variable {A R : Type} [Reps A R] {S : Set A}

theorem liftsOn_step {a b c : A → K} (ha : LiftsOn a S) (hb : LiftsOn b S) (hc : LiftsOn c S)
    (hb₀ : ∀ i ∈ S, b i ≠ 0) : LiftsOn (fun i => step (a i) (b i) (c i)) S :=
  (hc.div hb hb₀).div
    (LiftsOn.add (.const 1) (LiftsOn.add (.const 1) ((ha.mul hc).div (hb.pow 2)
      (fun i hi => pow_ne_zero _ <| hb₀ i hi))).sqrt)
    (fun _ _ => (low_one_add (K.sqrt_nonneg _)).ne_zero)

/-- Opposite displacements of two legs in transverse momentum, for desired
increment `D` in the sum of `b²/q`. Takes just the charges and pitch difference. -/
@[expose] def swap (q p d D : K) : K := step (q⁻¹+p⁻¹) d D

variable {q p d b' D : K}

theorem price_swap (hd : Low s d) (hD : Price t D) :
    Price (t-s) (swap q p d D) := price_step hd hD

theorem swap_spec (hq : Low r q) (hp : Low r p) (hd : Low s d)
    (hD : Price t D) (h : 2*s+r < t) (hy : b/q - b'/p = d) :
    let δ := swap q p d D
    (b+δ)^2/q + (b'-δ)^2/p = b^2/q + b'^2/p + D := by
  have hb := step_spec (hq.inv.add hp.inv) hd hD (by linarith)
  dsimp only [swap]
  linear_combination hb + 2*step (q⁻¹+p⁻¹) d D * hy

theorem liftsOn_swap {q p d D : A → K} (hq : LiftsOn q S) (hp : LiftsOn p S)
    (hd : LiftsOn d S) (hD : LiftsOn D S)
    (hq₀ : ∀ i ∈ S, q i ≠ 0) (hp₀ : ∀ i ∈ S, p i ≠ 0) (hd₀ : ∀ i ∈ S, d i ≠ 0) :
    LiftsOn (fun i => swap (q i) (p i) (d i) (D i)) S :=
  liftsOn_step ((hq.inv hq₀).add (hp.inv hp₀)) hd hD hd₀

end Step

/-! ## Plank lemma on tables -/

open Finset in
private theorem plank_fin {I J : Type} (s : Finset I) (t : Finset J)
    (a : I → J → ℝ) (b w : I → ℝ) :
    ∃ x : J → ℝ,
      (∀ j, |x j| ≤ ∑ i ∈ s, |a i j| * |w i|) ∧
      (∀ i ∈ s, ∀ j ∈ t, |w i| * a i j ^ 2 ≤ |b i + ∑ k ∈ t, a i k * x k|) := by
  classical
  let u (d : Finset I) (i : I) := if i ∈ d then w i else -w i
  let pair d (f : I → ℝ) := ∑ i ∈ s, f i * u d i
  let x d j := pair d (a · j)
  -- Maximize the squared length plus a bias over all signs.
  let F d := (∑ j ∈ t, x d j ^ 2) + 2 * pair d b
  obtain ⟨d, _, h⟩ := exists_max_image s.powerset F ⟨s, by simp⟩
  have hu i : |u d i| = |w i| := by dsimp [u]; split <;> simp
  use x d
  constructor
  · intro j
    simpa only [pair, x, abs_mul, hu] using (abs_sum_le_sum_abs (fun i => a i j * u d i) s)
  intro i hi j hj
  let d' := s.filter fun k => (k ∈ d ↔ k ≠ i)
  have change (f) : pair d' f = pair d f - 2 * u d i * f i := by
    dsimp only [pair]
    rw [← sum_erase_add _ _ hi, ← sum_erase_add s _ hi]
    have hui : u d' i = -(u d i) := by by_cases hm : i ∈ d <;> simp [u, d', hi, hm]
    rw [hui, add_sub_assoc]
    refine congrArg₂ (· + ·) (sum_congr rfl ?_) (by ring)
    intro k hk
    obtain ⟨ne, ks⟩ := mem_erase.mp hk
    simp [u, d', ne, ks]
  let q := u d i
  let y := b i + ∑ k ∈ t, a i k * x d k
  have hz : F d' - F d = 4 * (q^2 * ∑ k ∈ t, a i k ^ 2) - 4*q*y := by
    have step k : x d' k ^ 2 = x d k ^ 2 + (4*q^2 * (a i k ^ 2) - 4*q * (a i k * x d k)) := by
      dsimp only [q, x]; rw [change]; ring
    simp only [F, step, change, y, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    dsimp only [q]; ring
  have hd' : d' ∈ s.powerset := mem_powerset.mpr (filter_subset _ _)
  rw [← hu]
  change |q| * a i j ^ 2 ≤ |y|
  by_cases hq : q = 0
  · simpa only [hq, abs_zero, zero_mul] using abs_nonneg y
  apply le_of_mul_le_mul_left _ <| abs_pos.mpr hq
  rw [← mul_assoc, ← sq, sq_abs, ← abs_mul]
  calc
    q^2 * a i j ^ 2 ≤ q^2 * ∑ k ∈ t, a i k ^ 2 :=
      mul_le_mul_of_nonneg_left (single_le_sum (fun _ _ => sq_nonneg _) hj) (sq_nonneg _)
    _ ≤ q*y := by linear_combination (h _ hd') / 4 - hz/4
    _ ≤ |q*y| := le_abs_self _

open Ultra

section
variable [GenericTheory] [Zoom]
variable {I R J S : Type} [Reps I R] [Tabular I] [Reps J S] [Tabular J]

private theorem samples_tab : Samples (tabZ I) (tableRule (tableZ I)) := by
  refine Rule.Valid.samples
    ⟨.of_forall (.inl fun _ _ => zero_le_one), ?_, ?_⟩
  · intro x hx
    simp only [tableRule, Rule.set, Set.image_id] at hx
    simpa using (tabulates I).sound hx
  · simpa [tableRule, Rule.mass] using (tabulates I).moderate

private theorem reads_sum {f : I → K} {g : Hy (R → ℝ)} (hf : Models f g) :
    Reads (integralZ (tabZ I) f) (∑ r ∈ tableZ I, g r) := by
  simpa [tableRule, Rule.eval] using samples_tab.reads_k hf

/-- Plank lemma in `K`. There is a vector of small displacements `x` such that
every affine test `i` gets a response, in absolute value, at least the weight
times any squared coefficient. In particular one can impose positions with
nonuniform (even vanishing) weights.

Use `|w i|` as weights to avoid any side condition on nonnegativity. -/
theorem plank {a : I → J → K} {b w : I → K}
    (ha : Lifts (Function.uncurry a)) (hb : Lifts b) (hw : Lifts w) :
    ∃ x : J → K, Lifts x ∧
      (∀ j, |x j| ≤ ∫ᶻ i, |a i j| * |w i| ∂tabZ I) ∧
      (∀ i j, |w i| * a i j ^ 2 ≤ |b i + ∫ᶻ k, a i k * x k ∂tabZ J|) := by
  obtain ⟨A, ha⟩ := ha
  obtain ⟨B, hb⟩ := hb
  obtain ⟨W, hw⟩ := hw
  choose X hX hY using fun [UIdx] =>
    plank_fin (tableZ I) (tableZ J) (fun i j => A (i, j)) B W
  have hi (j : J) :
      Reads (∫ᶻ i, |a i j| * |w i| ∂tabZ I) (∑ r ∈ tableZ I, |A (r, rep j)| * |W r|) :=
    reads_sum fun _ _ _ hz =>
      (ha.reads_univ (hz.pair (.rep j))).abs.mul (hw.reads_univ hz).abs
  choose x hx using fun j => Moderate.exists_value
    ((hi j).moderate.of_bound (x := X (rep j))
      (.of_abs_le (.of_forall ((hX _).trans (le_abs_self _)))))
  have mx : Models x X := fun j _ _ h =>
    (hx j).congr (((Reads.rep j).ev_eq h).mono fun e => congrArg X e)
  refine ⟨x, mx.lifts, fun j => (hx j).abs.le (hi j) (.of_forall (hX _)), fun i j => ?_⟩
  have ri := Reads.rep i
  have rj := Reads.rep j
  have hk : Models (fun k => a i k * x k) (fun k => A (rep i, k) * X k) :=
    fun _ _ _ hz => (ha.reads_univ (ri.pair hz)).mul (mx.reads_univ hz)
  exact ((hw.reads_univ ri).abs.mul ((ha.reads_univ (ri.pair rj)).pow 2)).le
    ((hb.reads_univ ri).add (reads_sum hk)).abs
    ((ri.mem_tableZ.and rj.mem_tableZ).mono fun h => hY _ h.1 _ h.2)

end

/-! ## Plank lemma in finitary form

Though we impose many tests, an individual test is finitary; for example it only sees
legs of a (finite) alias and those used in the relevant restoring moves. For convenience,
an interface so the tests don't have to be written as sums.

Here "finitary" refers to genuine finiteness, not table-finiteness.
-/

variable {I R J S X Y : Type}

/-- Depends only on finitely many coordinates. -/
@[expose] def Finitary (L : (J → X) → Y) : Prop :=
  ∃ s : Finset J, ∀ f g, (∀ j ∈ s, f j = g j) → L f = L g

namespace Finitary

variable {Z : Type}

theorem eval (j : J) : Finitary (fun x : J → X => x j) :=
  ⟨{j}, fun _ _ e => e j (Finset.mem_singleton_self _)⟩

theorem const (c : Y) : Finitary (fun _ : J → X => c) :=
  ⟨∅, fun _ _ _ => rfl⟩

theorem map {f : (J → X) → Y} (h : Finitary f) (p : Y → Z) :
    Finitary (fun x => p (f x)) :=
  let ⟨s, hs⟩ := h
  ⟨s, fun _ _ e => congrArg p (hs _ _ e)⟩

theorem comp {f : (I → Y) → Z} {g : (J → X) → I → Y} (h : Finitary f)
    (k : ∀ i, Finitary (fun x => g x i)) : Finitary (fun x => f (g x)) := by
  classical
  obtain ⟨s, h⟩ := h
  choose t ht using k
  exact ⟨s.biUnion t, fun _ _ e => h _ _ fun i hi => ht i _ _ fun j hj =>
    e j (Finset.mem_biUnion.mpr ⟨_, hi, hj⟩)⟩

theorem prod {f : (J → X) → Y} {g : (J → X) → Z} (h : Finitary f) (k : Finitary g) :
    Finitary (fun x => (f x, g x)) := by
  classical
  obtain ⟨s, h⟩ := h
  obtain ⟨t, k⟩ := k
  refine ⟨s ∪ t, fun _ _ e => Prod.ext ?_ ?_⟩
  · exact h _ _ fun j hj => e j (Finset.mem_union_left _ hj)
  · exact k _ _ fun j hj => e j (Finset.mem_union_right _ hj)

theorem add [Add Y] {f g : (J → X) → Y} (h : Finitary f) (k : Finitary g) :
    Finitary (fun x => f x + g x) :=
  (h.prod k).map (fun p => p.1+p.2)

theorem sum [AddCommMonoid Y] {f : I → (J → X) → Y} {s : Finset I}
    (h : ∀ i ∈ s, Finitary (f i)) :
    Finitary (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun a ha =>
      h a (Finset.mem_insert_of_mem ha))

end Finitary

variable [Zoom]

open scoped Classical

/-- Basis displacement at a coordinate. -/
@[expose] def kick (j k : J) : K := if k = j then 1 else 0

theorem price_kick (j k : J) : Price 0 (kick j k) := by
  unfold kick
  split
  · exact .one
  · exact .zero

private theorem expand {L : (J → K) → K} (h : Finitary L) (hl : IsLinearMap K L) :
    ∃ s : Finset J, (∀ j ∉ s, L (kick j) = 0) ∧
      ∀ x, L x = ∑ j ∈ s, L (kick j) * x j := by
  obtain ⟨s, h⟩ := h
  refine ⟨s, fun j hj => (h _ 0 (fun k hk => ?_)).trans hl.map_zero, fun x => ?_⟩
  · simp [kick, show k ≠ j from fun e => hj (e ▸ hk)]
  · rw [h x (∑ j ∈ s, x j • kick j)]
    · refine (map_sum hl.mk' _ _).trans ?_
      change ∑ j ∈ s, L (x j • kick j) = _
      simp only [hl.map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => mul_comm ..
    · intro k hk
      simp [Finset.sum_apply, kick, hk]

variable [Reps J S] [Tabular J]

private theorem reads_kick {j k : J} {u v : Hy S} (h : Reads j u) (g : Reads k v) :
    Reads (kick j k) (if v = u then (1 : ℝ) else 0) := by
  unfold kick
  split
  · exact Reads.one.congr (((g.eq_iff h).mp ‹_›).mono fun e => (ite_eq_left e).symm)
  · exact Reads.zero.congr ((ev_not.mpr (mt (g.eq_iff h).mpr ‹_›)).mono fun e => (ite_eq_right e).symm)

theorem lifts_kick : Lifts (fun p : J × J => kick p.1 p.2) :=
  ⟨fun p => if p.2 = p.1 then 1 else 0, fun _ _ _ h => reads_kick h.fst h.snd⟩

variable [GenericTheory]

private theorem integral_kick (j : J) : integralZ (tabZ J) (kick j) = 1 := by
  have r := Reads.rep j
  have h : Models (kick j) (fun u => if u = rep j then (1 : ℝ) else 0) :=
    fun _ _ _ => reads_kick r
  exact (reads_sum h).eq .one (r.mem_tableZ.mono fun e => by simp [e])

theorem Finitary.integral {L : (J → K) → K} (h : Finitary L)
    (hl : IsLinearMap K L) (x) :
    ∫ᶻ j, L (kick j) * x j ∂tabZ J = L x := by
  obtain ⟨s, zero, e⟩ := expand h hl
  have he j : L (kick j) * x j = ∑ k ∈ s, (L (kick k)*x k)*kick k j := by
    by_cases hj : j ∈ s
    · simp [kick, hj]
    · rw [zero j hj]
      simp [kick, hj]
  rw [funext he, integralZ_sum]
  simp only [integralZ_const_mul, integral_kick, mul_one]
  exact (e _).symm

variable [Reps I R] [Tabular I]
variable {L : I → (J → K) → K} {b : I → K}

/-- Plank lemma with affine tests given as finitary linear part and constant term. -/
theorem plank_forms {w : I → K}
    (locality : ∀ i, Finitary (L i))
    (linear : ∀ i, IsLinearMap K (L i))
    (coeff : Lifts (fun p : I × J => L p.1 (kick p.2)))
    (hb : Lifts b) (hw : Lifts w) :
    ∃ x : J → K, Lifts x ∧
      (∀ j, |x j| ≤ ∫ᶻ i, |L i (kick j)| * |w i| ∂tabZ I) ∧
      (∀ i j, |w i| * L i (kick j) ^ 2 ≤ |b i + L i x|) := by
  obtain ⟨x, xl, hx, e⟩ := plank (a := fun i j => L i (kick j)) coeff hb hw
  exact ⟨x, xl, hx, fun i j => (locality i).integral (linear i) x ▸ e i j⟩

private theorem price_sum {f : I → K} {p q : ℝ}
    (hp : Price p (tabCard I)) (hl : Lifts f)
    (hq : ∀ i, Price q (f i)) :
    Price (p+q) (integralZ (tabZ I) f) := by
  have hm : (tabZ I).mass = tabCard I :=
    samples_tab.mass.eq (reads_tabCard I) (.of_forall (by simp [tableRule, Rule.mass]))
  have : (tabZ I).Finite := ⟨compactZ_tabular, ⟨_, samples_tab⟩⟩
  exact price_integralZ_finite (hm.symm ▸ hp) hl (fun i _ => hq i)

/-- Avoid all affine tests that could respond to individual motions.

We seek displacements of valuation at least `u`. The number of tests and
the coefficients in their linear parts have valuation at least `-h`, with
`h` meant to be a small fraction of `u`. A test responds well to the
joint displacement whenever the value of its linear part on **some**
displacement of valuation `-h` is sufficiently large. This witness need
not lift. -/
theorem dodge {h : ℝ} (u : ℝ)
    (count : Price (-h) (tabCard I))
    (locality : ∀ i, Finitary (L i))
    (linear : ∀ i, IsLinearMap K (L i))
    (coeff : Lifts (fun p : I × J => L p.1 (kick p.2)))
    (bound : ∀ i j, Price (-h) (L i (kick j))) (hb : Lifts b) :
    ∃ x : J → K, Lifts x ∧ (∀ j, Price u (x j)) ∧
      ∀ i (d : J → K), (∀ j, Price (-h) (d j)) → Low h (L i d) →
        Low (u + 6*h) (b i + L i x) := by
  let w := mon (u+2*h)
  obtain ⟨x, l, p, q⟩ := plank_forms locality linear coeff hb (.const w)
  refine ⟨x, l, fun j => ?_, fun i d hd he => ?_⟩
  · have hl : Lifts (fun i => L i (kick j)) :=
      coeff.comp (.pair .id (.const j)) (Set.mapsTo_univ ..)
    have a := price_sum count (hl.abs.mul (.const |w|))
      (fun i => (bound i j).abs.mul (Price.mon _).abs)
    exact (a.of_abs_le ((p j).trans (le_abs_self _))).mono (by linarith)
  · have : ∃ j, Low (2*h) (L i (kick j)) := by
      by_contra! e
      obtain ⟨_, _, a⟩ := expand (locality i) (linear i)
      rw [a] at he
      refine he (High.sum fun j _ => ?_)
      exact ((not_low_iff.mp (e j)).mul_price (hd j)).mono (by linarith)
    obtain ⟨j, hj⟩ := this
    have hw : Low (u+2*h) w := (ExactPrice.mon _).low
    have a := hw.abs.mul (hj.pow 2)
    have z := q i j
    exact (a.of_abs_le (by rwa [abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))])).mono
      (by push_cast; linarith)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Fab.Motion
