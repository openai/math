module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorJSysTable

/-!
# Picking frequency multipliers

An avoidance lemma used for clearance at D beam overlaps.
An energy test (squared), or a null-family square test, is a
quadratic form in multipliers, with fixed finite arity. Many
such tests must pass simultaneously. The inputs depend on
the test, by means of a key for each multiplier. Aliasing
is allowed: inputs may share a key.

Ordinary finite argument: sample a grid. If a quadratic
is witnessed by a direction with zero-one entries, then
along lines with that direction its leading coefficient
is the witness evaluation. Very few samples fail on each
such line.

We transfer to liftable multipliers on a table of tests over
the Robinson field. Costs depend mildly on table size
and **not** on arity.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Lottery

set_option autoImplicit false

@[expose] public section
noncomputable section

open ZoomCalc Finset

abbrev Form (ι R : Type) := Fin 3 → ι → R

variable {ι A P : Type} [Fintype ι]

def eval {R : Type} [CommRing R] (f : Form ι R) (x : ι → R) : R :=
  (f 0 ⬝ᵥ x) * (f 2 ⬝ᵥ x) - (f 1 ⬝ᵥ x) ^ 2

def mask {R : Type} [Zero R] [One R] (m : ι → Bool) (i : ι) : R :=
  if m i then 1 else 0

def Matches (m : ι → Bool) (key : ι → A) : Prop :=
  ∀ i j, key i = key j → m i = m j

namespace Grid

variable {n : ℕ}

theorem apart {a b : Fin n} (h : a ≠ b) : 1 ≤ |(a.val:ℝ)-b.val| := by
  rcases lt_or_gt_of_ne h with h' | h'
  · refine le_trans ?_ (neg_le_abs _)
    have h'' : (a.val:ℝ)+1 ≤ b.val := by exact_mod_cast Fin.lt_def.mp h'
    linarith only [h'']
  · exact le_trans (le_sub_iff_add_le'.mpr (by exact_mod_cast Fin.lt_def.mp h')) (le_abs_self _)

theorem apart_mul (x : ℝ) {a b : Fin n} (h : a ≠ b) :
    |x| ≤ |x * (a.val - b.val)| := by
  rw [abs_mul]
  exact le_mul_of_one_le_right (abs_nonneg _) (apart h)

def poly (a b c : ℝ) (x : Fin n) : ℝ :=
  a * (x.val:ℝ)^2 + b * x.val + c

theorem few {a b c : ℝ} {s : Finset (Fin n)}
    (h : ∀ i ∈ s, |poly a b c i| < |a|/4) : s.card ≤ 2 := by
  have pair {i j} (hi : i ∈ s) (hj : j ∈ s) (ne : i ≠ j) :
      |a * (i.val + j.val) + b| < |a|/2 := by
    refine (apart_mul _ ne).trans_lt ?_
    rw [show (a * (i.val + j.val) + b) * (i.val - j.val) =
      poly a b c i - poly a b c j by unfold poly; ring]
    exact (abs_sub ..).trans_lt ((add_lt_add (h _ hi) (h _ hj)).trans_eq (by ring))
  by_contra! hc
  obtain ⟨i, hi, j, hj, k, hk, ij, ik, jk⟩ := two_lt_card.mp hc
  have w := (abs_sub ..).trans_lt (add_lt_add (pair hi hj ij) (pair hi hk ik))
  rw [add_sub_add_right_eq_sub, ← mul_sub, add_sub_add_left_eq_sub, add_halves] at w
  exact (apart_mul a jk).not_gt w

theorem poly_eval (f : Form ι ℝ) (x v : ι → ℝ) (d : ℝ) :
    ∃ b c, ∀ i : Fin n, eval f (x + (i.val * d) • v) = poly (eval f v * d^2) b c i := by
  refine ⟨d * ((f 0 ⬝ᵥ x) * (f 2 ⬝ᵥ v) + (f 0 ⬝ᵥ v) * (f 2 ⬝ᵥ x) -
    2 * (f 1 ⬝ᵥ x) * (f 1 ⬝ᵥ v)), eval f x, fun i => ?_⟩
  simp only [eval, dotProduct_add, dotProduct_smul, smul_eq_mul, poly]
  ring

def num (d : ℝ) (i : Fin n) : ℝ := 1 + i.val * d

def bad (f : Form ι ℝ) (k : ι → A) (m : ι → Bool) (d : ℝ) (x : A → Fin n) : Prop :=
  Matches m k ∧ |eval f (fun i => num d (x (k i)))| < |eval f (mask m) * d^2|/4

variable [NeZero n]

def carry (x y : Fin n) := decide (n ≤ x.val + y.val)

theorem num_shift (x t : Fin n) (d : ℝ) (b : Bool) :
    let y := if b then t else 0
    num d (x+y) =
      (num d x - (if carry x y then n*d else 0)) +
        (t.val*d) * (if b then 1 else 0) := by
  cases b
  · simp [carry, not_le.mpr x.isLt]
  simp only [num, Fin.val_add_eq_ite, carry, decide_eq_true_eq, ite_true]
  split_ifs with h
  · rw [Nat.cast_sub h, Nat.cast_add]
    ring
  · rw [Nat.cast_add]
    ring

def step (k : ι → A) (m : ι → Bool) (t : Fin n) (a : A) :=
  if Function.extend k m (fun _ => false) a then t else 0

theorem few_shifts {f : Form ι ℝ} {k : ι → A} {m : ι → Bool} {d : ℝ}
    (x : A → Fin n) {s : Finset (Fin n)}
    (h : ∀ t ∈ s, bad f k m d (x + step k m t)) :
    s.card ≤ 2 ^ Fintype.card ι * 2 := by
  classical
  let bits (t : Fin n) (i : ι) := carry (x (k i)) (step k m t (k i))
  rw [card_eq_sum_card_fiberwise (f := bits) (t := univ) (fun _ _ => mem_univ _)]
  calc
    _ ≤ ∑ _ : ι → Bool, 2 := Finset.sum_le_sum fun c _ => ?_
    _ = _ := by simp
  let v (i : ι) := num d (x (k i)) - if c i then n*d else 0
  obtain ⟨a, b, hab⟩ := poly_eval (n := n) f v (mask m) d
  apply few (a := eval f (mask m) * d^2) (b := a) (c := b)
  intro t ht
  obtain ⟨hs, he⟩ := mem_filter.mp ht
  obtain ⟨hm, hw⟩ := h t hs
  rw [← hab]
  have factor : Function.FactorsThrough m k := fun i j => hm i j
  have eq : (fun i => num d ((x + step k m t) (k i))) =
      v + (t.val*d) • mask m := by
    funext i
    simp only [Pi.add_apply, step, Pi.smul_apply, smul_eq_mul, mask, v, ← he, bits,
      factor.extend_apply]
    exact num_shift ..
  rwa [← eq]

omit [NeZero n] in
private theorem avoid {X E : Type} [Nonempty X] [Fintype X] [Fintype E] (p : E → X → Prop)
    (σ : E → Fin n → X ≃ X) {m : ℕ}
    (few : ∀ i x (s : Finset (Fin n)), (∀ t ∈ s, p i (σ i t x)) → s.card ≤ m)
    (hn : Fintype.card E * m < n) :
    ∃ x, ∀ i, ¬ p i x := by
  classical
  by_contra! h
  let w i x := if p i x then 1 else (0:ℕ)
  have upper (i x) : ∑ t, w i (σ i t x) ≤ m := by
    simp only [w, sum_boole, Nat.cast_id]
    exact few i x _ (fun _ ht => (mem_filter.mp ht).2)
  have lower (x) : 1 ≤ ∑ i, w i x := by
    obtain ⟨i, hi⟩ := h x
    have : w i x = 1 := ite_eq_left hi
    rw [← this]
    exact single_le_sum (f := fun j => w j x) (fun _ _ => Nat.zero_le _) (mem_univ i)
  apply lt_irrefl (∑ _ : X, n)
  calc
    _ = ∑ _ : Fin n, ∑ _ : X, 1 := by simp [mul_comm]
    _ ≤ ∑ _ : Fin n, ∑ x, ∑ i, w i x := sum_le_sum fun _ _ => sum_le_sum fun _ _ => lower _
    _ = ∑ t, ∑ i, ∑ x, w i (σ i t x) := by
      refine sum_congr rfl (fun t _ => ?_)
      rw [sum_comm]
      exact sum_congr rfl (fun i _ => ((σ i t).sum_comp (w i)).symm)
    _ = ∑ i, ∑ x, ∑ t, w i (σ i t x) := sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)
    _ < _ := by
      rw [sum_comm]
      refine sum_lt_sum_of_nonempty (by simp) fun x _ => ?_
      exact (sum_le_sum fun i _ => upper i x).trans_lt (by simpa)

variable (ι) in
def cost : ℕ := 2 ^ Fintype.card ι * (2 ^ Fintype.card ι * 2)

theorem finite_pick [Fintype P] [Fintype A] (f : P → Form ι ℝ) (k : P → ι → A)
    (hn : Fintype.card P * cost ι < n) (d : ℝ) :
    ∃ x : A → Fin n, ∀ p m, ¬ bad (f p) (k p) m d x := by
  classical
  obtain ⟨x, hx⟩ := avoid
    (fun (i : P × (ι → Bool)) => bad (f i.1) (k i.1) i.2 d)
    (fun i (t : Fin n) => Equiv.addRight (step (k i.1) i.2 t))
    (fun i x _ => few_shifts x) (by simpa [cost, mul_assoc] using hn)
  exact ⟨x, fun p m => hx (p, m)⟩

theorem pick_indices (s : Finset P) (f : P → Form ι ℝ) (k : P → ι → A)
    (hn : s.card * cost ι < n) (d : ℝ) :
    ∃ x : A → Fin n, ∀ p ∈ s, ∀ m, ¬ bad (f p) (k p) m d x := by
  classical
  let t : Finset A := (s ×ˢ univ).image (fun i => k i.1 i.2)
  let keys (p : s) (i : ι) : t :=
    ⟨k p i, mem_image.mpr ⟨(p.1, i), mem_product.mpr ⟨p.2, mem_univ _⟩, rfl⟩⟩
  obtain ⟨x, hx⟩ := finite_pick (fun p => f p.1) keys (n := n) (by simpa) d
  let y (a : A) := if h : a ∈ t then x ⟨a, h⟩ else 0
  refine ⟨y, ?_⟩
  rintro p hp m ⟨hm, hb⟩
  refine hx ⟨p, hp⟩ m ⟨(fun i j h => hm i j (congrArg Subtype.val h)), ?_⟩
  have eq (i : ι) : y (k p i) = x (keys ⟨p, hp⟩ i) :=
    dite_eq_left (keys ⟨p, hp⟩ i).property
  simp only [eq] at hb
  exact hb

theorem pick_real (s : Finset P) (f : P → Form ι ℝ) (k : P → ι → A)
    (d : ℝ) :
    ∃ h : A → ℝ,
      (∀ a, |h a - 1| ≤ (s.card * (cost ι:ℝ) + 1) * |d|) ∧
      (∀ a b, h a ≠ h b → |d| ≤ |h a - h b|) ∧
      ∀ p ∈ s, ∀ m, Matches m (k p) →
        |eval (f p) (mask m) * d^2| ≤ 4 * |eval (f p) (h ∘ k p)| := by
  obtain ⟨x, hx⟩ := pick_indices s f k (Nat.lt_succ_self _) d
  refine ⟨num d ∘ x, ?_, ?_, ?_⟩
  · intro a
    rw [Function.comp_apply, num, add_sub_cancel_left, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (x a).isLt.le) (abs_nonneg _)
  · intro a b ne
    have hne : x a ≠ x b := fun h => ne (congrArg (num d) h)
    rw [Function.comp_apply, Function.comp_apply, num, num, add_sub_add_left_eq_sub,
      ← sub_mul, mul_comm]
    exact apart_mul d hne
  · intro p hp m hm
    rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 4)]
    exact le_of_not_gt (fun h => hx p hp m ⟨hm, h⟩)

end Grid

/-! ## Transfer to a zoom -/

open Ultra
variable [Zoom]

theorem eval_reads {f : Form ι K} {g : Hy (Form ι ℝ)} {x} {y : Hy (ι → ℝ)}
    (hf : Reads f g) (hx : Reads x y) :
    Reads (eval f x) (eval g y) := by
  have E (i) : Reads (f i ⬝ᵥ x) (g i ⬝ᵥ y) :=
    Reads.sum fun j _ => (hf i j).mul (hx j)
  exact ((E 0).mul (E 2)).sub ((E 1).pow 2)

omit [Fintype ι] in
theorem mask_reads (m : ι → Bool) : Reads (mask m : ι → K) (mask m) := by
  intro i
  cases h : m i
  · simpa [mask, h] using (Reads.zero (A := K))
  · simpa [mask, h] using (Reads.one (A := K))

variable {R S : Type} [Reps P S] [Reps A R]

omit [Zoom] in
theorem Matches.ev {m} {k : ι → A} {l : Hy (ι → R)} (h : Matches m k) (g : Reads k l) :
    Ev (Matches m l) := by
  refine Filter.eventually_all.mpr (fun i => Filter.eventually_all.mpr fun j => ?_)
  refine ev_imp.mpr (fun e => ?_)
  have t := h i j ((g i).eq (g j) e)
  exact Ev.of_forall t

variable [DiscreteZ A]

private theorem to_zoom (g : Hy (R → ℝ)) {b : K} {B : Hy ℝ} (hb : Reads b B)
    (h : Ev (∀ a, |g a - 1| ≤ B)) :
    ∃ f : A → K, ModelsOn f g Set.univ ∧ ∀ a, |f a - 1| ≤ b := by
  have ex (a : A) : ∃ t : K, Reads t (g (rep a)) := by
    have ha : Moderate (g (rep a) - 1) :=
      hb.moderate.of_bound (.of_abs_le (h.mono (fun hu => (hu _).trans (le_abs_self _))))
    refine Moderate.exists_value ?_
    simpa using ha.add (Moderate.const 1)
  choose f hf using ex
  refine ⟨f, ?_, ?_⟩
  · intro a _ x hx
    exact (hf a).congr (((Reads.rep a).ev_eq hx).mono (fun eq => congrArg _ eq))
  · exact fun a => ((hf a).sub .one).abs.le hb (h.mono fun hu => hu _)

variable [Tabular P] {f : P → Form ι K} {k : P → ι → A}

theorem pick_raw (hf : Lifts f) (hk : Lifts k) (d : K) :
    ∃ h : A → K, Lifts h ∧
      (∀ a, |h a - 1| ≤ (tabCard P * Grid.cost ι + 1) * |d|) ∧
      (∀ a b, h a ≠ h b → |d| ≤ |h a - h b|) ∧
      ∀ p m, Matches m (k p) →
        |eval (f p) (mask m) * d^2| ≤ 4 * |eval (f p) (h ∘ k p)| := by
  obtain ⟨F, hF⟩ := hf
  obtain ⟨K', hK⟩ := hk
  choose g g₁ g₂ g₃ using (fun [UIdx] => Grid.pick_real (tableZ P) F K' (rep d))
  obtain ⟨h, hr, hb⟩ := to_zoom (A := A) g
    ((((reads_tabCard P).mul (.natCast (Grid.cost ι))).add .one).mul (Reads.rep d).abs)
    (.of_forall g₁)
  refine ⟨h, ⟨_,hr⟩, hb, ?_, ?_⟩
  · intro a b ne
    have ha := hr trivial (Reads.rep a)
    have hb := hr trivial (Reads.rep b)
    have e : Ev (g (rep a) ≠ g (rep b)) := ev_not.mpr fun e => ne (ha.eq hb e)
    exact (Reads.rep d).abs.le (ha.sub hb).abs (e.mono (fun h => g₂ _ _ h))
  · intro p m hm
    have key := hK trivial (Reads.rep p)
    have comp : Reads (h ∘ k p) (g ∘ K' (rep p)) := fun i => hr trivial (key i)
    have ev := hF trivial (Reads.rep p)
    exact ((eval_reads ev (mask_reads m)).mul ((Reads.rep d).pow 2)).abs.le
      ((Reads.ofNat 4).mul (eval_reads ev comp).abs)
      (((Reads.rep p).mem_tableZ.and (hm.ev key)).mono fun t => g₃ _ t.1 m t.2)

/-- Avoid all keyed tests at once. The last clause controls the
actual evaluation given a Boolean witness on the keys used by
the test. The pairwise clause need not imply injectivity. -/
theorem pick {b : ℝ} (pos : 0 ≤ b) (card : Price (-b) (tabCard P))
    (hf : Lifts f) (hk : Lifts k) :
    ∃ h : A → K, Lifts h ∧
      (∀ a, Price b (h a - 1)) ∧
      (∀ a a', h a ≠ h a' → Low (2*b) (h a - h a')) ∧
      ∀ p m, Matches m (k p) → Low 0 (eval (f p) (mask m)) →
        Low (4*b) (eval (f p) (h ∘ k p)) := by
  obtain ⟨h, lift, bound, apart, mark⟩ := pick_raw hf hk (mon (2*b))
  have d := ExactPrice.mon (2*b)
  refine ⟨h, lift, fun a => ?_, fun a a' ne => d.low.of_abs_le (apart a a' ne),
    fun p m match_ low => ?_⟩
  · have r := card.mul (.natCast (Grid.cost ι))
    rw [add_zero] at r
    have t := (r.add (.mono .one (neg_nonpos.mpr pos))).mul d.price.abs
    rw [show -b + 2*b = b by ring] at t
    exact t.of_abs_le ((bound a).trans (le_abs_self _))
  · have t := (low.mul (d.low.pow 2)).div (.ofNat 4) (by norm_num)
    rw [show 0 + (↑(2:ℕ):ℝ) * (2*b) - 0 = 4*b by push_cast; ring] at t
    apply t.of_abs_le
    rw [abs_div, abs_of_pos (by norm_num : (0:K) < 4), div_le_iff₀' (by norm_num)]
    exact mark p m match_

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.F.Layout.Lottery
