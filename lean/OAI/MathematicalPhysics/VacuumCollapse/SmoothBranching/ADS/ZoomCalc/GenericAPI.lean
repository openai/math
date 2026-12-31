module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericSelect
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationGenericComplex
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastAdd
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseLift

/-!
# Proofs: generic integration in the zoom calculus

Makes `GenericTheory`.

For compactness, unions and images are easy; we exploit this directly, rather
than trying to establish more general topology-like closure properties.
For instance `price_imp_price` comes from minimizing an auxiliary positive function.

For sampling, the key estimate on weighted sums follows by transferring the
real mean-value squeeze (with the sign of the measure absorbed). This gives
not just order/price bounds but moderate growth, flat error tolerance, and thus
also the existence of an integral satisfying the evaluation property. Once
we translate this property to Cartesian shape values it's a direct calculation
to obtain Fubini. The noncompact cases then follow by cropping.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GenericAPI

set_option autoImplicit false
noncomputable section

section

open Ultra
open scoped FastAdd

/-! ## Size -/

namespace Size

open Cart

section
variable [Zoom] {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]

theorem size_le {x : A} {r : K} :
    size x ≤ r ↔ 0 ≤ r ∧ ∀ i, |coord x i| ≤ r := by
  rw [size, Finset.sup'_le_iff]
  simp [Option.forall]

theorem nonneg (x : A) : 0 ≤ size x := (size_le.mp le_rfl).1

theorem coord_le (x : A) (i) : |coord x i| ≤ size x := (size_le.mp le_rfl).2 i

theorem zero : size (0 : A) = 0 := le_antisymm (size_le.mpr (by simp)) (nonneg _)

theorem cases_size (x : A) : size x = 0 ∨ ∃ i, size x = |coord x i| := by
  let := Fintype.ofFinite (Index A)
  obtain ⟨_ | i, _, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun i : Option (Index A) => i.elim 0 (fun j => |coord x j|))
  · exact Or.inl h
  · exact Or.inr ⟨i, h⟩

theorem price {p : ℝ} {x : A} : Price p (size x) ↔ Price p x := by
  constructor
  · intro h
    exact price_iff.mpr fun i => h.of_abs_le ((coord_le x i).trans (le_abs_self _))
  · intro h
    rcases cases_size x with h0 | ⟨i, hi⟩
    · rw [h0]; exact .zero
    · rw [hi]; exact (price_iff.mp h i).abs

theorem scale (c : K) (x : A) : size (c • x) = |c| * size x := by
  apply le_antisymm
  · refine size_le.mpr ⟨mul_nonneg (abs_nonneg c) (nonneg x), fun i => ?_⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (coord_le x i) (abs_nonneg c)
  · rcases cases_size x with h | ⟨i, h⟩
    · rw [h, mul_zero]
      exact nonneg _
    · calc
        _ = |coord (c • x) i| := by rw [h, map_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
        _ ≤ _ := coord_le _ _

end

theorem lifts_sup' [Zoom] {α R ι : Type} [Reps α R] {f : α → ι → K}
    (hf : ∀ i, Lifts fun x => f x i) {s : Finset ι} (hne : s.Nonempty) :
    Lifts fun x => s.sup' hne (f x) := by
  induction hne using Finset.Nonempty.cons_induction with
  | singleton i => simpa only [Finset.sup'_singleton] using hf i
  | cons i s hi hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (hf i).max ih

theorem make : SizeTheory where
  size_nonneg := nonneg
  size_le_iff := size_le
  abs_coord_le_size := coord_le
  size_zero := zero
  size_eq_zero := by
    intro _ _ _ _ _ _ _ x
    exact ⟨fun h => zero_of_price (fun p => price.mp (h.symm ▸ Price.zero)), (· ▸ zero)⟩
  size_neg x := by simpa using scale (-1) x
  size_add_le x y := by
    refine size_le.mpr ⟨add_nonneg (nonneg x) (nonneg y), fun i => ?_⟩
    rw [map_add]
    exact (abs_add_le ..).trans (add_le_add (coord_le x i) (coord_le y i))
  size_smul := scale
  size_k x := le_antisymm (size_le.mpr ⟨abs_nonneg _, fun _ => le_rfl⟩) (coord_le x ())
  price_size := price
  high_size := by intros; simp only [High, price]
  lifts_size := by
    intros
    unfold Cart.size
    apply lifts_sup'
    rintro (_ | i)
    · exact .const _
    · exact (LiftsOn.id.coord.apply i).abs

end Size
attribute [local instance] Size.make

/-! ## Compact sets -/

namespace Compact

section
variable {α β R S : Type} [Reps α R] [Reps β S] {s : Set α} {t : Set β}

theorem empty : CompactZ (∅ : Set α) :=
  ⟨∅, fun h => ((ev_const (a := False)).mp h).elim, fun h => h.elim⟩

theorem single (x : α) : CompactZ ({x} : Set α) := by
  refine ⟨{rep x}, ⟨fun h => ⟨x, rfl, (Reads.rep x).congr (h.mono fun e => Eq.symm e)⟩, ?_⟩⟩
  rintro _ rfl
  exact ⟨_, .of_forall rfl, .rep _⟩

theorem union {t : Set α} (hs : CompactZ s) (ht : CompactZ t) : CompactZ (s ∪ t) := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  refine ⟨u ∪ v, ⟨?_, ?_⟩⟩
  · intro x h
    rcases ev_or.mp (show Ev (x ∈ u ∨ x ∈ v) from h) with hx | hx
    · obtain ⟨_, ha, r⟩ := hu.sound hx
      exact ⟨_, Or.inl ha, r⟩
    · obtain ⟨_, ha, r⟩ := hv.sound hx
      exact ⟨_, Or.inr ha, r⟩
  · rintro x (h | h)
    · obtain ⟨_, hx, r⟩ := hu.complete h
      exact ⟨_, hx.mono Or.inl, r⟩
    · obtain ⟨_, hx, r⟩ := hv.complete h
      exact ⟨_, hx.mono Or.inr, r⟩

theorem ins (hs : CompactZ s) (x : α) : CompactZ (insert x s) := union (single x) hs

theorem product (hs : CompactZ s) (ht : CompactZ t) : CompactZ (s ×ˢ t) := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨v, hv⟩ := ht
  refine ⟨u ×ˢ v, ⟨?_, ?_⟩⟩
  · intro x h
    obtain ⟨a, ha, ra⟩ := hu.sound (x := x.1) (h.mono fun h => h.1)
    obtain ⟨b, hb, rb⟩ := hv.sound (x := x.2) (h.mono fun h => h.2)
    exact ⟨(a, b), ⟨ha, hb⟩, ra, rb⟩
  · intro x h
    obtain ⟨a, ha, ra⟩ := hu.complete h.1
    obtain ⟨b, hb, rb⟩ := hv.complete h.2
    exact ⟨(a, b), ha.and hb, ra, rb⟩

theorem image {f : α → β} (hs : CompactZ s) (hf : LiftsOn f s) : CompactZ (f '' s) := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨g, hg⟩ := hf
  refine ⟨g '' u, ⟨?_, ?_⟩⟩
  · intro y h
    obtain ⟨x, hx⟩ := ev_exists.mp (show Ev (∃ x ∈ u, g x = y) from h)
    obtain ⟨_, ha, r⟩ := hu.sound hx.left
    exact ⟨_, ⟨_, ha, rfl⟩, (hg ha r).congr hx.right⟩
  · rintro _ ⟨_, ha, rfl⟩
    obtain ⟨x, hx, r⟩ := hu.complete ha
    exact ⟨g x, hx.mono (fun h => ⟨_, h, rfl⟩), hg ha r⟩

variable [Zoom]

theorem min_exists {f : α → K}
    (hs : CompactZ s) (hn : s.Nonempty) (hf : LiftsOn f s) : ∃ x ∈ s, IsMinOn f s x :=
  let ⟨_, h⟩ := CompactSelection.exists_algo hs hn
  let ⟨_, hx, hm, _⟩ := h hf.models
  ⟨_, hx, hm⟩

theorem max_exists {f : α → K}
    (hs : CompactZ s) (hn : s.Nonempty) (hf : LiftsOn f s) : ∃ x ∈ s, IsMaxOn f s x := by
  obtain ⟨_, hx, hm⟩ := min_exists hs hn hf.neg
  exact ⟨_, hx, fun _ hy => neg_le_neg_iff.mp (hm hy)⟩

theorem lift_min {f : α → β → K} {g : α → K}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ t)) (ht : CompactZ t)
    (hg : ∀ x ∈ s, IsLeast (f x '' t) (g x)) : LiftsOn g s := by
  by_cases hs : s.Nonempty
  · have hn : t.Nonempty := by
      obtain ⟨x, hx⟩ := hs
      obtain ⟨_, hy, _⟩ := (hg x hx).1
      exact ⟨_, hy⟩
    refine hf.min_output ht hn ((hf.mono fun _ h => ⟨h.1, h.2.1⟩).congr ?_)
    rintro ⟨x, y⟩ ⟨hx, hy, hm⟩
    obtain ⟨_, hz, e⟩ := (hg x hx).1
    exact le_antisymm ((hm hz).trans_eq e) ((hg x hx).2 ⟨_, hy, rfl⟩)
  · exact ⟨fun _ => 0, fun _ hx => (hs ⟨_, hx⟩).elim⟩

theorem lift_max {f : α → β → K} {g : α → K}
    (hf : LiftsOn (Function.uncurry f) (s ×ˢ t)) (ht : CompactZ t)
    (hg : ∀ x ∈ s, IsGreatest (f x '' t) (g x)) : LiftsOn g s := by
  have : LiftsOn (fun x => -g x) s := by
    refine lift_min (f := fun x y => -f x y) hf.neg ht (fun x hx => ?_)
    obtain ⟨_, hy, e⟩ := (hg x hx).1
    refine ⟨⟨_, hy, congrArg Neg.neg e⟩, ?_⟩
    rintro _ ⟨_, hy, rfl⟩
    exact neg_le_neg ((hg x hx).2 ⟨_, hy, rfl⟩)
  exact this.neg.congr (fun _ _ => neg_neg _)

theorem sandwich {f : α → K} (hs : CompactZ s) (hf : LiftsOn f s) (c : K) :
    ∃ t, CompactZ t ∧ {x ∈ s | f x < c} ⊆ t ∧ t ⊆ {x ∈ s | f x ≤ c} := by
  obtain ⟨u, hu⟩ := hs
  obtain ⟨g, hg⟩ := hf
  let v : Hy (Set R) := {x ∈ u | g x < rep c}
  let t := {x ∈ s | ∃ y : Hy R, Ev (y ∈ v) ∧ Reads x y}
  refine ⟨t, ⟨v, ⟨?_, fun h => h.2⟩⟩, ?_, ?_⟩
  · intro y h
    obtain ⟨_, hx, r⟩ := hu.sound (x := y) (h.mono fun h => h.1)
    exact ⟨_, ⟨hx, _, h, r⟩, r⟩
  · rintro _ ⟨hx, h⟩
    obtain ⟨_, hy, r⟩ := hu.complete hx
    exact ⟨hx, _, hy.and ((hg hx r).ev_lt (.rep c) h), r⟩
  · rintro _ ⟨hx, _, hy, r⟩
    exact ⟨hx, (hg hx r).le (.rep c) (hy.mono fun h => h.2.le)⟩

open Cart

variable {B S' : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B S'] [AddCommGroup S'] [Module ℝ S'] [RepsCart B S']

theorem price_exists {f : α → B} (hs : CompactZ s) (hf : LiftsOn f s) :
    ∃ p, ∀ x ∈ s, Price p (f x) := by
  by_cases hn : s.Nonempty
  · obtain ⟨x, _, hm⟩ := max_exists hs hn (hf.post lifts_size)
    obtain ⟨_, hp⟩ := exists_price (size (f x))
    exact ⟨_, fun _ hy => price_size.mp (hp.of_le (size_nonneg _) (hm hy))⟩
  · exact ⟨0, fun _ hx => (hn ⟨_, hx⟩).elim⟩

variable {C T : Type} [AddCommGroup C] [Module K C] [Prices C] [Arcs C] [Cart C]
  [Reps C T] [AddCommGroup T] [Module ℝ T] [RepsCart C T]

theorem imp {f : α → B} {g : α → C} (hs : CompactZ s)
    (hf : LiftsOn f s) (hg : LiftsOn g s) (h : ∀ x ∈ s, f x = 0 → g x = 0)
    (p : ℝ) : ∃ q, ∀ x ∈ s, Price q (f x) → Price p (g x) := by
  by_cases hn : s.Nonempty
  · let d x := max (size (f x)) (mon p - size (g x))
    have hd : LiftsOn d s :=
      (hf.post lifts_size).max ((LiftsOn.const _).sub (hg.post lifts_size))
    obtain ⟨x, hx, hm⟩ := min_exists hs hn hd
    have hpos : 0 < d x := by
      rcases (size_nonneg (f x)).eq_or_lt with e | e
      · refine lt_max_of_lt_right ?_
        rw [h x hx (size_eq_zero.mp e.symm), size_zero, sub_zero]
        exact mon_pos p
      · exact lt_max_of_lt_left e
    obtain ⟨q, hq⟩ := exists_mon_lt hpos
    obtain ⟨r, hr⟩ := exists_gt q
    refine ⟨r, fun y hy hp => ?_⟩
    rcases lt_max_iff.mp (hq.trans_le (hm hy)) with e | e
    · exact (not_lt_of_ge (le_abs_self _)
        (((price_size.mpr hp).high hr).abs_lt_mon.trans e)).elim
    · have := sub_pos.mp ((mon_pos q).trans e)
      exact price_size.mp ((Price.mon p).of_le (size_nonneg _) this.le)
  · exact ⟨0, fun _ hx => (hn ⟨_, hx⟩).elim⟩

theorem uniform {s : Set B} {f : B → C} (hs : CompactZ s) (hf : LiftsOn f s)
    (p : ℝ) : ∃ q, ∀ x ∈ s, ∀ y ∈ s, Price q (x-y) → Price p (f x - f y) := by
  obtain ⟨_, h⟩ := imp (product hs hs) (LiftsOn.id.fst.sub LiftsOn.id.snd)
    ((hf.comp LiftsOn.id.fst fun _ h => h.1).sub (hf.comp LiftsOn.id.snd fun _ h => h.2))
    (fun _ _ e => sub_eq_zero.mpr (congrArg f (sub_eq_zero.mp e))) p
  exact ⟨_, fun x hx y hy => h (x, y) ⟨hx, hy⟩⟩

end

theorem pi {ι : Type} [Finite ι] {α R : ι → Type} [∀ i, Reps (α i) (R i)] {s : ∀ i, Set (α i)}
    (h : ∀ i, CompactZ (s i)) : CompactZ {x : ∀ i, α i | ∀ i, x i ∈ s i} := by
  choose u hu using h
  refine ⟨{x | ∀ i, x i ∈ u i}, ⟨?_, ?_⟩⟩
  · intro x hx
    choose a ha r using fun i => (hu i).sound (x := x i) (hx.mono fun h => h i)
    exact ⟨a, ha, r⟩
  · intro x hx
    choose y hy r using fun i => (hu i).complete (hx i)
    exact ⟨fun i => y i, Filter.eventually_all.mpr hy, r⟩

theorem make : CompactTheory where
  empty := empty
  singleton := single
  union := union
  insert := ins
  of_finite h := Set.Finite.induction_on _ h empty (fun _ _ ih => ins ih _)
  iUnion := by
    intro _ _ _ ι _ s h
    have aux (t : Set ι) (ht : t.Finite) : CompactZ (⋃ i ∈ t, s i) := by
      induction t, ht using Set.Finite.induction_on with
      | empty => simpa using empty
      | @insert i t _ _ ih =>
        rw [Set.biUnion_insert]
        exact union (h i) ih
    simpa using aux Set.univ Set.finite_univ
  prod := product
  pi := pi
  image := image
  fst hs := image hs LiftsOn.id.fst
  snd hs := image hs LiftsOn.id.snd
  exists_isMaxOn := max_exists
  exists_isMinOn := min_exists
  exists_price hs := price_exists hs LiftsOn.id
  exists_price_image := price_exists
  sandwich := sandwich
  price_imp_price := imp
  uniform := uniform
  maxOn := lift_max
  minOn := lift_min

end Compact
attribute [local instance] Compact.make

/-! ## Mean-value squeeze and existence of the integral -/

variable {α β R S : Type}

namespace Sampling

theorem squeeze_raw (q : Rule R) (h : q.Signed) (g : R → ℝ) :
    (q.mass = 0 ∧ q.eval g = 0) ∨
    ((∃ x ∈ q.set, q.mass * g x ≤ q.eval g) ∧
     (∃ y ∈ q.set, q.eval g ≤ q.mass * g y)) := by
  rcases q.indices.eq_empty_or_nonempty with e | hn
  · exact Or.inl (by simp [Rule.mass, Rule.eval, e])
  right
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image q.indices (g ∘ q.x) hn
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image q.indices (g ∘ q.x) hn
  have hi' : q.x i ∈ q.set := ⟨_, hi, rfl⟩
  have hj' : q.x j ∈ q.set := ⟨_, hj, rfl⟩
  simp only [Rule.mass, Rule.eval, Finset.sum_mul]
  rcases h with hp | hp
  · refine ⟨⟨_, hi', ?_⟩, ⟨_, hj', ?_⟩⟩
    · exact Finset.sum_le_sum fun _ hk => mul_le_mul_of_nonneg_left (hmin _ hk) (hp _ hk)
    · exact Finset.sum_le_sum fun _ hk => mul_le_mul_of_nonneg_left (hmax _ hk) (hp _ hk)
  · refine ⟨⟨_, hj', ?_⟩, ⟨_, hi', ?_⟩⟩
    · exact Finset.sum_le_sum fun _ hk => mul_le_mul_of_nonpos_left (hmax _ hk) (hp _ hk)
    · exact Finset.sum_le_sum fun _ hk => mul_le_mul_of_nonpos_left (hmin _ hk) (hp _ hk)

theorem eval_add (q : Rule R) (g g' : R → ℝ) :
    q.eval g + q.eval g' = q.eval (g + g') := by
  simp only [Rule.eval, Pi.add_apply, smul_add, Finset.sum_add_distrib]

theorem eval_sub (q : Rule R) (g g' : R → ℝ) :
    q.eval g - q.eval g' = q.eval (g - g') := by
  simp only [Rule.eval, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem eval_mul (q : Rule R) (g : R → ℝ) (c : ℝ) :
    c * q.eval g = q.eval (fun x => c * g x) := by
  simp only [Rule.eval, Finset.mul_sum, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..

variable [Zoom]

theorem squeeze_mod {x l u : Hy ℝ} (hl : Moderate l) (hu : Moderate u)
    (hl' : Ev (l ≤ x)) (hu' : Ev (x ≤ u)) : Moderate x := by
  rcases ev_or.mp (show Ev (0 ≤ x ∨ x ≤ 0) from .of_forall (le_total ..)) with h | h
  · exact hu.of_bound (.of_le h hu')
  · refine hl.of_bound (.of_abs_le ?_)
    filter_upwards [h, hl'] with i hi hl
    rw [abs_of_nonpos hi, abs_of_nonpos (hl.trans hi)]
    exact neg_le_neg hl

def Squeeze (s : Set α) (m : K) (f : α → K) (r : K) : Prop :=
  (m = 0 ∧ r = 0) ∨ ∃ x ∈ s, ∃ y ∈ s, m * f x ≤ r ∧ r ≤ m * f y

variable [Reps α R] {s : Set α} {q : Hy (Rule R)}

def OnNodes (s : Set α) (q : Hy (Rule R)) (f : α → K) (g : Hy (R → ℝ)) : Prop :=
  ∀ x ∈ s, ∀ y : Hy R, Ev (y ∈ Rule.set q) → Reads x y → Reads (f x) (g y)

variable {f : α → K} {g : Hy (R → ℝ)}

theorem squeeze (h : Rule.Valid s q) {m : K} (hm : Reads m (Rule.mass q))
    (hg : OnNodes s q f g) :
    ∃ r, Reads r (Rule.eval q g) ∧ Squeeze s m f r := by
  rcases ev_or.mp (h.signed.mono fun h => squeeze_raw q h g) with e | h'
  · exact ⟨0, Reads.zero.congr (e.right.mono Eq.symm),
      Or.inl ⟨(hm.congr e.left).uniq .zero, rfl⟩⟩
  obtain ⟨x, hx⟩ := ev_exists.mp h'.left
  obtain ⟨y, hy⟩ := ev_exists.mp h'.right
  obtain ⟨a, ha, ra⟩ := h.nodes hx.left
  obtain ⟨b, hb, rb⟩ := h.nodes hy.left
  have hl := hm.mul (hg a ha _ hx.left ra)
  have hu := hm.mul (hg b hb _ hy.left rb)
  obtain ⟨_, hr⟩ := (squeeze_mod hl.moderate hu.moderate hx.right hy.right).exists_value
  exact ⟨_, hr, Or.inr ⟨_, ha, _, hb, hl.le hr hx.right, hr.le hu hy.right⟩⟩

theorem independent (h : Rule.Valid s q) {g' : Hy (R → ℝ)}
    (hg : OnNodes s q f g) (hg' : OnNodes s q f g')
    {r : K} (hr : Reads r (Rule.eval q g)) : Reads r (Rule.eval q g') := by
  have hd : OnNodes s q (fun _ => 0) (g' - g) := by
    intro x hx y hy ry
    simpa only [sub_self, Pi.sub_apply] using (hg' x hx y hy ry).sub (hg x hx y hy ry)
  obtain ⟨d, rd, hs⟩ := squeeze h h.mass.reads hd
  have e : d = 0 := by
    rcases hs with h0 | ⟨_, _, _, _, hl, hu⟩
    · exact h0.2
    · simp only [mul_zero] at hl hu
      exact le_antisymm hu hl
  apply hr.of_flat
  rw [← reads_zero_iff, ← e]
  exact rd.congr (.of_forall (eval_sub q g' g).symm)

theorem nodes (q : Hy (Rule R)) (hg : ModelsOn f g s) : OnNodes s q f g :=
  fun _ hx _ _ ry => hg hx ry

theorem samples (h : Rule.Valid s q) : Samples (MeasureZ.ofRule s q) q := by
  let P (f : α → K) (r : K) := ∃ g : Hy (R → ℝ), ModelsOn f g s ∧ Reads r (Rule.eval q g)
  obtain ⟨μ, e, hμ⟩ : ∃ μ : MeasureZ α, μ.set = s ∧ ∀ {f r}, P f r → integralZ μ f = r := by
    apply MeasureZ.extend
    · rintro f _ _ ⟨_, hg, r⟩ ⟨_, hg', r'⟩
      exact (independent h (nodes q hg) (nodes q hg') r).uniq r'
    · intro f hf
      exact ⟨fun _ => 0, (ModelsOn.const Reads.zero).congr hf.symm,
        Reads.zero.congr (.of_forall (by simp [Rule.eval]))⟩
    · rintro _ _ _ _ ⟨g, hg, r⟩ ⟨g', hg', r'⟩
      exact ⟨g + g', fun _ hx _ ry => (hg hx ry).add (hg' hx ry),
        (r.add r').congr (.of_forall (eval_add ..))⟩
    · rintro c _ _ ⟨g, hg, r⟩
      exact ⟨fun x => rep c * g x, fun _ hx _ ry => (Reads.rep c).mul (hg hx ry),
        ((Reads.rep c).mul r).congr (.of_forall (eval_mul ..))⟩
  subst s
  refine MeasureZ.choose_spec (P := fun ν => Samples ν q) ⟨μ, rfl, h, ?_⟩
  intro f g hg
  obtain ⟨_, r, _⟩ := squeeze h h.mass.reads (nodes q hg)
  rwa [hμ ⟨_, hg, r⟩]

variable {μ : MeasureZ α}

theorem mass (h : Samples μ q) : Reads μ.mass (Rule.mass q) := by
  apply (h.reads_k (ModelsOn.const Reads.one)).congr
  exact .of_forall (by simp [Rule.eval, Rule.mass])

theorem squeeze_integral [μ.Finite] (hf : LiftsOn f μ.set) :
    Squeeze μ.set μ.mass f (integralZ μ f) := by
  obtain ⟨_, h⟩ := μ.exists_samples
  obtain ⟨_, r, hs⟩ := squeeze h.valid (mass h) (nodes _ hf.models)
  rwa [(h.reads_k hf.models).uniq r]

theorem map [Reps β S] (h : Samples μ q) {t : Set β} {f : α → β} {g : Hy (R → S)}
    (hf : Set.MapsTo f μ.set t) (hg : ModelsOn f g μ.set) :
    Samples (μ.map t f hf) (Rule.map q g) := by
  refine ⟨⟨h.valid.signed, ?_, h.valid.mass⟩, ?_⟩
  · intro y hy
    have : Ev (∃ x ∈ Rule.set q, g x = y) := by
      filter_upwards [hy]
      rintro i ⟨j, hj, e⟩
      exact ⟨_, ⟨j, hj, rfl⟩, e⟩
    obtain ⟨_, hx⟩ := ev_exists.mp this
    obtain ⟨_, ha, ra⟩ := h.valid.nodes hx.left
    exact ⟨_, hf ha, (hg ha ra).congr hx.right⟩
  · intro _ _ hg'
    exact h.reads_k (hg'.comp hg hf)

end Sampling

/-! ## Vector form of the sampling and cropping properties -/

variable [Zoom] [Reps α R] [Reps β S] {μ : MeasureZ α} {ν : MeasureZ β}
variable {B T : Type} [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]
  [Reps B T] [AddCommGroup T] [Module ℝ T] [RepsCart B T]

namespace Sampling

theorem coord_eval (q : Rule R) (g : R → T) (i : Cart.Index B) :
    RepsCart.coord (q.eval g) i = q.eval (fun x => RepsCart.coord (g x) i) := by
  simp only [Rule.eval, map_sum, Finset.sum_apply, map_smul, Pi.smul_apply]

theorem reads_nodes {q : Hy (Rule R)} {f : α → B} {g : Hy (R → T)}
    (h : Samples μ q) (hf : LiftsOn f μ.set)
    (hg : ∀ x ∈ μ.set, ∀ y : Hy R, Ev (y ∈ Rule.set q) → Reads x y → Reads (f x) (g y)) :
    Reads (integralZ μ f) (Rule.eval q g) := by
  refine RepsCart.reads_iff.mpr (fun i => ?_)
  rw [Cart.coord_integralZ]
  simp only [coord_eval]
  obtain ⟨_, hc⟩ := hf.coord.apply i
  exact independent h.valid (nodes q hc)
    (fun x hx y hy ry => RepsCart.reads_iff.mp (hg x hx y hy ry) i)
    (h.reads_k hc)

theorem crop_integral {ν : MeasureZ α} {t : Set α} {f : α → B} (h : μ.Crop t ν)
    (hf : LiftsOn f μ.set) (hs : ∀ x ∈ μ.set, f x ≠ 0 → x ∈ t) :
    integralZ μ f = integralZ ν f := by
  apply Cart.coord.injective
  funext i
  rw [Cart.coord_integralZ, Cart.coord_integralZ]
  refine h.integral_k (hf.coord.apply i) (fun x hx hne => hs x hx (fun e => hne ?_))
  rw [e, map_zero]
  rfl

omit [Zoom] in
theorem make : SamplingTheory where
  samples := samples
  finite h hs := ⟨hs, _, samples h⟩
  mass := mass
  reads h hg := reads_nodes h hg.lifts (fun _ hx _ _ ry => hg hx ry)
  reads_nodes := reads_nodes
  map h hf hg := map h hf hg
  finite_map := by
    intro _ _ _ _ _ _ _ μ _ _ _ h hf ht
    obtain ⟨_, hq⟩ := μ.exists_samples
    exact ⟨ht, _, map hq h hf.models⟩
  integral := crop_integral

end Sampling
attribute [local instance] Sampling.make

/-! ## Fubini -/

namespace Fubini

omit [Zoom] in
theorem swap_raw (q : Rule R) (r : Rule S) (g : R × S → T) :
    q.eval (fun x => r.eval fun y => g (x, y)) = r.eval (fun y => q.eval fun x => g (x, y)) := by
  simp only [Rule.eval, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm ..

variable {f : α → β → B} {s : Set α}

theorem models_integral {g : Hy (R × S → T)} {r : Hy (Rule S)} (h : Samples ν r)
    (hg : ModelsOn (Function.uncurry f) g (s ×ˢ ν.set)) :
    ModelsOn (fun x => integralZ ν (f x))
      (fun x => Rule.eval r (fun y => g (x, y))) s :=
  fun x hx _ rx => h.reads (fun y hy _ ry => hg (a := (x, y)) ⟨hx, hy⟩ (rx.pair ry))

theorem lifts_finite [ν.Finite] (hf : LiftsOn (Function.uncurry f) (s ×ˢ ν.set)) :
    LiftsOn (fun x => integralZ ν (f x)) s :=
  let ⟨_, h⟩ := ν.exists_samples
  (models_integral h hf.models).lifts

theorem swap_finite [μ.Finite] [ν.Finite] (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ ν.set)) :
    (∫ᶻ x, (∫ᶻ y, f x y ∂ν) ∂μ) = ∫ᶻ y, (∫ᶻ x, f x y ∂μ) ∂ν := by
  obtain ⟨q, hq⟩ := μ.exists_samples
  obtain ⟨r, hr⟩ := ν.exists_samples
  obtain ⟨g, hg⟩ := hf
  have hg' : ModelsOn (Function.uncurry (fun y x => f x y))
      (fun p => g p.swap) (ν.set ×ˢ μ.set) :=
    fun p hp _ h => hg (a := p.swap) ⟨hp.2, hp.1⟩ (h.snd.pair h.fst)
  exact ((hq.reads (models_integral hr hg)).congr (.of_forall (swap_raw q r g))).uniq
    (hr.reads (models_integral hq hg'))

variable {u : Set α} {v : Set β} {μ' : MeasureZ α} {ν' : MeasureZ β}

theorem support_outer
    (hu : ∀ y ∈ ν.set, ∀ x ∈ s, f x y ≠ 0 → x ∈ u) :
    ∀ x ∈ s, integralZ ν (f x) ≠ 0 → x ∈ u := by
  intro x hx h
  by_contra hn
  exact h ((integralZ_congr (fun y hy => not_ne_iff.mp (fun e => hn (hu y hy x hx e)))).trans
    (integralZ_zero ν))

theorem slice_crop (hf : LiftsOn (Function.uncurry f) (s ×ˢ ν.set))
    (hv : ∀ x ∈ s, ∀ y ∈ ν.set, f x y ≠ 0 → y ∈ v) (h : ν.Crop v ν') :
    Set.EqOn (fun x => integralZ ν (f x)) (fun x => integralZ ν' (f x)) s :=
  fun x hx =>
    let hfx : LiftsOn (f x) ν.set :=
      hf.comp ((LiftsOn.const x).pair .id) (fun _ hy => ⟨hx, hy⟩)
    h.integral hfx (hv x hx)

theorem lifts [ν.Local] (hf : LiftsOn (Function.uncurry f) (s ×ˢ ν.set))
    (hs : SupportFamilyZ f s ν.set) : LiftsOn (fun x => integralZ ν (f x)) s := by
  obtain ⟨_, hc, hv, h⟩ := hs
  obtain ⟨_, hc⟩ := ν.crop hc hv
  have := hc.finite
  exact (lifts_finite (hf.mono (Set.prod_mono .rfl hc.subset))).congr (slice_crop hf h hc).symm

theorem double_crop (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ ν.set))
    (hu : ∀ y ∈ ν.set, ∀ x ∈ μ.set, f x y ≠ 0 → x ∈ u)
    (hv : ∀ x ∈ μ.set, ∀ y ∈ ν.set, f x y ≠ 0 → y ∈ v)
    (hc : μ.Crop u μ') (hd : ν.Crop v ν') :
    (∫ᶻ x, (∫ᶻ y, f x y ∂ν) ∂μ) = ∫ᶻ x, (∫ᶻ y, f x y ∂ν') ∂μ' := by
  have := hd.finite
  refine (integralZ_congr (slice_crop hf hv hd)).trans (hc.integral ?_ ?_)
  · exact lifts_finite (hf.mono (Set.prod_mono .rfl hd.subset))
  · exact support_outer fun y hy => hu y (hd.subset hy)

theorem swap [μ.Local] [ν.Local] (hf : LiftsOn (Function.uncurry f) (μ.set ×ˢ ν.set))
    (hs : SupportZ (Function.uncurry f) (μ.set ×ˢ ν.set)) :
    (∫ᶻ x, (∫ᶻ y, f x y ∂ν) ∂μ) = ∫ᶻ y, (∫ᶻ x, f x y ∂μ) ∂ν := by
  obtain ⟨_, hu, hμ, h⟩ := hs.family_swap
  obtain ⟨_, hv, hν, h'⟩ := hs.family
  obtain ⟨μ', hc⟩ := μ.crop hu hμ
  obtain ⟨ν', hd⟩ := ν.crop hv hν
  have := hc.finite
  have := hd.finite
  have hf' : LiftsOn (Function.uncurry (fun y x => f x y)) (ν.set ×ˢ μ.set) :=
    hf.comp (LiftsOn.id.snd.pair LiftsOn.id.fst) (fun _ h => ⟨h.2, h.1⟩)
  rw [double_crop hf h h' hc hd, double_crop hf' h' h hd hc]
  exact swap_finite (hf.mono (Set.prod_mono hc.subset hd.subset))

omit [Zoom] in
theorem make : FubiniTheory where
  integralZ_swap_finite := swap_finite
  integralZ_swap := swap
  integralZ_finite := lifts_finite
  integralZ := lifts
  integrableZ_integralZ hf hs :=
    let ⟨_, hc, hu, h⟩ := hs.family_swap
    ⟨lifts hf hs.family, _, hc, hu, support_outer h⟩

end Fubini

/-! ## Finite-measure bounds -/

namespace Bound

open Cart

section
variable [μ.Finite] {f : α → B}

theorem main (hf : LiftsOn f μ.set) :
    integralZ μ f = 0 ∨ ∃ x ∈ μ.set, size (integralZ μ f) ≤ |μ.mass| * size (f x) := by
  rcases Size.cases_size (integralZ μ f) with h | ⟨i, h⟩
  · exact Or.inl (size_eq_zero.mp h)
  rw [coord_integralZ] at h
  rcases Sampling.squeeze_integral (hf.coord.apply i) with ⟨_, he⟩ | ⟨x, hx, y, hy, l, u⟩
  · rw [he, abs_zero] at h
    exact Or.inl (size_eq_zero.mp h)
  right
  have bound (z : α) : |μ.mass * coord (f z) i| ≤ |μ.mass| * size (f z) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_coord_le_size ..) (abs_nonneg _)
  rcases le_total 0 (∫ᶻ x, coord (f x) i ∂μ) with hp | hp
  · rw [h, abs_of_nonneg hp]
    exact ⟨_, hy, (u.trans (le_abs_self _)).trans (bound y)⟩
  · rw [h, abs_of_nonpos hp]
    exact ⟨_, hx, ((neg_le_neg l).trans (neg_le_abs _)).trans (bound x)⟩

theorem zero (hm : μ.mass = 0) (hf : LiftsOn f μ.set) : integralZ μ f = 0 := by
  rcases main hf with h | ⟨_, _, h⟩
  · exact h
  · rw [hm, abs_zero, zero_mul] at h
    exact size_eq_zero.mp (le_antisymm h (size_nonneg _))

theorem bound {c : K} (hf : LiftsOn f μ.set) (h : ∀ x ∈ μ.set, size (f x) ≤ c) :
    size (integralZ μ f) ≤ |μ.mass| * c := by
  rcases main hf with he | ⟨_, hx, hx'⟩
  · rw [he, size_zero]
    by_cases hn : μ.set.Nonempty
    · obtain ⟨_, hx⟩ := hn
      exact mul_nonneg (abs_nonneg _) ((size_nonneg _).trans (h _ hx))
    · have hm : μ.mass = 0 :=
        (integralZ_congr (fun _ hx => (hn ⟨_, hx⟩).elim)).trans (integralZ_zero _)
      rw [hm, abs_zero, zero_mul]
  · exact hx'.trans (mul_le_mul_of_nonneg_left (h _ hx) (abs_nonneg _))

variable {p q : ℝ}

theorem price (hm : Price p μ.mass) (hf : LiftsOn f μ.set) (h : ∀ x ∈ μ.set, Price q (f x)) :
    Price (p+q) (integralZ μ f) := by
  rcases main hf with he | ⟨_, hx, hx'⟩
  · rw [he]; exact .zero
  · have hp := hm.abs.mul (price_size.mpr (h _ hx))
    exact price_size.mp (hp.of_le (size_nonneg _) hx')

theorem high (hm : Price p μ.mass) (hf : LiftsOn f μ.set) (h : ∀ x ∈ μ.set, High q (f x)) :
    High (p+q) (integralZ μ f) := by
  rcases main hf with he | ⟨_, hx, hx'⟩
  · rw [he]; exact .zero
  · obtain ⟨_, hr, hp⟩ := hm.abs.mul_high (high_size.mpr (h _ hx))
    exact high_size.mp ((hp.of_le (size_nonneg _) hx').high hr)

theorem pos {f : α → K} (hf : LiftsOn f μ.set) (h : ∀ x ∈ μ.set, 0 ≤ μ.mass * f x) :
    0 ≤ integralZ μ f := by
  rcases Sampling.squeeze_integral hf with ⟨_, e⟩ | ⟨_, hx, _, _, hl, _⟩
  · exact e.ge
  · exact (h _ hx).trans hl

end

omit [Zoom] in
theorem make : BoundTheory where
  size_integralZ_le_or_zero := main
  size_integralZ_le := bound
  abs_integralZ_le hf h := by
    rw [← size_k]
    exact bound hf (fun x hx => (size_k _).trans_le (h x hx))
  price_integralZ_finite := price
  high_integralZ_finite := high
  integralZ_eq_zero_of_mass_zero := zero
  pos_of_mass_nonneg hm :=
    ⟨fun hf h => pos hf.lifts (fun x hx => mul_nonneg hm (h x hx))⟩
  integralZ_mono_finite hm hf hg h := by
    rw [← sub_nonneg, ← integralZ_sub]
    exact pos (hg.sub hf) fun x hx => mul_nonneg hm (sub_nonneg.mpr (h x hx))
  integralZ_anti_finite hm hf hg h := by
    rw [← sub_nonneg, ← integralZ_sub]
    exact pos (hf.sub hg) fun x hx => mul_nonneg_of_nonpos_of_nonpos hm (sub_nonpos.mpr (h x hx))
  exists_price_integralZ μ := by
    intro _ _ ht hs
    obtain ⟨ν, h⟩ := μ.crop ht hs
    have := h.finite
    obtain ⟨p, hp⟩ := exists_price ν.mass
    refine ⟨p, ?_⟩
    intro _ _ _ _ _ _ _ _ _ _ _ q f hf hs hq
    rw [h.integral hf hs]
    exact price hp (hf.mono h.subset) (fun x hx => hq x (h.subset hx))

end Bound

/-! ## Positive measures -/

namespace Positive

open Cart MeasureZ.Pos
open scoped ComplexConjugate

section
variable [μ.Pos]

theorem mono {f g : α → K} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (h : ∀ x ∈ μ.set, f x ≤ g x) : integralZ μ f ≤ integralZ μ g := by
  rw [← sub_nonneg, ← integralZ_sub]
  exact nonneg (hg.sub hf) fun x hx => sub_nonneg.mpr (h x hx)

theorem abs_bound {f g : α → K} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ)
    (h : ∀ x, |f x| ≤ g x) : |integralZ μ f| ≤ integralZ μ g := by
  have hl := mono hf.neg hg (fun x _ => (neg_le_abs _).trans (h x))
  rw [integralZ_neg] at hl
  exact abs_le.mpr ⟨neg_le.mp hl, mono hf hg (fun x _ => (le_abs_self _).trans (h x))⟩

theorem size_bound {f : α → B} (hf : IntegrableZ f μ) :
    size (integralZ μ f) ≤ ∫ᶻ x, size (f x) ∂μ := by
  have hg := hf.comp lifts_size size_zero
  refine size_le_iff.mpr ⟨nonneg hg (fun _ _ => size_nonneg _), fun i => ?_⟩
  rw [coord_integralZ]
  exact abs_bound
    (hf.comp (LiftsOn.id.coord.apply i) (by simp)) hg
    (fun _ => abs_coord_le_size _ i)

omit [μ.Pos] in
theorem norm_int {f : α → KC} (hf : IntegrableZ f μ) :
    IntegrableZ (fun x => (f x).abs) μ :=
  hf.comp LiftsOn.id.norm KC.abs_zero

theorem norm_bound {f : α → KC} (hf : IntegrableZ f μ) :
    (integralZ μ f).abs ≤ ∫ᶻ x, (f x).abs ∂μ := by
  let z := integralZ μ f
  rcases z.abs_nonneg.eq_or_lt with hz | hz
  · exact hz.symm.trans_le (nonneg (norm_int hf) (fun _ _ => KC.abs_nonneg _))
  · have h (x : α) : (f x * conj z).re ≤ (f x).abs * z.abs := by
      simpa only [KC.abs_mul, KC.abs_conj] using
        (le_abs_self _).trans (KC.abs_re_le_abs (f x * conj z))
    apply le_of_mul_le_mul_right _ hz
    calc
      _ = (z * conj z).re := by rw [KC.mul_conj, KC.ofK_re, ← KC.sq_abs, pow_two]
      _ = ∫ᶻ x, (f x * conj z).re ∂μ := by rw [← re_integralZ, integralZ_mul_const_c]
      _ ≤ ∫ᶻ x, (f x).abs * z.abs ∂μ := mono
        ((hf.mul_right (.const _)).comp LiftsOn.id.re (by simp))
        ((norm_int hf).mul_right (.const _))
        (fun x _ => h x)
      _ = _ := integralZ_mul_const ..

theorem cs_quad {a b c : K} (h : ∀ x, 0 ≤ a * (x*x) + 2*b * x + c) : b^2 ≤ a*c := by
  have hd := sub_nonpos.mp (discrim_le_zero h)
  rw [mul_pow, mul_assoc (4:K), show (2:K)^2 = 4 by ring] at hd
  exact le_of_mul_le_mul_left hd (by norm_num)

theorem cs {f g : α → K} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) :
    (∫ᶻ x, f x * g x ∂μ)^2 ≤ (∫ᶻ x, f x ^ 2 ∂μ) * ∫ᶻ x, g x ^ 2 ∂μ := by
  apply cs_quad
  intro c
  have hk : IntegrableZ (fun x => f x * c + g x) μ :=
    (hf.mul_right (.const c)).add hg
  rw [← integralZ_mul_const, ← integralZ_const_mul, ← integralZ_mul_const,
    ← integralZ_add, ← integralZ_add]
  refine (nonneg (hk.mul hk) (fun _ _ => mul_self_nonneg _)).trans_eq ?_
  exact integralZ_congr fun _ _ => by ring

theorem cs_complex {f g : α → KC} (hf : IntegrableZ f μ) (hg : IntegrableZ g μ) :
    (∫ᶻ x, f x * g x ∂μ).abs ^ 2 ≤
      (∫ᶻ x, (f x).abs ^ 2 ∂μ) * ∫ᶻ x, (g x).abs ^ 2 ∂μ := by
  have h := norm_bound (hf.mul hg)
  simp only [KC.abs_mul] at h
  exact (pow_le_pow_left₀ (KC.abs_nonneg _) h 2).trans (cs (norm_int hf) (norm_int hg))

end

omit [Zoom] in
theorem make : PositiveTheory where
  integralZ_nonneg := nonneg
  integralZ_mono := mono
  abs_integralZ_le_integralZ_abs hf :=
    abs_bound hf (hf.comp LiftsOn.id.abs abs_zero) (fun _ => le_rfl)
  size_integralZ_le_integralZ_size := size_bound
  norm_integralZ_le_integralZ_norm := norm_bound
  integralZ_mul_sq_le := cs
  norm_integralZ_mul_sq_le := cs_complex

end Positive

omit [Zoom] in
public theorem makeGenericTheory : GenericTheory :=
  ⟨Compact.make, Size.make, Fubini.make, Bound.make, Positive.make, Sampling.make⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.ZoomCalc.GenericAPI.makeGenericTheory

end

-- Small assembly bridges for subtheory assumptions.

public theorem provideCompactTheory [GenericTheory] : CompactTheory := GenericTheory.toCompactTheory
public theorem provideSizeTheory [GenericTheory] : SizeTheory := GenericTheory.toSizeTheory
public theorem provideFubiniTheory [GenericTheory] : FubiniTheory := GenericTheory.toFubiniTheory
public theorem provideBoundTheory [GenericTheory] : BoundTheory := GenericTheory.toBoundTheory
public theorem providePositiveTheory [GenericTheory] : PositiveTheory := GenericTheory.toPositiveTheory
public theorem provideSamplingTheory [GenericTheory] : SamplingTheory := GenericTheory.toSamplingTheory

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.ZoomCalc.GenericAPI.provideCompactTheory
  SmoothBranching.ADS.ZoomCalc.GenericAPI.provideSizeTheory
  SmoothBranching.ADS.ZoomCalc.GenericAPI.provideFubiniTheory
  SmoothBranching.ADS.ZoomCalc.GenericAPI.provideBoundTheory
  SmoothBranching.ADS.ZoomCalc.GenericAPI.providePositiveTheory
  SmoothBranching.ADS.ZoomCalc.GenericAPI.provideSamplingTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.GenericAPI
