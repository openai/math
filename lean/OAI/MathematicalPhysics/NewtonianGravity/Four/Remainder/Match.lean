module

public import OAI.MathematicalPhysics.NewtonianGravity.Four.Spec
import OAI.MathematicalPhysics.NewtonianGravity.Four.Machines
import OAI.MathematicalPhysics.NewtonianGravity.Four.Hierarchy
import OAI.MathematicalPhysics.NewtonianGravity.Four.Metric

set_option backward.isDefEq.respectTransparency false

namespace OAI.MathematicalPhysics.NewtonianGravity.Four.Remainder

noncomputable section

open Set Filter MeasureTheory Topology

public structure Rich (o : Oracle) (ν : Measure (EReal × EReal)) (I : Set ℝ) (v : EReal) : Prop where
  prob : IsProbabilityMeasure ν
  comp : Comp (jump o) ν
  realize {f : ℝ → ℝ} (hf : Comp o (fun x => lower (f x))) (hI : ∀ x, f x ∈ I) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (a b : ℝ), Ioo a b ⊆ Ioo 0 1 →
        ∀ S : Set (EReal × EReal), MeasurableSet S →
          (∀ x ∈ Ioo a b, ((f x : EReal), v) ∈ S) →
          c * (b - a) ≤ ν.real S

/-! ## Late matches and remainder domination -/

section

/-- There is a match, but none through stage `s`. -/
@[expose] public def Late (p : ℕ → Prop) (s : ℕ) :=
  (∃ e, p e) ∧ ∀ e ≤ s, ¬p e

/-- Ω and a match relation with guaranteed late matches
on appropriate intervals. -/
public structure Match (o : Oracle) where
  total : ℝ
  omega : IsOmega o total
  approx : ℕ → ℝ
  bound (s) : approx s ∈ Icc 0 total
  tendsto : Tendsto approx atTop (𝓝 total)
  comp : Comp o approx
  hit : ℝ → ℕ → Prop
  late (s : ℕ) (x : ℝ) : x ∈ Ioo (approx s) total → Late (hit x) s

variable {o : Oracle}

namespace Match

/-- Candidate test of complexity Π at level `k+1`, for the corresponding jump. -/
public theorem exists_match (o : Oracle) (k : ℕ) :
    ∃ m : Match (iterJump o (k + 1)),
      EffP o k (fun z : ℝ × ℕ => m.hit z.1 z.2) := by
  obtain ⟨M, hM⟩ := exists_isOmega (iterJump o (k + 1))
  obtain ⟨q, cq, mq, hq, tq⟩ := hM.comp_lower.approx_lower'
  let a (n) := max 0 (q n : ℝ)
  have ca : Comp (iterJump o (k + 1)) a := by unfold a; effective
  have ma : Monotone a := fun _ _ h => max_le_max le_rfl (Rat.cast_le.mpr (mq h))
  have ta : Tendsto a atTop (𝓝 M) := max_eq_right hM.mem_Ioo.1.le ▸ tendsto_const_nhds.max tq
  have ba (s) : a s ∈ Icc 0 M :=
    ⟨le_max_left .., max_le hM.mem_Ioo.1.le (hq s).le⟩
  have h : EffS o (k + 1) (fun z : ℝ × ℕ => z.1 < a z.2) :=
    EffS.of_iterJump (by effective)
  obtain ⟨r, hr, he⟩ := effS_succ.mp h
  let p (x : ℝ) (e : ℕ) := r ((x, e.unpair.1), e.unpair.2)
  have hp : EffP o k (fun z : ℝ × ℕ => p z.1 z.2) :=
    hr.comp (f := fun z : ℝ × ℕ => ((z.1, z.2.unpair.1), z.2.unpair.2)) (by effective)
  refine ⟨⟨M, hM, a, ba, ta, ca, p, ?_⟩, hp⟩
  intro s x hx
  constructor
  · obtain ⟨n, hn⟩ := (ta.eventually (lt_mem_nhds hx.2)).exists
    obtain ⟨i, hi⟩ := (he (x, n)).mp hn
    exact ⟨Nat.pair n i, by unfold p; rwa [Nat.unpair_pair]⟩
  · intro e hes hpe
    have lt := (he (x, e.unpair.1)).mpr ⟨_, hpe⟩
    exact lt_asymm hx.1 (lt.trans_le (ma ((Nat.unpair_left_le e).trans hes)))

public theorem exists_jump (o : Oracle) :
    ∃ m : Match (jump o), Comp o (fun x e => ¬m.hit x e) := by
  obtain ⟨m, h⟩ := exists_match o 0
  exact ⟨m, Comp.curry (effP_zero.mp h)⟩

/-- Remainder criterion: if late-match inputs can be made to contribute
to the event while avoiding the stage test. -/
public theorem remainder {α : Type} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] (m : Match o)
    {S : Set α} (E : ℕ → Set α)
    (hm : Monotone E) (hu : (⋃ s, E s) = S) (he : ∀ s, MeasurableSet (E s))
    (hc : Comp o (fun s => lower (μ.real (E s))))
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in atTop, ∀ a b : ℝ,
      Ioo a b ⊆ Ioo 0 1 → (∀ x ∈ Ioo a b, Late (m.hit x) s) →
        c * (b - a) ≤ μ.real (S \ E s)) :
    MeasurableSet S ∧ IsOmega o (μ.real S) := by
  subst S
  have ht := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ s, E s))).comp
    (tendsto_measure_iUnion_atTop hm)
  refine ⟨.iUnion he, m.omega.of_remainder _ _ m.comp hc m.tendsto ht
    (fun s => (m.bound s).2) ?_ ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  obtain ⟨c, hc, hl⟩ := hl
  refine ⟨c, hc, ?_⟩
  filter_upwards [hl] with s hs
  rw [← measureReal_sdiff (subset_iUnion E s) (he s)]
  exact hs _ _ (Ioo_subset_Ioo (m.bound s).1 m.omega.mem_Ioo.2.le) (m.late s)

end Match

variable {ν : Measure (EReal × EReal)} {I : Set ℝ} {v : EReal}

/-- Apply remainder criterion using richness. Note there are two oracles:
`o` for realization, `o'` for the stage-test weights and Ω conclusion. -/
public theorem Rich.remainder (hr : Rich o ν I v)
    {o' : Oracle} (m : Match o')
    {S : Set (EReal × EReal)} (E : ℕ → Set (EReal × EReal))
    (hm : Monotone E) (hu : (⋃ s, E s) = S) (he : ∀ s, MeasurableSet (E s))
    (hc : Comp o' (fun s => lower (ν.real (E s))))
    {f : ℝ → ℝ} (hf : Comp o (fun x => lower (f x))) (hI : ∀ x, f x ∈ I)
    (hl : ∀ s x, Late (m.hit x) s → ((f x : EReal), v) ∈ S \ E s) :
    MeasurableSet S ∧ IsOmega o' (ν.real S) := by
  have := hr.prob
  apply m.remainder E hm hu he hc
  obtain ⟨c, hc, hr⟩ := hr.realize hf hI
  have hs : MeasurableSet S := hu ▸ .iUnion he
  refine ⟨c, hc, .of_forall fun s a b h hab => ?_⟩
  exact hr a b h _ (hs.diff (he s)) fun x hx => hl s x (hab x hx)

/-! ### Paying a deficit -/

/-- For a sequence approaching the boundary value from the left:
return a value reaching as far as allowed by the first match.
If there is a match we stay strictly below the boundary; a late match
also means we reach the stage threshold. We only have to recognize
prefixes of missed candidates to compute from below. -/
private theorem deficit {p : ℝ → ℕ → Prop} (hp : Comp o (fun x e => ¬p x e))
    {b : ℝ} {g : ℕ → ℝ} (hg : Comp o g) (hm : Monotone g) (hlt : ∀ n, g n < b) :
    ∃ f : ℝ → ℝ, Comp o (fun x => lower (f x)) ∧ (∀ x, f x ∈ Icc (g 0) b) ∧
      ∀ s x, Late (p x) s → f x ∈ Ico (g s) b := by
  let A (x : ℝ) := g '' {n | ∀ e < n, ¬p x e}
  have init (x) : g 0 ∈ A x := ⟨0, fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩
  have ne (x) : (A x).Nonempty := ⟨_, init x⟩
  have bd (x) : ∀ y ∈ A x, y ≤ b := by
    rintro _ ⟨n, _, rfl⟩
    exact (hlt n).le
  have ba (x) : BddAbove (A x) := ⟨_, fun y => bd x y⟩
  refine ⟨fun x => sSup (A x), ?_,
    fun x => ⟨le_csSup (ba x) (init x), csSup_le (ne x) (bd x)⟩, ?_⟩
  · change Comp o (fun x q => lower (sSup (A x)) q)
    simp only [real_lower, lt_csSup_iff (ba _) (ne _)]
    simp only [A, exists_mem_image, mem_ofPred]
    effective
  · rintro s x ⟨⟨e, he⟩, hs⟩
    refine ⟨le_csSup (ba x) ⟨s, fun i hi => hs i hi.le, rfl⟩, lt_of_le_of_lt ?_ (hlt e)⟩
    apply csSup_le (ne x)
    rintro _ ⟨n, hn, rfl⟩
    exact hm (le_of_not_gt fun lt => hn e lt he)

/-- A test for open targets such as strict thresholds. Along the horizontal
slice we can leave the target, from the left, at a left-c.e. value.
Then the probability of the target is an Ω.

Here we use a deficit adapted to a sequence of rational approximations
(rather than a geometric deficit). -/
public theorem Rich.boundary (hr : Rich o ν I v)
    {a b : ℝ} (hab : a < b) (hi : Icc a b ⊆ I) (hb : Comp o (lower b))
    (hv : Comp (jump o) v)
    {S : Set (EReal × EReal)} (hS : Comp (jump o) S)
    (hout : ((b : EReal), v) ∉ S) (hin : ∀ x ∈ Ico a b, ((x : EReal), v) ∈ S) :
    MeasurableSet S ∧ IsOmega (jump o) (ν.real S) := by
  have := hr.prob
  obtain ⟨m, hp⟩ := Match.exists_jump o
  obtain ⟨q, cq, mq, hq, tq⟩ := hb.approx_lower'
  obtain ⟨i, hi'⟩ := (tq.eventually (lt_mem_nhds hab)).exists
  let g (s) : ℝ := q (s + i)
  have cg : Comp o g := by unfold g; effective
  have mg : Monotone g := fun _ _ h => Rat.cast_le.mpr (mq (Nat.add_le_add_right h _))
  have ag : a ≤ g 0 := by simpa only [g, zero_add] using hi'.le
  obtain ⟨f, cf, hf, hl⟩ := deficit hp cg mg (fun s => hq (s + i))
  have ha (x) := ag.trans (hf x).1
  -- Exhaust, temporarily excluding a slice segment.
  let E (s) := {z : EReal × EReal | z ∈ S ∧
    (z.1 < g s ∨ (b : EReal) < z.1 ∨ z.2 ≠ v)}
  have me : Monotone E := by
    intro s t h z hz
    exact ⟨hz.1, hz.2.imp_left fun lt => lt.trans_le (EReal.coe_le_coe_iff.mpr (mg h))⟩
  have ue : (⋃ s, E s) = S := by
    refine Subset.antisymm (iUnion_subset fun _ _ hz => hz.1) ?_
    rintro ⟨x, y⟩ hxy
    apply mem_iUnion.mpr
    rcases lt_trichotomy x (b : EReal) with lt | rfl | gt
    · have tg : Tendsto g atTop (𝓝 b) := tq.comp (tendsto_add_atTop_nat i)
      obtain ⟨s, hs⟩ := ((EReal.tendsto_coe.mpr tg).eventually (lt_mem_nhds lt)).exists
      exact ⟨s, hxy, .inl hs⟩
    · have : y ≠ v := by rintro rfl; exact hout hxy
      exact ⟨0, hxy, .inr (.inr this)⟩
    · exact ⟨0, hxy, .inr (.inl gt)⟩
  have ce : Comp (jump o) E := by
    have cb := hb.of_lower_jump'
    have cg' := cg.toJump
    unfold E
    effective
  have avoid (s) (x) (hx : Late (m.hit x) s) :
      ((f x : EReal), v) ∈ S \ E s := by
    obtain ⟨hle, hlt⟩ := hl s x hx
    refine ⟨hin _ ⟨ha x, hlt⟩, fun h => ?_⟩
    rcases h.2 with h | h | h
    · exact hle.not_gt (EReal.coe_lt_coe_iff.mp h)
    · exact hlt.asymm (EReal.coe_lt_coe_iff.mp h)
    · exact h rfl
  exact hr.remainder m E me ue
    (fun s => (ce.app (Disc.comp s)).isOpen.measurableSet)
    (hr.comp.lower_measureReal ce) cf (fun x => hi ⟨ha x, (hf x).2⟩) avoid

/-- A test for closed targets such as a specified power or pair of powers,
or convergence to a common power. Along the horizontal slice we can enter
the target from the left, at a left-c.e. value. Then the probability
of the target is one minus an Ω. -/
public theorem Rich.closed (hr : Rich o ν I v)
    {a b : ℝ} (hab : a < b) (hi : Icc a b ⊆ I) (hb : Comp o (lower b))
    (hv : Comp (jump o) v)
    {S : Set (EReal × EReal)} (hS : Comp (jump o) (fun z => z ∉ S))
    (hin : ((b : EReal), v) ∈ S) (hout : ∀ x ∈ Ico a b, ((x : EReal), v) ∉ S) :
    MeasurableSet S ∧ IsOmega (jump o) (1 - ν.real S) := by
  have := hr.prob
  obtain ⟨hS', hΩ⟩ := hr.boundary hab hi hb hv (S := Sᶜ) hS (fun h => h hin) hout
  rw [measureReal_compl hS'.of_compl, probReal_univ] at hΩ
  exact ⟨hS'.of_compl, hΩ⟩

/-! ### Higher tests -/


public theorem iter_iter (o : Oracle) (k n : ℕ) :
    iterJump (iterJump o k) n = iterJump o (k + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterJump_succ, ih]
    rfl

/-- Encodable target at rank n+2. Arrange the target as a countable
union of Π sets of level n+1. Also arrange to encode arbitrary Π
predicates of level n+2 on x (with candidate index e), by lower-semicomputable
functions into I. We just require that a late match gives a late
match for membership in the union. -/
public def Encodes (o : Oracle) (n : ℕ) (I : Set ℝ) (S : Set EReal) : Prop :=
  ∃ p : EReal → ℕ → Prop,
    EffP o n (fun z : EReal × ℕ => p z.1 z.2) ∧
    S = {x | ∃ e, p x e} ∧
    ∀ hit : ℝ → ℕ → Prop,
      EffP o (n+1) (fun z : ℝ × ℕ => hit z.1 z.2) →
      ∃ f : ℝ → ℝ, Comp o (fun x => lower (f x)) ∧ (∀ x, f x ∈ I) ∧
        ∀ s x, Late (hit x) s → Late (p (f x)) s

variable {n : ℕ} {S : Set EReal}

lemma Encodes.effS (h : Encodes o n I S) : EffS o (n+1) (· ∈ S) := by
  obtain ⟨p, hp, rfl, -⟩ := h
  exact hp.exists'

/-- Probability at rank n+2 for an encoded target, allowing also
intersection with an effective closed set G including the slice.

We count using the stage events with witnesses `e ≤ s`, also Π at that level.
As the law is computable with one jump, the stage probabilities
are computable with n+2 jumps. -/
public theorem Rich.higher (hr : Rich o ν I v) (h : Encodes o n I S)
    {G : Set (EReal × EReal)} (cg : Comp o (fun z => z ∉ G))
    (hg : ∀ x ∈ I, ((x : EReal), v) ∈ G) :
    MeasurableSet {z ∈ G | z.1 ∈ S} ∧
      IsOmega (iterJump o (n + 2)) (ν.real {z ∈ G | z.1 ∈ S}) := by
  obtain ⟨p, hp, rfl, encode⟩ := h
  let E (s : ℕ) := {z ∈ G | ∃ e ≤ s, p z.1 e}
  have me : Monotone E := by
    rintro s t h z ⟨g, e, he, hz⟩
    exact ⟨g, e, he.trans h, hz⟩
  have ue : (⋃ s, E s) = {z ∈ G | ∃ e, p z.1 e} := by
    ext z
    rw [mem_iUnion]
    exact ⟨fun ⟨_, g, e, _, h⟩ => ⟨g, e, h⟩, fun ⟨g, e, h⟩ => ⟨e, g, e, le_rfl, h⟩⟩
  have hE : EffP (iterJump o 1) n
      (fun z : (EReal × EReal) × ℕ => z.1 ∈ G ∧ ∃ e ≤ z.2, p z.1.1 e) := by
    refine EffP.oracle_mono (o := o)
      (.and (.of_comp (by effective)) (.exists_le ?_ Comp.prod_snd))
      Comp.orcl.toJump
    exact hp.comp (f := fun z : ((EReal × EReal) × ℕ) × ℕ => (z.1.1.1, z.2)) (by effective)
  have he (s) : MeasurableSet (E s) := by
    exact (hE.comp (f := fun z => (z, s)) (by effective)).measurableSet
  have := hr.prob
  have hc : Comp (iterJump o (n + 2)) (fun s => lower (ν.real (E s))) := by
    have c : Comp (iterJump o (n + 2)) (fun s => ν.real (E s)) := by
      have := hE.prob hr.comp
      rw [iter_iter, add_comm 1] at this
      exact this
    effective
  obtain ⟨m, h⟩ := Match.exists_match o (n + 1)
  obtain ⟨f, cf, hf, hl⟩ := encode m.hit h
  apply hr.remainder m E me ue he hc cf hf
  intro s x hx
  obtain ⟨hy, hlate⟩ := hl s x hx
  exact ⟨⟨hg _ (hf x), hy⟩, fun ⟨_, e, he, hm⟩ => hlate e he hm⟩

/-- A universal sequence for the given rank. -/
public theorem universal (R : Oracle) (n : ℕ) (α : Type) [Rep α] [Based α] :
    ∃ E : ℕ → Set α, EffS R n (fun z : α × ℕ => z.1 ∈ E z.2) ∧
      ∀ S : Set α, EffS R n (· ∈ S) → ∃ i, E i = S := by
  induction n generalizing α with
  | zero =>
    obtain ⟨e, ce, he⟩ := Comp.universal α
    have ce' : Comp R e := ce.lift
    refine ⟨fun i => {x | e R i x}, effS_zero.mpr ?_, fun S h => he R _ (effS_zero.mp h)⟩
    simp only [mem_ofPred]; effective
  | succ n ih =>
    obtain ⟨E, c, h⟩ := ih (α × ℕ)
    refine ⟨fun i => {x | ∃ j, (x, j) ∉ E i}, EffP.exists ?_, ?_⟩
    · exact c.not.comp (f := fun z : (α × ℕ) × ℕ => ((z.1.1, z.2), z.1.2)) (by effective)
    intro S hS
    obtain ⟨r, cr, hr⟩ := effS_succ'.mp hS
    obtain ⟨i, hi⟩ := h {z | r z} cr
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi]
    exact Set.ext fun x => (hr x).symm

end

open Probabilities

section

open Relation

/-- Optional dyadic restriction. -/
def dy (d : Bool) (q : ℚ) : Prop :=
  d = true → ∃ (z : ℤ) (j : ℕ), q = (z : ℚ) / 2 ^ j

variable {d : Bool}

lemma dy_mid {q r : ℚ} (hq : dy d q) (hr : dy d r) : dy d ((q+r)/2) := by
  intro h
  obtain ⟨u, i, rfl⟩ := hq h
  obtain ⟨v, j, rfl⟩ := hr h
  refine ⟨u*2^j + v*2^i, i+j+1, ?_⟩
  push_cast
  rw [pow_succ, pow_add]
  field_simp

lemma dy_dense (d : Bool) {x y : ℝ} (h : x < y) : ∃ q : ℚ, dy d q ∧ x < q ∧ (q : ℝ) < y := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr h) one_half_lt_one
  have hp : (0:ℝ) < 2^n := pow_pos zero_lt_two _
  let z := ⌊x * 2^n⌋
  refine ⟨(↑(z+1 : ℤ):ℚ) / 2^n, fun _ => ⟨_, _, rfl⟩, ?_⟩
  push_cast
  rw [div_pow, one_pow, div_lt_iff₀ hp, sub_mul, lt_sub_iff_add_lt'] at hn
  exact ⟨(lt_div_iff₀ hp).mpr (Int.lt_floor_add_one _),
    (div_lt_iff₀ hp).mpr ((add_le_add_left (Int.floor_le _) _).trans_lt hn)⟩

namespace IntervalTree

/- `p e i` is success on test `i` for candidate `e`. `ban e` is to be excluded if the
first fully successful candidate comes strictly after `e`. -/
variable (ban : ℕ → ℚ) (p : ℕ → ℕ → Prop)

def start (q a b : ℚ) : ℚ :=
  if q < b then (max q a + b) / 2 else a

/-- A sequence of subdivision points increasing to `b`. -/
def cut (q a b : ℚ) (n : ℕ) : ℚ :=
  b - (b - start q a b) * (1 / 2) ^ n

/-- Step to a child, whenever the first k tests succeed. -/
def Step (v w : ℕ × ℚ × ℚ) : Prop :=
  ∃ k, (∀ i < k, p v.1 i) ∧
    w = (v.1 + 1, cut (ban v.1) v.2.1 v.2.2 k, cut (ban v.1) v.2.1 v.2.2 (k + 1))

/-- Reachable left endpoints. -/
def reach (e : ℕ) (a b : ℚ) : Set ℝ :=
  {y | ∃ w, ReflTransGen (Step ban p) (e, a, b) w ∧ y = w.2.1}

def value (e : ℕ) (a b : ℚ) : ℝ := sSup (reach ban p e a b)

variable {a b : ℚ}

lemma start_spec (q : ℚ) (h : a < b) :
    a ≤ start q a b ∧ start q a b < b ∧ (q < start q a b ∨ b ≤ q) := by
  unfold start
  split
  next hq =>
    have hw := max_lt hq h
    have hw' := left_lt_add_div_two.mpr hw
    exact ⟨(le_max_right ..).trans hw'.le, add_div_two_lt_right.mpr hw,
      Or.inl ((le_max_left ..).trans_lt hw')⟩
  next hq => exact ⟨le_rfl, h, Or.inr (le_of_not_gt hq)⟩

lemma cut_mono (q : ℚ) (h : a < b) : StrictMono (cut q a b) :=
  fun _ _ hmn => sub_lt_sub_left
    (mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ one_half_pos one_half_lt_one hmn)
      (sub_pos.mpr (start_spec q h).2.1)) _

lemma cut_lt (q : ℚ) (h : a < b) (k : ℕ) : cut q a b k < b :=
  sub_lt_self _ (mul_pos (sub_pos.mpr (start_spec q h).2.1) (pow_pos one_half_pos k))

lemma start_le_cut (q : ℚ) (h : a < b) (k : ℕ) : start q a b ≤ cut q a b k :=
  calc
    _ = cut q a b 0 := by rw [cut, pow_zero, mul_one, sub_sub_cancel]
    _ ≤ _ := (cut_mono q h).monotone (Nat.zero_le k)

lemma cut_tendsto (q a b : ℚ) : Tendsto (fun k => (cut q a b k : ℝ)) atTop (𝓝 b) := by
  have h0 : Tendsto (fun k => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one
  unfold cut
  push_cast
  simpa only [mul_zero, sub_zero] using
    (h0.const_mul ((b : ℝ) - (start q a b : ℝ))).const_sub (b : ℝ)

variable {e : ℕ}

lemma root_mem : (a : ℝ) ∈ reach ban p e a b :=
  ⟨_, .refl, rfl⟩

lemma upper (h : a < b) : (b : ℝ) ∈ upperBounds (reach ban p e a b) := by
  rintro y ⟨w, hr, rfl⟩
  have : w.2.1 < w.2.2 ∧ w.2.2 ≤ b := by
    induction hr with
    | refl => exact ⟨h, le_rfl⟩
    | tail _ hs ih =>
      obtain ⟨k, -, rfl⟩ := hs
      exact ⟨cut_mono _ ih.1 (Nat.lt_succ_self k), (cut_lt _ ih.1 _).le.trans ih.2⟩
  exact Rat.cast_le.mpr (this.1.le.trans this.2)

lemma isLUB (h : a < b) : IsLUB (reach ban p e a b) (value ban p e a b) :=
  isLUB_csSup ⟨_, root_mem ban p⟩ ⟨_, upper ban p h⟩

lemma bounds (h : a < b) : value ban p e a b ∈ Icc (a : ℝ) b :=
  ⟨(isLUB ban p h).1 (root_mem ban p), (isLUB ban p h).2 (upper ban p h)⟩

-- Full success: children stretch to the right endpoint.
lemma hit (h : a < b) (hp : ∀ i, p e i) : value ban p e a b = b := by
  refine le_antisymm (bounds ban p h).2 (le_of_tendsto' (cut_tendsto (ban e) a b) ?_)
  exact fun k => (isLUB ban p h).1 ⟨_, .single ⟨k, fun _ _ => hp _, rfl⟩, rfl⟩

-- Failure at this node: value remains that of the last available child.
lemma miss (h : a < b) (hp : ¬ ∀ i, p e i) : ∃ k,
    value ban p e a b =
      value ban p (e + 1) (cut (ban e) a b k) (cut (ban e) a b (k + 1)) := by
  classical
  have ha := not_forall.mp hp
  let k := Nat.find ha
  have hi : ∀ i < k, p e i := fun _ hi => not_not.mp (Nat.find_min ha hi)
  have hc := cut_mono (ban e) h
  have lub := isLUB ban p (e := e + 1) (hc (Nat.lt_succ_self k))
  refine ⟨k, le_antisymm ((isLUB ban p h).2 ?_) (lub.2 ?_)⟩
  · rintro y ⟨w, hw, rfl⟩
    rcases hw.cases_head with rfl | ⟨_, ⟨j, hj, rfl⟩, htail⟩
    · exact le_trans (Rat.cast_le.mpr ((start_spec _ h).1.trans (start_le_cut _ h _)))
        (lub.1 (root_mem ban p))
    have hjk : j ≤ k := le_of_not_gt fun hlt => Nat.find_spec ha (hj k hlt)
    rcases hjk.eq_or_lt with rfl | hlt
    · exact lub.1 ⟨w, htail, rfl⟩
    have hi' := upper ban p (hc (Nat.lt_succ_self j)) ⟨w, htail, rfl⟩
    exact hi'.trans ((Rat.cast_le.mpr (hc.monotone (show j + 1 ≤ k from hlt))).trans
      (lub.1 (root_mem ban p)))
  · rintro y ⟨w, hw, rfl⟩
    exact (isLUB ban p h).1 ⟨w, hw.head ⟨k, hi, rfl⟩, rfl⟩

lemma dy_cut {q : ℚ} (hq : dy d q) (ha : dy d a) (hb : dy d b) (k : ℕ) :
    dy d (cut q a b k) := by
  induction k with
  | zero =>
    rw [cut, pow_zero, mul_one, sub_sub_cancel, start]
    split
    · refine dy_mid ?_ hb
      rcases le_total q a with h | h
      · rwa [max_eq_right h]
      · rwa [max_eq_left h]
    · exact ha
  | succ k ih =>
    rw [show cut q a b (k+1) = (cut q a b k + b)/2 by unfold cut; rw [pow_succ]; ring]
    exact dy_mid ih hb

-- A first success lands on a rational not previously banned.
lemma first_hit {t : ℕ} (hp : ∀ i, p t i) (ht : ∀ j < t, ¬ ∀ i, p j i)
    (hb : ∀ e, dy d (ban e))
    (he : e ≤ t) (h : a < b) (da : dy d a) (db : dy d b) :
    ∃ q : ℚ, dy d q ∧ value ban p e a b = q ∧ ∀ j ∈ Ico e t, ban j ≠ q := by
  induction he using Nat.decreasingInduction generalizing a b with
  | self => exact ⟨b, db, hit ban p h hp, fun j hj => (not_lt.mpr hj.1 hj.2).elim⟩
  | of_succ e he ih =>
    obtain ⟨k, hk⟩ := miss ban p h (ht e he)
    have hc := cut_mono (ban e) h (Nat.lt_succ_self k)
    have dc := dy_cut (hb e) da db
    obtain ⟨q, dq, hq, ih⟩ := ih hc (dc _) (dc _)
    refine ⟨q, dq, hk.trans hq, fun j hj => ?_⟩
    rcases hj.1.eq_or_lt with rfl | hlt
    · have hb := bounds ban p (e := e + 1) hc
      rw [hq] at hb
      rcases (start_spec (ban e) h).2.2 with hban | hban
      · exact ne_of_lt (hban.trans_le ((start_le_cut _ h k).trans (Rat.cast_le.mp hb.1)))
      · exact ne_of_gt (((Rat.cast_le.mp hb.2).trans_lt (cut_lt _ h _)).trans_le hban)
    · exact ih j ⟨hlt, hj.2⟩

lemma rtc {α : Type} [Rep α] [Disc α] {o : Oracle} :
    Comp o (@ReflTransGen α) := by
  let F (r : α → α → Prop) (s : α → Prop) (y : α) := ∃ z, s z ∧ r z y
  have eq : @ReflTransGen α = fun r x y => ∃ n : ℕ, (F r)^[n] (x = ·) y := by
    ext r x y
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | tail _ hy ih =>
        obtain ⟨n, hn⟩ := ih
        refine ⟨n+1, ?_⟩
        rw [Function.iterate_succ_apply']
        exact ⟨_, hn, hy⟩
    · rintro ⟨n, hn⟩
      induction n generalizing y with
      | zero => change x = y at hn; subst y; exact .refl
      | succ n ih =>
        rw [Function.iterate_succ_apply'] at hn
        obtain ⟨z, hz, hy⟩ := hn
        exact (ih _ hz).tail hy
  rw [eq]
  unfold F
  effective

lemma query (h : a < b) (q : ℚ) :
    lower (value ban p e a b) q ↔
      ∃ w, ReflTransGen (Step ban p) (e, a, b) w ∧ q < w.2.1 := by
  rw [real_lower]
  have h := isLUB ban p (e := e) h
  constructor
  · intro lt
    obtain ⟨_, ⟨w, hw, rfl⟩, hq, _⟩ := h.exists_between lt
    exact ⟨w, hw, Rat.cast_lt.mp hq⟩
  · rintro ⟨w, hw, hq⟩
    exact (Rat.cast_lt.mpr hq).trans_le (h.1 ⟨w, hw, rfl⟩)

lemma comp {o : Oracle} (hb : Comp o ban) (h : a < b) :
    Comp o (fun r => lower (value ban r e a b)) := by
  change Comp o (fun r q => lower (value ban r e a b) q)
  simp only [query _ _ h]
  have hc : Comp o cut := by unfold cut start; effective
  have hs : Comp o (Step ban) := by unfold Step; effective
  have hrtc := rtc (α := ℕ × ℚ × ℚ) (o := o)
  effective

end IntervalTree

def good (k : Kind) (d : Bool) (U : Set ℝ) (q : ℚ) :=
  dy d q ∧ (k = .super → 1 < q) ∧ (q : ℝ) ∈ U

variable {o : Oracle} {k : Kind} {U : Set ℝ}

lemma comp_good (k : Kind) (d : Bool) (cu : Comp o U) : Comp o (good k d U) := by
  unfold good dy
  effective

lemma rational_eq :
    rationals k d U = {x : EReal | ∃ q, good k d U q ∧ x = (q : ℝ)} := by
  simp only [rationals, good, dy, and_assoc]

public theorem rational_class (R : Oracle) (k : Kind) (dyadic : Bool) (U : Set ℝ)
    (cu : Comp R U) : EffS R 1 (· ∈ rationals k dyadic U) := by
  have := comp_good k dyadic cu
  rw [rational_eq]
  refine EffS.exists (.and (.of_comp (by effective)) (EffP.of_comp ?_).toS)
  simp only [← ne_eq]
  effective

/-- Encoding by rationality (or dyadic rationality) of the lower power,
inside any interval of the open range above the floor. -/
public theorem rational_encodes {c r : ℝ} (d : Bool)
    (hc : k.floor < c) (h : c < r) (cu : Comp o U) (hu : Icc c r ⊆ U) :
    Encodes o 0 (Icc c r) (rationals k d U) := by
  classical
  obtain ⟨a, da, ha, ha'⟩ := dy_dense d h
  obtain ⟨b, db, hb, hb'⟩ := dy_dense d ha'
  have hab := Rat.cast_lt.mp hb
  have ok (q) (dq : dy d q) (hq : (q : ℝ) ∈ Icc c r) : good k d U q := by
    refine ⟨dq, ?_, hu hq⟩
    rintro rfl
    exact (Rat.cast_lt (K := ℝ)).mp (by rw [Rat.cast_one]; exact hc.trans_le hq.1)
  obtain ⟨ban, cb, gb, surj⟩ := (comp_good k d cu).enumerate' ⟨_, ok a da ⟨ha.le, ha'.le⟩⟩
  refine ⟨(fun x e => x = (ban e : ℝ)), EffP.of_comp ?_, ?_, ?_⟩
  · simp only [← ne_eq]
    effective
  · rw [rational_eq]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨e, rfl⟩ := surj q hq
      exact ⟨e, rfl⟩
    · exact fun ⟨e, he⟩ => ⟨_, gb e, he⟩
  intro hit chit
  obtain ⟨R, cr, eh⟩ := effP_succ.mp chit
  rw [effS_zero] at cr
  let test (x : ℝ) (e i : ℕ) := R ((x, e), i)
  have ct : Comp o test := by unfold test; effective
  let f (x : ℝ) := IntervalTree.value ban (test x) 0 a b
  have hf (x) : f x ∈ Icc c r :=
    Icc_subset_Icc ha.le hb'.le (IntervalTree.bounds _ _ hab)
  refine ⟨f, (IntervalTree.comp ban cb hab).comp ct, hf, ?_⟩
  rintro s x ⟨hx, hs⟩
  let t := Nat.find hx
  have ht : hit x t := Nat.find_spec hx
  have ts : s < t := lt_of_not_ge fun le => hs t le ht
  obtain ⟨q, dq, eq, avoid⟩ := IntervalTree.first_hit ban (test x) ((eh (x, t)).mp ht)
    (fun j hj h => Nat.find_min hx hj ((eh (x, j)).mpr h))
    (fun i => (gb i).1) (Nat.zero_le t) hab da db
  change f x = q at eq
  obtain ⟨e, rfl⟩ := surj q (ok q dq (eq ▸ hf x))
  refine ⟨⟨e, EReal.coe_eq_coe_iff.mpr eq⟩,
    fun i hi pi => avoid i ⟨i.zero_le, hi.trans_lt ts⟩ ?_⟩
  exact Rat.cast_injective ((EReal.coe_eq_coe_iff.mp pi.symm).trans eq)

end

/-!
## Targets defined by digits

For rank n+2. The candidate digits are semidecidable, giving Π
conditions of level n+2 on inputs by the pattern `passes n` (its
innermost check is "for all i, this bit gets set"). This pattern is
complete for that Π class. But on the lower-power line, where the
closed digit tests can be used instead, `passes n` only costs Π of
level n+1.
-/

section

open Probabilities.Digits

variable {o : Oracle}

/-! ### Tuple indexing -/

def tuples (s n : ℕ) : Finset (List ℕ) :=
  (fun A => (Finset.range (s+1)).biUnion (fun i => A.image (i :: ·)))^[n] {[]}

lemma mem_tuples (l : List ℕ) (s : ℕ) (h : l.sum ≤ s) : l ∈ tuples s l.length := by
  induction l with
  | nil => exact Finset.mem_singleton_self []
  | cons i l ih =>
    rw [List.sum_cons] at h
    rw [tuples, List.length_cons, Function.iterate_succ_apply']
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨l, ih (by omega), rfl⟩⟩

@[local effective] lemma comp_tuples : Comp o tuples := by unfold tuples; effective

lemma comp_lex : Comp o (fun l r : List ℕ => l < r) := by
  simp only [List.lt_iff_exists]
  effective

@[local effective] lemma ans_lex {α : Type} [Rep α] {l r : α → List ℕ}
    (cl : Comp o l) (cr : Comp o r) : Comp o (fun x => ans (l x < r x)) := by
  have := comp_lex (o := o)
  apply Comp.ans_of_both (by effective)
  simp only [not_lt, le_iff_lt_or_eq]
  effective

open scoped Classical in
lemma preds_eq (l : List ℕ) :
    {l' | l'.length = l.length ∧ earlier l' l} =
    ((tuples l.sum l.length).filter (fun l' => l'.length = l.length ∧ earlier l' l) :
      Finset (List ℕ)) := by
  ext l'
  rw [Finset.mem_coe, Finset.mem_filter]
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  rw [← h.1]
  exact mem_tuples _ _ (h.2.elim le_of_lt (fun h => h.1.le))

@[local effective] lemma comp_index : Comp o index := by
  unfold index
  simp only [preds_eq, ncard_coe_finset]
  unfold earlier
  simp only [List.sum_eq_foldr]
  effective

def key (l : List ℕ) := toLex (l.sum, l)

lemma index_lt {l r : List ℕ} (e : l.length = r.length) (h : key l < key r) :
    index l < index r := by
  unfold index
  refine ncard_lt_ncard ?_ (by rw [preds_eq]; exact Finset.finite_toSet _)
  have iff (l r) : earlier l r ↔ key l < key r := by rw [Prod.Lex.lt_iff]; rfl
  simp only [iff]
  exact ⟨fun _ p => ⟨p.1.trans e, p.2.trans h⟩,
    fun sub => lt_irrefl _ (sub (a := l) ⟨e, h⟩).2⟩

lemma index_inj {l r : List ℕ} (e : l.length = r.length) (h : index l = index r) :
    l = r := by
  rcases lt_trichotomy (key l) (key r) with lt | eq | gt
  · exact ((index_lt e lt).ne h).elim
  · exact congrArg (fun z => (ofLex z).2) eq
  · exact ((index_lt e.symm gt).ne' h).elim

/-! ### Normal form -/

variable {n : ℕ}

lemma peel {p : ℝ × List ℕ → Prop} (hp : EffP o (n+1) p) (k : ℕ) :
    ∃ q : ℝ × List ℕ → Prop, EffS o n q ∧
      ∀ x l, l.length = k → (p (x, l) ↔ ∀ i, q (x, l ++ [i])) := by
  obtain ⟨r, cr, hr⟩ := effP_succ.mp hp
  let f (z : ℝ × List ℕ) := ((z.1, z.2.take k), (z.2.drop k).head?.getD 0)
  refine ⟨_, cr.comp (f := f) (by unfold f; effective), ?_⟩
  rintro x l rfl
  simpa [f] using hr (x, l)

/-- Normal form as a digit pattern with semidecidable bits. -/
lemma normal {p : ℝ × List ℕ → Prop} (hp : EffP o (n+1) p) (k : ℕ) :
    ∃ bits : ℝ → ℕ → Prop, Comp o bits ∧
      ∀ x l, l.length = k → (p (x, l) ↔ passes n l (bits x)) := by
  induction n generalizing p k with
  | zero =>
    obtain ⟨q, cq, hq⟩ := peel hp k
    rw [effS_zero] at cq
    refine ⟨(fun x i => ∃ l, l.length = k+1 ∧ index l = i ∧ q (x, l)), by effective, ?_⟩
    intro x l hl
    rw [hq x l hl, passes]
    refine forall_congr' fun i => ?_
    have e : (l ++ [i]).length = k+1 := by simp [hl]
    exact ⟨fun h => ⟨_, e, rfl, h⟩,
      fun ⟨_, a, b, h⟩ => index_inj (a.trans e.symm) b ▸ h⟩
  | succ n ih =>
    obtain ⟨q, cq, hq⟩ := peel hp k
    obtain ⟨bits, cb, hb⟩ := ih cq.not (k+1)
    refine ⟨bits, cb, ?_⟩
    intro x l hl
    rw [hq x l hl, passes]
    exact forall_congr' fun i => (not_not.symm.trans (not_congr (hb x _ (by simp [hl]))))

/-! ### Tape values -/

variable {a b : ℚ}

@[local effective] lemma comp_value : Comp o value := by unfold value spread; effective

lemma recover (t : ℕ → Bool) (i : ℕ) :
    binary (fraction (spread t)) (2*i) = t i := by
  let n := 2*i+1
  have z : spread t n ≠ true := by simp [spread, n]
  have lt := (truncation_fraction (spread t) (n+1)).2
  rw [truncation_succ, ite_eq_right z, add_zero] at lt
  have lt' := lt.trans_lt (add_lt_add_right
    (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)) _)
  have hr := lt'.trans_le (truncation_bound _ _)
  have := (binary_prefix ⟨(fraction_mem _).1, hr⟩ _ n).mpr
    ⟨(truncation_fraction _ n).1, lt'⟩ (2*i) (Nat.lt_succ_self _)
  simpa [spread] using this

lemma inj (h : a < b) : Function.Injective (value a b) := by
  intro t u e
  have eq := mul_left_cancel₀ (sub_pos.mpr (Rat.cast_lt.mpr h)).ne'
    (add_left_cancel e)
  exact funext fun i => by rw [← recover t i, eq, recover]

lemma bounds (h : a < b) (t) : value a b t ∈ Icc (a : ℝ) b := by
  obtain ⟨hl, hr⟩ := fraction_mem (spread t)
  have pos : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.mpr (Rat.cast_le.mpr h.le)
  exact ⟨le_add_of_nonneg_right (mul_nonneg pos hl),
    le_sub_iff_add_le'.mp (mul_le_of_le_one_right pos hr)⟩

lemma lower_value (h : a < b) {t : ℝ → ℕ → Bool} (ct : Comp o (fun x i => t x i = true)) :
    Comp o (fun x => lower (value a b (t x))) := by
  refine Comp.lower_tape (by effective) ?_ ct
  intro r s hrs
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (strictMono_fraction.monotone ?_) (sub_nonneg.mpr (Rat.cast_le.mpr h.le)))
  intro i
  unfold spread
  split
  · exact hrs _
  · exact le_rfl

/-! ### Complexity and encoding -/

/-- Closed digit test. -/
def bit (a b : ℚ) (y : EReal) (i : ℕ) :=
  ∃ t, y = value a b t ∧ t i = true

lemma bit_eq (h : a < b) (t) : bit a b (value a b t) = (fun i => t i = true) := by
  ext i
  exact ⟨fun ⟨_, e, p⟩ => (inj h (EReal.coe_eq_coe_iff.mp e)).symm ▸ p,
    fun p => ⟨t, rfl, p⟩⟩

lemma row_iff (h : a < b) (t) (n e : ℕ) :
    (value a b t : EReal) ∈ row a b n e ↔ passes n [e] (fun i => t i = true) :=
  ⟨fun ⟨_, w, p⟩ => (inj h (EReal.coe_eq_coe_iff.mp w)).symm ▸ p, fun p => ⟨t, rfl, p⟩⟩

section

variable {α : Type} [Rep α] [Based α] [EffReg α]
  {A B : α → ℚ} {y : α → EReal} (ca : Comp o A) (cb : Comp o B) (cy : Comp o y)

include ca cb cy

lemma eff_pass (n) {l : α → List ℕ} (cl : Comp o l) :
    EffP o n (fun x => passes n (l x) (bit (A x) (B x) (y x))) := by
  induction n generalizing α with
  | zero =>
    simp only [passes]
    refine EffP.forall (.of_comp ?_)
    simp only [bit, not_exists, not_and_or, ← ne_eq]
    effective
  | succ n ih =>
    simp only [passes]
    exact EffS.forall (ih (by effective) (by effective) (by effective) (by effective)).not

lemma eff_row {e : α → ℕ} (ce : Comp o e) (h : ∀ x, A x < B x) (n) :
    EffP o n (fun x => y x ∈ row (A x) (B x) n (e x)) := by
  have range : EffP o n (fun x => ∃ t, y x = value (A x) (B x) t) := by
    apply EffP.of_comp
    simp only [not_exists, ← ne_eq]
    effective
  refine (range.and (eff_pass ca cb cy n (l := fun x => [e x]) (by effective))).congr ?_
  intro x
  constructor
  · rintro ⟨⟨t, w⟩, p⟩
    rw [w, bit_eq (h x)] at p
    exact ⟨t, w, p⟩
  · rintro ⟨t, w, p⟩
    exact ⟨⟨t, w⟩, by rwa [w, bit_eq (h x)]⟩

end

/-- Encode in the first block, with other blocks either identical or disjoint. -/
lemma row_encodes {I : Set ℝ} {A B : ℕ → ℚ} (ca : Comp o A) (cb : Comp o B)
    (h : ∀ j, A j < B j) (hi : Icc (A 0 : ℝ) (B 0) ⊆ I)
    (hd : ∀ j, (A j = A 0 ∧ B j = B 0) ∨ B 0 < A j) :
    Encodes o n I (⋃ j, ⋃ e, row (A j) (B j) n e) := by
  let p (y : EReal) (i : ℕ) := y ∈ row (A i.unpair.1) (B i.unpair.1) n i.unpair.2
  refine ⟨p, ?_, ?_, ?_⟩
  · unfold p
    exact eff_row (by effective) (by effective) (by effective) (by effective) (fun _ => h _) n
  · ext y
    simp only [mem_iUnion, mem_ofPred, p]
    exact ⟨fun ⟨j, e, g⟩ => ⟨Nat.pair j e, by rwa [Nat.unpair_pair]⟩, fun ⟨_, g⟩ => ⟨_, _, g⟩⟩
  intro hit chit
  obtain ⟨bits, cbits, eq⟩ := normal (chit.comp
    (f := fun z : ℝ × List ℕ => (z.1, z.2.head?.getD 0)) (by effective)) 1
  let t x i := ans (bits x i)
  let f x := value (A 0) (B 0) (t x)
  have hf (x) : f x ∈ Icc (A 0 : ℝ) (B 0) := bounds (h 0) _
  refine ⟨f, lower_value (h 0) ?_, fun x => hi (hf x), ?_⟩
  · simp only [t, ans_eq_true]; exact cbits
  rintro s x ⟨⟨e, he⟩, miss⟩
  have iff (i) : (f x : EReal) ∈ row (A 0) (B 0) n i ↔ hit x i := by
    simp only [f, row_iff (h 0), t, ans_eq_true]
    exact (eq x [i] rfl).symm
  refine ⟨⟨Nat.pair 0 e, by unfold p; rwa [Nat.unpair_pair, iff]⟩, ?_⟩
  intro i hi pi
  unfold p at pi
  rcases hd i.unpair.1 with same | other
  · rw [same.1, same.2, iff] at pi
    exact miss _ ((Nat.unpair_right_le i).trans hi) pi
  · obtain ⟨u, hu, -⟩ := pi
    exact other.not_ge (Rat.cast_le.mp
      (((bounds (h _) u).1.trans_eq (EReal.coe_eq_coe_iff.mp hu.symm)).trans (hf x).2))

lemma left_mono : Monotone left :=
  fun _ _ h => sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (Nat.add_le_add_right h _)) _

lemma width (j : ℕ) : left j < right j := lt_add_of_pos_right _ (by positivity)

lemma right_lt (j : ℕ) : right j < 9/8 := by
  rw [right, left, ← lt_sub_iff_add_lt', sub_sub_cancel]
  exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)

/-! ### Fixed sharp targets -/

/-- Our standard intervals to use with realization. -/
@[expose] public def start : Kind → ℝ
  | .expl => 4
  | .super => 17/16

@[expose] public def stop : Kind → ℝ
  | .expl => 5
  | .super => 9/8

public theorem sharp_encodes (k : Kind) (n : ℕ) :
    Encodes o n (Icc (start k) (stop k)) (sharp k (n+1)) := by
  cases k with
  | expl =>
    rw [sharp, ← iUnion_const (ι := ℕ) (s := ⋃ e, row 4 5 n e)]
    refine row_encodes (A := fun _ => 4) (B := fun _ => 5)
      (by effective) (by effective) (by norm_num) ?_ (fun _ => Or.inl ⟨rfl, rfl⟩)
    simp [start, stop]
  | super =>
    rw [sharp]
    refine row_encodes (by unfold left; effective) (by unfold right left; effective) width ?_ ?_
    · apply Icc_subset_Icc
      · norm_num [start, left]
      · norm_num [stop, right, left]
    · rintro (_ | j)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (lt_of_lt_of_le (by norm_num [right, left]) (left_mono (Nat.succ_pos j)))

public theorem sharp_class (k : Kind) (n : ℕ) : EffS 0 n (· ∈ sharp k n) := by
  cases n with
  | zero =>
    cases k <;> simp only [sharp, mem_Iio, mem_Ioo] <;> exact EffS.of_comp (by effective <;> norm_num)
  | succ n => exact (sharp_encodes k n).effS

public theorem sharp_ranges (n : ℕ) :
    sharp .expl (n+1) ⊆ Icc 4 5 ∧ sharp .super (n+1) ⊆ Ioo 1 ((9/8 : ℝ) : EReal) := by
  rw [sharp, sharp]
  constructor
  · apply iUnion_subset
    rintro _ _ ⟨t, rfl, -⟩
    have h := bounds (show (4:ℚ) < 5 by decide) t
    push_cast at h
    exact ⟨EReal.coe_le_coe_iff.mpr h.1, EReal.coe_le_coe_iff.mpr h.2⟩
  · refine iUnion_subset fun j => iUnion_subset ?_
    rintro _ _ ⟨t, rfl, -⟩
    have lo : 1 < left j := lt_of_lt_of_le (by norm_num [left]) (left_mono j.zero_le)
    have h := bounds (width j) t
    have lo' := (Rat.cast_lt.mpr lo).trans_le h.1
    have hi' := h.2.trans_lt (Rat.cast_lt.mpr (right_lt j))
    exact ⟨by exact_mod_cast lo', EReal.coe_lt_coe_iff.mpr (by push_cast at hi'; exact hi')⟩

end

end
end OAI.MathematicalPhysics.NewtonianGravity.Four.Remainder
