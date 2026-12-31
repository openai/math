module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Finsupp.Interval
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Test
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.EZPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysZed

/-!
# A filter of samples

One step in the annular phase placements. There are many cells `C` doing placements
at once; we have to produce the entire table liftably. Each cell samples from a
large discrete grid `T`, with requirements also indexed by a table `Y` of challenges.
Use a pigeonhole argument, in a form allowing the failure predicates to be
*detectable*.

For bookkeeping we phrase this as a filter on applications `C → T`, economizing
on enumerations in finite conjunctions of tests.

-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairground

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section

open ZoomCalc

open Ultra Finset Filter
variable [Zoom] (C Y T : Tablet)

omit [Zoom] in
theorem cutoff {α : Type} {s : Finset α} {P : α → Prop}
    (hs : ∀ a ∈ s, P a) (n : ℕ)
    (h : ∀ v : Fin (n + 1) → α, Function.Injective v → (∀ i, P (v i)) → False) : #s ≤ n := by
  by_contra! hn
  obtain ⟨e⟩ : Nonempty (Fin (n + 1) ↪ s) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  exact h _ (Subtype.val_injective.comp e.injective) (fun i => hs _ (e i).property)

def sample : Filter (C → T) where
  sets := {s | ∃ P : C × Y × T → Prop,
    DetectOn Set.univ P ∧
    (∃ n : ℕ, ∀ c y (u : Finset T), (∀ x ∈ u, P (c, y, x)) → #u ≤ n) ∧
    ∀ f, Lifts f → (∀ c y, ¬P (c, y, f c)) → f ∈ s}
  univ_sets := ⟨_, .const False, ⟨0, fun _ _ _ e => cutoff e 0 (fun _ _ h => h 0)⟩, by simp⟩
  sets_of_superset := fun ⟨_, hp, cp, h⟩ e => ⟨_, hp, cp, fun _ hf g => e (h _ hf g)⟩
  inter_sets := by
    classical
    rintro s t ⟨p, hp, ⟨n, cp⟩, hs⟩ ⟨q, hq, ⟨m, cq⟩, ht⟩
    refine ⟨_, hp.or hq, ⟨n + m, ?_⟩, ?_⟩
    · intro c y u g
      rw [← card_filter_add_card_filter_not (fun x => p (c, y, x))]

      apply add_le_add (cp c y _ fun _ h => (mem_filter.mp h).2)
      exact cq c y _ fun _ h =>
        (g _ (mem_filter.mp h).1).resolve_left (mem_filter.mp h).2
    · exact fun f hf h => ⟨hs f hf (fun c y g => h c y (.inl g)),
        ht f hf (fun c y g => h c y (.inr g))⟩

theorem sample_lifts : ∀ᶠ f in sample C Y T, Lifts f :=
  ⟨_, .const False, ⟨0, fun _ _ _ e => cutoff e 0 (fun _ _ h => h 0)⟩, fun _ h _ => h⟩

variable {C Y T}

theorem sample_avoid (P : C × Y × T → Prop) (h : DetectOn Set.univ P)
    (n : ℕ) (few : ∀ c y (v : Fin (n + 1) → T), Function.Injective v →
      (∀ i, P (c, y, v i)) → False) :
    ∀ᶠ f in sample C Y T, ∀ c y, ¬P (c, y, f c) :=
  ⟨_, h, ⟨n, fun c y _ e => cutoff e n (few c y)⟩, fun _ _ k => k⟩

omit [Zoom] in
private theorem finite_pick {α β : Type} (P : α → β → Prop) (n : ℕ)
    (s : Finset α) (t : Finset β) (hlt : #s * n < #t)
    (h : ∀ a ∈ s, ∀ v : Fin (n + 1) → β, Function.Injective v →
      (∀ i, v i ∈ t ∧ P a (v i)) → False) :
    ∃ b ∈ t, ∀ a ∈ s, ¬ P a b := by
  classical
  by_contra! g

  have sub : t ⊆ s.biUnion (fun a => t.filter (P a)) := fun b hb =>
    let ⟨_, ha, hp⟩ := g b hb
    mem_biUnion.mpr ⟨_, ha, mem_filter.mpr ⟨hb, hp⟩⟩
  exact hlt.not_ge ((card_le_card sub).trans
    (card_biUnion_le_card_mul _ _ _ fun a ha => cutoff (fun _ => mem_filter.mp) n (h a ha)))

theorem sample_neBot (C : Tablet) (hlt : ∀ n : ℕ, tabCard Y * n < tabCard T) :
    (sample C Y T).NeBot := by
  classical
  constructor
  intro hbot
  obtain ⟨P, hp, ⟨n, count⟩, bad⟩ := show ∅ ∈ sample C Y T by simp [hbot]
  obtain ⟨d, det, mono⟩ := hp.tests_mono
  -- At each finite detection depth, choose a sample simultaneously
  -- avoiding tests for all Y, by finite pigeonhole on raw tables.
  have lt : Ev (#(tableZ Y) * n < #(tableZ T)) :=
    (((reads_tabCard Y).mul (.natCast n)).ev_lt (reads_tabCard T) (hlt n)).mono
      fun a => by exact_mod_cast a
  have finite_depth (m : ℕ) :
      Ev (∀ c ∈ tableZ C, ∃ t ∈ tableZ T, ∀ y ∈ tableZ Y, ¬d m (c, y, t)) := by
    have ev : Ev (∀ c ∈ tableZ C, ∀ y ∈ tableZ Y, ∀ v : Fin (n + 1) → T.R,
        Function.Injective v → (∀ i, v i ∈ tableZ T ∧ d m (c, y, v i)) → False) := by
      simp only [ev_forall, ev_imp, ev_const]

      intro a ha b hb v hi hv
      obtain ⟨c, hc⟩ := (tabulates C).sound ha
      obtain ⟨y, hy⟩ := (tabulates Y).sound hb
      choose t ht using fun i : Fin (n + 1) => (tabulates T).sound (hv i).left
      have inj : Function.Injective t := fun i j e => ev_const.mp
        ((hi.and (((ht i).eq_iff (ht j)).mp e)).mono fun h => h.1 h.2)
      have h := count c y (univ.image t) fun x hx => by
        obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact (det trivial (hc.pair (hy.pair (ht i)))).mpr ⟨m, (hv i).right⟩
      simp [card_image_of_injective _ inj] at h
    exact (lt.and ev).mono fun g c hc =>
      finite_pick (fun y t => d m (c, y, t)) _ _ _ g.1 (g.2 c hc)
  obtain ⟨M, hM, ev⟩ := overspill (fun m => ∀ c ∈ tableZ C, ∃ t ∈ tableZ T,
    ∀ y ∈ tableZ Y, ¬d m (c, y, t)) finite_depth
  obtain ⟨g, hg⟩ : ∃ g : Hy (C.R → T.R), Ev (∀ c ∈ tableZ C, g c ∈ tableZ T ∧
      ∀ y ∈ tableZ Y, ¬d M (c, y, g c)) := by
    apply (ev_exists (P := fun g : C.R → T.R => ∀ c ∈ tableZ C, g c ∈ tableZ T ∧
      ∀ y ∈ tableZ Y, ¬d M (c, y, g c))).mp
    exact ev.mono fun h => by choose! g h1 h2 using h; exact ⟨g, fun c hc => ⟨h1 c hc, h2 c hc⟩⟩
  have sat (c : C) := (hg.and (Reads.rep c).mem_tableZ).mono fun h => h.1 _ h.2
  choose f hf using fun c => (tabulates T).sound (sat c).left

  refine bad f ⟨g, fun {c} _ {_} hx =>
    (hf c).congr (((Reads.rep c).ev_eq hx).mono fun e => congrArg _ e)⟩ ?_
  intro c y h
  obtain ⟨m, hm⟩ := (det trivial ((Reads.rep c).pair ((Reads.rep y).pair (hf c)))).mp h
  have hm' : Ev (m ≤ M) := hM.tendsto.eventually (eventually_ge_atTop m)
  obtain ⟨_, ok, hy, le, hit⟩ :=
    ((sat c).right.and ((Reads.rep y).mem_tableZ.and (hm'.and hm))).exists_point
  exact ok _ hy (mono _ le hit)

/-! ## The grid and its alphabet -/

open J
open scoped ZoomCalc.Tablet
abbrev last (s : ℝ) := Zed.floor (mon (-s))
abbrev grid (s : ℝ) := Tablet.of (last s).set

variable {s : ℝ}
def letter (x : grid s) : K := x.val.val

theorem letter_lifts (s) : Lifts (@letter _ s) :=
  Zed.lifts_val_iff.mpr (show Lifts (fun a : grid s => a.val) from
    ⟨fun a => a, fun _ _ _ h => h⟩)

theorem letter_bound (x : grid s) : |letter x| ≤ mon (-s) := by
  simpa [letter] using Zed.le_floor.mp x.property

theorem grid_nonempty (s) : Nonempty (grid s) := by
  refine ⟨⟨0, ?_⟩⟩
  change |(0 : Zed)| ≤ _
  rw [abs_zero, Zed.le_floor]
  exact (mon_pos _).le

theorem grid_card (h : 0 < s) : ExactPrice (-s) (tabCard (grid s)) := by
  rw [Zed.card_set]
  let a := mon (-s)
  have lo := a.floor_le
  have hi := a.lt_floor_add_one
  change ExactPrice _ (max (a.floor + a.floor + 1) 0)
  dsimp only [a] at *
  zprice + sign [lo, hi, h, mon_pos (-s)]

theorem letter_of {x : K} {r : ℝ} (hi : IntK x) (hp : Price (-r) x) (lt : r < s) :
    ∃ i : grid s, letter i = x := by
  refine ⟨⟨⟨x, hi⟩, ?_⟩, rfl⟩
  change |_| ≤ last s
  rw [Zed.le_floor, Zed.val_abs]
  exact (hp.high (neg_lt_neg lt)).abs_lt_mon.le

theorem low_of_int {x : K} (hi : IntK x) (h : x ≠ 0) : Low 0 x := by
  rcases h.lt_or_gt with h|h
  · have : x ≤ -1 := by linarith [hi.add_one_le .zero h]
    zprice + sign [this]
  · zprice + sign [IntK.zero.add_one_le hi h]

def pitch (x : grid s) := letter x / mon (-s)

theorem pitch_lifts (s) : Lifts (@pitch _ s) :=
  (letter_lifts s).div (.const _) (fun _ _ => (mon_pos _).ne')

theorem pitch_le (x : grid s) : |pitch x| ≤ 1 := by
  rw [pitch, abs_div, abs_of_pos (mon_pos _), div_le_one (mon_pos _)]
  exact letter_bound x

theorem pitch_price (x : grid s) : Price 0 (pitch x) := by
  zprice + sign [pitch_le x]

theorem pitch_sep {x y : grid s} (h : x ≠ y) : Low s (pitch x - pitch y) := by
  rw [pitch, pitch, ← sub_div]
  have nz : letter x - letter y ≠ 0 := sub_ne_zero.mpr
    (fun e => h (Subtype.ext (Zed.ext e)))
  have int : IntK (letter x - letter y) := x.val.int.sub y.val.int
  zprice [low_of_int int nz]

theorem sample_grid_neBot (C : Tablet) {r : ℝ} (h : 0 < s) (lt : r < s)
    (card : Price (-r) (tabCard Y)) : (sample C Y (grid s)).NeBot :=
  sample_neBot C fun _ => by
    zprice + sign [grid_card h, tabCard_nonneg (A := grid s), lt, card]

/-! ## Interpolation -/

open Polynomial

variable {b c : ℝ} {n : ℕ} {p : K[X]}

/-- Recover an initial segment of coefficients by divided differences.
Higher coefficients are controlled, not necessarily zero. -/
theorem recover (hs : 0 ≤ s) (hb : 0 ≤ b)
    (x : Fin n → K) (size : ∀ i, Price b (x i))
    (sep : Pairwise fun i j => Low s (x i - x j))
    (tail : ∀ j, n ≤ j → Price (c - b) (p.coeff j))
    (value : ∀ i, Price (c + (n - 1 : ℝ) * s) (p.eval (x i))) :
    ∀ j, j < n → Price c (p.coeff j) := by
  induction n generalizing p with
  | zero => simp
  | succ n ih =>
    obtain ⟨q, h⟩ := X_sub_C_dvd_sub_C_eval (a := x 0) (p := p)
    have eq (j : ℕ) : p.coeff (j + 1) = q.coeff j - x 0 * q.coeff (j + 1) := by
      simpa only [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_C_succ, sub_zero] using
        congrArg (fun P => P.coeff (j + 1)) h
    have qt (j : ℕ) (hj : n ≤ j) : Price (c - b) (q.coeff j) := by
      suffices ∀ k i : ℕ, n ≤ i → q.natDegree < i + k → Price (c - b) (q.coeff i) from
        this (q.natDegree + 1) _ hj (by omega)
      intro k
      induction k with
      | zero =>
        intro i _ hi
        rw [Nat.add_zero] at hi
        rw [coeff_eq_zero_of_natDegree_lt hi]; exact .zero
      | succ k ik =>
        intro i hi gt
        zprice [ik (i + 1) (by omega) (by omega), tail (i + 1) (by omega), hb, size 0, eq i]

    have init : ∀ j, j < n → Price c (q.coeff j) := by
      apply ih (fun i => x i.succ) (fun _ => size _) (fun _ _ hne => sep
        ((Fin.succ_injective _).ne hne)) qt
      intro i
      have v := congrArg (fun P => P.eval (x i.succ)) h
      simp only [eval_mul, eval_sub, eval_X, eval_C] at v
      zprice [v, value i.succ, value 0, sep i.succ_ne_zero]
    have qa (j) : Price (c - b) (q.coeff j) := (le_or_gt n j).elim
      (qt j) (fun hj => (init _ hj).mono (by linarith))
    rintro (_|j) hj
    · have e := congrArg (fun P => P.coeff 0) h
      simp only [sub_mul, coeff_sub, coeff_C_zero, coeff_X_mul_zero, coeff_C_mul] at e
      zprice [hs, size 0, value 0, qa 0, e]
    · rw [eq]
      zprice [size 0, init j (by omega), qa (j + 1)]

theorem interpolate (hs : 0 ≤ s)
    (x : Fin (n + 1) → K) (size : ∀ i, Price 0 (x i))
    (sep : Pairwise fun i j => Low s (x i - x j)) (deg : p.natDegree ≤ n)
    (value : ∀ i, Price c (p.eval (x i))) (j : ℕ) :
    Price (c - n * s) (p.coeff j) := by
  have tail k (hk : n + 1 ≤ k) : p.coeff k = 0 :=
    coeff_eq_zero_of_natDegree_lt (by omega)
  by_cases h : j < n + 1
  · apply recover hs le_rfl x size sep _ _ j h
    · intro k hk; rw [tail k hk]; exact .zero
    · simpa using value
  · rw [tail _ (not_lt.mp h)]; exact .zero

theorem eval_price {t : K} (hb : 0 ≤ b) (ht : Price (-b) t)
    (deg : p.natDegree ≤ n) (coeff : ∀ i, Price c (p.coeff i)) :
    Price (c - n * b) (p.eval t) := by
  rw [eval_eq_sum_range]
  refine .sum fun i hi => ?_
  rw [mem_range] at hi
  zprice [hb, ht, deg, coeff i, hi]

theorem eval_higher {t : K} (hb : 0 ≤ b) (ht : Price b t)
    (coeff : ∀ i, Price c (p.coeff i)) :
    Price (c + b) (p.eval t - p.eval 0) := by
  simp only [eval_eq_sum_range, ← sum_sub_distrib]

  refine .sum ?_
  rintro (_|i) _
  · rw [pow_zero, pow_zero, sub_self]; exact .zero
  · zprice [ht, hb, coeff (i + 1)]

theorem interpolate_nat (deg : p.natDegree ≤ n)
    (value : ∀ i : Fin (n + 1), Price c (p.eval (i.val : K))) :
    ∀ j, Price c (p.coeff j) := by
  have sep (i j : Fin (n + 1)) (h : i ≠ j) : Low 0 ((i.val : K) - j.val) :=
    low_of_int ((IntK.natCast _).sub (.natCast _)) (sub_ne_zero.mpr (by
      exact_mod_cast (show i.val ≠ j.val from fun e => h (Fin.ext e))))
  simpa using interpolate (s := 0) le_rfl (fun i => (i.val : K)) (fun i => by zprice [])
    (fun _ _ => sep _ _) deg value

def Path {R : Type} [Field R] (n : ℕ) (f : R → R) : Prop :=
  ∃ p : R[X], p.natDegree ≤ n ∧ ∀ x, f x = p.eval x

theorem Path.extend {f : K → K} (h : Path n f)
    (value : ∀ i : Fin (n + 1), Price c (f i.val))
    {t : K} (hb : 0 ≤ b) (ht : Price (-b) t) :
    Price (c - n * b) (f t) := by
  obtain ⟨p, deg, e⟩ := h
  simp only [e] at *
  exact eval_price hb ht deg (interpolate_nat deg value)

theorem sample_anchor (hs : 0 < s) {f : C × Y × K → K}
    (lift : Lifts f) (line : ∀ a y, Path n (fun t => f (a, y, t))) {t : K} (ht : Price 0 t) :
    ∀ᶠ g in sample C Y (grid s), ∀ a y r, Price r (f (a, y, pitch (g a))) →
      Price (r - (n + 1) * s) (f (a, y, t)) := by
  let hit (w : C × Y × grid s) :=
    |f (w.1, w.2.1, pitch w.2.2)| < mon ((n + 1) * s) * |f (w.1, w.2.1, t)|
  have find : DetectOn Set.univ hit := by
    apply DetectOn.lt
    · exact ((LiftsOn.id.fst.pair (.pair LiftsOn.id.snd.fst
        (.post LiftsOn.id.snd.snd (pitch_lifts s)))).post lift).abs
    · exact .mul (.const _)
        (((LiftsOn.id.fst.pair (.pair LiftsOn.id.snd.fst (.const t))).post lift).abs)
  refine (sample_avoid hit find n ?_).mono fun g h a y r hr => by
    have k := h a y
    dsimp only [hit] at k
    zprice + sign [hr, k, mon_pos ((n + 1) * s)]
  intro a y v inj many
  obtain ⟨p, deg, eq⟩ := line a y
  simp only [hit, eq] at many
  have nz : p.eval t ≠ 0 := by zprice + sign [many 0]
  obtain ⟨r, hr⟩ := exists_exact nz

  have val (i) : Price (r + (n + 1) * s) (p.eval (pitch (v i))) := by
    zprice + sign [many i, hr]
  have coeff := interpolate hs.le (fun i => pitch (v i)) (fun i => pitch_price _)
    (fun _ _ h => pitch_sep (inj.ne h)) deg val
  have better := eval_price (b := 0) le_rfl (t := t) (by simpa) deg coeff
  zprice [better, hs, hr]

/-! ## Successive coordinates -/

variable {I : Type}

def Curve {R : Type} [Field R] (n : ℕ) (f : (I → R) → R) : Prop :=
  ∀ x y : I → R, Path n fun t => f (fun i => x i + y i * t)

open scoped Classical in
def write (i : I) (x : I → K) (a : K) (j : I) :=
  if j = i then a else x j

def multi (C Y : Tablet) (s : ℝ) : List I → Filter (C → I → K)
  | [] => pure 0
  | i::l => (multi C Y s l).bind fun g =>
      (sample C Y (grid s)).map fun k c => write i (g c) (pitch (k c))

theorem multi_neBot (h : (sample C Y (grid s)).NeBot) (l : List I) :
    (multi C Y s l).NeBot := by
  induction l with
  | nil => rw [multi]; infer_instance
  | cons i l ih =>
    rw [multi]
    constructor
    intro e
    have hbad := eventually_bind.mp
      ((show ∀ᶠ _ in (⊥ : Filter (C → I → K)), False by simp).filter_mono e.le)
    obtain ⟨_, hg⟩ := hbad.exists
    exact (eventually_map.mp hg).exists.choose_spec

theorem write_lifts {A R : Type} [Reps A R] (i : I) {g : A → I → K} {k : A → K}
    (hg : Lifts g) (hk : Lifts k) : Lifts fun a => write i (g a) (k a) :=
  .pi fun j => by
    by_cases h : j = i <;> simp only [write, h, ite_true, ite_false]; exact hk; exact hg.apply _

theorem multi_good (C Y : Tablet) (s) (l : List I) :
    ∀ᶠ g in multi C Y s l, Lifts g ∧ ∀ c, Price 0 (g c) := by
  induction l with
  | nil =>
    rw [multi, eventually_pure]
    exact ⟨.const _, fun _ => .zero⟩
  | cons i l ih =>
    simp only [multi, eventually_bind, eventually_map]
    filter_upwards [ih] with g h
    filter_upwards [sample_lifts _ _ _] with k hk
    refine ⟨write_lifts i h.1 (hk.post (pitch_lifts _)), fun c => price_pi_iff.mpr fun j => ?_⟩
    unfold write; split
    · exact pitch_price _
    · exact (h.2 c).apply _

theorem Curve.freeze {f : (I → K) → K} (h : Curve n f) (i) (a) :
    Curve n (fun x => f (write i x a)) := by
  intro x y
  convert h (write i x a) (write i y 0) using 1
  ext t
  apply congrArg f
  ext j
  unfold write
  split <;> simp

theorem Curve.slide {f : (I → K) → K} (h : Curve n f) (i) (x) :
    Path n (fun t => f (write i x t)) := by
  convert h (write i x 0) (write i 0 1) using 1
  ext t
  apply congrArg f
  ext j
  unfold write
  split <;> simp

theorem multi_cube (hs : 0 < s) (l : List I)
    (f : C × Y × (I → K) → K)
    (lift : Lifts f) (curve : ∀ a y, Curve n (fun x => f (a, y, x))) :
    ∀ᶠ g in multi C Y s l, ∀ a y r, Price r (f (a, y, g a)) →
      ∀ x, Price 0 x → (∀ i ∉ l, x i = 0) →
      Price (r - l.length * ((n + 1) * s)) (f (a, y, x)) := by
  induction l generalizing f with
  | nil =>
    rw [multi, eventually_pure]
    intro a y r h x _ e
    have : x = 0 := funext (fun i => e i (by simp))
    simpa [this]

  | cons i l ih =>
    simp only [multi, eventually_bind, eventually_map]
    have steps (j : Fin (n + 1)) := ih (fun z => f (z.1, z.2.1, write i z.2.2 j.val))
      ((LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
        (write_lifts i LiftsOn.id.snd.snd (.const _)))).post lift)
      (fun a y => (curve a y).freeze i _)
    filter_upwards [eventually_all.mpr steps, multi_good _ _ _ _] with g hg good
    let line (z : C × Y × K) := f (z.1, z.2.1, write i (g z.1) z.2.2)
    have hl : Lifts line := ((LiftsOn.id.fst.pair (LiftsOn.id.snd.fst.pair
      (write_lifts i (LiftsOn.id.fst.post good.1) LiftsOn.id.snd.snd))).post lift)
    have samples (j : Fin (n + 1)) := sample_anchor hs hl
      (fun a y => (curve a y).slide i (g a)) (t := j.val) (by zprice [])
    filter_upwards [eventually_all.mpr samples] with k hk a y r h x hx out
    let u := write i x 0
    have hu : Price 0 u := price_pi_iff.mpr fun j => by
      unfold u write
      split
      · exact .zero
      · exact hx.apply _

    have outside (j) (hj : j ∉ l) : u j = 0 := by
      unfold u write; split
      · rfl
      · rename_i hne; exact out j (by simp [hne, hj])
    have ext := ((curve a y).slide i u).extend
      (fun j => hg j a y _ (hk j a y r h) u hu outside)
      (b := 0) le_rfl (t := x i) (by simpa using hx.apply i)
    have e : write i u (x i) = x := by ext j; by_cases hj : j = i <;> simp [u, write, hj]
    rw [e] at ext
    exact ext.mono (by simp; exact le_of_eq (by ring))

/-! ## Gauss estimates -/

theorem Curve.grow {f : (I → K) → K} (hf : Curve n f)
    (z : I → K) (hz : Price 0 z) (hs : 0 ≤ s)
    (cube : ∀ x, Price s (x - z) → Price c (f x))
    {x} (hb : 0 ≤ b) (hx : Price (-b) x) :
    Price (c - n * (s + b)) (f x) := by
  let m := mon (s + b)
  let u i := (x i - z i) * m
  have values (j : Fin (n + 1)) : Price c (f (fun i => z i + u i * j.val)) := by
    apply cube; refine price_pi_iff.mpr fun i => ?_
    simp only [Pi.sub_apply, add_sub_cancel_left, u, m]
    zprice [hb, hx.apply i, hz.apply i]
  have ht : Price (-(s + b)) m⁻¹ := by unfold m; zprice []
  have h := (hf z u).extend values (add_nonneg hs hb) ht
  have e : (fun i => z i + u i * m⁻¹) = x := by
    ext i
    unfold u
    rw [mul_assoc, mul_inv_cancel₀ (mon_pos _).ne']; ring
  rwa [e] at h

theorem Curve.lip {f : (I → K) → K} (hf : Curve n f)
    (cube : ∀ x, Price 0 x → Price c (f x))
    {x x' : I → K} (hx : Price 0 x) (hb : 0 ≤ b) (dx : Price b (x' - x)) :
    Price (c + b) (f x' - f x) := by
  let u i := (x' i - x i) / mon b
  obtain ⟨p, deg, e⟩ := hf x u
  have values (j : Fin (n + 1)) : Price c (p.eval (j.val : K)) := by
    rw [← e]
    apply cube; refine price_pi_iff.mpr fun i => ?_
    have := dx.apply i
    rw [Pi.sub_apply] at this
    unfold u
    zprice [this, hx.apply i]
  have h := eval_higher hb (Price.mon b) (interpolate_nat deg values)
  have endpt : (fun i => x i + u i * mon b) = x' := by
    ext i
    unfold u
    rw [div_mul_cancel₀ _ (mon_pos _).ne']
    ring
  simp only [← e, endpt] at h
  simpa using h

def tax (I : Type) (n : ℕ) (s : ℝ) : ℝ := ((Nat.card I : ℝ) + 1) * (n + 1) * s

/-- Near-generic knobs, per cell. `Y` indexes challenges with liftable data.
Relative losses are charged by `tax`. -/
structure Draw (C Y : Tablet) (s : ℝ) (l : Filter (C × (I → K))) : Prop where
  realize : ∀ P : C × (I → K) → Prop, (∀ᶠ x in l, P x) →
    ∃ g : C → (I → K), Lifts g ∧ ∀ a, P (a, g a)
  size : ∀ᶠ x in l, Price 0 x.2
  test : ∀ (n : ℕ) (f : (C × Y) → (I → K) → K),
    Lifts (fun z : (C × Y) × (I → K) => f z.1 z.2) →
    (∀ w, Curve n (f w)) →
    ∀ᶠ x in l, ∀ y r, Price r (f (x.1, y) x.2) →
      ∀ v, Price 0 v → Price (r - tax I n s) (f (x.1, y) v)

theorem draw [Finite I] (hs : 0 < s) (lt : b < s) (card : Price (-b) (tabCard Y))
    (z : C → (I → K)) (hz : Lifts z) (lo : ∀ a, Price 0 (z a)) :
    ∃ l, Draw C Y s l ∧ ∀ᶠ x in l, Price s (x.2 - z x.1) := by
  let := Fintype.ofFinite I
  let base := multi C Y s (univ (α := I)).toList
  have : base.NeBot := multi_neBot (sample_grid_neBot C hs lt card) _
  let l := base.bind fun g => (⊤ : Filter C).map fun a => (a, z a + mon s • g a)
  have iff (P) : (∀ᶠ x in l, (P : C × (I → K) → Prop) x) ↔
      ∀ᶠ g in base, ∀ a, P (a, z a + mon s • g a) := by
    simp [l, eventually_bind]
  have near : ∀ᶠ x in l, Price s (x.2 - z x.1) := by
    rw [iff]
    exact (multi_good _ _ _ _).mono fun _ h a => by
      simpa using (Price.mon s).smul (h.2 a)
  refine ⟨l, ⟨?_, near.mono ?_, ?_⟩, near⟩
  · intro P h
    obtain ⟨g, hg, hg', _⟩ := (((iff P).mp h).and (multi_good _ _ _ _)).exists
    exact ⟨_, hz.add (.smul (.const (mon s)) hg'), hg⟩
  · intro x h
    simpa using (h.mono hs.le).add (lo x.1)

  · intro n f lift curve
    rw [iff]
    let g (w : C × Y × (I → K)) := f (w.1, w.2.1) (z w.1 + mon s • w.2.2)
    have read : Lifts g :=
        (((LiftsOn.id.fst.pair LiftsOn.id.snd.fst).pair
        ((LiftsOn.id.fst.post hz).add (.smul (.const _) LiftsOn.id.snd.snd))).post lift)
    have path a y : Curve n (fun x => g (a, y, x)) := by
      intro x u
      convert curve (a, y) (z a + mon s • x) (mon s • u) using 1
      ext t
      apply congrArg (f (a, y))
      ext i
      simp; ring
    filter_upwards [multi_cube hs _ _ read path] with knob h a y r hr v hv
    have core := h a y r hr
    rw [length_toList, card_univ, ← Nat.card_eq_fintype_card] at core
    let c := r - (Nat.card I : ℝ) * ((n + 1) * s)
    have cube (u) (hu : Price s (u - z a)) : Price c (f (a, y) u) := by
      have hu' : Price 0 ((mon s)⁻¹ • (u - z a)) := by zprice [hu]
      have hit := core _ hu' (by simp)
      simp only [g, smul_inv_smul₀ (mon_pos _).ne', add_sub_cancel] at hit
      exact hit
    exact ((curve _).grow _ (lo a) hs.le cube (b := 0) le_rfl (by simpa)).mono
      (by unfold tax c; linarith)

end

/-!
# Tape

Arithmetic of rational functions in the knob variables used in the
annular phase placement proof. "Polynomial" here only means liftable,
polynomial along lines. "Rational" means made polynomial by multiplying
by a power of a common denominator, even at the singular points.

-/

section

open ZoomCalc

variable {R I A B : Type}
variable [Field R] [Reps R ℝ] [Reps A B]
variable {n k D : ℕ}
variable {f g : A × (I → R) → R}

structure Ink (k : ℕ) (f : A × (I → R) → R) : Prop where
  lift : Lifts f
  curve (a) : Curve k (fun x => f (a, x))

namespace Ink
open Polynomial

theorem congr (h : Ink k f) (e : ∀ w, f w = g w) : Ink k g := funext e ▸ h

theorem mono (h : Ink k f) (e : k ≤ n) : Ink n f :=
  ⟨h.lift, fun a x y => let ⟨_, d, p⟩ := h.curve a x y; ⟨_, d.trans e, p⟩⟩

theorem backdrop {p : A → R} (h : Lifts p) : Ink (I := I) k (fun w => p w.1) :=
  ⟨LiftsOn.id.fst.post h, fun a _ _ => ⟨C (p a), by simp, by simp⟩⟩

theorem coord (i : I) : Ink (A := A) (R := R) 1 (fun w => w.2 i) := by
  refine ⟨LiftsOn.id.snd.apply i, fun _ x y => ⟨C (x i) + C (y i) * X, ?_, by simp⟩⟩
  exact (natDegree_add_le _ _).trans (max_le (by simp)
    (natDegree_mul_le.trans (by simp)))

theorem const (x : R) : Ink (I := I) (A := A) k (fun _ => x) :=
  backdrop (.const x)

end Ink

class Media (R : Type) [Field R] [Reps R ℝ] : Prop extends RepsGroup R ℝ, RepsMul R ℝ

instance [Zoom] : Media K := ⟨⟩

namespace Ink
open Polynomial
variable [Media R]

theorem add (h : Ink k f) (h' : Ink k g) : Ink k (fun w => f w + g w) := by
  refine ⟨h.lift.add h'.lift, fun a x y => ?_⟩
  obtain ⟨p, d, e⟩ := h.curve a x y
  obtain ⟨q, d', e'⟩ := h'.curve a x y
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le d d'),
    fun t => by simpa only [eval_add] using congrArg₂ (·+·) (e t) (e' t)⟩

theorem mul (h : Ink k f) (h' : Ink n g) : Ink (k + n) (fun w => f w * g w) := by
  refine ⟨h.lift.mul h'.lift, fun a x y => ?_⟩
  obtain ⟨p, d, e⟩ := h.curve a x y
  obtain ⟨q, d', e'⟩ := h'.curve a x y
  exact ⟨p * q, natDegree_mul_le.trans (add_le_add d d'),
    fun t => by simpa only [eval_mul] using congrArg₂ (·*·) (e t) (e' t)⟩

theorem pow (h : Ink k f) (n : ℕ) : Ink (n * k) (fun w => f w ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const 1
  | succ _ ih => simp only [Nat.succ_mul, pow_succ]; exact ih.mul h

end Ink

structure Page (A I R : Type) {B : Type} [Field R] [Reps R ℝ] [Reps A B] (D : ℕ) where
  h : A × (I → R) → R
  ink : Ink D h

def Page.white : Page A I R 0 := ⟨_, .const 1⟩

structure Writes (P : Page A I R D) (k : ℕ) (f : A × (I → R) → R) : Prop where
  ink : Ink (k * (D + 1)) (fun w => (P.h w) ^ k * f w)

namespace Writes
variable {P : Page A I R D}

theorem congr (h : Writes P k f) (e : ∀ w, f w = g w) : Writes P k g :=
  funext e ▸ h

theorem cond {Q : Prop} [Decidable Q] (h : Q → Writes P k f) (h' : ¬Q → Writes P k g) :
    Writes P k (fun w => if Q then f w else g w) := by
  by_cases e : Q
  · simpa [e] using h e
  · simpa [e] using h' e

theorem white (h : Writes .white k f) : Ink k f := by simpa [Page.white] using h.ink

variable [Media R]

theorem mono (h : Writes P k f) (e : k ≤ n) : Writes P n f := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le e
  refine ⟨((h.ink.mul (P.ink.pow j)).mono (by rw [add_mul]; gcongr; omega)).congr ?_⟩
  intro; rw [pow_add]; ring

theorem of (h : Ink k f) : Writes P k f :=
  ⟨((P.ink.pow k).mul h).mono (by simp [mul_add])⟩

theorem backdrop {p : A → R} (h : Lifts p) : Writes P k (fun w => p w.1) :=
  of (.backdrop h)

theorem const (x : R) : Writes P k (fun _ => x) := of (.const x)

theorem coord (i : I) : Writes P 1 (fun w => w.2 i) := of (.coord i)

theorem add (h : Writes P k f) (h' : Writes P k g) :
    Writes P k (fun w => f w + g w) :=
  ⟨(h.ink.add h'.ink).congr fun _ => (mul_add ..).symm⟩

theorem mul (h : Writes P k f) (h' : Writes P n g) :
    Writes P (k + n) (fun w => f w * g w) := by
  refine ⟨((h.ink.mul h'.ink).mono (by rw [add_mul])).congr ?_⟩
  intro; rw [pow_add]; ring

theorem times (h : Writes P k f) (h' : Writes P 0 g) :
    Writes P k (fun w => f w * g w) := h.mul h'

theorem scale (h : Writes P 0 f) (h' : Writes P k g) :
    Writes P k (fun w => f w * g w) := (h.mul h').mono (by simp)

theorem neg (h : Writes P k f) : Writes P k (fun w => -f w) :=
  (scale (.const (-1)) h).congr fun _ => neg_one_mul _

theorem sub (h : Writes P k f) (h' : Writes P k g) :
    Writes P k (fun w => f w - g w) :=
  (h.add h'.neg).congr fun _ => (sub_eq_add_neg ..).symm

theorem div (h : Writes P k f) (x : R) : Writes P k (fun w => f w / x) :=
  (h.times (.const x⁻¹)).congr fun _ => (div_eq_mul_inv ..).symm

theorem pow (h : Writes P k f) (n : ℕ) : Writes P (n * k) (fun w => f w ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact .const 1
  | succ _ ih => simp only [pow_succ, Nat.succ_mul]; exact ih.mul h

variable {J : Type} {s : Finset J} {F : J → A × (I → R) → R}

theorem sum (h : ∀ j ∈ s, Writes P k (F j)) :
    Writes P k (fun w => ∑ j ∈ s, F j w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact .add (h _ (by simp)) (ih (fun _ hm => h _ (Finset.mem_insert_of_mem hm)))

theorem prod (d : J → ℕ) (h : ∀ j ∈ s, Writes P (d j) (F j)) :
    Writes P (∑ j ∈ s, d j) (fun w => ∏ j ∈ s, F j w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const _
  | @insert j _ hj ih =>
    simp only [Finset.sum_insert hj, Finset.prod_insert hj]
    exact .mul (h _ (by simp)) (ih (fun _ hm => h _ (Finset.mem_insert_of_mem hm)))

theorem product (h : ∀ j ∈ s, Writes P k (F j)) :
    Writes P (s.card * k) (fun w => ∏ j ∈ s, F j w) := by
  simpa using prod (fun _ => k) h

section
variable [DecidableEq J] [Fintype J] {M : A × (I → R) → Matrix J J R}

theorem det (h : ∀ i j, Writes P k (fun w => M w i j)) :
    Writes P (Fintype.card J * k) (fun w => (M w).det) := by
  simp only [Matrix.det_apply']
  refine .sum fun σ _ => .scale (.const _) ?_
  exact product (fun _ _ => h _ _)

theorem adj (h : ∀ i j, Writes P k (fun w => M w i j)) (i j) :
    Writes P (Fintype.card J * k) (fun w => (M w).adjugate i j) := by
  simp only [Matrix.adjugate_apply]
  apply det
  intro a b
  by_cases e : a = j
  · simp only [e, Matrix.updateRow_self]; exact .const _
  · simp only [Matrix.updateRow_ne e]; exact h _ _

theorem matInv (h : ∀ i j, Writes P k (fun w => M w i j))
    (u : Writes P n (fun w => (M w).det⁻¹)) (i j) :
    Writes P (n + Fintype.card J * k) (fun w => (M w)⁻¹ i j) := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
  exact u.mul (adj h i j)
end

open MvPolynomial
variable {x : A × (I → R) → J → R}

private theorem monomial (h : ∀ j, Writes P k (fun w => x w j))
    (v : J →₀ ℕ) (hv : ∑ j ∈ v.support, v j ≤ n) :
    Writes P (n * k) (fun w => ∏ j ∈ v.support, x w j ^ (v j)) :=
  (prod (fun j => v j * k) (fun j _ => (h j).pow _)).mono
    (by rw [← Finset.sum_mul]; gcongr)

theorem aeval {S : Type} [CommRing S] [Algebra S R]
    (p : MvPolynomial J S) (deg : p.totalDegree ≤ n)
    (h : ∀ j, Writes P k (fun w => x w j)) :
    Writes P (n * k) (fun w => MvPolynomial.aeval (x w) p) := by
  simp only [aeval_def, eval₂_eq]
  exact .sum fun v hv => .scale (.const _) (monomial h v
    (le_trans (Finset.le_sup (f := fun u => ∑ j ∈ u.support, u j) hv) deg))

theorem polynomial (p : MvPolynomial J R) (deg : p.totalDegree ≤ n)
    (h : ∀ j, Writes P k (fun w => x w j)) :
    Writes P (n * k) (fun w => MvPolynomial.eval (x w) p) :=
  aeval p deg h

end Writes

variable {J : Type}

theorem box (s : Finset J) (n : ℕ) : ∃ t : Finset (J →₀ ℕ), ∀ v,
    v ∈ t ↔ v.support ⊆ s ∧ ∑ j ∈ v.support, v j ≤ n := by
  classical
  let b := Finsupp.onFinset s (fun j => if j ∈ s then n else 0) (by simp; aesop)
  refine ⟨(Finset.Iic b).filter _, fun v => Finset.mem_filter.trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨h, le⟩
  refine Finset.mem_Iic.mpr (fun j => ?_)
  by_cases hj : j ∈ v.support
  · simp only [b, Finsupp.onFinset_apply, h hj, ite_true]
    exact (Finset.single_le_sum (f := fun j => v j) (fun _ _ => Nat.zero_le _) hj).trans le
  · simp only [Finsupp.mem_support_iff, not_not] at hj
    simp [hj]

variable [Media R] {P : Page A I R D}

open MvPolynomial in
theorem Writes.subst (p : A → MvPolynomial J R) (deg : ∀ a, (p a).totalDegree ≤ n)
    (read : ∀ v, Lifts fun a => (p a).coeff v)
    (x : A × (I → R) → J → R)
    (s : Finset J) (off : ∀ w j, j ∉ s → x w j = 0)
    (h : ∀ j, Writes P k (fun w => x w j)) :
    Writes P (n * k) (fun w => MvPolynomial.eval (x w) (p w.1)) := by
  obtain ⟨t, ht⟩ := box s n
  have eq (w) : MvPolynomial.eval (x w) (p w.1) =
      ∑ v ∈ t, (p w.1).coeff v * ∏ j ∈ v.support, x w j ^ (v j) := by
    rw [eval_eq]
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ (fun _ _ _ => rfl)
    · intro v hv ht'
      have le : ∑ j ∈ v.support, v j ≤ n :=
        le_trans (Finset.le_sup (f := fun u => ∑ j ∈ u.support, u j) hv) (deg _)
      obtain ⟨j, hj, out⟩ := Finset.not_subset.mp (fun sub => ht' ((ht v).mpr ⟨sub, le⟩))
      rw [Finset.prod_eq_zero hj
        (by rw [off w _ out, zero_pow (Finsupp.mem_support_iff.mp hj)]), mul_zero]
    · intro v _ he
      simp [mem_support_iff] at he
      rw [he, zero_mul]
  simp only [eq]
  exact .sum fun v hv => .scale (.backdrop (read v)) (monomial h v ((ht v).mp hv).2)

theorem Writes.factor_inv (hg : Ink D g) (eq : ∀ w, P.h w = g w * f w) :
    Writes P 2 (fun w => (f w)⁻¹) := by
  refine ⟨((P.ink.mul hg).mono (by omega)).congr fun w => ?_⟩
  rw [eq]
  by_cases h : f w = 0
  · simp [h]
  · field_simp

def Page.extend (h : Writes P k f) : Page A I R (D + k * (D + 1)) where
  h w := P.h w * (P.h w ^ k * f w)
  ink := P.ink.mul h.ink

theorem Writes.extend (h : Writes P n g) (add : Writes P k f) :
    Writes (Page.extend add) n g := by
  refine ⟨((h.ink.mul (add.ink.pow n)).mono (le_of_eq (by ring))).congr fun w => ?_⟩
  dsimp only [Page.extend]
  rw [mul_pow]
  ring

theorem Writes.extended_inv (add : Writes P k f) :
    Writes (Page.extend add) 2 (fun w => (f w)⁻¹) := by
  have hi : Ink (D + k * (D + 1)) (fun w => P.h w * P.h w ^ k) :=
    (P.ink.mul (P.ink.pow k)).mono (by gcongr; omega)
  exact factor_inv hi (fun _ => (mul_assoc ..).symm)

namespace Page
open Finset

theorem ink_prod {s : Finset J} {F : J → A × (I → R) → R}
    (h : ∀ j, Ink k (F j)) :
    Ink (s.card * k) (fun w => ∏ j ∈ s, F j w) :=
  Writes.white (.product fun j _ => .of (h j))

def bundle (s : Finset J) {F : J → A × (I → R) → R}
    (h : ∀ j, Ink k (F j)) : Page A I R (s.card * k) :=
  ⟨_, ink_prod h⟩

theorem bundle_inv {s : Finset J} {F : J → A × (I → R) → R}
    (h : ∀ j, Ink k (F j)) (j) (hj : j ∈ s) :
    Writes (bundle s h) 2 (fun w => (F j w)⁻¹) := by
  classical
  have le : (s.erase j).card * k ≤ s.card * k :=
    Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))
  exact .factor_inv ((ink_prod h).mono le) (fun _ => (prod_erase_mul _ _ hj).symm)

end Page

/-! ## The generic point over the constants -/

namespace Generic
open Filter Polynomial

/-- Filter for non-vanishing polynomial tests. -/
def keep (I R : Type) [Field R] [Reps R ℝ] [Media R] [Infinite R] : Filter (I → R) where
  sets := {s | ∃ n, ∃ f : Unit × (I → R) → R, Ink n f ∧
    (∃ x, f ((), x) ≠ 0) ∧ ∀ x, f ((), x) ≠ 0 → x ∈ s}
  univ_sets := ⟨0, _, .const 1, ⟨0, one_ne_zero⟩, fun _ _ => trivial⟩
  sets_of_superset := fun ⟨_, _, h, ne, hs⟩ sub =>
    ⟨_, _, h, ne, fun _ nz => sub (hs _ nz)⟩
  inter_sets := by
    rintro s t ⟨_, f, hf, ⟨x, hx⟩, hs⟩ ⟨_, g, hg, ⟨y, hy⟩, ht⟩
    refine ⟨_, _, hf.mul hg, ?_, fun _ nz => ⟨hs _ (left_ne_zero_of_mul nz),
      ht _ (right_ne_zero_of_mul nz)⟩⟩
    obtain ⟨p, _, ep⟩ := hf.curve () x (y - x)
    obtain ⟨q, _, eq⟩ := hg.curve () x (y - x)
    have hp : p ≠ 0 := fun e => hx (by simpa [e] using ep 0)
    have hq : q ≠ 0 := fun e => hy (by simpa [e] using eq 1)
    by_contra! e
    apply mul_ne_zero hp hq
    apply Polynomial.funext
    intro u
    rw [eval_mul, ← ep u, ← eq u, eval_zero]
    exact e _

variable [Infinite R]

instance : (keep I R).NeBot := by
  constructor
  intro e
  obtain ⟨_, _, _, ⟨_, nz⟩, h⟩ := show ∅ ∈ keep I R by simp [e]
  exact h _ nz

theorem avoid {p : Page Unit I R D} {z : Unit × (I → R) → R}
    (h : Writes p k z) (v : I → R) (d : p.h ((), v) ≠ 0) (nz : z ((), v) ≠ 0) :
    ∀ᶠ x in keep I R, z ((), x) ≠ 0 :=
  ⟨_, _, h.ink, ⟨v, mul_ne_zero (pow_ne_zero _ d) nz⟩, fun _ e => right_ne_zero_of_mul e⟩

end Generic

/-! ## Liftability and Gauss transfer -/

open Filter
variable [Zoom]

theorem Writes.read {p : Page A I K D} {z : A × (I → K) → K}
    (h : Writes p k z) {A' B' : Type} [Reps A' B'] {w : A' → A × (I → K)}
    (hw : Lifts w) (nz : ∀ a, p.h (w a) ≠ 0) : Lifts fun a => z (w a) := by
  refine ((hw.post h.ink.lift).div (((hw.post p.ink.lift)).pow k)
    (fun a _ => pow_ne_zero _ (nz a))).congr ?_
  intro a _
  dsimp only
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (nz a))

structure Match (budget loss fee : ℝ) (f d : (I → K) → K) (x : I → K) : Prop where
  extrapolate : ∀ r, Price r (f x) →
    ∀ v, Price (-budget) v → d v = 1 → Price (r - loss) (f v)
  vary : ∀ r, Price r (f x) →
    ∀ u, 0 ≤ u → ∀ v, Price u (v - x) → d v = d x → Price (r + u - fee) (f v - f x)

structure Cost (I : Type) (s : ℝ) (degree : ℕ) (budget loss fee : ℝ) : Prop where
  nn : 0 ≤ budget
  covers : tax I degree s + degree * budget ≤ loss
  cheap : tax I degree s ≤ fee

variable {C Y : Tablet} {l : Filter (C × (I → K))} {s budget loss fee : ℝ}

theorem Draw.match_test (draw : Draw C Y s l)
    {p : Page (C × Y) I K D} {z : (C × Y) × (I → K) → K}
    (h : Writes p k z) (cost : Cost I s (k * (D + 1)) budget loss fee) :
    ∀ᶠ t in l, ∀ y,
      Price 0 (p.h ((t.1, y), t.2)) → p.h ((t.1, y), t.2) ≠ 0 →
      Match budget loss fee (fun v => z ((t.1, y), v)) (fun v => p.h ((t.1, y), v)) t.2 := by
  let N (w) (v) := (p.h (w, v)) ^ k * z (w, v)
  filter_upwards [draw.test _ N h.ink.lift h.ink.curve, draw.size]
    with t hN hx y small nz
  let w := (t.1, y)
  have curve : Curve (k * (D + 1)) (N w) := h.ink.curve w
  constructor
  · intro r hr v size d
    have hbase : Price r (N (t.1, y) t.2) := by unfold N; zprice [small, hr]
    have g := curve.grow (s := 0) 0 .zero le_rfl (fun x ht => hN y r hbase x (by simpa using ht))
      cost.nn size
    simp only [N, w, d, one_pow, one_mul, zero_add] at g
    exact g.mono (by linarith [cost.covers])

  · intro r hr u hu v hv d
    obtain ⟨a, ha⟩ := exists_exact (pow_ne_zero k nz)
    have base : Price (a + r) (N (t.1, y) t.2) := ha.price.mul hr
    have g := curve.lip (hN y _ base) hx hu hv
    simp only [N, w, d, ← mul_sub] at g
    zprice [ha, g, cost.cheap]

theorem Match.low {f d : (I → K) → K} {x : I → K}
    (h : Match budget loss fee f d x)
    (v) (size : Price (-budget) v) (emerald : d v = 1)
    {r} (hl : Low r (f v)) : Low (r + loss) (f x) := by
  rintro ⟨_, lt, p⟩
  exact hl ((h.extrapolate _ p v size emerald).high (by linarith))

end

/-!
# Choosing a common dilation

Step `light` in the annular placements (ADS annuli). The controls at
`τ` can be priced by a witness *index*, not the degree bound (which
could be much larger). In the divided differences, spacings are paid
for the value terms but not for estimating contributions of higher coefficients.

-/

open ZoomCalc

open Filter Polynomial Voltage
open scoped ZoomCalc.Tablet
variable [Zoom] {d : ℝ} {r : K}

def swell (d : ℝ) (r : K) (x : grid (4 * d)) : K :=
  r + (1 + pitch x) * mon (d / 2)

theorem swell_bounds (hd : 0 < d) (hr : 0 < r) (hp : ExactPrice (d / 5) r)
    (x) : r ≤ swell d r x ∧ swell d r x ≤ 1.00001 * r := by
  have h : 0 ≤ 1 + pitch x := by linarith [(abs_le.mp (pitch_le x)).1]
  have upper : (1 + pitch x) * mon (d / 2) ≤ 0.00001 * r := by
    zprice + sign [hd, hr, hp, pitch_price x]
  exact ⟨le_add_of_nonneg_right (mul_nonneg h (mon_pos _).le), by unfold swell; linarith⟩

variable {Y : Tablet} {n : ℕ}

private theorem step_light
    (hd : 0 < d) (hp : ExactPrice (d / 5) r)
    (ok : Y → Prop) (ha : Lifts ok)
    (p : Y → Polynomial K) (hl : ∀ i, Lifts fun y => (p y).coeff i)
    (deg : ∀ y, ok y → (p y).natDegree ≤ n) :
    ∀ᶠ g in sample (.of Unit) Y (grid (4 * d)), ∀ y, ok y →
      (∀ i, Price (-(0.01 * d)) ((p y).coeff i)) →
      ∀ j, Low (0.01 * d) ((p y).coeff j) →
      Low ((5 * (j : ℝ) + 0.2) * d) ((p y).eval (swell d r (g ()))) := by
  let value (y : Y) (x) := ∑ i ∈ Finset.range (n + 1), (p y).coeff i * swell d r x ^ i
  have eq (y) (h : ok y) (x) : value y x = (p y).eval (swell d r x) :=
    (eval_eq_sum_range' (Nat.lt_succ_of_le (deg y h)) _).symm
  let hit (j : Fin (n + 1)) (w : Unit × Y × grid (4 * d)) :=
    ok w.2.1 ∧
    (∀ i : Fin (n + 1), High (-(0.02 * d)) ((p w.2.1).coeff i)) ∧
    ¬Price (0.02 * d) ((p w.2.1).coeff j) ∧
    High ((5 * (j.val : ℝ) + 0.2) * d) (value w.2.1 w.2.2)

  have det (j) : DetectOn Set.univ (hit j) := by
    refine .and ((LiftsOn.id.snd.fst.post ha).detect) (.and (.forall_finite fun i =>
      .highK (LiftsOn.id.snd.fst.post (hl _)) _) (.and
        (.not_priceK (LiftsOn.id.snd.fst.post (hl _)) _) (.highK ?_ _)))
    exact .sum fun i _ => .mul (LiftsOn.id.snd.fst.post (hl i))
      ((LiftsOn.const _).add (((LiftsOn.const _).add
        (LiftsOn.id.snd.snd.post (pitch_lifts _))).mul (.const _)) |>.pow _)
  have step (j : Fin (n + 1)) : ∀ᶠ g in sample (.of Unit) Y (grid (4 * d)),
      ∀ a y, ¬ hit j (a, y, g a) := by
    apply sample_avoid _ (det j) j.val
    intro _ y v inj h
    obtain ⟨ok', high, low, _⟩ := h 0
    dsimp only at high low ok'
    apply low
    apply recover (s := 5 * d) (b := d / 5) (by positivity) (by positivity)
      (fun i => swell d r (v i)) _ _ _ _ j.val (by omega)
    · intro i
      unfold swell
      zprice [hd, hp, pitch_price (v i)]
    · intro i k hne
      rw [show swell d r (v i) - swell d r (v k) =
        (pitch (v i) - pitch (v k)) * mon (d / 2) by unfold swell; ring]
      zprice [hd, pitch_sep (inj.ne hne)]

    · intro k _
      by_cases hk : k < n + 1
      · exact (high ⟨k, hk⟩).price.mono (by linarith)
      · have := deg y ok'
        rw [coeff_eq_zero_of_natDegree_lt (by omega)]
        exact .zero
    · intro i
      rw [← eq y ok']
      exact (h i).2.2.2.price.mono (by push_cast; linarith)
  filter_upwards [eventually_all.mpr step] with g hg y ok' cheap j low
  by_cases hj : j < n + 1
  · intro hf
    apply hg ⟨j, hj⟩ () y
    refine ⟨ok', fun i => (cheap _).high (by linarith), fun k => low (k.high (by linarith)), ?_⟩
    rw [eq y ok']
    exact hf
  · have := deg y ok'
    exact absurd (coeff_eq_zero_of_natDegree_lt (by omega)) low.ne_zero

variable [Request] [Design] [Forecast]

theorem light (b : Book) (hb : 0 < b.f)
    (r : K) (hr : 0 < r) (hp : ExactPrice (b.d / 5) r)
    (C : Tablet) (hC : Price (-(3 * b.d)) (tabCard C))
    (active : C → Prop) (ha : Lifts active)
    {h : ℕ} (s : C → Storm h) (read : Storm.Readable s)
    (ok : ∀ c, active c → (s c).Valid) :
    ∃ τ : K, r ≤ τ ∧ τ ≤ 1.00001 * r ∧ ∀ c, active c → (s c).Lit b τ := by
  have hd : 0 < b.d := by eprice [hb]
  have gap : b.i 4 < b.d / 2 := by eprice [hb]
  let Y := C.prod (grid (b.d / 2))
  have card : Price (-(3.5 * b.d)) (tabCard Y) := by
    rw [tabCard_prod]
    exact (hC.mul (grid_card (s := b.d / 2) (by positivity)).price).mono (by linarith)
  let l := sample (.of Unit) Y (grid (4 * b.d))
  have : l.NeBot := sample_grid_neBot _ (by positivity) (by linarith) card
  have test {k} (t : C → Tempest k h) (lift : Tempest.Readable t)
      (good : ∀ c, active c → (t c).Valid) :
      ∀ᶠ g in l, ∀ c, active c → (t c).Lit b (swell b.d r (g ())) := by

    have step i := step_light hd hp (fun y : Y => active y.1) (LiftsOn.id.fst.post ha)
      (fun y => (t y.1).ref i (letter y.2))
      (fun j => ((LiftsOn.id.fst.pair
        (LiftsOn.id.snd.post (letter_lifts _))).post (lift.ref i j)))
      (fun y hy => (good _ hy).ref _ _)
    filter_upwards [eventually_all.mpr step] with g hg c hc i z hi hz
    obtain ⟨w, rfl⟩ := letter_of hi hz gap
    exact hg i (c, w) hc
  obtain ⟨g, a, e⟩ := ((test _ read.1 (fun c hc => (ok c hc).1)).and
    (test _ read.2 (fun c hc => (ok c hc).2))).exists
  have bound := swell_bounds hd hr hp (g ())
  exact ⟨_, bound.1, bound.2, fun c hc => ⟨a c hc, e c hc⟩⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Place.Fairground
