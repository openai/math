module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop.Workshop
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Residue
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.KitSpacing
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthLayoutBoard
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Scale.ThirdKitTangentAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Fifth.CircuitBuild
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.ThirdKitInstalledWire

-- internal

/-!
# Drawing a placement

Subpower test counts; therefore `lucky` (the choice succeeds).

An API for variation strategies in the two sets of slots.
We'll use this first for polygon motions in `Variation`, then
for the ruling variations in `Swivel`.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop

open scoped Accelerate FastAdditive
set_option autoImplicit false

open scoped Dominance Price

open Ep

/-! ## Test counts -/

section

abbrev Few {α : Type} (s : ℋ (Finset α)) : Prop := Fifth.Small s.card

variable {α β : Type} {s : ℋ (Finset α)} {m n : ℋ ℕ}

theorem small_add (h : Fifth.Small m) (h' : Fifth.Small n) : Fifth.Small (m + n) := by
  simp only [Fifth.Small, Nat.cast_add]
  exact Scale.Bd.add h h'

theorem small_mul (h : Fifth.Small m) (h' : Fifth.Small n) : Fifth.Small (m * n) := by
  simp only [Fifth.Small, Nat.cast_mul] at *
  simpa only [add_zero] using h.mul h'

theorem Few.image [DecidableEq β] (h : Few s) {f : ℋ (α → β)} : Few (s.image f) :=
  Fifth.Small.mono h (Ev.all Finset.card_image_le)

theorem Few.product (h : Few s) {t : ℋ (Finset β)} (h' : Few t) : Few (s ×ˢ t) := by
  simp only [Few, Finset.card_product]
  exact small_mul h h'

theorem Few.union [DecidableEq α] (h : Few s) {t : ℋ (Finset α)} (h' : Few t) :
    Few (s ∪ t) :=
  (small_add h h').mono (Ev.all (Finset.card_union_le ..))

theorem Few.insert [DecidableEq α] (h : Few s) (a : ℋ α) : Few (insert a s) :=
  (small_add h (Fifth.Small.const 1)).mono (Ev.all (Finset.card_insert_le ..))

theorem Few.biUnion [DecidableEq β] (h : Few s) {f : ℋ (α → Finset β)}
    (h' : ∀ i : ℋ α, Ev (i ∈ s) → Few (f i)) : Few (s.biUnion f) :=
  (Fifth.Small.sum (f := fun i => (f i).card) h h').mono (Ev.all Finset.card_biUnion_le)

theorem Few.const (s : Finset α) : Few s := Fifth.Small.const _

end

variable [Epoch]

theorem epoch_bound (v a b : ℝ) :
    ((epochs v a b).card : ℝ) ≤ 3 + |b - a| / Δ := by
  have h := Int.floor_le ((b - v) / Δ + 1)
  have h' := Int.le_ceil ((a - v) / Δ - 1)
  rw [epochs, Int.card_Icc]
  price [Δ_pos]

theorem epochs_few (v : ℋ ℝ) {a b : ℋ ℝ} (h : b - a ≲ₚ 1) : Few (epochs v a b) := by
  have h' : Ev (((epochs v a b).card : ℝ) ≤ 3 + |b - a| / Δ) :=
    Ev.all (epoch_bound ..)
  have h'' : Ev (0 ≤ ((epochs v a b).card : ℝ)) := Ev.all (Nat.cast_nonneg _)
  unfold Few Fifth.Small
  dominance [Δ_pos]

section

variable [Designed] [TxPrep]

theorem slots_few : Few slots := by
  classical
  apply Few.insert
  apply Few.biUnion (Fifth.Small.mono ports_small (Ev.all (Finset.card_filter_le ..)))
  intro p hp
  have hw := hp.mono fun hp => (Finset.mem_filter.mp hp).2
  apply Few.image
  simp only [Few, Finset.card_range]
  exact small_add (TxPrep.temp hw).count (Fifth.Small.const _)

theorem gallery_few {a b : ℋ ℝ} (h : b - a ≲ₚ 1) : Few (gallery a b) :=
  slots_few.biUnion fun _ _ => (epochs_few _ h).image

theorem exhibits_few : Few exhibits :=
  gallery_few (Gauge.Dom.const _)

omit [Designed] [TxPrep] in
theorem gateSlots_few : Few gateSlots :=
  epochs_few _ (Gauge.Dom.const _)

theorem knots_few : Few knots :=
  exhibits_few.image.union (Few.product gates_small gateSlots_few).image

theorem casts_few : Few casts := by
  classical
  exact ((exhibits_few.image.union
    (exhibits_few.product (Few.const _)).image).union
    (Few.product gates_small gateSlots_few).image).union
    (Few.product ports_small gateSlots_few).image

private theorem getTest {A T E : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [FiniteDimensional ℝ T] [NormedAddCommGroup E]
    {m : ℕ} {I : ℋ (Finset A)} (hm : Module.finrank ℝ T = m) (hI : Few I)
    (err : ℋ (A → A → Dice → T → E)) :
    ∀ᶠ d in K.seeds Key, Test m I err d := by
  have hk : Fifth.Small (Fintype.card Key) := by
    simp only [Key, Fintype.card_prod, Fintype.card_coe]
    exact small_mul slots_few (Fifth.Small.const _)
  exact K.tangent hk hm (hI.product hI) _

theorem lucky : Lucky roll := by
  have h : ∀ᶠ (d : ℋ Dice) in K.seeds Key, Lucky d := by
    have dz : Module.finrank ℝ (X 0) = 0 := Module.finrank_fin_fun ℝ
    have dx : Module.finrank ℝ (X 3) = 3 := Module.finrank_fin_fun ℝ
    have d1 : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
    have d2 : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
    filter_upwards [K.seeds_ball Key,
      getTest dz knots_few errTime, getTest dx knots_few errLink,
      getTest d1 casts_few (errSpot .inner), getTest d1 casts_few (errSpot .outer),
      getTest d2 casts_few errWalk, getTest d2 casts_few errSweep, getTest d1 casts_few errDeep]
      with d hb ht hl hi ho hw hs hd
    refine ⟨hb, ht, hl, ?_, hw, hs, hd⟩
    rintro (_ | _)
    · exact hi
    · exact ho
  exact roll_spec h.exists

end

/-! ## Index jargon for the variation games -/

abbrev Lit (l : ℋ Lens) := Ev l.Ok
abbrev Light (c : ℋ Cast) := Ev c.Ok
abbrev Ripe (k : ℋ Knot) := Ev k.Ok

omit [Epoch] in
theorem knot_cases (k : ℋ Knot) :
    (∃ (a : ℋ Addr) (j : ℋ ℤ), Ev (k = .gate a j)) ∨
    (∃ l : ℋ Lens, Ev (k = .bend l)) := by
  have h : Ev ((∃ a j, k = .gate a j) ∨ ∃ l, k = .bend l) := by
    evt []
    cases k
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr ⟨_, rfl⟩
  simpa only [Ev.or_iff, Ev.exists_iff] using h

/-- A non-pin lens. -/
def Free [Cur] (l : Lens) : Prop := 0 < l.index ∧ l.index + 1 < N l.track

/-- Not even neighboring indices on the same wire,
ignoring epochs. -/
def Apart (l m : Lens) : Prop :=
  l.track = m.track → l.index + 1 < m.index ∨ m.index + 1 < l.index

def Remote (l : Lens) : Knot → Prop
  | .gate _ _ => True
  | .bend m => Apart l m

/-! ## What the tests cover

Given `Display`, tests include valid indices with origin times
in our window (for fans, encode by tuning the angle to an endpoint).
-/

def Window (t : ℝ) : Prop := t ∈ Set.Icc (-(2 * Δ)) (2 * Δ)

theorem mem_epochs {a b t v : ℝ} {j : ℤ} (ht : t ∈ Set.Icc a b)
    (hv : |t - (v + mark j)| ≤ Δ) :
    j ∈ epochs v a b := by
  rw [epochs, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
  unfold mark at hv
  constructor
  · price only [Δ_pos, ht.1, (abs_le.mp hv).2]
  · price only [Δ_pos, ht.2, (abs_le.mp hv).1]

theorem gateSlot {j : ℤ} (h : Window (gateTime + mark j)) : j ∈ gateSlots :=
  mem_epochs h (by rw [sub_self, abs_zero]; exact Δ_pos.le)

section
variable [Cur]

theorem slot_mem {p : Port} {i : ℕ} (hp : board.IsWire p) (hi : i ≤ N p) :
    (p, i) ∈ slots := by
  classical
  apply Finset.mem_insert_of_mem
  exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Board.mem_ports.mpr (.inr hp.1), hp⟩,
    Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩⟩

/-- Restored wires have the expected bend count and sampling dates.
(The verification is later.) -/
structure Display : Prop where
  count (p) : board.IsWire p → (wire p).n = N p
  time {l : Lens} : l.Ok → |l.t - ((template l.track).t l.index + mark l.epoch)| ≤ Δ

namespace Display
variable (h : Display)
include h

theorem gallery_mem {a b : ℝ} {l : Lens} (hl : l.Ok) (ht : l.t ∈ Set.Icc a b) :
    l ∈ gallery a b := by
  have hi := (h.count _ hl.1) ▸ hl.2
  exact Finset.mem_biUnion.mpr ⟨_, slot_mem hl.1 hi.le, Finset.mem_image.mpr
    ⟨l.epoch, mem_epochs ht (h.time hl), rfl⟩⟩

theorem knot_mem {k : Knot} (hk : k.Ok) (ht : Window k.t) : k ∈ knots := by
  apply Finset.mem_union.mpr
  cases k with
  | gate a j =>
    exact .inr (Finset.mem_image.mpr ⟨(a, j), Finset.mem_product.mpr ⟨hk, gateSlot ht⟩, rfl⟩)
  | bend l =>
    exact .inl (Finset.mem_image.mpr ⟨l, h.gallery_mem hk ht, rfl⟩)

theorem cast_mem {c : Cast} (hc : c.Ok) (ht : Window c.u)
    {b : ℝ} (hb : b = 0 ∨ b = 1) : tune c b ∈ casts := by
  classical
  simp only [casts, Finset.mem_union]
  cases c with
  | stem p j =>
    right
    exact Finset.mem_image.mpr ⟨(p, j),
      Finset.mem_product.mpr ⟨Board.mem_ports.mpr hc, gateSlot ht⟩, rfl⟩
  | probe a j =>
    left; right
    exact Finset.mem_image.mpr ⟨(a, j), Finset.mem_product.mpr ⟨hc.1, gateSlot ht⟩, rfl⟩
  | fan l θ =>
    left; left; right
    exact Finset.mem_image.mpr ⟨(l, b), Finset.mem_product.mpr
      ⟨h.gallery_mem hc.1 ht, by simpa using hb⟩, rfl⟩
  | rule l =>
    left; left; left
    exact Finset.mem_image.mpr ⟨l, h.gallery_mem hc ht, rfl⟩

end Display
end

/-! ## At the chosen placement -/

section
variable [Cur]

theorem roll_poly : jig roll = poly := /-impl-/
  by rfl

theorem roll_seed : swivel roll = seed := /-impl-/
  by rfl

theorem roll_model : model roll = wire := /-impl-/
  by rfl

theorem roll_atLens (l : Lens) : atLens roll l = l.leg := by
  rw [atLens, roll_model]; rfl

theorem roll_loc (k : Knot) : loc roll k = k.pt := by
  cases k
  · rfl
  · rw [loc, roll_atLens]; rfl

theorem roll_date (k : Knot) : date roll k = k.t := by
  rw [date, roll_loc]; rfl

theorem roll_launch (c : Cast) : launch roll c = c.z := by
  cases c
  · rfl
  · rfl
  · rw [launch, roll_atLens]; rfl
  · rw [launch, roll_loc, roll_atLens]; rfl

theorem roll_picture (c : Cast) (t : ℝ) : picture .inner roll c t = c.pt t := by
  rw [picture, roll_date, roll_launch]; rfl

end

/-! ## Spacetime wobble and pole swivel -/

abbrev Fair (d : ℋ Dice) : Prop := Ev (‖d‖ ≤ 1)

variable {d : ℋ Dice}

theorem cluster_tiny : cluster ≺ₒ 1 := by simpa only [sub_zero] using cv_tiny cluster_cv

theorem readout_tiny {q : ℕ} [NeZero q] (c : Fin q → Channel)
    (h : Fair d) (s : ℋ Slot) : readout c d s ≺ₒ cluster := by
  have bd : d ≲ₒ 1 := Gauge.Dom.of_le (h.mono fun h => h.trans (le_abs_self _))
  refine Strict.pi fun i => ?_
  unfold readout
  dominance only [proj_dom bd (addr s, c i), cluster_tiny, Ev.all cluster_pos]

theorem wobble_tiny (h : Fair d) (p : ℋ Port) (i : ℋ ℕ) :
    wobble d p i ≺ₒ cluster :=
  readout_tiny _ h _

theorem swivel_cv (h : Fair d) (p : ℋ Port) (i : ℋ ℕ) :
    Cv (swivel d p i) 0 :=
  (cluster_tiny.smaller (readout_tiny _ h _).bound).cv

/-! ## Variation strategies

At any witness in a tangent test (subpower nuisance, power-small error),
we can get a second witness, moving slots and nuisance parameters
to first order as prescribed for some unit vector `v`. We package this
in `Ticket.run`:

* `Can n P` requests a way to play the slots to guarantee
  `P` relating the second seed, the step, and `v`; `n` is one plus
  the nuisance dimension.
* The way we play is to designate `Play`s (vectors depending
  linearly on `v`) at a bounded number of slot positions.
* We can also play the nuisance, independently. The test needn't
  be specified when developing strategies (`Can`).
-/

variable {n m : ℕ}

/-- A linear response as a function of `v`; bound means subpower coefficients. -/
structure Play {E : ℋ Type}
    [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
    (f : ℋ (X n → E)) : Prop where
  linear : Ev (IsLinearMap ℝ f)
  bound (v : ℋ (X n)) : v ≲ₚ 1 → f v ≲ₚ 1

section
omit [Epoch]

variable {E : ℋ Type} [∀ [Cur], NormedAddCommGroup E] [∀ [Cur], NormedSpace ℝ E]
  {f : ℋ (X n → E)}

theorem Play.zero : Play (fun _ : X n => (0 : E)) where
  linear := Ev.all ⟨fun _ _ => (add_zero _).symm, fun _ _ => (smul_zero _).symm⟩
  bound _ _ := Gauge.Dom.zero

theorem Play.congr {g : ℋ (X n → E)} (hf : Play f) (h : Ev (f = g)) : Play g where
  linear := by
    evt [hf.linear, h] with l h
    rwa [← h]
  bound v hv := (hf.bound v hv).congr (h.mono fun h => congrFun h v)

theorem play_if {g : ℋ (X n → E)} {p : ℋ Prop} [∀ [Cur], Decidable p]
    (h : Ev p → Play f) (k : Ev (¬p) → Play g) :
    Play (fun x => if p then f x else g x) := by
  by_cases e : Ev p
  · exact (h e).congr (e.mono fun e => funext fun _ => (ite_eq_left e).symm)
  · have e := Ev.not_iff.mpr e
    exact (k e).congr (e.mono fun e => funext fun _ => (ite_eq_right e).symm)

theorem play_self : Play (fun v : X n => v) where
  linear := Ev.all ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  bound _ hv := hv

theorem play_tail : Play (X.tail (d := n)) where
  linear := Ev.all ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  bound _ hv := tail_dom hv

theorem Play.spatial {f : ℋ (X n → X m)} (hf : Play f) :
    Play (fun v => X.cons 0 (f v)) where
  linear := by
    evt [hf.linear] with hf
    constructor
    · intro u v; rw [hf.map_add, ← X.cons_add, add_zero]
    · intro c u; rw [hf.map_smul, ← X.cons_smul]; simp
  bound _ hv := cons_dom Gauge.Dom.zero (hf.bound _ hv)

theorem play_axis (i : Fin n) {x : ℋ E} (h : x ≲ₚ 1) :
    Play (fun v : X n => v i • x) where
  linear := Ev.all ⟨fun _ _ => add_smul .., fun _ _ => mul_smul ..⟩
  bound _ hv := by dominance only [proj_dom hv i, h]

def basis (j : Fin n) : X n := Pi.single j 1

theorem play_sum {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] (f : X n → T)
    (hf : IsLinearMap ℝ f) (v : X n) : ∑ j, v j • f (basis j) = f v := by
  let g := IsLinearMap.mk' f hf
  change ∑ j, v j • g (basis j) = g v
  simp only [← map_smul, ← map_sum, basis, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single]

theorem Play.columns [NeZero n] (h : Play f) :
    K.Bd 0 (fun j => f (basis j)) := by
  have : (fun j => f (basis j)) ≲ₚ 1 := by
    apply pi_dom
    intro j
    refine h.bound _ (Gauge.Dom.of_le ?_)
    evt []
    exact (Pi.norm_single _).le
  dominance

theorem Play.move (h : Play f)
    {s : Step} {v : ℋ (X n)} (hv : v ≲ₚ 1)
    {x y : ℋ E}
    (e : ¬ K.Lo 0 (s.h⁻¹ • (y - x) - ∑ j, v j • f (basis j))) :
    Move s x y (f v) := by
  apply Move.of_div (h.bound _ hv)
  have : s.h⁻¹ • (y - x) - ∑ j, v j • f (basis j) ≺ₚ 1 := by dominance only [e]
  refine this.congr ?_
  evt [h.linear] with hf
  rw [play_sum f hf v]

end

/-- A second seed, step and unit vector. -/
structure Toss (n : ℕ) where
  d : ℋ Dice
  s : Step
  v : ℋ (X n)
  fair : Fair d
  unit : Ev (‖v‖ = 1)

theorem Toss.bound (t : Toss n) : t.v ≲ₚ 1 :=
  Gauge.Dom.of_le (t.unit.mono fun h => h.le.trans (le_abs_self _))

theorem Toss.absurd (t : Toss n) : ¬ t.v ≺ₚ 1 := by dominance [t.unit]

theorem toss_zero (t : Toss (n + 1))
    (a : t.v 0 ≺ₚ 1) (b : X.tail t.v ≺ₚ 1) : False :=
  t.absurd (by simpa using a.cons b)

/-- A suitable play ensures `P`, given the first-order seed response
and exact freezing on idle keys. For tests with nuisance dimension one
less than `n`. -/
def Can (n : ℕ) (P : Toss n → Prop) : Prop :=
  ∃ f : ℋ (X n → Dice), Play f ∧
    Scale.SeedSparse (fun j => f (basis j)) ∧
    ∀ t : Toss n, Move t.s roll t.d (f t.v) →
      Ev (∀ k, (∀ v, f v k = 0) → t.d k = roll k) → P t

theorem Can.mono {P Q : Toss n → Prop} (hp : Can n P) (h : ∀ t, P t → Q t) : Can n Q := by
  obtain ⟨f, hf, hs, hm⟩ := hp
  exact ⟨f, hf, hs, fun t m e => h t (hm t m e)⟩

section
variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {A E : Type} [NormedAddCommGroup E]

/-- Run the experiment at a witness of a tangent test. Gives a
step (`t.s`), a unit vector (`t.v`), a second seed and nuisance
(`t.d`, `w`). Both test errors are power-small even relative to
the step. We get `P` and our prescribed nuisance motion. -/
structure Ticket (m : ℕ) (err : ℋ (Dice → T → E)) : Prop where
  run {P} : Can (m + 1) P → ∀ {u : ℋ T}, u ≲ₚ 1 → err roll u ≺ₚ 1 →
    ∀ {f : ℋ (X (m + 1) → T)}, Play f →
    ∃ (t : Toss (m + 1)) (w : ℋ T), P t ∧ Move t.s u w (f t.v) ∧
      err roll u ≺ₚ t.s.h ∧ err t.d w ≺ₚ t.s.h

theorem Test.ticket {I : ℋ (Finset A)} {err : ℋ (A → A → Dice → T → E)}
    (test : Test m I err roll) {i j : ℋ A} (hi : Ev (i ∈ I)) (hj : Ev (j ∈ I)) :
    Ticket m (err i j) := by
  constructor
  intro P hp u hu e f hf
  obtain ⟨g, hg, hs, ht⟩ := hp
  have ij : Ev ((i, j) ∈ I ×ˢ I) := by evt [hi, hj]; exact Finset.mk_mem_product hi hj
  obtain ⟨h, v, d, w, H⟩ := test ij (show K.Bd 0 u by dominance only [hu])
    (by dominance! only [e]) _ _ hg.columns hf.columns hs
  let s : Step := ⟨h, by dominance only [H.small], H.pos⟩
  let t : Toss (m + 1) := ⟨d, s, v, H.ball, H.unit⟩
  have tiny {z : ℋ E} (hz : ¬ K.Lo 0 (‖z‖ / h)) : z ≺ₚ h := by dominance only [hz, H.pos]
  exact ⟨t, w, ht t (hg.move t.bound H.seed) (H.freeze.mono fun a k e => a k (fun _ => e _)),
    hf.move t.bound H.param, tiny H.error, tiny H.error'⟩

end

/-! ## Playing slots -/

section
omit [Epoch]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Score (n : ℕ) (E : Type) := Slot → X n → E

/-- A sparse score of plays (one play at each slot). -/
structure Sparse (f : ℋ (Score n E)) : Prop where
  point (i : ℋ Slot) : Play (f i)
  support : ∃ N : ℕ, Ev (∃ S : Finset Slot, S.card ≤ N ∧ ∀ i ∉ S, ∀ v, f i v = 0)

theorem Sparse.zero : Sparse (fun _ (_ : X n) => (0 : E)) where
  point _ := Play.zero
  support := ⟨0, Ev.all ⟨∅, by simp, fun _ _ _ => rfl⟩⟩

theorem Sparse.write {f : ℋ (Score n E)} (h : Sparse f) (j : ℋ Slot)
    {g : ℋ (X n → E)} (hg : Play g) :
    Sparse (fun i v => if i = j then g v else f i v) where
  point i := play_if (fun _ => hg) (fun _ => h.point i)
  support := by
    obtain ⟨N, hN⟩ := h.support
    refine ⟨N + 1, ?_⟩
    evt [hN]
    obtain ⟨S, hc, hS⟩ := hN
    refine ⟨insert j S, (Finset.card_insert_le ..).trans (Nat.add_le_add_right hc _),
      fun i hi v => ?_⟩
    rw [Finset.mem_insert, not_or] at hi
    rw [ite_eq_right hi.1]
    exact hS i hi.2 v

end

section

variable {q : ℕ} (ch : Channel → ℝ × Fin q) {w : ℋ (Score n (X q))}

/-- Encode a score, routing it to chosen channels and compensating
the readout scale. `ch` specifies a multiplier (we'll use 1 for
forwarding, 0 for muting) and a coordinate on each channel. -/
def code [Cur] (w : Score n (X q)) (v : X n) : Dice := fun k =>
  ((ch k.2).1 * (cluster ^ 2)⁻¹) * w k.1 v (ch k.2).2

theorem code_play (hw : Sparse w) : Play (code ch w) where
  linear := by
    have lw : Ev (∀ s, IsLinearMap ℝ (w s)) := Ev.forall_iff.mpr fun s => (hw.point s).linear
    evt [lw]
    constructor <;> intros <;> funext k
    · simp only [code, Pi.add_apply, (lw k.1).map_add, mul_add]
    · simp only [code, Pi.smul_apply, (lw k.1).map_smul]
      exact mul_left_comm _ _ _
  bound v hv := by
    have : ∀ [Cur], Nonempty Key := fun [_] => ⟨addr default, default⟩
    refine pi_dom fun k => ?_
    have b := proj_dom (Gauge.Dom.const (G := K.g) (fun i => (ch i).1)) k.2
    unfold code
    dominance only [b, cluster_mag, proj_dom ((hw.point k.1).bound v hv) (ch k.2).2]

theorem code_sparse (hw : Sparse w) : Scale.SeedSparse (fun j => code ch w (basis j)) := by
  obtain ⟨N, hN⟩ := hw.support
  refine ⟨N * Fintype.card Channel, ?_⟩
  evt [hN]
  obtain ⟨S, c, h⟩ := hN
  refine ⟨S.image addr ×ˢ Finset.univ, ?_, fun k hk j => ?_⟩
  · rw [Finset.card_product, Finset.card_univ]
    exact Nat.mul_le_mul_right _ (Finset.card_image_le.trans c)
  · have hx : ↑k.1 ∉ S := fun hx => hk (Finset.mk_mem_product
      (Finset.mem_image.mpr ⟨_, hx, dite_eq_left k.1.2⟩) (Finset.mem_univ _))
    unfold code
    rw [h _ hx, Pi.zero_apply, mul_zero]

omit [Epoch] in
theorem rescale {x y u v c : ℋ ℝ} {s : Step}
    (hc : c ≲ₚ 1) (h : Move s x y u) (e : Ev (c * u = v)) :
    Move s (c * x) (c * y) v := by
  refine ⟨by dominance only [hc, h.bd, e], ?_⟩
  have : c * (y - x - s.h • u) ≺ₚ s.h := by dominance only [hc, h.rem]
  refine this.congr ?_
  evt [e]
  rw [← e, mul_sub, mul_sub, smul_eq_mul, smul_eq_mul, mul_left_comm c s.h]

theorem code_read [NeZero q] {t : Toss n} (ht : Move t.s roll t.d (code ch w t.v))
    (c : Fin q → Channel) (hc : ∀ i, ch (c i) = (1, i))
    {s : ℋ Slot} (hs : Ev (s ∈ slots)) :
    Move t.s (readout c roll s) (readout c t.d s) (w s t.v) := by
  have b : cluster ^ 2 ≲ₚ 1 := by dominance only [cluster_mag]
  refine Move.pi fun i => rescale b (ht.proj (addr s, c i)) ?_
  evt [hs]
  simp only [code, hc, addr, dite_eq_left hs, one_mul]
  exact mul_inv_cancel_left₀ (pow_ne_zero 2 cluster_pos.ne') _

end

/-- Can play the spacetime offsets. -/
theorem play_wobble {w : ℋ (Score n (X 4))} (hw : Sparse w) :
    Can n (fun t =>
      ∀ (p : ℋ Port) (i : ℋ ℕ), Ev ((p, i) ∈ slots) →
        Move t.s (wobble roll p i) (wobble t.d p i) (w (p, i) t.v)) :=
  ⟨_, code_play (Sum.elim (fun i => (1, i)) (fun _ => (0, 0))) hw, code_sparse _ hw,
    fun _ ht _ _ _ => code_read _ ht .inl (fun _ => rfl)⟩

/-- Can play the swivel knobs keeping the polygon fixed exactly. -/
theorem play_swivel {w : ℋ (Score n (X 2))} (hw : Sparse w) :
    Can n (fun t =>
      Ev (jig t.d = jig roll) ∧
      ∀ (p : ℋ Port) (i : ℋ ℕ), Ev ((p, i) ∈ slots) →
        Move t.s (swivel roll p i) (swivel t.d p i) (w (p, i) t.v)) := by
  refine ⟨_, code_play (Sum.elim (fun _ => (0, 0)) (fun i => (1, i))) hw, code_sparse _ hw,
    fun t ht hz => ⟨?_, fun _ _ => code_read _ ht .inr (fun _ => rfl)⟩⟩
  evt [hz]
  have e : wobble t.d = wobble roll := by
    funext _ _ _
    exact congrArg (cluster ^ 2 * ·) (hz _ (fun _ => by simp [code]))
  unfold jig
  rw [e]

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Kit.Shop
