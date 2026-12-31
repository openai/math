module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolvePaceField
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Based
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FastGear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoLorentzTopology
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Frost
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.TensRing.GeoTensorTactic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoTensorBaseCalc

/-!
# Common coefficient calculus of cap and gas

[V] C1. Composition for bounded fields and application to the first
jets of a metric. `Tide` (cap projection) and `Voyage` (gas) build on
these coefficients independently.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide

set_option autoImplicit false
set_option synthInstance.maxSize 512
open scoped Accelerate FastAdditive

open scoped Est TensRing

open Filter Topology MeasureTheory
open scoped FastGear
open Gear hiding norm C

/-! ## Cash uniform estimates

To show some uniform constant works it suffices to show any large
hyperreal constant works. Used e.g. in `BankAPI`.
-/

theorem budget {α : Type*} (P : α → ℝ → Prop)
    (h : ∀ (x : ℋ α) (B : ℋ ℝ), Huge B → Ev (P x B)) :
    ∃ B : ℝ, ∀ x, P x B := by
  exact Ev.const_iff.mp (Ev.exists_iff.mpr ⟨_, Ev.forall_iff.mpr (fun x => h x _ huge_index)⟩)

/-! ## Pace helpers

Recall `Gear.Pace T b k s f r` means `f` (regular through
order `s`) has order-`s` norm O(`r`) if `b` true, little-o if false;
total norm if `T` true, uniform-local if false.
-/

section Pace

variable {F : Type} [Gear F] [AddCommGroup F] [Module ℝ F] [Lawful F]
    {s t : ℝ} {k : ℋ ℕ} {f g : ℋ F} {r : ℋ ℝ} {T b : Bool}

abbrev HasE (k : ℋ ℕ) (s : ℝ) (f : ℋ F) := Ev (Has k s f)

theorem low (h : HasE k s f) (l : t ≤ s) : HasE k t f :=
  h.mono fun u => u.lower l

theorem flip (h : Pace T b k s (f-g) r) : Pace T b k s (g-f) r :=
  h.neg.congr (Ev.all (by intros; exact neg_sub _ _))

theorem faster (h : Huge r) (hf : Pace T b k s f 1) :
    Pace T false k s f r :=
  hf.small fun _ hC => (h _).mono fun t => (div_le_iff₀' hC).mp t

theorem total {k : ℕ} (h : Pace false b k s f r) :
    Pace true b k s f r :=
  h.globalize.relax (C := √k + 1) (by positivity) <|
    h.nn.mono fun hr => mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr

theorem const_O {k : ℕ} {f : F} (h : Has k s f) : O k s f 1 :=
  ⟨_, lt_add_of_nonneg_of_lt (Gear.norm_nonneg k s f) zero_lt_one, Ev.all <| by
    intro; rw [mul_one]; exact h.bd.mono (le_add_of_nonneg_right zero_le_one)⟩

omit [AddCommGroup F] [Module ℝ F] [Lawful F] in
theorem lot {k : ℕ} {f : F} (h : Pace T b k s f r) : Has k s f := Ev.const_iff.mp h.has

end Pace

/-! ## Composition for bounded fields

Profiles smooth on an open neighborhood of a uniform range. Lipschitz,
linearization and secant estimates hold at all lower orders, also for
uniform-local and negative norms.

* `Arrayed` fields range in a good compact and are uloc bounded at
  a multiplier order. Same after applying profile (`bounded`).
* `Band`: eligibility to multiply lower-order estimands.
* `lipschitz`: postcomposition preserves pace of difference at any
  eligible lower order.
* `remainder`: further gain smallness at multiplier order by
  subtracting the linearization.

Use `DSS.divided_difference`. No convexity needed. -/

section Profile

variable {d : ℕ} {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {s t : ℝ} {k : ℋ ℕ} {f f' f₀ : ℋ (X d → E)} {g : ℋ (X d → F)}
    {r r' : ℋ ℝ} {T b : Bool}

structure Band (d : ℕ) (t s : ℝ) : Prop where
  high : (d : ℝ)/2 < t
  neg : -t ≤ s
  pos : s ≤ t

theorem band (ht : (d : ℝ)/2 < t) : Band d t t :=
  ⟨ht, by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)], le_rfl⟩

theorem bilin (A : E →L[ℝ] F →L[ℝ] G) (bs : Band d t s)
    (hf : Pace T b k s f r) (hg : UO k t g r') :
    Pace T b k s (fun x => A (f x) (g x)) (r*r') :=
  hf.bilin hg A le_rfl bs.pos (neg_le_iff_add_nonneg.mp bs.neg)
    (by rw [add_sub_cancel_left]; exact bs.high)

theorem times (A : E →L[ℝ] F →L[ℝ] G) (bs : Band d t s)
    (hf : Pace T b k s f r) (hg : Bounded k t g) :
    Pace T b k s (fun x => A (f x) (g x)) r :=
  (bilin A bs hf hg).rcongr (Ev.all (by intro; exact mul_one _))

theorem tiny (A : E →L[ℝ] F →L[ℝ] G) (bs : Band d t s)
    (hf : Pace T b k s f r) (hg : Uo k t g 1) :
    Pace T false k s (fun x => A (f x) (g x)) r := by
  obtain ⟨q, hq, -, hq'⟩ := hg.factor
  exact ((bilin A bs hf (pace_big hq')).rcongr
    (Ev.all (by intro; rw [mul_one, mul_comm]))).tiny_mul hq hf.nn

/-- Values stay in a compact subset off the origin. -/
def Deck (f : ℋ (X d → E)) (D : Set E) :=
  ∃ K : Set E, IsCompact K ∧ K ⊆ D ∧ Ev (∀ x, x ≠ 0 → f x ∈ K)

structure Arrayed (k : ℋ ℕ) (t : ℝ) (f : ℋ (X d → E)) (D : Set E) : Prop where
  high : (d : ℝ)/2 < t
  bd : Bounded k t f
  deck : Deck f D

variable {D : Set E} {D' : Set F}

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedSpace ℝ F] [FiniteDimensional ℝ F] in
theorem Deck.pair (hf : Deck f D) (hg : Deck g D') :
    Deck (fun x => (f x, g x)) (D ×ˢ D') := by
  obtain ⟨K, c, l, a⟩ := hf
  obtain ⟨K', c', l', a'⟩ := hg
  exact ⟨_, c.prod c', Set.prod_mono l l', (a.and a').mono fun w x h => ⟨w.1 x h, w.2 x h⟩⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem deck_union (hf : Deck f D) (hf' : Deck f' D) (hf₀ : Deck f₀ D) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ D ∧ Ev (∀ x, x ≠ 0 → f x ∈ K ∧ f' x ∈ K ∧ f₀ x ∈ K) := by
  obtain ⟨K, c, l, a⟩ := hf
  obtain ⟨K', c', l', a'⟩ := hf'
  obtain ⟨K₀, c₀, l₀, a₀⟩ := hf₀
  exact ⟨_, c.union (c'.union c₀), Set.union_subset l (Set.union_subset l' l₀),
    (a.and (a'.and a₀)).mono fun w x h => ⟨.inl (w.1 x h),
      .inr (.inl (w.2.1 x h)), .inr (.inr (w.2.2 x h))⟩⟩

theorem deck (ht : (d : ℝ)/2 < t) (hf : Bounded k t f) : Deck f Set.univ := by
  obtain ⟨C, -, h⟩ := hf
  obtain ⟨L, -, p⟩ := DSS.ub_eval d E t ht
  exact ⟨_, isCompact_closedBall 0 (L*(C*1)), Set.subset_univ _,
    h.mono fun w _ hx => mem_closedBall_zero_iff.mpr (p w.uniform hx)⟩

theorem Arrayed.pair (hf : Arrayed k t f D) (hg : Arrayed k t g D') :
    Arrayed k t (fun x => (f x, g x)) (D ×ˢ D') :=
  ⟨hf.high, hf.bd.pair hg.bd, hf.deck.pair hg.deck⟩

open Classical in
def post (P : E → F) (f : X d → E) (x : X d) : F := if x = 0 then 0 else P (f x)

def dpost (P : E → F) (f h : X d → E) (x : X d) : F :=
  post (fderiv ℝ P) f x (h x)

variable {P : E → F} {m : ℕ}

section

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem post_zero (P : E → F) (f : X d → E) : post P f 0 = 0 := ite_eq_left rfl

theorem post_eq {f : X d → E} {x : X d} (hx : x ≠ 0) :
    post P f x = P (f x) := ite_eq_right hx

end

theorem Deck.post_growth (h : Deck f D) (hf : UO k t f r)
    (hr : Ev (1 ≤ r)) (ht : 0 < t) (hm : t + 1 < m) (hp : COn m P D) :
    UO k t (post P f) r := by
  obtain ⟨_, a, i, e⟩ := h
  exact hf.compose_growth hr ht hm a (fun x hx => hp x (i hx)) e
    (Ev.all (post_zero ..)) (Ev.all fun _ hx => post_eq hx)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Deck.range (h : Deck f D) : Ev (∀ x, x ≠ 0 → f x ∈ D) := by
  obtain ⟨_, _, i, e⟩ := h
  exact e.mono fun h x hx => i (h x hx)

namespace Arrayed

theorem apply_cost (bs : Band d t s) (h : Pace T b k s f r)
    {q : ℋ (X d → E →L[ℝ] F)} (hq : UO k t q r') :
    Pace T b k s (fun x => q x (f x)) (r*r') := by
  have := bilin (ContinuousLinearMap.apply ℝ F) bs h hq
  exact this

theorem apply_bound (bs : Band d t s) (h : Pace T b k s f r)
    {q : ℋ (X d → E →L[ℝ] F)} (hq : Bounded k t q) :
    Pace T b k s (fun x => q x (f x)) r :=
  (apply_cost bs h hq).rcongr (Ev.all (by intro; exact mul_one _))

theorem post_finite (hf : Arrayed k t f D) (hm : t+1 < m) (hp : COn m P D) :
    Bounded k t (post P f) :=
  hf.deck.post_growth hf.bd (Ev.all le_rfl) (lt_of_le_of_lt (by positivity) hf.high) hm hp

theorem bounded (hf : Arrayed k t f D) (hp : COn ⊤ P D) :
    Bounded k t (post P f) :=
  let ⟨_, hm⟩ := exists_nat_gt (t+1)
  hf.post_finite hm (hp.lower le_top)

theorem slope (bs : Band d t s) (hp : COn ⊤ P D)
    (hf : Arrayed k t f D) {h : ℋ (X d → E)}
    (hh : Pace T b k s h r) :
    Pace T b k s (dpost P f h) r := by
  have hq := hf.bounded (P := fderiv ℝ P)
    (fun x hx => (hp x hx).fderiv_right (by simp))
  exact apply_bound bs hh hq

/-- A divided difference valid also on a designated diagonal. -/
theorem divided (hp : COn (m+1) P D)
    (hf : Deck f D) (hf' : Deck f' D) (hf₀ : Deck f₀ D) :
    ∃ Q : E × E → E →L[ℝ] F, COn m Q (D ×ˢ D) ∧
    Ev (post (fderiv ℝ P) f₀ = post Q (fun x => (f₀ x, f₀ x)) ∧
      post P f - post P f' =
        fun x => post Q (fun x => (f x, f' x)) x (f x-f' x)) := by
  obtain ⟨K, c, l, a⟩ := deck_union hf hf' hf₀
  obtain ⟨Q, hq, hd, hs⟩ := DSS.divided_difference m c (fun x hx => hp x (l hx))
  refine ⟨Q, fun _ _ => hq.contDiffAt, a.mono fun h => ⟨?_, ?_⟩⟩
  · funext x
    by_cases hx : x = 0
    · simp [hx, post_zero]
    · simpa only [post_eq hx] using (hd _ (h x hx).2.2).symm
  · funext x
    by_cases hx : x = 0
    · simp [hx, post_zero]
    · simpa only [Pi.sub_apply, post_eq hx] using hs _ (h x hx).1 _ (h x hx).2.1

theorem lipschitz_finite (bs : Band d t s) (hm : t+1 < m) (hp : COn (m+1) P D)
    (hf : Arrayed k t f D) (hf' : Arrayed k t f' D)
    (h : Pace T b k s (f-f') r) :
    Pace T b k s (post P f-post P f') r := by
  obtain ⟨Q, hq, e⟩ := divided hp hf.deck hf'.deck hf.deck
  exact (apply_bound bs h
    ((hf.pair hf').post_finite hm hq)).congr (e.mono fun w => w.2.symm)

theorem lipschitz (bs : Band d t s) (hp : COn ⊤ P D)
    (hf : Arrayed k t f D) (hf' : Arrayed k t f' D)
    (h : Pace T b k s (f-f') r) :
    Pace T b k s (post P f-post P f') r :=
  let ⟨_, hm⟩ := exists_nat_gt (t+1)
  lipschitz_finite bs hm (hp.lower le_top) hf hf' h

theorem remainder (bs : Band d t s) (hp : COn ⊤ P D)
    (hf : Arrayed k t f D) (hf' : Arrayed k t f' D) (hf₀ : Arrayed k t f₀ D)
    (hu : UO k t (f-f₀) r') (hv : UO k t (f'-f₀) r')
    (h : Pace T b k s (f-f') r) :
    Pace T b k s (post P f-post P f'-dpost P f₀ (f-f')) (r*r') := by
  obtain ⟨m, hm⟩ := exists_nat_gt (t+1)
  obtain ⟨Q, hq, e⟩ := divided (m := m+1) (hp.lower le_top) hf.deck hf'.deck hf₀.deck
  have diff := lipschitz_finite (band hf.high) hm (by simpa using hq : COn (m+1) Q (D ×ˢ D))
    (hf.pair hf') (hf₀.pair hf₀)
    (show UO _ _ _ r' from hu.pair hv)
  refine (apply_cost bs h diff).congr ?_
  evt [e]
  rw [e.2]
  funext x
  unfold dpost
  rw [e.1]
  rfl

theorem secant (bs : Band d t s) (hp : COn ⊤ P D)
    (hf : Arrayed k t f D) (hf' : Arrayed k t f' D) (hf₀ : Arrayed k t f₀ D)
    (hu : Uo k t (f-f₀) 1) (hv : Uo k t (f'-f₀) 1)
    (h : Pace T b k s (f-f') r) :
    Pace T false k s (post P f-post P f'-dpost P f₀ (f-f')) r := by
  obtain ⟨q, hq, -, l⟩ := (hu.prod hv).factor
  have w := pace_big l
  exact ((remainder bs hp hf hf' hf₀ w.fst w.snd h).rcongr
    (Ev.all (by intro; rw [mul_one, mul_comm]))).tiny_mul hq h.nn

end Arrayed

/-- Tame little-oh estimate at fixed period for rates above ordinary bounds.
Only pointwise compactness needed in addition to the high estimate. -/
theorem tame_post {k : ℕ} (hr : Huge r) (hs : 0 < s)
    (hd : Deck f D) (hp : COn ⊤ P D)
    (hf : o k s f r) : o k s (post P f) r := by
  obtain ⟨K, c, l, a⟩ := hd
  obtain ⟨m, hm⟩ := exists_nat_gt (s+1)
  obtain ⟨L, hL, w⟩ := DSS.bd_post d s hs m hm c (fun x hx => (hp x (l hx)).lower le_top)
  refine hf.transfer (C := 2*L) (by positivity) ?_
  intro M hM h
  evt [a, h, hr (√k / M)] with a h bnd
  refine Level.of_dyadic (post_zero ..) ?_
  exact ((w h.dyadic a).1.congr (fun _ hx => (post_eq hx).symm)).mono (by
    calc
      _ ≤ L * (M*r + M*r) := by gcongr; exact (div_le_iff₀' hM).mp bnd
      _ = _ := by ring)

theorem tame_pair {k : ℕ} (hr : Huge r) (hs : 0 < s)
    (A : E →L[ℝ] F →L[ℝ] G)
    (hd : Deck f D) (he : Deck g D') (hf : o k s f r) (hg : o k s g r) :
    o k s (fun x => A (f x) (g x)) r := by
  refine (tame_post hr hs (hd.pair he) (P := fun y => A y.1 y.2) ?_ (hf.pair hg)).congr ?_
  · intro y _
    unfold CAt
    fun_prop
  · evt [hf.has] with h
    funext x
    by_cases h0 : x = 0
    · simp [post_zero, h0, Level.atZero (T := true) h.bd]
    · exact post_eq h0

end Profile

section Jet
open scoped PD

variable {d : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℋ ℕ} {s : ℝ}

theorem has_COn {k : ℕ} {f : X d → E} (hf : Has k s f) {n : ℕ}
    (hs : (d : ℝ)/2+n < s) : COn n f {0}ᶜ :=
  hf.2.cOn hs

theorem reg {k : ℕ} {f : X 4 → E} (hf : Has k s f) (hs : 4 ≤ s) : COn 1 f {0}ᶜ :=
  has_COn hf (n := 1) (by push_cast; linarith only [hs])

def jet (f : X d → E) (x : X d) : E × (Fin d → E) :=
  (f x, fun i => DSS.rpd i f x)

theorem pace_jet {f : ℋ (X d → E)} {r : ℋ ℝ} {T b : Bool}
    (hc : Ev (COn 1 f {0}ᶜ)) (hf : Pace T b k (s+1) f r) :
    Pace T b k s (jet f) r :=
  (hf.lower (le_add_of_nonneg_right zero_le_one)).pair
    (pace_pi hf.nn (fun i => (hf.rpd hc i).lower (by rw [add_sub_cancel_right])))

variable {f g : X d → E}

omit [FiniteDimensional ℝ E] in
theorem jet_line (hf : COn 1 f {0}ᶜ) (hg : COn 1 g {0}ᶜ) (t : ℝ) :
    jet (f+t•g) = jet f + t • jet g := by
  funext x
  refine Prod.ext rfl ?_
  funext i
  change len x • pd i (fun y => f y + t • g y) x = len x • pd i f x + t • len x • pd i g x
  by_cases hx : x = 0
  · simp [hx]
  specialize hf x hx
  specialize hg x hx
  pdiff
  module

omit [FiniteDimensional ℝ E] in
theorem jet_sub (hf : COn 1 f {0}ᶜ) (hg : COn 1 g {0}ᶜ) :
    jet (f-g) = jet f - jet g := by
  simpa [sub_eq_add_neg] using jet_line hf hg (-1)

end Jet

/-! ## Metric jet -/

abbrev JA := Mat 4 × Arr3 4

def tempus : Set (Mat 4) := {A | Temporal A}

def ja : Set JA := tempus ×ˢ Set.univ

structure Hold (k : ℋ ℕ) (q : ℝ) (g : ℋ Met) : Prop where
  high : 9 ≤ q
  based : Based k (q+1) g

variable {s q : ℝ} {k : ℋ ℕ} {g g' : ℋ Met} {r : ℋ ℝ} {T b : Bool}

namespace Hold

theorem ten (h : Hold k q g) : 10 ≤ q+1 := by linarith only [h.high]

theorem high' (h : Hold k q g) : ((4 : ℕ) : ℝ)/2 < q := lt_of_lt_of_le (by norm_num) h.high

theorem band (h : Hold k q g) (hs : 0 ≤ s) (hs' : s ≤ q) : Band 4 q s :=
  ⟨h.high', (neg_nonpos.mpr (hs.trans hs')).trans hs, hs'⟩

theorem bd (h : Hold k q g) : Bounded k (q+1) g := h.based.bounded

theorem temp (h : Hold k q g) : Ev (Temp g) :=
  h.based.elim fun _ m => m.mono fun w => w.temp

theorem reg (h : Hold k q g) : Ev (COn 1 g {0}ᶜ) :=
  h.bd.has.mono fun w => Tide.reg w (le_trans (by norm_num) h.ten)

theorem deck (h : Hold k q g) : Deck g tempus := by
  obtain ⟨K, a⟩ := h.based
  exact ⟨_, isCompact_temporal 3 K, fun _ hv => hv.1, a.mono fun w x hx => ⟨w.temp x hx, w.bound x hx⟩⟩

theorem array (h : Hold k q g) : Arrayed k q (jet g) ja := by
  have a := pace_jet h.reg h.bd
  exact ⟨h.high', a, h.deck.pair (Tide.deck h.high' (a.clm (ContinuousLinearMap.snd ℝ _ _)))⟩

theorem reg_sub (h : Hold k q g) (h' : Hold k q g') : Ev (COn 1 (g-g') {0}ᶜ) :=
  (h.reg.and h'.reg).mono fun w x hx => (w.1 x hx).sub (w.2 x hx)

theorem jet_diff (h : Hold k q g) (h' : Hold k q g') (hr : Pace T b k (s+1) (g-g') r) :
    Pace T b k s (jet g-jet g') r :=
  (pace_jet (h.reg_sub h') hr).congr
    ((h.reg.and h'.reg).mono fun w => jet_sub w.1 w.2)

theorem pos (h : Hold k q g) : Ev (0 < k) :=
  h.based.pos

end Hold

/-! ## Connection coefficients

`conn` operates on either ordinary or scaled jet data. -/

def conn (j : JA) : Arr3 4 :=
  fun a i k => ∑ l, j.1.inv a l * (j.2 i k l + j.2 k i l - j.2 l i k) / 2

theorem conn_reg {n : ℕ∞} (j : JA) (hd : j.1.det ≠ 0) : CAt n conn j := by
  unfold conn
  est [Mat.smoothAt_inv hd]

theorem conn_smooth : COn ⊤ conn ja :=
  fun j hj => conn_reg j hj.1.lorentz.det

theorem gamma (g : Met) : Γ g = post conn (jet g) := by
  funext x
  by_cases hx : x = 0
  · simp [hx, Γ, post_zero]
  rw [post_eq hx]
  funext i j k
  simp only [conn, jet, DSS.rpd, Γ, Pi.smul_apply, christ]
  tens_ring

theorem Hold.gamma_bd (h : Hold k q g) : Bounded k q (Γ g) :=
  (h.array.bounded conn_smooth).congr (Ev.all (by intro; exact (gamma _).symm))

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Red.Tide
