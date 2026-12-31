module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.LocalizedVorticity.Gate.Branch


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
open scoped FastVector

namespace VorticityPreparation.LocalizedVorticity.Gate
open Lens Set
open scoped Gate.Pay

variable {α L : Type} {n m : ℕ}
variable {p : Cell} {r : Rig} {R : ℝ} {k : WashKit}

/-- Map on columns lifted row-wise. -/
abbrev across (f : Fin n → Fin m) (i : α × Fin n) := (i.1, f i.2)

abbrev columns (l : α → L) (i : α × Fin n) := (l i.1, i.2)

/-- Tray positions with `s` the sites, `l` the row labels. -/
abbrev onRows (p : Cell) (s : α → R3) (l : α → L) (u : L × Fin n → R3) :=
  atLane p (s ∘ Prod.fst) (columns l) u

/-- Occupied rows (`α`), identified by their sites `s` and labels `l`.
Layouts `u` specify lanes by row label and column (up to the maximum width). -/
structure Rows (p : Cell) (R : ℝ) [Fintype L] (s : α → R3) (l : α → L) (width : ℕ)
    : Prop extends Grounds p R s where
  one : OnePer s l
  few (n : ℕ) (h : n ≤ width) : Few p (L × Fin n)

variable {s : α → R3} {l : α → L} {width : ℕ}

theorem Rows.tray [Fintype L] (h : Rows p R s l width) (hn : n ≤ width) :
    Tray p R (s ∘ Prod.fst) (columns (n := n) l) where
  toGrounds := h.reindex _
  one _ _ es el := Prod.ext (h.one es (Prod.mk.inj el).1) (Prod.mk.inj el).2
  few := h.few _ hn

/-! ## The top pair -/

scoped infixr:67 " +:: " => Matrix.vecCons

/-- Column map collapsing the first two. -/
def pinch : Fin (n + 2) → Fin (n + 1) := 0 +:: id

def first (i : Fin (n + 1)) := decide (i = 0)

theorem top_tags : OnePer (across (α := α) (pinch (n := n))) (fun i => first i.2) := by
  rintro ⟨a, i⟩ ⟨b, j⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp +contextual [across, pinch, first]

/-- Duplicate top packet of each row. -/
def topFork (l : α → L) :
    Fork (columns l) (columns l) (across (pinch (n := n))) where
  key := across pinch
  bit i := first i.2
  two i := first i.2
  tags := top_tags
  lane _ := rfl
  full := by
    rintro ⟨a, i⟩ bit
    constructor
    · rintro ⟨⟨a, j⟩, he, rfl⟩
      rw [← he]
      cases j using Fin.cases
      · exact Or.inr (show first 0 = true by simp [first])
      · exact Or.inl (by simp [first])
    · cases bit
      · exact fun _ => ⟨(a, i.succ), rfl, by simp [first]⟩
      · simp only [first, decide_eq_true_eq, Bool.true_eq_false, false_or]
        rintro rfl
        exact ⟨(a, 0), rfl, rfl⟩

/-- Join top pair of each row into one slot; keep both wires there. -/
def topJoin (l : α → L) :
    Join (columns l) (columns l ∘ across (pinch (n := n))) id :=
  (topFork l).reverse

theorem Rows.copy [Fintype α] [Fintype L] [Cash p]
    (h : Rows p R s l width) (D : Parts p r R k) (hn : n + 2 ≤ width)
    {u : L × Fin (n + 1) → R3} {v : L × Fin (n + 2) → R3}
    (hu : Dry p u) (hv : Dry p v) (T : Clock p r) :
    Build p r T 6 (onRows p s l u) (onRows p s l v)
      (duplicator p k (across pinch)) :=
  (topFork l).build D (h.tray (by omega)) (h.tray hn) (fun _ => rfl) hu hv T

@[elab_as_elim] def topTwo {motive : Fin (n + 2) → Sort*}
    (first : motive 0) (second : motive (Fin.succ 0))
    (rest : ∀ i : Fin n, motive i.succ.succ) (j) : motive j :=
  Fin.cases first (fun i => Fin.cases (motive := fun i => motive i.succ) second rest i) j

@[local simp] theorem zero_ne_succ (i : Fin n) : 0 ≠ i.succ := (Fin.succ_ne_zero _).symm

open scoped Classical in
def topFold : Fold (across (α := α) (pinch (n := n))) where
  fibers j := ({(j.1, 0), (j.1, Fin.succ 0)} +:: fun i => {(j.1, i.succ.succ)}) j.2
  rep := across Fin.succ
  mem := by
    rintro ⟨a, i⟩ ⟨b, j⟩
    cases j using Fin.cases <;> cases i using topTwo <;>
      simp [across, pinch, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']
  small := by
    rintro ⟨a, i⟩
    cases i using Fin.cases <;> simp

def addTop (z : α × Fin (n + 2) → ℂ) (j : α × Fin (n + 1)) : ℂ :=
  ((z (j.1, 0) + z (j.1, Fin.succ 0)) +:: fun i => z (j.1, i.succ.succ)) j.2

/-- Verification rule at collapsing colocated wires: for each row
check the inks match in the top pair; then continue with signal their sum. -/
theorem top_wp [Fintype α] [Cash p] {r : Register} {y : α × Fin (n + 1) → R3}
    {w : Wire (α × Fin (n + 2))} {u z ε} {Q : Wire (α × Fin (n + 1)) → Prop}
    (h : Effect p r w u z ε) (he : 0 ≤ ε)
    (same : ∀ b a, u b (a, 0) = u b (a, Fin.succ 0))
    (next : ∀ v,
      Effect p r v (fun b i => u b (across Fin.succ i)) (addTop z) (2 * ε) →
      Q v) :
    (repack p (y ∘ across pinch) y topFold.wire).wp w Q := by
  refine repack_wp (topFold.mass y h ?_) (next _ ?_)
  · rintro b ⟨a, i⟩
    cases i using Fin.cases
    · exact (same b a).symm
    · rfl
  · have eq : addTop z = fun j => ∑ i ∈ topFold.fibers j, z i := by
      funext ⟨a, i⟩
      cases i using Fin.cases <;> simp [addTop, topFold]
    rw [eq]
    exact topFold.effect h he

namespace Product

/-!
Initial columns: top receiver, then source, then idles.
Output: product, then idles.
During interaction:

* 0: receptor on source slice
* 1: control receptor
* 2: heavy source (`star`)
* remaining columns idle
-/

def mulTop (z : α × Fin (n + 2) → ℂ) (j : α × Fin (n + 1)) : ℂ :=
  ((z (j.1, 0) * z (j.1, Fin.succ 0)) +:: fun i => z (j.1, i.succ.succ)) j.2

/-- Which input provides the ink at an output. -/
def origin : Fin (n + 1) → Fin (n + 2) :=
  0 +:: fun i => i.succ.succ

abbrev cap (p : Cell) := p.E ^ (1e-12 : ℝ)

/-- The second column (source) must have known actual weight
which we can bring to one unit, scaling even the passive ink. -/
structure Input (p : Cell) (F : α → ℝ) (x : Wire (α × Fin (n + 2))) : Prop where
  valid : Valid p (cap p) x
  raised (b a) : ‖F a * x.ink b (a, Fin.succ 0)‖ ≤ cap p * p.unit
  current (a) : F a * x.c (a, Fin.succ 0) = p.unit

/-- The product contract; `F` says how much the source has
to be brightened to reach unit strength. -/
def spec (p : Cell) (k : WashKit) (F : α → ℝ) :
    WireSpec (α × Fin (n + 2)) (α × Fin (n + 1)) where
  pre := Input p F
  post x y := Effect p k.toRegister y (fun b i => x.ink b (across origin i))
    (mulTop (x.read k.toRegister)) (p.E ^ (-0.026 : ℝ))

/-! ## Interaction pattern -/

def star : Fin (n + 3) := (Fin.succ 0).succ
def heavy : Set (α × Fin (n + 3)) := {i | i.2 = star}

def src (i : α × Fin (n + 3)) : Option (α × Fin (n + 3)) :=
  (some (i.1, star) +:: fun _ => none) i.2

/-- Anchor column for each slot. -/
def foot : Fin (n + 3) → Fin (n + 3) :=
  star +:: Fin.succ

variable [Fintype L]

def layout (p : Cell) (j : L × Fin (n + 3)) :=
  diagonal p _ (across foot j) + east p (first j.2)

section
variable [Cash p] (h : Rows p R s l width) (hn : n + 3 ≤ width)
include h hn

theorem layout_dry : Dry p (layout (L := L) (n := n) p) := by
  refine (h.few _ hn).diagonal_wide.pair ?_
  rintro ⟨a, i⟩ ⟨b, j⟩
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp +contextual [foot, across, first]

/-- All vertical separations needed to isolate product signals.
Different anchors: either distant, or same site but different diagonal
lanes, hence separated by height. -/
theorem apart {i j : α × Fin (n + 3)} (hne : across foot i ≠ across foot j) :
    Quad.Apart p (onRows p s l (layout p) i) (onRows p s l (layout p) j) := by
  apply or_iff_not_imp_left.mpr
  intro hd
  have same : s i.1 = s j.1 :=
    (h.tray hn).same (layout_dry h hn).toLayout ((lt_of_not_ge hd).le.trans (by pay))
  have he : across foot (columns l i) ≠ across foot (columns l j) :=
    fun eq => hne ((h.tray hn).one same eq)
  have gap : p.P ≤ dist (layout p (columns l i) 2) (layout p (columns l j) 2) := by
    have flat b : east p b 2 = 0 := by cases b <;> simp [east]
    simpa [layout, flat] using diagonal_dist (p := p) he 2
  simp only [onRows, atLane, Function.comp_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, same, add_sub_add_left_eq_sub, ← mul_sub]
  rw [Real.dist_eq] at gap
  pay [gap]

theorem plan :
    Quad.Plan p p.N (onRows p s l (layout (n := n) p)) heavy src where
  separate i hi j hj hij :=
    apart h hn fun e => hij (Prod.ext (Prod.mk.inj e).1 (hi.trans hj.symm))
  isolate := by
    rintro ⟨a, i⟩ hi ⟨b, j⟩ (rfl : j = star) g
    refine apart h hn ?_
    intro e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    cases i using Fin.cases
    · exact g rfl
    · exact hi e
  source := by
    rintro ⟨a, i⟩ _ j he
    cases i using Fin.cases with
    | zero =>
      have he' : (a, star) = j := Option.some.inj he
      subst j
      exact ⟨rfl, by
        change s a + p.h • (_ + p.N • _) = (s a + p.h • (_ + 0)) + _
        rw [smul_add, smul_smul, ← add_assoc, add_zero]
        rfl⟩
    | succ => cases he

end

/-! ## Join and erase -/

/-- Pick everything except the star. -/
def pick : Fin (n + 2) → Fin (n + 3) :=
  0 +:: Fin.succ 0 +:: fun i => i.succ.succ.succ

private def unpick : Fin (n + 3) → Fin (n + 2) :=
  0 +:: Fin.succ 0 +:: 0 +:: fun i => i.succ.succ

private theorem left (i : Fin (n + 2)) : unpick (pick i) = i := by
  cases i using topTwo <;> rfl

private theorem right {i : Fin (n + 3)} (hi : i ≠ star) : pick (unpick i) = i := by
  cases i using topTwo with
  | first | second => rfl
  | rest i => cases i using Fin.cases; exact (hi rfl).elim; rfl

theorem pick_not (i : Fin (n + 2)) : pick i ≠ star := by
  cases i using topTwo <;> simp [pick, star, -Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one']

/-- Send the two receptors to the top slot; erase star (at the erase dock for that slot). -/
private def eraseJoin (l : α → L) :
    Join (columns l) (columns l ∘ across pinch) (across (n := n + 2) pick) where
  key := across (pinch ∘ unpick)
  tag i := if i.2 = star then none else some (first (unpick i.2))
  lane j := by simp [across, columns, left]
  inj _ _ e := Prod.ext (Prod.mk.inj e).1
    ((Function.LeftInverse.injective left) (Prod.mk.inj e).2)
  tags := by
    intro i j e t
    refine Prod.ext (Prod.mk.inj e).1 ?_
    dsimp only at t
    split_ifs at t with hi hj hj
    · exact hi.trans hj.symm
    · have : across unpick i = across unpick j := top_tags e (Option.some.inj t)
      rw [← right hi, ← right hj, (Prod.mk.inj this).2]
  live := by
    intro i
    change _ ↔ (if i.2 = star then none else some _) ≠ none
    simp only [Ne, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
    constructor
    · rintro ⟨_, rfl⟩
      exact pick_not _
    · exact fun hi => ⟨across unpick i, Prod.ext rfl (right hi)⟩

/-! ## Preparing the quadratic stroke -/

variable [Cash p]

abbrev low (p : Cell) := p.E ^ (-2.2 : ℝ)

/-- Star goes to unit actual weight; all other lanes are attenuated. -/
def fade (p : Cell) (F : α → ℝ) (i : α × Fin (n + 3)) :=
  if i.2 = star then F i.1 else low p

variable {F : α → ℝ} {x : Wire (α × Fin (n + 2))}

structure Prepared (p : Cell) (k : WashKit) (x : Wire (α × Fin (n + 2)))
    (y : Wire (α × Fin (n + 3))) : Prop where
  input : Quad.Input p k.toRegister heavy (x.read k.toRegister ∘ across pinch) y
  source a : y.c (a, star) = p.unit
  ink b i : y.ink b (across pick i) = low p * x.ink b (across pinch (across pick i))

private theorem prepare (hr : k.toRegister.Good p.N) (hx : Input p F x) :
    ((duplicator p k (across pinch)).seq
      (setter p k.toRegister (fade p F) (fun _ => 1))).wp x (Prepared p k x) := by
  -- After fork; check setter precondition.
  refine Contract.step (hx.valid.mono (by pay) le_rfl (by pay)) fun y hy => ?_
  change Effect .. at hy
  have raised b i : ‖fade p F i * y.ink b i‖ ≤ cap p * p.unit := by
    rw [hy.ink, fade]
    split
    next hi =>
      rcases i with ⟨a, i⟩
      obtain rfl : i = star := hi
      exact hx.raised b a
    · pay [hx.valid.coeff b (across pinch i)]
  refine ⟨⟨hy.valid hr (by pay) (fun i => ?_) (fun b i => ?_), fun b i => ?_⟩, ?_⟩
  · pay [hx.valid.bound hr (across pinch i)]
  · pay [hx.valid.coeff b (across pinch i)]
  · pay [raised b i]
  -- After setter; predict from initial readings.
  intro z hz
  change Effect .. at hz
  simp only [Complex.ofReal_one, one_mul] at hz
  have eff : Effect p k.toRegister z (fun b i => fade p F i * y.ink b i)
      (fun i => x.read k.toRegister (across pinch i)) (p.E ^ (-2.91 : ℝ)) :=
    hz.change hr (fun _ _ => rfl) (fun i => by pay [hy.read hr i])

  refine ⟨⟨eff.valid hr (by pay) (fun i => ?_) (fun b i => ?_),
    ?_, eff.near, ?_⟩, ?_, ?_⟩
  · pay [hx.valid.bound hr (across pinch i)]
  · pay [raised b i]
  · exact fun _ => (hx.valid.bound hr _).trans (by pay)
  · intro i hi
    rw [Wire.c, eff.ink, hy.ink, fade, ite_eq_right (show i.2 ≠ star from hi)]
    pay [hx.valid.coeff false (across pinch i)]
  · intro a
    rw [Wire.c, eff.ink, hy.ink, fade, ite_eq_left rfl]
    exact hx.current a
  · intro b i
    rw [eff.ink, hy.ink, fade, ite_eq_right (pick_not _)]

variable {y v : Wire (α × Fin (n + 3))} {q : Quad.Calibration}

/-! ## Subtracting the base response -/

theorem base (hq : q.Good p) : 1 / 2 ≤ q.base := by
  have : |q.base - 1| ≤ 1 / 2 := hq.close.trans (by pay)
  linarith only [(abs_le.mp this).1]

/-- Gains at join: receptor minus control; idle compensates
base and gets the same tiny strength as the product.
The gain at the star is unused. -/
def gains (q : Quad.Calibration) : Fin (n + 3) → ℝ :=
  1 +:: (-1) +:: fun _ => q.gain / q.base

theorem gains_le (hq : q.Good p) (i : Fin (n + 3)) : |gains q i| ≤ 8 := by
  cases i using topTwo with
  | first => exact show |(1 : ℝ)| ≤ 8 from by norm_num
  | second => exact show |(-1 : ℝ)| ≤ 8 from by norm_num
  | rest _ =>
    change |q.gain / q.base| ≤ 8
    pay [hq.size.1, hq.size.2, base hq]

/-- The join's target signals, after adding top two, are
`q.gain` times the desired signals, up to tiny errors. -/
theorem cancel (hq : q.Good p) {z : α × Fin (n + 2) → ℂ}
    (hs : ∀ a, y.c (a, star) = p.unit)
    (hv : Quad.Output p k.toRegister q heavy src (z ∘ across pinch) y v)
    (i : α × Fin (n + 1)) :
    ‖addTop (fun j => gains q (pick j.2) * v.read k.toRegister (across pick j)) i -
      q.gain * mulTop z i‖ ≤ p.E ^ (-2.899 : ℝ) := by
  rcases i with ⟨a, i⟩
  let f (j : Fin (n + 2)) := v.read k.toRegister (a, pick j)
  have h (j : Fin (n + 2)) := hv.receptor (a, pick j) (pick_not j)
  cases i using Fin.cases with
  | zero =>
    have h0 := h 0
    have h1 := h (Fin.succ 0)
    let T := z (a, 0)
    let S := z (a, Fin.succ 0)
    change ‖f 0 - T * (q.base + q.gain * (y.c (a, star) / p.unit * S))‖ ≤ _ at h0
    change ‖f (Fin.succ 0) - T * (q.base + q.gain * (0 : ℂ))‖ ≤ _ at h1
    rw [hs, div_self (Complex.ofReal_ne_zero.mpr (by pay)), one_mul] at h0
    rw [mul_zero, add_zero] at h1
    change ‖↑(1 : ℝ) * f 0 + ↑(-1 : ℝ) * f (Fin.succ 0) - q.gain * (T * S)‖ ≤ _
    rw [Complex.ofReal_neg, Complex.ofReal_one, one_mul, neg_one_mul]
    rw [show f 0 + -f (Fin.succ 0) - q.gain * (T * S) =
        (f 0 - T * (q.base + q.gain * S)) - (f (Fin.succ 0) - T * q.base) from by ring]
    pay [h0, h1]
  | succ i =>
    let j := i.succ.succ
    let Z := z (a, j)
    have hi := h j
    change ‖f j - Z * (q.base + q.gain * (0 : ℂ))‖ ≤ _ at hi
    rw [mul_zero, add_zero] at hi
    change ‖↑(q.gain / q.base : ℝ) * f j - q.gain * Z‖ ≤ _
    have hne : (q.base : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by pay [base hq])
    have he : q.gain * Z = (q.gain / (q.base : ℂ)) * (Z * q.base) := by
      rw [mul_comm Z, ← mul_assoc, div_mul_cancel₀ _ hne]
    rw [Complex.ofReal_div, he, ← mul_sub]
    pay [hi, base hq, hq.size.1, hq.size.2]

abbrev factor (p : Cell) (q : Quad.Calibration) := q.gain * low p

/-- Result after merge and releveling by the interaction gain. -/
def faint (p : Cell) (k : WashKit) (q : Quad.Calibration)
    (x : Wire (α × Fin (n + 2))) (w : Wire (α × Fin (n + 1))) : Prop :=
  Effect p k.toRegister w
    (fun b i => (factor p q : ℝ) * x.ink b (across origin i))
    (mulTop (x.read k.toRegister)) (p.E ^ (-0.03 : ℝ))

/-! ## Restoring level -/

theorem recovery [p.Knob] (hq : q.Good p) : (factor p q)⁻¹ ∈ p.levelRange :=
  ⟨by pay [hq.size.1, hq.size.2], by pay [hq.size.1]⟩

theorem signal_bound (hr : k.toRegister.Good p.N)
    (hx : Input p F x) (i) :
    ‖mulTop (x.read k.toRegister) i‖ ≤ p.E ^ (1e-11 : ℝ) := by
  rcases i with ⟨a, i⟩
  cases i using Fin.cases with
  | zero =>
    change ‖x.read _ (a, 0) * x.read _ (a, Fin.succ 0)‖ ≤ _
    pay [hx.valid.bound hr (a, 0), hx.valid.bound hr (a, Fin.succ 0)]
  | succ i => exact (hx.valid.bound hr (a, i.succ.succ)).trans (by pay)

theorem finish (hr : k.toRegister.Good p.N) (hq : q.Good p)
    (hx : Input p F x)
    {w} (hw : faint p k q x w) :
    (setter p k.toRegister (fun _ => (factor p q)⁻¹) (fun _ => 1)).wp w
      ((spec p k F).post x) := by
  change Effect .. at hw
  have ink b i : ↑((factor p q)⁻¹ : ℝ) * w.ink b i = x.ink b (across origin i) := by
    rw [hw.ink, Complex.ofReal_inv, inv_mul_cancel_left₀]
    exact Complex.ofReal_ne_zero.mpr (by pay [hq.size.1])
  have hb b i : ‖x.ink b (across origin i)‖ ≤ p.E ^ (1e-12 : ℝ) * p.unit :=
    hx.valid.coeff _ _
  refine ⟨⟨hw.valid hr (by pay) (fun i => ?_) (fun b i => ?_), fun b i => ?_⟩, ?_⟩
  · pay [signal_bound hr hx i]
  · pay [hb b i, hq.size.1, hq.size.2]
  · rw [ink]
    pay [hb b i]
  · intro z hz
    change Effect .. at hz
    refine hz.change hr ink (fun i => ?_)
    rw [Complex.ofReal_one, one_mul]
    pay [hw.read hr i]

/-! ## Assembly -/

def cost (p : Cell) [p.Knob] := (6 + 3 * (p.rungs + 1)) + (1 + (3 + 3 * (p.rungs + 1)))

theorem cost_bounds (p : Cell) [p.Knob] : cost p ∈ Icc 1 p.chargeCap := by
  unfold cost Cell.chargeCap
  constructor <;> omega

/-- The product gate. Copy; set levels; interact; join (cancel base);
add the two receptors; relevel by the interaction gain; restore levels. -/
theorem build [p.Knob] [Fintype α]
    (h : Rows p R s l width) (D : Parts p r R k) (hn : n + 3 ≤ width)
    {u : L × Fin (n + 2) → R3} {v : L × Fin (n + 1) → R3} (hu : Dry p u) (hv : Spacious p v)
    {g : L → ℝ} (hg : ∀ a, g a ∈ p.levelRange) (T : Clock p r) :
    Build p r T (cost p) (onRows p s l u) (onRows p s l v) (spec p k (g ∘ l)) := by
  -- Duplicate the receiver and set levels.
  have td := layout_dry h hn
  have tr := h.tray hn
  have bright := tr.ready td
  have hf (i : α × Fin (n + 3)) : fade p (g ∘ l) i ∈ p.levelRange := by
    unfold fade
    split
    · exact hg _
    · exact ⟨by pay, by pay⟩
  have openers := (h.copy D hn hu td T).seq (D.set (s := fun _ => 1) bright bright
    (tr.routes td.toLayout td.toLayout (fade p g) (fun _ => 1)) hf
    (fun _ => by pay) _)

  -- Quadratic interaction.
  let T1 := T.drop (6 + 3 * (p.rungs + 1))
  obtain ⟨q, hq, make⟩ := D.quad D.reg p.N ⟨le_rfl, by pay⟩ _ _ (T1.increment 0)
  have shot := Build.tick (T := T1) (make bright.toSeated (plan h hn))

  -- Merge with base subtraction, relevel, recover strength.
  have join := (eraseJoin l).build D tr (t := s ∘ Prod.fst)
    (fun _ => rfl) td hv (f := fun i => gains q i.2)
    (fun _ => gains_le hq _) (T1.drop 1)
  change Build _ _ _ _ _ _ (broadcast p k (across pick) (fun i => gains q (pick i.2))) at join
  let endpos := onRows p s l v
  have ends := h.tray (show n + 1 ≤ width by omega)
  have ready := ends.ready hv.dry
  have setter := D.set ready ready (t := fun _ => (factor p q)⁻¹) (s := fun _ => 1)
    (ends.routes hv.dry.toLayout hv.dry.toLayout (fun _ => _) (fun _ => 1))
    (fun _ => recovery hq) (fun _ => by pay) ((T1.drop 1).drop 3)
  have close := (setter.pre endpos (Wire.hol_relevel (fun _ => q.gain))).pre
    (endpos ∘ across pinch) topFold.hol
  refine (openers.seq (shot.seq (join.seq close))).verify ?_

  -- Verify. After copy and setting levels we have a prepared state y.
  intro x hx
  refine Contract.chain (prepare D.reg hx) ?_
  rintro y ⟨hi, hs, ink⟩
  refine Contract.step hi.valid fun z out => ?_
  have hz := out _ hi
  refine Contract.step hz.valid fun w hw => ?_
  rw [Contract.wp_seq]
  -- Inks agree at joined pair, so we can add.
  refine top_wp hw (by pay) (fun b a => ?_) (fun w hw => ?_)
  · rw [hz.ink, ink, ink]
    rfl

  -- Divide profiles by interaction gain, get the faint-state effect, finish.
  rw [Contract.wp_seq]
  refine repack_wp (Wire.mass_relevel (fun _ => by pay [hq.size.1]) _ _ _)
    (finish D.reg hq hx ?_)
  refine hw.relevel D.reg (fun b i => ?_) (fun i => ?_)
  · rw [hz.ink, ink, factor, Complex.ofReal_mul, ← mul_assoc]
    rcases i with ⟨a, i⟩
    cases i using Fin.cases <;> rfl
  · have hne : (q.gain : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by pay [hq.size.1])
    rw [← inv_mul_cancel_left₀ hne (mulTop _ i), ← mul_sub]
    pay [cancel hq hs hz i, hq.size.1]

end Product
end VorticityPreparation.LocalizedVorticity.Gate

end

end OAI.MathematicalPhysics.NavierStokes
