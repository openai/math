module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Special
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.ProfileDefs
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.H.Bundles.Tilt
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.LatticeGap
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Max
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.Depth.Loss
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H.SlopeBasic

/-!
# Optimization with global and local penalties

We work in arbitrary (not necessarily neutral) bundles: the focus quotient
will be an essential case. Our games are supermodular, with value as a
function of width. For global penalties see also tilt compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology _root_.CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal

namespace BSD.P2.Tape.K10.Far
open _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.H SharedCat BSD.H.Bundles

variable {A : Arith} {X : A.C}

/-- Package the sum of local penalties on a disjoint collection of
windows. The depth records the regions used. -/
structure Fees (X : A.C) where
  depth : Depth A
  due : Cut X → ℝ
  nonneg x : 0 ≤ due x
  bound [Shifts A] [H.Good A] [Bundle X] {x y} : Rational x → Rational y →
    due x - due y ≤ dirDist x y * depth.cost
  exchange [Shifts A] [H.Good A] [Bundle X] {x y} : Rational x → Rational y →
    due (x ⊓ y) + due (x ⊔ y) ≤ due x + due y + depth.excess x y

namespace Fees

instance : Zero (Fees X) where
  zero := {
    depth := 0
    due := fun _ => 0
    nonneg := fun _ => le_rfl
    bound := by simp
    exchange := by
      intro _ _ _ _ _ hx hy
      simpa only [add_zero, zero_add] using Depth.excess_nonneg 0 hx.visible hy.visible }

@[simp] lemma due_zero (x : Cut X) : (0 : Fees X).due x = 0 := rfl

private lemma submod {Z : Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z]
    [LengthLattice Z] (u v t : Z) :
    dirDist (u ⊓ v) t + dirDist (u ⊔ v) t ≤ dirDist u t + dirDist v t := by
  simp only [dirDist_eq_size_sup_sub]
  rw [sub_add_sub_comm, sub_add_sub_comm (size (u ⊔ t)),
    ← size_inf_add_size_sup (u ⊔ t) (v ⊔ t)]
  refine sub_le_sub (add_le_add (size_mono ?_) (size_mono ?_)) le_rfl
  · exact le_inf (sup_le_sup inf_le_left le_rfl) (sup_le_sup inf_le_right le_rfl)
  · exact sup_le (sup_le (le_trans le_sup_left le_sup_left)
      (le_trans le_sup_left le_sup_right)) (le_trans le_sup_right le_sup_left)

/-- One local penalty with specified target. -/
def single (d : Depth A) (t : Cut X) : Fees X where
  depth := d
  due x := dirDist (d.sp x) (d.sp t)
  nonneg _ := dirDist_nonneg ..
  bound := by
    intro _ _ _ x y hx hy
    rw [sub_le_iff_le_add]
    exact (dirDist_triangle _ (d.sp y) _).trans (add_le_add (d.fee_le hx.visible hy.visible) le_rfl)
  exchange := by
    intro _ _ _ x y hx hy
    rw [d.excess_sup hx.visible hy.visible]
    have vv := (hx.inf hy).visible
    have hl := dirDist_mono (le_inf (d.sp_mono vv hx.visible inf_le_left)
      (d.sp_mono vv hy.visible inf_le_right)) (le_refl (d.sp t))
    have hr := dirDist_triangle (d.sp (x ⊔ y)) (d.sp x ⊔ d.sp y) (d.sp t)
    linarith only [hl, hr, submod (d.sp x) (d.sp y) (d.sp t)]

def plus (g f : Fees X) (h : g.depth.Coprm f.depth) : Fees X where
  depth := g.depth + f.depth
  due x := g.due x + f.due x
  nonneg x := add_nonneg (g.nonneg x) (f.nonneg x)
  bound := by
    intro _ _ _ x y hx hy
    rw [Depth.cost_add, mul_add, add_sub_add_comm]
    exact add_le_add (g.bound hx hy) (f.bound hx hy)
  exchange := by
    intro _ _ _ x y hx hy
    have eq : dirDist ((g.depth + f.depth).spec x) ((g.depth + f.depth).spec y) =
        dirDist (g.depth.spec x) (g.depth.spec y) +
          dirDist (f.depth.spec x) (f.depth.spec y) :=
      h.gap_add _ _
    have e := add_le_add (g.exchange hx hy) (f.exchange hx hy)
    unfold Depth.excess at *
    simp only [Depth.fee, Depth.sp_eq _ hx, Depth.sp_eq _ hy] at *
    rw [eq, Depth.cost_add]
    linarith only [e]

variable [Shifts A] [H.Good A] [Bundle X] {x y : Cut X}

lemma mono (g : Fees X) (hx : Rational x) (hy : Rational y) (le : x ≤ y) :
    g.due x ≤ g.due y := by
  simpa [dirDist_eq_zero.mpr le] using g.bound hx hy

lemma super (g : Fees X) (hx : Rational x) (hy : Rational y) :
    cutDeg x - g.due x + (cutDeg y - g.due y) ≤
      cutDeg (x ⊓ y) - g.due (x ⊓ y) + (cutDeg (x ⊔ y) - g.due (x ⊔ y)) := by
  linarith only [g.exchange hx hy, g.depth.excess_le hx hy]

end Fees

/-- Total ordinary penalty for a tilt: weights times directed distances. -/
def toll (b : Tilt (Cut X)) (x : Cut X) := b.weight * size x - b.score x

@[simp] lemma toll_nil (x : Cut X) : toll [] x = 0 := by simp [toll]

@[simp] lemma toll_cons (b : Tilt (Cut X)) (t : Cut X × ℝ≥0) (x : Cut X) :
    toll (t::b) x = t.2 * dirDist x t.1 + toll b x := by
  simp [toll, dirDist]; ring

@[simp] lemma toll_append (b b' : Tilt (Cut X)) (x : Cut X) :
    toll (b ++ b') x = toll b x + toll b' x := by
  simp [toll]; ring

lemma toll_nonneg (b : Tilt (Cut X)) (x : Cut X) : 0 ≤ toll b x := by
  induction b with
  | nil => simp
  | cons t _ ih =>
    rw [toll_cons]
    exact add_nonneg (mul_nonneg t.2.coe_nonneg (dirDist_nonneg ..)) ih

@[simp] lemma toll_bot (b : Tilt (Cut X)) : toll b ⊥ = 0 := by simp [toll]

lemma toll_continuous (b : Tilt (Cut X)) : Continuous (toll b) :=
  (continuous_const.mul continuous_size).sub (Tilt.score_continuous b)

lemma toll_submod (b : Tilt (Cut X)) (x y : Cut X) :
    toll b (x ⊓ y) + toll b (x ⊔ y) ≤ toll b x + toll b y := by
  unfold toll
  linarith only [Tilt.supermodular b x y,
    congrArg (b.weight * ·) (size_inf_add_size_sup x y)]

/-- Parameters of a game: location (degree scale), ordinary penalties
and local fees. -/
structure Game (X : A.C) where
  z : TimeAxis
  tilt : Tilt (Cut X)
  fees : Fees X

/-- Interval of cuts with rational lower endpoint. -/
structure Arena (X : A.C) where
  lo : Cut X
  hi : Cut X
  le : lo ≤ hi
  rational : Rational lo

namespace Arena

def cap (t : Cut X) : Arena X := ⟨⊥, t, bot_le, rational_bot _⟩

instance : Top (Arena X) where top := cap ⊤

structure Allows (d : Arena X) (x : Cut X) : Prop where
  rat : Rational x
  left : d.lo ≤ x
  right : x ≤ d.hi

variable {x y : Cut X} {d : Arena X}

lemma Allows.inf (hx : d.Allows x) (hy : d.Allows y) : d.Allows (x ⊓ y) :=
  ⟨hx.rat.inf hy.rat, le_inf hx.left hy.left, inf_le_left.trans hx.right⟩

lemma Allows.sup (hx : d.Allows x) (hy : d.Allows y) : d.Allows (x ⊔ y) :=
  ⟨hx.rat.sup hy.rat, hx.left.trans le_sup_left, sup_le hx.right hy.right⟩

lemma allows_top (hx : Rational x) : (⊤ : Arena X).Allows x := ⟨hx, bot_le, le_top⟩

lemma allows_cap (hx : Rational x) (le : x ≤ y) : (cap y).Allows x := ⟨hx, bot_le, le⟩

end Arena

namespace Game

open Arena

variable (g : Game X) {x y : Cut X}

/-- Score at width w, considered on rational cuts. -/
def score (w : ℝ) (x : Cut X) :=
  (cutDeg x - g.fees.due x) / g.z.R + w * size x - toll g.tilt x

lemma score_add (w s : ℝ) (x : Cut X) :
    g.score (w+s) x = g.score w x + s * size x := by unfold score; ring

lemma score_sub (w s : ℝ) (x : Cut X) :
    g.score (w-s) x = g.score w x - s * size x := by unfold score; ring

variable [Shifts A] [H.Good A] [Bundle X]

lemma score_super (w : ℝ) (hx : Rational x) (hy : Rational y) :
    g.score w x + g.score w y ≤ g.score w (x ⊓ y) + g.score w (x ⊔ y) := by
  unfold score
  have h := div_le_div_of_nonneg_right (g.fees.super hx hy) g.z.R_pos.le
  simp only [add_div] at h
  linarith only [h, toll_submod g.tilt x y, congrArg (w * ·) (size_inf_add_size_sup x y)]

omit [Shifts A] [H.Good A] [Bundle X] in
private lemma condition (x : Cut X) (t : ℝ) :
    t ≤ g.score 0 x ↔ (t + toll g.tilt x) * g.z.R + g.fees.due x ≤ cutDeg x := by
  rw [score, zero_mul, add_zero, le_sub_iff_add_le, le_div_iff₀ g.z.R_pos, le_sub_iff_add_le]

omit [Shifts A] [H.Good A] [Bundle X] in
private lemma lower (x : Cut X) (t : ℝ) (h : t ≤ g.score 0 x) : t * g.z.R ≤ cutDeg x :=
  (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (toll_nonneg g.tilt x))
    g.z.R_pos.le).trans ((le_add_of_nonneg_right (g.fees.nonneg x)).trans
      ((g.condition x t).mp h))

private lemma closed (d : Arena X) (t : ℝ) :
    IsClosed {x | d.Allows x ∧ t ≤ g.score 0 x} := by
  refine isClosed_iff_frequently.mpr fun x hx => ?_
  obtain ⟨rx, _⟩ := le_cutDeg_of_tendsto_of_frequently
    tendsto_id tendsto_const_nhds (hx.mono fun y hy => ⟨hy.1.rat, g.lower y t hy.2⟩)
  have hx' : x ∈ Set.Icc d.lo d.hi :=
    isClosed_Icc.mem_of_frequently_of_tendsto
      (hx.mono fun y hy => ⟨hy.1.left, hy.1.right⟩) tendsto_id
  have h := le_cutDeg_of_tendsto_of_frequently tendsto_id
    ((((toll_continuous g.tilt).tendsto x).const_add t).mul_const g.z.R |>.add
     (((continuous_dirDist.comp (continuous_const.prodMk continuous_id) :
            Continuous (dirDist x)).tendsto x).mul_const g.fees.depth.cost
        |>.const_sub (g.fees.due x)))
    (hx.mono fun y hy => ⟨hy.1.rat, (add_le_add le_rfl
        (sub_le_comm.mp (g.fees.bound rx hy.1.rat))).trans ((g.condition y t).mp hy.2)⟩)
  exact ⟨⟨rx, hx'.1, hx'.2⟩, (g.condition x t).mpr (by simpa [dirDist_self] using h.2)⟩

/-- At zero width. -/
private def start (d : Arena X) : MaxProblem (Cut X) where
  dom := {x | d.Allows x}
  deg := g.score 0
  nonempty := ⟨d.lo, d.rational, le_rfl, d.le⟩
  bounded := ⟨Hcut (⊤ : Cut X) 0 / g.z.R, fun x hx =>
    (le_div_iff₀ g.z.R_pos).mpr ((g.lower x _ le_rfl).trans
      (by simpa [cutChi] using hx.rat.le_Hcut le_top 0))⟩
  closed := g.closed d
  inf_mem := fun _ _ hx hy => Allows.inf hx hy
  sup_mem := fun _ _ hx hy => Allows.sup hx hy
  supermodular := fun _ _ hx hy => g.score_super 0 hx.rat hy.rat

/-- Maximum at width w. -/
@[no_expose] def value (d : Arena X) (w : ℝ) := (g.start d).transform (-w)

@[no_expose] def great (d : Arena X) (w : ℝ) := (g.start d).level (-w)
@[no_expose] def least (d : Arena X) (w : ℝ) := (g.start d).strict (-w)

/-- A cut attaining the maximum. -/
structure Wins (d : Arena X) (w : ℝ) (x : Cut X) : Prop extends d.Allows x where
  eq : g.score w x = g.value d w

variable {w : ℝ} {d : Arena X}

lemma score_le (hx : d.Allows x) (w : ℝ) : g.score w x ≤ g.value d w := by
  change x ∈ (g.start d).dom at hx
  simpa [value, start, ← score_add] using (g.start d).le_transform hx (-w)

private lemma wins_iff : g.Wins d w x ↔ (g.start d).Wins (-w) x := by
  simp [MaxProblem.Wins, start, ← score_add]
  exact ⟨fun h => ⟨h.toAllows, h.eq⟩, fun ⟨h,e⟩ => ⟨h,e⟩⟩

lemma wins_great (d : Arena X) (w : ℝ) : g.Wins d w (g.great d w) :=
  g.wins_iff.mpr ((g.start d).wins_level _)

lemma wins_least (d : Arena X) (w : ℝ) : g.Wins d w (g.least d w) :=
  g.wins_iff.mpr ((g.start d).wins_strict _)

lemma wins (hx : d.Allows x) (h : g.value d w ≤ g.score w x) : g.Wins d w x :=
  ⟨hx, (g.score_le hx w).antisymm h⟩

lemma value_le {b : ℝ} (h : ∀ x, d.Allows x → g.score w x ≤ b) : g.value d w ≤ b :=
  (g.wins_great d w).eq ▸ h _ (g.wins_great d w).toAllows

variable {g} in
lemma Wins.le (h : g.Wins d w x) : x ≤ g.great d w := (g.wins_iff.mp h).le_level

variable {g} in
lemma Wins.ge (h : g.Wins d w x) : g.least d w ≤ x := (g.wins_iff.mp h).strict_le

lemma great_mono (d : Arena X) : Monotone (g.great d) :=
  fun _ _ h => (g.start d).antitone_level (neg_le_neg h)

lemma score_lim {ι : Type*} {l : Filter ι} {f : ι → Cut X} {t : ℝ}
    (lim : Tendsto f l (𝓝 x))
    (h : ∃ᶠ i in l, d.Allows (f i) ∧ t ≤ g.score w (f i)) :
    d.Allows x ∧ t ≤ g.score w x := by
  have hc : IsClosed {y | d.Allows y ∧ t ≤ g.score w y} := by
    simpa [MaxProblem.price, start, ← score_add] using ((g.start d).price (-w)).closed t
  exact hc.mem_of_frequently_of_tendsto h lim

lemma tendsto_great {f : ℝ → Cut X} (hf : ∀ u, g.Wins d u (f u)) (w : ℝ) :
    Tendsto f (𝓝[>] w) (𝓝 (g.great d w)) := by
  have h (s : ℝ) : (g.start d).Wins s (f (-s)) := by simpa using g.wins_iff.mp (hf (-s))
  simpa [Function.comp_def] using!
    ((g.start d).tendsto_level h (-w)).comp tendsto_neg_nhdsGT

lemma tendsto_least {f : ℝ → Cut X} (hf : ∀ u, g.Wins d u (f u)) (w : ℝ) :
    Tendsto f (𝓝[<] w) (𝓝 (g.least d w)) := by
  have h (s : ℝ) : (g.start d).Wins s (f (-s)) := by simpa using g.wins_iff.mp (hf (-s))
  simpa [Function.comp_def] using!
    ((g.start d).tendsto_strict h (-w)).comp tendsto_neg_nhdsLT

lemma value_bounds (d : Arena X) (w : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    0 ≤ g.value d (w+h) - g.value d w ∧
    g.value d (w+h) - g.value d w ≤ h * mass X := by
  constructor
  · rw [sub_nonneg]
    refine g.value_le fun x hx => le_trans ?_ (g.score_le hx (w+h))
    rw [score_add]
    exact le_add_of_nonneg_right (mul_nonneg hh (size_nonneg x))
  · rw [sub_le_iff_le_add']
    refine g.value_le fun x hx => ?_
    rw [score_add]
    exact add_le_add (g.score_le hx w) (mul_le_mul_of_nonneg_left (size_cut_le _) hh)

/-- Comparing two near maximizers controls their distance via
two-sided secants. -/
lemma dist_le (hx : d.Allows x) (hy : d.Allows y) (w h : ℝ) :
    h * dist x y ≤ g.value d (w+h) + g.value d (w-h) - g.score w x - g.score w y := by
  have h₁ := g.score_le (hx.sup hy) (w+h)
  have h₂ := g.score_le (hx.inf hy) (w-h)
  rw [score_add] at h₁
  rw [score_sub] at h₂
  rw [LengthLattice.dist_eq]
  linarith only [h₁, h₂, g.score_super w hx.rat hy.rat]

end Game

/-- Starting game with ordinary penalties only. -/
def offer (z : TimeAxis) (b : Tilt (Cut X)) : Game X := ⟨z,b,0⟩

lemma offer_score (z : TimeAxis) (b : Tilt (Cut X)) (w : ℝ) (x : Cut X) :
    (offer z b).score w x = cutDeg x / z.R + w * size x - toll b x := by
  simp [Game.score, offer]

lemma charge_score (z : TimeAxis) (b : Tilt (Cut X)) (t : Cut X × ℝ≥0) (w : ℝ) (x : Cut X) :
    (offer z (t::b)).score w x = (offer z b).score w x - t.2 * dirDist x t.1 := by
  rw [offer_score, offer_score, toll_cons]
  ring

end BSD.P2.Tape.K10.Far

end OAI.NumberTheory.BirchSwinnertonDyer
