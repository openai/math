module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.SecondTailTipOperator
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.CoordsBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.DrumAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Linear
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ode.Ret
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEstSym
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDominance
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcPDiff
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymAxes
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.SecondTailStrip
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvBounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcCvJetAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFTC
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.GeoODEVariableIntegral
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.SobEndSym
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSymExtras
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.ComFits
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Wedge.Drum.BoxBounds

/-!
# Inverting the indicial operator on conormal tails

`Setup` packages an operator `P` with `OpForm`.

`Tail D d b f`: purely local condition on `f` in the zone
`0 < ρ < d` and `bot < v ≤ hi` (all times). Smooth there, vanishes
for `v ≤ lo`, conormal of order `b` uniformly to the past.

* `Setup.onto`, `Setup.inject`: invert `I` on tails of order `b - 1`
  when `b` is `High`, uniquely modulo agreement in the zone.
* `Setup.size_error`, `Setup.size_P`: order gain `β - 1` for
  `P - I`, loss of one order for `P`.
* `Setup.improve`: hence the model upgrades the order of
  approximate solutions of the full homogeneous equation.

Internal to the tip lift ([V] H2); `Borel` uses this local theory
for global fields with echo.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Indix

set_option autoImplicit false

open scoped Accelerate FastAdditive

open StableAttractors.Extensions
open scoped Dominance Est Price
open Set _root_.Filter Topology Wedge
open scoped EstAuto

variable {D : Drum} {a b d : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : X 4 → E}

/-! ## Zone, test points and tails -/

structure Small (D : Drum) (d : ℝ) : Prop extends D.Sound where
  pos : 0 < d
  le : d ≤ D.tail

/-- Vertical lower limit at a fixed slope. -/
def bot (D : Drum) (x : X 4) := D.ρ x * (D.lower - 3)

structure In (D : Drum) (d : ℝ) (x : X 4) : Prop where
  pos : 0 < D.ρ x
  lt : D.ρ x < d
  bot : bot D x < D.v x
  hi : D.v x ≤ D.hi (D.θ x)

def zone (D : Drum) (d : ℝ) := {x | In D d x}

def low (D : Drum) (x : X 4) := D.v x ≤ D.lo (D.θ x)

/-- Testing uniform estimates to the past. -/
structure Test (D : Drum) (x : ℋ (X 4)) : Prop where
  loc : Ev (In D D.tail x)
  small : Cv (D.ρ x) 0
  time : ∃ T : ℝ, Ev (x 0 ≤ T)

/-- Symbol of order `b` uniformly to the past, tested at infinitesimal radii. -/
def Size (D : Drum) (b : ℝ) (f : X 4 → E) :=
  ∀ x : ℋ (X 4), Test D x → ordinary.Sym ⊤ f x (D.cost x) (D.ρ x ^ b)

/-- A conormal tail (see file header). -/
structure Tail (D : Drum) (d b : ℝ) (f : X 4 → E) : Prop where
  reg : COn ⊤ f (zone D d)
  zero : ∀ x, In D d x → low D x → f x = 0
  size : Size D b f

section Geometry

variable {x : X 4}

theorem small (h : D.Sound) : Small D D.tail := ⟨h, h.tail_pos, le_rfl⟩

theorem In.mono (hx : In D a x) (le : a ≤ d) : In D d x :=
  { hx with lt := hx.lt.trans_le le }

theorem punct (hp : 0 < D.ρ x) : x ∈ D.punct := fun eq => by
  simp [Drum.ρ, Drum.θ, Drum.rel, eq] at hp

theorem cove (h : D.Sound) (hx : D.ρ x ≤ D.tail)
    (hbot : bot D x ≤ D.v x) (hv : D.v x ≤ D.ρ x * (D.upper + 2)) :
    x ∈ D.cove (2 * D.tail) := by
  unfold bot at hbot
  constructor
  · price only [hx, h.tail_pos]
  · price only [hx, h.tail_pos, hbot, hv, h.lower, h.upper]

theorem In.upper (hx : In D d x) : D.v x < D.ρ x * D.upper :=
  hx.hi.trans_lt (mul_lt_mul_of_pos_left (sub_lt_self _
    (Real.rpow_pos_of_pos hx.pos _)) hx.pos)

theorem cove20 (h : D.Sound) : D.cove (2 * D.tail) ⊆ D.cove (20 * D.tail) :=
  h.cove_mono (by price only [h.tail_pos])

theorem In.cove (hx : In D d x) (hd : Small D d) : x ∈ D.cove (2 * D.tail) :=
  Indix.cove hd.toSound (hx.lt.le.trans hd.le) hx.bot.le
    (by price only [hx.upper, hx.pos])

theorem In.mem (hx : In D d x) (hd : Small D d) : x ∈ D.wedge ∩ D.punct :=
  ⟨(hd.wedge_on_cove (cove20 hd.toSound (hx.cove hd))).2 hx.hi, punct hx.pos⟩

theorem In.core (hx : In D d x) (hd : Small D d) :
    x ∈ D.core ↔ low D x :=
  hd.core_on_cove (hx.cove hd)

/-- Anchor. -/
def base (D : Drum) (x : X 4) := D.ρ x * (D.lower - 2)

theorem base_mem (h : D.Sound) (hp : 0 < D.ρ x) (hl : D.ρ x ≤ D.tail) :
    base D x ∈ Ioo (bot D x) (D.lo (D.θ x)) := by
  have lo : (D.lower - 1) * D.ρ x ≤ D.lo (D.θ x) :=
    Weights.mul_le_barrier h.weights (hl.trans h.tail_lt_one.le) le_rfl
  unfold base bot
  constructor <;> price only [hp, lo]

theorem strip_zone (h : D.Sound) (hx : x ∈ D.strip ∩ D.punct) (hl : D.ρ x < d) :
    In D d x := by
  have hp := h.band_ρ_pos hx.1 hx.2
  obtain ⟨h₁, h₂⟩ := base_mem h hp hx.1.1
  exact ⟨hp, hl, h₁.trans (h₂.trans_le hx.1.2.1), hx.1.2.2⟩

/-- Vertical coordinate replaced by w. -/
def move (D : Drum) (x : X 4) (w : ℝ) := D.pt (x 0) w (D.θ x)

theorem move_in (hx : In D d x) {w : ℝ}
    (hw : w ∈ Ioc (bot D x) (D.hi (D.θ x))) : In D d (move D x w) := by
  constructor <;> simp only [move, bot, Drum.ρ_pt, Drum.v_pt, Drum.θ_pt]
  exacts [hx.pos, hx.lt, hw.1, hw.2]

theorem θ_smooth (D : Drum) (x : X 4) : CAt ⊤ D.θ x := by
  unfold Drum.θ Drum.rel
  est

theorem v_smooth (D : Drum) (x : X 4) : CAt ⊤ D.v x := by
  unfold Drum.v Drum.rel
  est

theorem ρ_smooth (h : D.Sound) (hp : 0 < D.ρ x) : CAt ⊤ D.ρ x :=
  (Weights.rho_smooth h.weights (h.ρ_pos.mp hp)).chain (θ_smooth D x)

theorem move_reg (D : Drum) (x : X 4) (w : ℝ) : CAt ⊤ (move D x) w := by
  unfold move Drum.pt
  est

theorem thick_gen (h : D.Sound) (p : X 2 → ℝ) (hp : Continuous p) (le : p ≤ D.hi) :
    let s := {x | In D d x ∧ D.v x ≤ p (D.θ x)}
    s ⊆ closure (interior s) := by
  intro s x hx
  obtain ⟨hx, hv⟩ := hx
  have lim : Tendsto (move D x) (𝓝[<] (D.v x)) (𝓝 x) := by
    simpa [ContinuousWithinAt, move] using
      (move_reg D x (D.v x)).continuousAt.continuousWithinAt (s := Iio (D.v x))
  apply mem_closure_of_tendsto lim
  filter_upwards [Ioo_mem_nhdsLT hx.bot] with w hw
  let y := move D x w
  have hy : In D d y := move_in hx ⟨hw.1, hw.2.le.trans hx.hi⟩
  have hv' : D.v y < p (D.θ y) := by simpa [y, move] using hw.2.trans_le hv
  have cr := h.ρ_reg.continuous.continuousAt (x := y)
  have cv := (v_smooth D y).continuousAt
  have cb : ContinuousAt (bot D) y := cr.mul continuousAt_const
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [cr (Ioo_mem_nhds hy.pos hy.lt), cb.eventually_lt cv hy.bot,
    cv.eventually_lt (hp.continuousAt.comp (θ_smooth D y).continuousAt) hv'] with z hz hb hv
  exact ⟨⟨hz.1, hz.2, hb, hv.le.trans (le _)⟩, hv.le⟩

def thick (s : Set (X 4)) := s ⊆ closure (interior s)

theorem thick_zone (h : D.Sound) : thick (zone D d) := by
  have eq : zone D d = {x | In D d x ∧ D.v x ≤ D.hi (D.θ x)} :=
    Set.ext fun _ => (and_iff_left_of_imp In.hi).symm
  rw [eq]
  exact thick_gen h D.hi h.hi_reg.continuous le_rfl

theorem thick_low (h : D.Sound) : thick {x | In D d x ∧ low D x} :=
  thick_gen h D.lo h.lo_reg.continuous h.lo_le_hi

end Geometry

theorem thick.sym {s : Set (X 4)} (hs : thick s)
    {x : ℋ (X 4)} (hx : Ev (x ∈ s))
    {F G : ℋ (X 4 → E)} {cost : ℋ (X 4)} {r : ℋ ℝ}
    (hf : ordinary.Sym ⊤ F x cost r)
    (hg : Ev (CAt ⊤ G x)) (he : Ev (EqOn F G s)) :
    ordinary.Sym ⊤ G x cost r := by
  refine ⟨.of_ev hg, fun w hw _ => (hf.bound w hw).congr ?_⟩
  evt [hx, hg, he, hf.uc _ hw] with hx hg he hf
  exact pds_eq_boundary (hs hx) (he.eventuallyEq.filter_mono inf_le_right) w hf (hg.lower hw)

theorem thick.pd {s : Set (X 4)} (hs : thick s)
    (hf : COn ⊤ f s) (hg : COn ⊤ g s) (he : EqOn f g s) (i : Fin 4) :
    EqOn (StableAttractors.pd i f) (StableAttractors.pd i g) s := fun _ hx =>
  pd_eq_boundary (hs hx) (he.eventuallyEq.filter_mono inf_le_right)
    i ((hf _ hx).lower le_top) ((hg _ hx).lower le_top)

section Test
variable {x : ℋ (X 4)}

theorem Test.pos (hx : Test D x) : Ev (0 < D.ρ x) :=
  hx.loc.mono fun h => h.pos

theorem Test.in_zone (hx : Test D x) (hd : 0 < d) : Ev (In D d x) := by
  evt [hx.loc, hx.small.ev (eventually_lt_nhds hd)] with hx hl
  exact { hx with lt := hl }

theorem test_axis (h : D.Sound) {t : ℝ} (hc : Cv x (D.axis t))
    (hl : Ev (x ∈ D.strip ∩ D.punct)) : Test D x := by
  have cs : Cv (D.ρ x) 0 := by
    simpa using hc.post h.ρ_reg.continuous.continuousAt
  have ct : Cv (x 0) t := by
    simpa using hc.post (continuous_apply (0 : Fin 4)).continuousAt
  refine ⟨?_, cs, t + 1, (ct.ev (eventually_lt_nhds (lt_add_one t))).mono fun h => h.le⟩
  evt [hl, cs.ev (eventually_lt_nhds h.tail_pos)] with hl ht
  exact strip_zone h hl ht

theorem Test.v_dom (hx : Test D x) :
    ordinary.Dom (D.v x) (D.ρ x) := by
  refine ⟨|D.lower - 3| + |D.upper|, ?_⟩
  evt [hx.loc] with hl
  have hb := hl.bot
  unfold bot at hb
  price only [hb, hl.upper, hl.pos]

theorem Test.cv (hx : Test D x) (h : D.Sound) {t : ℝ} (ht : Cv (x 0) t) :
    Cv x (D.axis t) := by
  apply tendsto_pi_nhds.mpr
  intro i
  cases i using Fin.cases with
  | zero => simpa using ht
  | succ i =>
    have hp := (Weights.wt_mem h.weights i).1
    have cr : Cv (D.rel x i) 0 := by
      apply (h.rel_dom hx.v_dom i).cv_zero
      simpa [Real.zero_rpow hp.ne'] using hx.small.rpow_const (.inr hp.le)
    simpa [Drum.rel, Drum.axis] using! cr.add_const (D.o i)

theorem order_dom (hx : Test D x) {a b : ℋ ℝ} (hle : Ev (a ≤ b)) :
    ordinary.Dom (D.ρ x ^ b) (D.ρ x ^ a) := by
  apply Gauge.Dom.of_le
  evt [hx.pos, hx.small.ev (eventually_lt_nhds zero_lt_one), hle] with hp hs hle
  price +logs only [hp, hs, hle]

end Test

theorem Size.mono (hf : Size D b f) (hle : a ≤ b) : Size D a f :=
  fun x hx => (hf x hx).mono (order_dom hx (.all hle))

theorem Size.deep (hf : Size D b f) (h : D.Sound) : Deep D b f :=
  fun _ x hc hl => hf x (test_axis h hc hl)

theorem Tail.mono (hf : Tail D d b f) (hle : a ≤ b) : Tail D d a f :=
  { hf with size := hf.size.mono hle }

theorem Tail.sub (hf : Tail D d b f) (hg : Tail D d b g) : Tail D d b (f - g) where
  reg x hx := (hf.reg x hx).sub (hg.reg x hx)
  zero x hx hl := by simp [hf.zero x hx hl, hg.zero x hx hl]
  size x hx := (hf.size x hx).sub (hg.size x hx)

theorem Tail.scale (hf : Tail D d b f) (r : ℝ) : Tail D d b (r • f) where
  reg x hx := (hf.reg x hx).const_smul r
  zero x hx hl := by simp [hf.zero x hx hl]
  size x hx := by
    change ordinary.Sym _ (fun y => r • f y) _ _ _
    est [hf.size x hx]

theorem Size.congr (hd : Small D d) (hf : Size D b f)
    (hg : COn ⊤ g (zone D d)) (he : EqOn f g (zone D d)) : Size D b g :=
  fun x hx => (thick_zone hd.toSound).sym (hx.in_zone hd.pos) (hf x hx)
    ((hx.in_zone hd.pos).mono fun hm => hg _ hm) (Ev.const_iff.mpr he)

theorem Tail.congr (hd : Small D d) (hf : Tail D d b f)
    (hg : COn ⊤ g (zone D d)) (he : EqOn f g (zone D d)) : Tail D d b g where
  reg := hg
  zero x hx hl := (he hx).symm.trans (hf.zero x hx hl)
  size := hf.size.congr hd hg he

/-! ## Symbol toolkit -/

section Coord

theorem cost0 (D : Drum) (x : X 4) : D.cost x 0 = 1 := by simp [Drum.cost]

theorem costS (D : Drum) (x : X 4) (i : Fin 3) :
    D.cost x i.succ = D.ρ x ^ (-wt D.b i) := by simp [Drum.cost]

theorem fit_cost {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F ι]
    {c : ℋ (ι → ℝ)} {p : ℋ (F → X 4)} {x : ℋ F}
    (hp : Ev (0 < D.ρ (p x)))
    (ht : ordinary.Drift ⊤ (fun y => p y 0) x c 1)
    (hr : ∀ i, ordinary.Drift ⊤ (fun y => D.rel (p y) i) x c (D.ρ (p x) ^ wt D.b i)) :
    ordinary.Fits ⊤ p x c (D.cost (p x)) := by
  refine .of_coord fun i => ?_
  cases i using Fin.cases with
  | zero => exact ⟨1, ht, by simp only [cost0]; dominance⟩
  | succ i =>
    refine ⟨D.ρ (p x) ^ wt D.b i, ?_, ?_⟩
    · simpa only [Drum.rel, Pi.sub_apply, sub_add_cancel] using!
        (hr i).add (.const (D.o i))
    · simp only [costS]
      dominance +logs

variable {x : ℋ (X 4)}

theorem drift_t (D : Drum) (x : ℋ (X 4)) :
    ordinary.Drift ⊤ (fun y : X 4 => y 0) x (D.cost x) 1 :=
  .coord_self (0 : Fin 4) (by simp only [cost0]; dominance)

theorem drift_rel (hp : Ev (0 < D.ρ x)) (i : Fin 3) :
    ordinary.Drift ⊤ (fun y => D.rel y i) x (D.cost x) (D.ρ x ^ wt D.b i) :=
  Gauge.Drift.sub (.coord_self i.succ (by simp only [costS]; dominance +logs)) (.const (D.o i))

theorem Test.sym_v (hx : Test D x) :
    ordinary.Sym ⊤ D.v x (D.cost x) (D.ρ x) := by
  refine Gauge.Drift.sym ?_ hx.v_dom
  simpa using! drift_rel hx.pos 0

theorem sym_pow (h : D.Sound) (hp : Ev (0 < D.ρ x)) (b : ℝ) :
    ordinary.Sym ⊤ (fun y => D.ρ y ^ b) x (D.cost x) (D.ρ x ^ b) := by
  have hn := hp.mono fun hx => h.ρ_pos.mp hx
  refine (Weights.sym_rho h.weights ordinary b hn).comp (f := D.θ) (x := x) ?_
  refine .of_coord fun i => ⟨_, drift_rel hp i.succ, ?_⟩
  simp only [wt_succ, ← Drum.ρ_def]
  dominance +logs

theorem sym_ρ (h : D.Sound) (hp : Ev (0 < D.ρ x)) :
    ordinary.Sym ⊤ D.ρ x (D.cost x) (D.ρ x) := by
  simpa using sym_pow h hp 1

end Coord

theorem sym_cv {F ι : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Axes F ι]
    {x : ℋ F} {p : F} (hc : Cv x p) {f : F → E} (hf : CAt ⊤ f p) :
    ordinary.Sym ⊤ f x 1 1 :=
  (CvJet.fixed hf hc).sym

theorem sym_periodic {L : ℝ} (hL : 0 < L) {f : ℝ → E}
    (hp : Function.Periodic f L) (hf : COn ⊤ f univ) (t : ℋ ℝ) :
    ordinary.Sym ⊤ f t 1 1 := by
  obtain ⟨k, p, hc⟩ := exists_cv_mod t hL
  simp only [sub_eq_add_neg] at hc
  refine (sym_cv hc (hf p trivial)).translate.congr ?_
  evt []
  refine Eventually.of_forall fun y => ?_
  simpa only [zsmul_eq_mul, Int.cast_neg, neg_mul] using (hp.zsmul (-k) y).symm

/-! ## Vertical integration -/

section Vertical

/-- Vertical primitive from the base (in the low zone). -/
def prim (D : Drum) (f : X 4 → E) (x : X 4) :=
  ∫ w in base D x..D.v x, f (move D x w)

variable {x : X 4} {w : ℝ}

theorem base_in (hd : Small D d) (hx : In D d x) :
    base D x ∈ Ioc (bot D x) (D.lo (D.θ x)) :=
  Ioo_subset_Ioc_self (base_mem hd.toSound hx.pos (hx.lt.le.trans hd.le))

theorem move_path (hd : Small D d) (hx : In D d x)
    (hw : w ∈ uIcc (base D x) (D.v x)) : In D d (move D x w) := by
  obtain ⟨hb, hl⟩ := base_in hd hx
  apply move_in hx
  rw [mem_uIcc] at hw
  price only [hw, hx.bot, hx.hi, hb, hl.trans (hd.lo_le_hi _)]

theorem move_low (hd : Small D d) (hx : In D d x) (hl : low D x)
    (hw : w ∈ uIcc (base D x) (D.v x)) : low D (move D x w) := by
  unfold low at hl
  simp only [low, move, Drum.v_pt, Drum.θ_pt]
  rw [mem_uIcc] at hw
  price only [hw, hl, (base_in hd hx).2]

theorem move_deriv (D : Drum) (x : X 4) (w : ℝ) :
    HasDerivAt (move D x) (axis (X 4) (1 : Fin 4)) w := by
  have ax (i : Fin 3) : axis (X 4) i.succ = X.cons 0 (axis (X 3) i) := by
    ext j
    cases j using Fin.cases <;> simp [axis_pi, Pi.single_apply, (Fin.succ_ne_zero i).symm]
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, ax]
  exact (hasDerivAt_const w (x 0)).xcons ((X.hasDerivAt_time w (D.θ x)).const_add D.o)

theorem along_move (hf : CAt ⊤ f (move D x w)) :
    HasDerivAt (f ∘ move D x) (pd 1 f (move D x w)) w :=
  (hf.diff le_top).hasFDerivAt.comp_hasDerivAt w (move_deriv D x w)

theorem vertical_zero [CompleteSpace E] (hd : Small D d) (hf : COn ⊤ f (zone D d))
    (hl : ∀ x, In D d x → low D x → f x = 0)
    (hz : EqOn (pd 1 f) 0 (zone D d)) :
    EqOn f 0 (zone D d) := by
  intro x hx
  have hder (w) (hw : w ∈ uIcc (base D x) (D.v x)) :
      HasDerivAt (f ∘ move D x) 0 w := by
    have hm := move_path hd hx hw
    have eq : pd 1 f (move D x w) = 0 := hz hm
    rw [← eq]
    exact along_move (hf _ hm)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ => (0 : E))
    hder intervalIntegrable_const
  have hb : f (move D x (base D x)) = 0 :=
    hl _ (move_path hd hx left_mem_uIcc) (by simpa [move, low] using (base_in hd hx).2)
  rw [Function.comp_apply, Function.comp_apply, hb] at he
  simpa [move] using he.symm

theorem prim_reg [CompleteSpace E] (hd : Small D d) (hf : COn ⊤ f (zone D d)) :
    COn ⊤ (prim D f) (zone D d) := by
  intro x hx
  refine contDiffAt_intervalIntegral'
    ((ρ_smooth hd.toSound hx.pos).mul contDiffAt_const) (v_smooth D x)
    (c := fun z => f (move D z.1 z.2)) ?_
  intro w hw
  refine (hf _ (move_path hd hx hw)).chain
    (f := Function.uncurry (move D)) ?_
  unfold Function.uncurry move Drum.pt
  est [θ_smooth D]

theorem vertical_prim [CompleteSpace E] (hd : Small D d) (hf : COn ⊤ f (zone D d)) :
    EqOn (pd 1 (prim D f)) f (zone D d) := by
  intro x hx
  have hf' (w) (hw : w ∈ uIcc (base D x) (D.v x)) : CAt ⊤ (f ∘ move D x) w :=
    (hf _ (move_path hd hx hw)).chain (move_reg D x w)
  have hp := along_move (prim_reg hd hf _ (move_path hd hx right_mem_uIcc))
  have eq : prim D f ∘ move D x =
      fun w => ∫ r in base D x..w, (f ∘ move D x) r := by
    funext w
    simp [prim, move, base, Drum.ρ]
  rw [eq] at hp
  simpa [move] using hp.unique (integral_hasDerivAt hf')

theorem Test.base_sym {x : ℋ (X 4)} (hx : Test D x) (h : D.Sound) :
    ordinary.Sym ⊤ (base D) x (D.cost x) (D.ρ x) := by
  unfold base
  est [sym_ρ h hx.pos]

theorem move_ρ (D : Drum) (x : X 4) (r : ℝ) : D.ρ (move D x r) = D.ρ x :=
  Drum.ρ_pt ..

def vcost (D : Drum) (x : X 4) := Sum.elim (D.cost x) (fun _ : Unit => (D.ρ x)⁻¹)

theorem move_sym {x : ℋ (X 4)} (hx : Test D x) (h : D.Sound) (hf : Size D b f)
    (r : ℋ ℝ) (hr : Ev (r ∈ uIcc (base D x) (D.v x))) :
    ordinary.Sym ⊤ (fun p => f (move D p.1 p.2)) (x, r) (vcost D x) (D.ρ x ^ b) := by
  have hy : Test D (move D x r) := by
    refine ⟨?_, by simpa [move_ρ] using hx.small, hx.time⟩
    evt [hx.loc, hr] with hx hr
    exact move_path (small h) hx hr
  have hs := hf _ hy
  simp only [move_ρ] at hs
  refine hs.comp (f := Function.uncurry (move D)) (x := (x, r))
    (fit_cost hy.pos ((drift_t D x).liftLeft.mask (fun _ _ => trivial)) ?_)
  intro i
  simp only [Function.uncurry, move_ρ]
  simp only [move, Drum.rel_pt]
  cases i using Fin.cases with
  | zero =>
    simp only [X.cons_zero, wt_zero, Real.rpow_one]
    exact .coord_self (Sum.inr ()) (by simp only [vcost, Sum.elim_inr]; dominance +logs [hx.pos])
  | succ i =>
    simp only [X.cons_succ]
    exact (drift_rel hx.pos i.succ).liftLeft.mask (fun _ _ => trivial)

/-- Vertical integration gains one order. -/
theorem Tail.primitive [CompleteSpace E] (hd : Small D d) (hf : Tail D d (b - 1) f) :
    Tail D d b (prim D f) where
  reg := prim_reg hd hf.reg
  zero x hx hl := by
    unfold prim
    have hz (w : ℝ) (hw : w ∈ uIcc (base D x) (D.v x)) :
        f (move D x w) = 0 :=
      hf.zero _ (move_path hd hx hw) (move_low hd hx hl hw)
    rw [intervalIntegral.integral_congr hz]
    simp
  size x hx := by
    refine (Gauge.sym_integral_var (C := vcost D x)
      (hx.base_sym hd.toSound).drift hx.sym_v.drift .refl
      ?_ ((hx.sym_v.sub (hx.base_sym hd.toSound)).val)
      (move_sym hx hd.toSound hf.size)).mono ?_
    · simp only [vcost, Sum.elim_inr]; dominance +logs [hx.pos]
    · dominance +logs [hx.pos]

end Vertical

/-! ## Rays -/

/-- Point on the comoving ray through x, at time s. -/
def ray (D : Drum) (x : X 4) (s : ℝ) :=
  com D.o D.b (x 0) (X.cons s (D.rel x))

def flow (D : Drum) (x : X 4) :=
  X.cons 1 (D.b.κ • (wt D.b * D.rel x))

section Ray

variable (D) (x : X 4) (s : ℝ)

theorem ray_t : ray D x s 0 = s := by simp [ray]

theorem ray_rel : D.rel (ray D x s) = dil D.b (depth D.b (x 0) s) (D.rel x) := by
  simp [Drum.rel, ray, tail_com]

theorem ray_v : D.v (ray D x s) = depth D.b (x 0) s * D.v x := by
  simp [Drum.v, ray_rel]

theorem ray_ray (t : ℝ) : ray D (ray D x s) t = ray D x t := by
  rw [ray, ray_rel, ray_t]
  simp [ray, com, dil_dil (depth_pos _ _ _).le (depth_pos _ _ _).le,
    mul_comm (depth D.b s t), depth_mul]

theorem ray_self : ray D x (x 0) = x := by
  simp [ray, com, Drum.rel]

theorem ray_deriv : HasDerivAt (ray D x) (flow D (ray D x s)) s := by
  unfold ray flow Drum.rel
  rw [← pd_com_time]
  exact ((com_reg _ _ _ _).diff le_top).along_time

theorem ray_reg : CAt ⊤ (Function.uncurry (ray D)) (x, s) := by
  unfold Function.uncurry ray com dil
  simp only [X.cons_zero, X.tail_cons, depth_rpow, Drum.rel]
  est

variable {D}

theorem ray_ρ (h : D.Sound) : D.ρ (ray D x s) = depth D.b (x 0) s * D.ρ x := by
  simp [Drum.ρ, Drum.θ, ray_rel, Weights.rho_adil h.weights (depth_pos _ _ _).le]

variable {x s}

theorem depth_le (h : D.Sound) (hs : s ≤ x 0) : depth D.b (x 0) s ≤ 1 :=
  Real.exp_le_one_iff.mpr (by price only [hs, h.κ_pos])

theorem ray_ρ_le (h : D.Sound) (hs : s ≤ x 0) : D.ρ (ray D x s) ≤ D.ρ x := by
  rw [ray_ρ _ _ h]
  price only [depth_le h hs, h.ρ_nonneg x]

theorem ray_below (h : D.Sound) (C : ℝ)
    (hx : D.v x ≤ D.ρ x * (C - D.ρ (ray D x s) ^ barrierExp D.b)) :
    D.v (ray D x s) ≤ barrier D.b C (D.θ (ray D x s)) := by
  rw [ray_v, barrier, ← Drum.ρ_def]
  nth_rw 1 [ray_ρ _ _ h]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (depth_pos _ _ _).le

theorem below_past (h : D.Sound) (hs : s ≤ x 0) (C : ℝ)
    (hx : D.v x ≤ barrier D.b C (D.θ x)) :
    D.v (ray D x s) ≤ barrier D.b C (D.θ (ray D x s)) := by
  apply ray_below h
  refine hx.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left ?_ _) (h.ρ_nonneg _))
  exact Real.rpow_le_rpow (h.ρ_nonneg _) (ray_ρ_le h hs)
    (Weights.barrierExp_pos h.weights).le

theorem ray_bot (h : D.Sound) (hb : bot D x < D.v x) (s : ℝ) :
    bot D (ray D x s) < D.v (ray D x s) := by
  rw [bot, ray_ρ _ _ h, ray_v, mul_assoc]
  exact mul_lt_mul_of_pos_left hb (depth_pos _ _ _)

theorem In.past (hx : In D d x) (h : D.Sound) (hs : s ≤ x 0) :
    In D d (ray D x s) where
  pos := by rw [ray_ρ _ _ h]; exact mul_pos (depth_pos _ _ _) hx.pos
  lt := (ray_ρ_le h hs).trans_lt hx.lt
  bot := ray_bot h hx.bot s
  hi := below_past h hs _ hx.hi

theorem Test.past {x : ℋ (X 4)} (hx : Test D x) (h : D.Sound)
    {s : ℋ ℝ} (hs : Ev (s ≤ x 0)) : Test D (ray D x s) := by
  constructor
  · evt [hx.loc, hs] with hx hs
    exact hx.past h hs
  · exact squeeze_zero' (Eventually.of_forall fun _ => h.ρ_nonneg _)
      (hs.mono fun hs => ray_ρ_le h hs) hx.small
  · obtain ⟨T, ht⟩ := hx.time
    refine ⟨T, ?_⟩
    evt [ht, hs]
    simpa [ray_t] using hs.trans ht

/-- Far enough to the past, even points perturbed off the zone
give samples inside, by the strict barrier correction. -/
theorem test_far (h : D.Sound) (hx : In D d x) {y : ℋ (X 4)} (cy : Cv y x)
    {s : ℋ ℝ} (hs : Follows s atBot) : Test D (ray D y s) := by
  have ct := cy.post (continuous_apply (0 : Fin 4)).continuousAt
  have cr := cy.post h.ρ_reg.continuous.continuousAt
  have cv := cy.post (v_smooth D x).continuousAt
  have cd : Cv (depth D.b (y 0) s) 0 := by
    have ha : Follows (s - y 0) atBot := by
      obtain ⟨C, hC⟩ := ct.neg.isBoundedUnder_le
      simp only [sub_eq_add_neg]
      exact tendsto_atBot_add_right_of_ge' _ C hs hC
    exact Real.tendsto_exp_atBot.comp (ha.const_mul_atBot h.κ_pos)
  have cz : Cv (D.ρ (ray D y s)) 0 := by simpa [ray_ρ _ _ h] using cd.mul cr
  have hp := Weights.barrierExp_pos h.weights
  have cz' : Cv (D.ρ (ray D y s) ^ barrierExp D.b) 0 := by
    simpa [Real.zero_rpow hp.ne'] using cz.rpow_const (.inr hp.le)
  have hv : D.v x < D.ρ x * (D.upper - 0) := by simpa using hx.upper
  have hb : Ev (bot D y < D.v y) := (cr.mul_const _).eventually_lt cv hx.bot
  have ha : Ev (D.v y < D.ρ y * (D.upper - D.ρ (ray D y s) ^ barrierExp D.b)) :=
    cv.eventually_lt (cr.mul (cz'.const_sub _)) hv
  refine ⟨?_, cz, 0, ?_⟩
  · evt [hb, ha, cr.ev (eventually_gt_nhds hx.pos), cz.ev (eventually_lt_nhds h.tail_pos)]
      with hb ha hr hz
    refine ⟨?_, hz, ray_bot h hb s, ray_below h _ ha.le⟩
    rw [ray_ρ _ _ h]
    exact mul_pos (depth_pos _ _ _) hr
  · simpa [ray_t] using hs.ev (eventually_le_atBot 0)

def rcost (D : Drum) (x : X 4) := Sum.elim (D.cost x) (fun _ : Unit => (1 : ℝ))

theorem drift_s (D : Drum) (y : ℋ (X 4)) (s : ℋ ℝ) :
    ordinary.Drift ⊤ Prod.snd (y, s) (rcost D y) 1 :=
  .coord_self (Sum.inr ()) (by simp only [rcost, Sum.elim_inr]; dominance)

theorem drift_yt (D : Drum) (y : ℋ (X 4)) (s : ℋ ℝ) :
    ordinary.Drift ⊤ (fun p => p.1 0) (y, s) (rcost D y) 1 :=
  .coord_self (Sum.inl 0) (by simp only [rcost, Sum.elim_inl, cost0]; dominance)

theorem sym_exp {P ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [Axes P ι]
    {x : ℋ P} {c : ℋ (ι → ℝ)} {p : ℋ (P → ℝ)} (hp : ordinary.Drift ⊤ p x c 1) (b : ℝ) :
    ordinary.Sym ⊤ (fun y => Real.exp (b * p y)) x c (Real.exp (b * p x)) := by
  have hm : ordinary.Drift ⊤ (fun y => b * p y) x c 1 :=
    hp.clm (b • ContinuousLinearMap.id ℝ ℝ)
  exact hm.exp (by dominance)

/-- Ray evaluation, jointly in the base point and ray time, respects scales. -/
theorem ray_fit (h : D.Sound) {y : ℋ (X 4)} {s : ℋ ℝ} (ht : Test D (ray D y s)) :
    ordinary.Fits ⊤ (fun p => ray D p.1 p.2) (y, s) (rcost D y) (D.cost (ray D y s)) := by
  have hp : Ev (0 < D.ρ y) := by
    evt [ht.pos] with hp
    rw [ray_ρ _ _ h] at hp
    exact pos_of_mul_pos_right hp (depth_pos _ _ _).le
  have hv := ht.v_dom
  simp only [ray_v, ray_ρ _ _ h] at hv
  have hd : Ev (0 < depth D.b (y 0) s) := .all (depth_pos _ _ _)
  have hv' : ordinary.Dom (D.v y) (D.ρ y) := by dominance +logs
  refine fit_cost ht.pos (by simpa only [ray_t] using drift_s D y s) ?_
  intro i
  have hx : ordinary.Sym ⊤ (fun p => D.rel p.1 i) (y, s) (rcost D y)
      (D.ρ y ^ wt D.b i) :=
    ((drift_rel hp i).sym (h.rel_dom hv' i)).liftLeft.mask (fun _ _ => trivial)
  have he : ordinary.Sym ⊤ (fun p => depth D.b (p.1 0) p.2 ^ wt D.b i)
      (y, s) (rcost D y) (depth D.b (y 0) s ^ wt D.b i) := by
    simp only [depth_rpow]
    exact sym_exp ((drift_s D y s).sub (drift_yt D y s)) _
  simp only [ray_rel, dil_apply, ray_ρ _ _ h]
  exact ((he.mul hx).mono (by dominance +logs)).drift

/-- Source on a ray, weighted for the retarded equation. -/
def source (D : Drum) (b : ℝ) (f : X 4 → E) (x : X 4) (s : ℝ) :=
  Real.exp (-(b * D.b.κ) * s) • f (ray D x s)

def scale (D : Drum) (b : ℝ) (x : X 4) :=
  Real.exp (-(b * D.b.κ) * x 0) * D.ρ x ^ b

/-- The source for the retarded ODE. Target size depends on the base point
but crucially not on ray time. Applies even if the base point isn't in the zone. -/
theorem src_sym (h : D.Sound) {y : ℋ (X 4)} {s : ℋ ℝ} (ht : Test D (ray D y s))
    (hf : Size D b f) :
    ordinary.Sym ⊤ (Function.uncurry (source D b f)) (y, s) (rcost D y) (scale D b y) := by
  refine ((sym_exp (drift_s D y s) (-(b * D.b.κ))).smul
    ((ray_fit h ht).postSym (hf _ ht))).mono ?_
  have hp := ht.pos
  simp only [ray_ρ _ _ h, scale, depth] at hp ⊢
  apply Gauge.Dom.of_le
  evt [hp]
  have hp' := pos_of_mul_pos_right hp (Real.exp_pos _).le
  have e : -(b * D.b.κ) * s + D.b.κ * (s - y 0) * b = -(b * D.b.κ) * y 0 := by ring
  rw [Real.mul_rpow (Real.exp_pos _).le hp'.le, ← Real.exp_mul,
      ← mul_assoc, ← Real.exp_add, Real.norm_eq_abs, e]

end Ray

theorem bounded_above_cases {s : ℋ ℝ} {t : ℝ} (hs : Ev (s ≤ t)) :
    (∃ u ≤ t, Cv s u) ∨ Follows s atBot := by
  by_cases h : ∃ C : ℝ, Ev (C ≤ s)
  · obtain ⟨C, hc⟩ := h
    obtain ⟨u, hu, hcu⟩ := exists_cv_mem isCompact_Icc (hc.and hs)
    exact .inl ⟨u, hu.2, hcu⟩
  · right
    refine tendsto_atBot.mpr fun C => ?_
    have hn : Ev (¬ C ≤ s) := Ev.not_iff.mpr fun hc => h ⟨_, hc⟩
    exact hn.mono fun hz => le_of_not_ge hz

/-- Past regularity of the source from the near/far dichotomy.
Uniform through the past on a (standard, order-dependent) neighbourhood despite
the narrowing zone; use the compactness criterion in `Ode.pastReg_from_tests`. -/
theorem src_reg (hd : Small D d) (hf : Tail D d b f) {x : X 4} (hx : In D d x) :
    Ode.PastReg ⊤ (source D b f) x (x 0) := by
  apply Ode.pastReg_from_tests
  intro y s cy hs
  rcases bounded_above_cases hs with ⟨t, ht, cs⟩ | hfar
  · apply sym_cv (cy.prodMk_nhds cs)
    have hr : CAt ⊤ (fun z : X 4 × ℝ => f (ray D z.1 z.2)) (x, t) :=
      (hf.reg _ (hx.past hd.toSound ht)).chain
        (f := Function.uncurry (ray D)) (x := (x, t)) (ray_reg D x t)
    unfold Function.uncurry source
    est
  · have hq := src_sym hd.toSound (test_far hd.toSound hx cy hfar) hf.size
    have cr := cy.post hd.ρ_reg.continuous.continuousAt
    have pw (a : ℝ) : Cv (D.ρ y ^ a) (D.ρ x ^ a) := cr.rpow_const (.inl hx.pos.ne')
    have ct := cy.post (continuous_apply (0 : Fin 4)).continuousAt
    have cq : Cv (scale D b y) (scale D b x) := (ct.const_mul _).rexp.mul (pw b)
    refine (hq.mono cq.dom).cost ?_
    rintro (i | _)
    · simp only [rcost, Sum.elim_inl, Pi.one_apply, Drum.cost_rpow]
      exact (pw _).dom
    · simp only [rcost, Sum.elim_inr, Pi.one_apply]
      dominance

/-! ## The indicial problem -/

/-- Parameters at a fixed station (for either of the two operators). -/
structure Setup (D : Drum) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  sound : D.Sound
  L : ℝ
  β : ℝ
  z : ℂ
  period_pos : 0 < L
  gain : 0 < β
  norm_z : 1 ≤ ‖z‖
  P : (X 4 → E) → X 4 → E
  cross : ℝ → ℝ
  R : ℝ → E →L[ℝ] E
  rate : ℝ
  form : OpForm D L β rate P cross R

namespace Setup

variable [CompleteSpace E] (S : Setup D E)

/-- First order factor. -/
def A (f : X 4 → E) (x : X 4) :=
  fderiv ℝ f x (flow D x) - S.R (x 0) (f x)

/-- Indicial operator. -/
def I (f : X 4 → E) (x : X 4) :=
  S.cross (x 0) • pd 1 (S.A f) x

/-- After exponential weighting the ODEs on the rays are stable. -/
def High (b : ℝ) := S.rate < b * D.b.κ

variable {S} in
theorem High.mono (h : S.High a) (le : a ≤ b) : S.High b :=
  lt_of_lt_of_le h (mul_le_mul_of_nonneg_right le S.sound.κ_pos.le)

/-! ### Shift to stable -/

/-- Generator after conjugating by the principal exponential weight. -/
def B (b t : ℝ) :=
  S.R t - (b * D.b.κ) • ContinuousLinearMap.id ℝ E

theorem R_reg (t : ℝ) : CAt ⊤ S.R t := S.form.smoothR t trivial

theorem B_reg (b t : ℝ) : CAt ⊤ (S.B b) t :=
  (S.R_reg t).sub contDiffAt_const

theorem B_apply (b t : ℝ) (x : E) : S.B b t x = S.R t x - (b * D.b.κ) • x := rfl

theorem prop_shift (b s t : ℝ) : Ode.prop (S.B b) s t =
    Real.exp (-(b * D.b.κ) * (t - s)) • Ode.prop S.R s t := by
  ext x
  let k := -(b * D.b.κ)
  let y (t : ℝ) := Real.exp (k * (t - s)) • Ode.prop S.R s t x
  have hr u : Ode.Coeff S.R s u := fun r _ => (S.R_reg r).lower (l := 0) le_top
  have hb : Ode.Coeff (S.B b) s t := fun r _ => (S.B_reg b r).lower (l := 0) le_top
  have hy (u : ℝ) : HasDerivAt y (S.B b u (y u)) u := by
    have he := (((hasDerivAt_id' u).sub_const s).const_mul k).exp
    refine (he.smul ((hr u).hasDerivAt_apply x)).congr_deriv ?_
    simp only [B_apply, y, map_smul, k]
    module
  have he := hb.eq_prop_apply (fun u _ => (hy u).hasDerivWithinAt)
  have ys : y s = x := by simp [y]
  rw [ys] at he
  exact he.symm

theorem ustable (hb : S.High b) (t : ℋ ℝ) : Ode.UStable ordinary (S.B b) t := by
  refine ⟨.all (fun r _ => (S.B_reg b r).lower le_top),
    _, sub_pos.mpr hb, fun r _ s hs => ?_⟩
  obtain ⟨C, hc⟩ := S.form.growth
  refine ⟨C, ?_⟩
  evt [hs]
  rw [S.prop_shift, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (hc _ _ hs) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, ← Real.exp_add, abs_of_pos (Real.exp_pos _)]
  rw [← add_mul, neg_sub, neg_add_eq_sub]

theorem stable (hb : S.High b) (t : ℝ) : Ode.Stable (S.B b) t :=
  Ev.const_iff.mp (S.ustable hb t).stable

theorem B_sym (b : ℝ) (s : ℋ ℝ) : ordinary.Sym ⊤ (S.B b) s 1 1 :=
  sym_periodic S.period_pos (fun t => by rw [B, B, S.form.echoR t]) (fun _ _ => S.B_reg b _) s

theorem B_past (b : ℝ) (x : X 4) (t : ℝ) :
    Ode.PastReg ⊤ (fun _ => S.B b) x t := by
  refine Ode.pastReg_from_tests (fun {y s} _ _ =>
    (S.B_sym b s).comp (f := Prod.snd) (x := (y, s)) ?_)
  exact (show ordinary.Drift ⊤ Prod.snd (y, s) 1 1 from
    .coord_self (Sum.inr ()) (by simp only [Pi.one_apply]; dominance)).fits_one

/-! ### Solving A -/

/-- Invert A by a retarded integral on each ray. -/
def lift (b : ℝ) (f : X 4 → E) (x : X 4) :=
  Real.exp (b * D.b.κ * x 0) • Ode.ret (S.B b) (source D b f x) (x 0)

theorem diag_fit {x : ℋ (X 4)} (hp : Ev (0 < D.ρ x)) :
    ordinary.Fits ⊤ (fun y : X 4 => (y, y 0)) x (D.cost x) (rcost D x) := by
  apply Gauge.Fits.of_inv
  rintro (i | _)
  · refine Gauge.Drift.coord_self i ?_
    simp only [rcost, Sum.elim_inl, Drum.cost_rpow]
    dominance +logs
  · simp only [rcost, Sum.elim_inr, inv_one]
    exact drift_t D x

omit [CompleteSpace E] in
theorem upast {F : ℋ (X 4 → ℝ → E)} {x : ℋ (X 4)} {s : ℋ ℝ} (h : Ev (Ode.PastReg ⊤ F x s)) :
    Ode.UPastReg ⊤ F x s :=
  fun _ _ => h.mono fun h n _ => h n le_top

theorem derivative_source (b : ℝ) {x : X 4} {s : ℝ}
    (hf : CAt ⊤ f (ray D x s)) :
    HasDerivAt (source D b f x)
      (S.B b s (source D b f x s) +
        Real.exp (-(b * D.b.κ) * s) • S.A f (ray D x s)) s := by
  have he := ((hasDerivAt_id' s).const_mul (-(b * D.b.κ))).exp
  have hy := (hf.diff le_top).hasFDerivAt.comp_hasDerivAt s (ray_deriv D x s)
  refine (he.smul hy).congr_deriv ?_
  simp only [B_apply, A, source, ray_t, map_smul, Function.comp_apply]
  module

section Lift

variable (hd : Small D d) (hb : S.High b) (hf : Tail D d b f)
include hd hb hf

theorem lift_reg : COn ⊤ (S.lift b f) (zone D d) := by
  intro x hx
  have hr := ((S.stable hb _).pastReg (B := fun _ : X 4 => S.B b) (p := x)
    le_top (S.B_past b x _) (src_reg hd hf hx)).cat
  have hk := hr.chain (f := fun y : X 4 => (y, y 0)) (x := x) (by est)
  exact (show CAt ⊤ (fun y : X 4 => Real.exp (b * D.b.κ * y 0)) x from by est).smul hk

theorem lift_tail : Tail D d b (S.lift b f) where
  reg := S.lift_reg hd hb hf
  size x hx := by
    have up : Ode.UPastReg ⊤ (source D b f) x (x 0) :=
      upast ((hx.in_zone hd.pos).mono fun hz => src_reg hd hf hz)
    have hu := (S.ustable hb (x 0)).sym_ret (L := fun _ => S.B b) (p := x)
      le_top (upast (.all (S.B_past b _ _))) up fun s hs =>
        ⟨((drift_s D x s).fits_one.postSym (S.B_sym b s)).drift,
          src_sym S.sound (hx.past S.sound hs) hf.size⟩
    refine ((sym_exp (drift_t D x) (b * D.b.κ)).smul
      ((diag_fit hx.pos).postSym hu)).mono ?_
    unfold scale
    simp only [← mul_assoc, neg_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    dominance
  zero x hx hl := by
    have hs := (src_reg hd hf hx).past
    suffices he : (0 : E) = Ode.ret (S.B b) (source D b f x) (x 0) by
      simp [lift, ← he]
    apply (S.stable hb _).eq_ret (y := fun _ => 0) hs
    · intro s hs
      have hz := hf.zero _ (hx.past S.sound hs) (below_past S.sound hs _ hl)
      simpa [source, hz] using hasDerivWithinAt_const s (Iic (x 0)) (0 : E)
    · exact ⟨0, by simp⟩

theorem A_lift : EqOn (S.A (S.lift b f)) f (zone D d) := by
  intro x hx
  have he : source D b (S.lift b f) x = Ode.ret (S.B b) (source D b f x) := by
    funext s
    have hh : source D b f (ray D x s) = source D b f x := by
      funext t; simp only [source, ray_ray]
    rw [source, lift, hh, ray_t, smul_smul, ← Real.exp_add, neg_mul, neg_add_cancel,
      Real.exp_zero, one_smul]
  have hra := S.derivative_source b (S.lift_reg hd hb hf (ray D x (x 0))
    (by simpa only [ray_self] using hx))
  rw [he, ray_self] at hra
  have hc := add_left_cancel (hra.unique ((S.stable hb _).hasDerivAt (src_reg hd hf hx).past))
  rw [source, ray_self] at hc
  exact smul_right_injective _ (Real.exp_pos _).ne' hc

theorem unique_A (hz : EqOn (S.A f) 0 (zone D d)) :
    EqOn f 0 (zone D d) := by
  intro x hx
  have hp : Ode.Past (fun _ => (0 : E)) (x 0) := ⟨fun _ _ => contDiffAt_const, 0, by simp⟩
  have he : source D b f x (x 0) = Ode.ret (S.B b) (fun _ => 0) (x 0) := by
    refine (S.stable hb _).eq_ret hp ?_ (src_reg hd hf hx).past.2
    intro s hs
    have hy := In.past hx S.sound hs
    simpa [hz hy] using (S.derivative_source b (hf.reg _ hy)).hasDerivWithinAt
      (s := Iic (x 0))
  simpa [Ode.ret, source, ray_self, smul_eq_zero] using he

end Lift

/-! ### Bijectivity -/

section Algebra
variable {s : Set (X 4)}

theorem A_reg_at {n : ℕ∞} {x : X 4} (hf : CAt (n+1) f x) : CAt n (S.A f) x := by
  unfold A flow Drum.rel
  est [S.R_reg]

theorem A_reg (hf : COn ⊤ f s) : COn ⊤ (S.A f) s :=
  fun x hx => S.A_reg_at (hf x hx)

theorem I_reg (hf : COn ⊤ f s) : COn ⊤ (S.I f) s := by
  intro x hx
  unfold I
  est [S.A_reg hf x hx, S.form.smooth (x 0) trivial]

theorem A_congr (hs : thick s) (hf : COn ⊤ f s) (hg : COn ⊤ g s) (he : EqOn f g s) :
    EqOn (S.A f) (S.A g) s := by
  intro x hx
  unfold A
  simp only [he hx, fderiv_eq_sum, fun i => hs.pd hf hg he i hx]

theorem I_congr (hs : thick s) (hf : COn ⊤ f s) (hg : COn ⊤ g s) (he : EqOn f g s) :
    EqOn (S.I f) (S.I g) s := by
  intro x hx
  rw [I, I, hs.pd (S.A_reg hf) (S.A_reg hg) (S.A_congr hs hf hg he) 1 hx]

theorem I_smul (r : ℝ) (f : X 4 → E) : S.I (r • f) = r • S.I f := by
  have he : S.A (r • f) = r • S.A f := by
    funext x
    simp [A, fderiv_const_smul_field, smul_sub]
  funext x
  simp only [Pi.smul_apply, I, he, pd, fderiv_const_smul_field, smul_apply]
  module

theorem I_sub (hs : thick s) (hf : COn ⊤ f s) (hg : COn ⊤ g s) :
    EqOn (S.I (f - g)) (S.I f - S.I g) s := by
  have ha : EqOn (S.A (f - g)) (fun x => S.A f x - S.A g x) s := by
    intro x hx
    simp only [A, Pi.sub_apply, map_sub,
      fderiv_sub ((hf x hx).diff le_top) ((hg x hx).diff le_top),
      sub_apply]
    abel
  have hr : COn ⊤ (f - g) s := fun x hx => (hf x hx).sub (hg x hx)
  intro x hx
  have he := hs.pd (S.A_reg hr) (fun y hy => (S.A_reg hf y hy).sub (S.A_reg hg y hy)) ha 1 hx
  rw [pd_sub _ ((S.A_reg hf x hx).diff le_top) ((S.A_reg hg x hx).diff le_top)] at he
  simp only [I, Pi.sub_apply, he, smul_sub]

theorem zeros (hf : Tail D d b f) {x : X 4} (hx : In D d x) (hl : low D x) :
    S.A f x = 0 ∧ S.I f x = 0 := by
  have ha : S.A 0 = 0 := by funext; simp [A]
  have hi : S.I 0 = 0 := by funext; simp [I, ha, pd]
  let s := {x | In D d x ∧ low D x}
  have hr : COn ⊤ f s := fun y hy => hf.reg y hy.1
  have he : EqOn f 0 s := fun y hy => hf.zero y hy.1 hy.2
  have hs := thick_low (d := d) S.sound
  have h0 : COn ⊤ (0 : X 4 → E) s := fun _ _ => contDiffAt_const
  rw [S.A_congr hs hr h0 he ⟨hx, hl⟩, S.I_congr hs hr h0 he ⟨hx, hl⟩, ha, hi]
  exact ⟨rfl, rfl⟩

theorem inject_zero (hd : Small D d) (hb : S.High b) (hf : Tail D d b f)
    (hz : EqOn (S.I f) 0 (zone D d)) : EqOn f 0 (zone D d) := by
  apply S.unique_A hd hb hf
  refine vertical_zero hd (S.A_reg hf.reg) (fun _ hx hl => (S.zeros hf hx hl).1) ?_
  intro x hx
  exact (smul_eq_zero.mp (hz hx)).resolve_left (S.form.pos _).ne'

theorem inject (hd : Small D d) (hb : S.High b) (hf : Tail D d b f) (hg : Tail D d b g)
    (he : EqOn (S.I f) (S.I g) (zone D d)) : EqOn f g (zone D d) := by
  have hz : EqOn (S.I (f - g)) 0 (zone D d) :=
    (S.I_sub (thick_zone S.sound) hf.reg hg.reg).trans (fun _ hx => sub_eq_zero.mpr (he hx))
  exact fun _ hx => sub_eq_zero.mp (S.inject_zero hd hb (hf.sub hg) hz hx)

theorem div_cross (hf : Tail D d b f) :
    Tail D d b (fun x => (S.cross (x 0))⁻¹ • f x) := by
  have hr : COn ⊤ (fun t => (S.cross t)⁻¹) univ :=
    fun t _ => (S.form.smooth t trivial).inv (S.form.pos t).ne'
  refine ⟨?_, ?_, ?_⟩
  · exact fun x hx => ((hr _ trivial).chain (f := fun y : X 4 => y 0) (by est)).smul (hf.reg x hx)
  · intro x hx hl; simp [hf.zero x hx hl]
  · intro x hx
    have h := sym_periodic S.period_pos (by intro t; simp only [S.form.periodic t]) hr (x 0)
    exact (((drift_t D x).fits_one.postSym h).smul (hf.size x hx)).mono (by dominance)

theorem onto (hd : Small D d) (hb : S.High b) (hf : Tail D d (b - 1) f) :
    ∃ u, Tail D d b u ∧ EqOn (S.I u) f (zone D d) := by
  have hg := S.div_cross hf
  have hp := hg.primitive hd
  have hu := S.lift_tail hd hb hp
  refine ⟨_, hu, ?_⟩
  intro x hx
  have he := (thick_zone S.sound).pd (S.A_reg hu.reg) hp.reg (S.A_lift hd hb hp) 1 hx
  rw [I, he, vertical_prim hd hg.reg hx]
  exact smul_inv_smul₀ (S.form.pos _).ne' _

end Algebra

end Setup

/-! ## Error gain, using normalized comoving shells -/

section Normalize

/-- Reference time chosen so the depth at x is the x-radius. -/
structure Ref (D : Drum) (x : ℋ (X 4)) (r : ℋ ℝ) : Prop extends Test D x where
  sound : D.Sound
  depth_eq : Ev (depth D.b r (x 0) = D.ρ x)

variable {x : ℋ (X 4)} {r : ℋ ℝ}

theorem Test.ref (hx : Test D x) (h : D.Sound) : ∃ r : ℋ ℝ, Ref D x r :=
  ⟨x 0 - Real.log (D.ρ x) / D.b.κ, hx, h, hx.pos.mono (fun hp => h.depth_shift hp _)⟩

theorem Ref.bounds (hr : Ref D x r) :
    ordinary.Dom (X.tail (uncom D.o D.b r x)) 1 ∧
      ordinary.Dom (1 : ℋ ℝ) ‖X.tail (X.tail (uncom D.o D.b r x))‖ :=
  Drum.box_bounds (D := D) (Ev.all hr.sound) ⟨_, Ev.all rfl⟩ hr.depth_eq hr.toTest.v_dom

theorem Ref.bound (hr : Ref D x r) (i : Fin 3) :
    ordinary.Dom (uncom D.o D.b r x i.succ) 1 :=
  hr.bounds.1.clm (Axes.coord i)

theorem Ref.cost (hr : Ref D x r) (i : Fin 4) :
    Ev (X.cons 1 (fun j => depth D.b r (x 0) ^ (-wt D.b j)) i = D.cost x i) := by
  evt [hr.depth_eq] with he
  rw [he, Drum.cost]

theorem Ref.to_fit (hr : Ref D x r) :
    ordinary.Fits ⊤ (uncom D.o D.b r) x (D.cost x) 1 :=
  ((uncom_drift D.o D.b r hr.bound).cost
    (fun i => Gauge.Dom.refl.congr_right (hr.cost i))).fits_one

theorem Ref.pull (hr : Ref D x r) (hf : Size D b f) :
    ordinary.Sym ⊤ (f ∘ com D.o D.b r) (uncom D.o D.b r x) 1 (D.ρ x ^ b) := by
  refine Gauge.Sym.comp ?_ (com_fits D.o D.b r hr.bound)
  simp only [com_uncom, time_uncom]
  exact (hf x hr.toTest).cost fun i => Gauge.Dom.refl.congr (hr.cost i)

end Normalize

namespace Setup

variable [CompleteSpace E] (S : Setup D E)

def err (r : ℝ) := opError D S.cross S.R r S.P

def leading (r : ℝ) (f : X 4 → E) :=
  pd 1 (advect S.R (f ∘ com D.o D.b r))

/-- Return operator values from normalized coordinates. -/
def back (r : ℝ) (f : X 4 → E) (x : X 4) :=
  S.cross (x 0) • (depth D.b r (x 0) ^ (-1 : ℝ)) • f (uncom D.o D.b r x)

theorem back_add (r : ℝ) (f : X 4 → E) (x : X 4) :
    S.back r (S.err r f) x + S.back r (S.leading r f) x = S.P f x := by
  simp only [back, ← smul_add, err, opError, leading, sub_add_cancel, time_uncom, com_uncom,
    Real.rpow_neg_one, smul_smul]
  rw [mul_assoc, ← mul_div_assoc, inv_mul_cancel₀ (depth_ne _ _ _),
    one_div, mul_inv_cancel₀ (S.form.pos _).ne', one_smul]

section Leading
variable {x y : X 4} {r : ℝ}

theorem adv_eq (hf : CAt 1 f (com D.o D.b r y)) :
    advect S.R (f ∘ com D.o D.b r) y = S.A f (com D.o D.b r y) := by
  unfold advect A Function.comp
  rw [pd_chain _ (hf.diff le_rfl) ((com_reg _ _ _ _).diff le_top), pd_com_time, time_com]
  rfl

theorem leading_eq (hf : CAt 2 f (com D.o D.b r y)) :
    S.leading r f y = depth D.b r (y 0) • pd 1 (S.A f) (com D.o D.b r y) := by
  have hc := com_reg D.o D.b r y
  have he : advect S.R (f ∘ com D.o D.b r) =ᶠ[𝓝 y] fun z => S.A f (com D.o D.b r z) := by
    filter_upwards [hc.continuousAt.eventually (hf.eventually (by simp))] with z hz
    exact S.adv_eq (CAt.lower hz (by decide))
  have ha : CAt 1 (S.A f) (com D.o D.b r y) := S.A_reg_at hf
  unfold leading pd
  rw [he.fderiv_eq]
  rw [← pd, pd_chain _ (ha.diff le_rfl) (hc.diff le_top)]
  have hc' : pd 1 (com D.o D.b r) y = depth D.b r (y 0) • axis (X 4) (1 : Fin 4) := by
    rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, pd_com_succ]
    funext i
    simp [axis_pi, Pi.single_apply]
  rw [hc', map_smul]

theorem back_error (r : ℝ) (hf : CAt 2 f x) :
    S.back r (S.err r f) x = (S.P f - S.I f) x := by
  rw [Pi.sub_apply, ← S.back_add r f]
  suffices h : S.back r (S.leading r f) x = S.I f x by rw [h, add_sub_cancel_right]
  rw [back, S.leading_eq (by simpa using hf), com_uncom, time_uncom, Real.rpow_neg_one,
    inv_smul_smul₀ (depth_ne _ _ _)]
  rfl

end Leading

variable {x : ℋ (X 4)} {r : ℋ ℝ}

theorem back_sym (hr : Ref D x r) {F : ℋ (X 4 → E)}
    (hf : ordinary.Sym ⊤ F (uncom D.o D.b r x) 1 (D.ρ x ^ b)) :
    ordinary.Sym ⊤ (S.back r F) x (D.cost x) (D.ρ x ^ (b-1)) := by
  have ht := (drift_t D x).fits_one
  have hc := ht.postSym (sym_periodic S.period_pos S.form.periodic S.form.smooth (x 0))
  have hd := ht.postSym (sym_depth ordinary D.b r (x 0) (-1))
  refine (hc.smul (hd.smul (hr.to_fit.postSym hf))).mono ?_
  dominance +logs [hr.depth_eq, hr.toTest.pos]

theorem err_sym (hr : Ref D x r) (hf : Size D b f) :
    ordinary.Sym ⊤ (S.err r f) (uncom D.o D.b r x) 1 (D.ρ x ^ (b + S.β)) := by
  have cs : Cv (depth D.b r (x 0)) 0 := hr.small.congr_ev (hr.depth_eq.mono fun h => h.symm)
  refine (S.form.indicial (ref := r) (x := uncom D.o D.b r x)
    (by simpa using cs) hr.bounds.1 hr.bounds.2 ?_ (hr.pull hf)).mono ?_
  · evt [hr.loc] with hx
    simpa using (hx.mem (small S.sound)).1
  · simp only [time_uncom]
    dominance +logs [hr.depth_eq, hr.toTest.pos]

theorem size_error (hf : Size D b f) : Size D (b + S.β - 1) (S.P f - S.I f) := by
  intro x hx
  obtain ⟨r, hr⟩ := hx.ref S.sound
  refine (S.back_sym hr (S.err_sym hr hf)).congr ?_
  have hc : Ev (CAt 2 f x) := (hf x hx).uc 2 le_top
  evt [hc]
  filter_upwards [hc.eventually (by simp)] with y hy
  exact (S.back_error r hy).symm

theorem leading_sym (hr : Ref D x r) (hf : Size D b f) :
    ordinary.Sym ⊤ (S.leading r f) (uncom D.o D.b r x) 1 (D.ρ x ^ b) := by
  let y : ℋ (X 4) := uncom D.o D.b r x
  have hc := sym_periodic S.period_pos S.form.echoR S.form.smoothR (y 0)
  have dt : ordinary.Drift ⊤ (fun p : X 4 => p 0) y 1 1 :=
    .coord_self (0 : Fin 4) (by simp only [Pi.one_apply]; dominance)
  have hc' := dt.fits_one.postSym hc
  have hu := hr.pull hf
  unfold leading advect
  dsimp only [y] at hc'
  est

theorem size_P (hf : Size D b f) : Size D (b - 1) (S.P f) := by
  intro x hx
  obtain ⟨r, hr⟩ := hx.ref S.sound
  have he := S.back_sym hr (S.err_sym hr hf)
  have hl := S.back_sym hr (S.leading_sym hr hf)
  have le : b-1 ≤ b+S.β-1 := by price only [S.gain]
  refine ((he.mono (order_dom hx (.all le))).add hl).congr ?_
  evt []
  exact Eventually.of_forall fun y => (S.back_add r f y).symm

/-- Improvement when the P defect is flat. -/
theorem improve (hd : Small D d) (hb : S.High b) (hf : Tail D d b f)
    (hp : Size D (b + S.β - 1) (S.P f)) :
    Tail D d (b + S.β) f := by
  have hi : Tail D d (b + S.β - 1) (S.I f) := by
    refine ⟨S.I_reg hf.reg, fun _ hx hl => (S.zeros hf hx hl).2, ?_⟩
    intro x hx
    have hs := (hp x hx).sub (S.size_error hf.size x hx)
    simpa only [Pi.sub_apply, sub_sub_cancel] using! hs
  have hle : b ≤ b + S.β := le_add_of_nonneg_right S.gain.le
  obtain ⟨u, hu, he⟩ := S.onto hd (hb.mono hle) hi
  exact hu.congr hd hf.reg (S.inject hd hb (hu.mono hle) hf he)

end Setup

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.PBH.Indix
