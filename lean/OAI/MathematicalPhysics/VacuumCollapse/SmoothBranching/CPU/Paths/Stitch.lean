module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.Trace
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.PacketDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths.LensCost
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Pass.Image
import Mathlib.MeasureTheory.Group.Integral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.LocalTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Budget.Average

/-!
# Stitching a grid

Set up shots robust to moving endpoints of any piece of the grid.
The chain on an initial piece has an output field; to cut this again
at a fixed intermediate grid time, we just use the spatial sending
operation on the output slice.

This file includes estimates for these operations, using the
protection (sharp engine cost) available on exterior segments of
the chain.

On a piece of grid marked out as a passage:
* `Crossing` stores kernel data.
* `Scoped`: the crossing has an image, the grid centers are exact.
* `Scheduled`: the masks match that image (plus an extra clip).
* `Carries`: the model message matches the output.

This is set up for both sending from the left end (`launch`)
and interior crossings (`transmit`). We can match the output
at every cut, including the final one. Thus we can induct on
passages:
* provided our message remains moderate and continuous,
  we can go from one crossing to the next, matching if
  we use the price and the refraction law (`Screen`; at
  the junction the two chart coordinates differ by a shift);
* with a lens gain hypothesis, transverse estimates on the
  message (`Clear`) also continue to hold, at a given cost.
  There's a local version (for label-local gains) as well.

Ch, Ci6.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll Ultra.Grow Ultra.UPar

open Ultra Param Ch EAlg
open MeasureTheory _root_.Set
open scoped _root_.Matrix Matrix.Norms.Elementwise
  FastInstances FastInstances.Elementwise FastInstances.Normed

sb_fix_matrix

local notation "ly" => Budget.level YY

/-! ## Splitting -/

section

-- Segment notation: fixed endpoints replaced by s,t.

def spanGrid (G : Grid) (i j : ℕ) (s t : ℝ) : Grid :=
  (G.sub i j).ends s t

variable {G : Grid} {i j k : ℕ} {s t : ℝ} {F : Sym} {M : Masks}

private theorem chain_congr (G H : Grid)
    (hl : G.lo = H.lo) (hr : G.hi = H.hi)
    (h : ∀ a ∈ Icc G.lo G.hi, G.time a = H.time a) (imp : Bool) :
    F.chain M imp G = F.chain M imp H := by
  unfold Sym.chain
  rw [← hl, ← hr]
  apply SpK.stack_congr
  intro i hi
  obtain ⟨il, ir⟩ := Finset.mem_Ico.mp hi
  unfold Sym.step Grid.pulse
  rw [hl, h i ⟨il, ir.le⟩, h (i+1) ⟨Nat.le_succ_of_le il, ir⟩]

set_option backward.isDefEq.respectTransparency.types false in
private theorem split_chain (ij : i < j) (jk : j < k)
    (h : F.Nice M true (spanGrid G i k s t)) :
    F.chain M true (spanGrid G i k s t) =
      (F.chain M false (spanGrid G j k (G.time j) t)).comp
        (F.chain M true (spanGrid G i j s (G.time j))) := by
  rw [h.join ij jk]
  congr 1 <;> (apply chain_congr; rfl; rfl) <;> intro a ha <;>
    simp only [Grid.sub_lo, Grid.sub_hi, Grid.ends_lo, Grid.ends_hi, Grid.sub_time,
      spanGrid, Grid.ends_time, mem_Icc] at ha ⊢
  · simp only [(ij.trans_le ha.1).ne', ite_false]
    by_cases ha : a = j
    · rw [ha, ite_eq_left rfl, ite_eq_right jk.ne]
    rw [ite_eq_right ha]
  · rw [ite_eq_right (ha.2.trans_lt jk).ne]
    by_cases ha : a = j
    · rw [ha, ite_eq_left rfl]
    rw [ite_eq_right ha]

end

/-- Field of a shot after an initial segment. -/
def Shot.out (D : Shot) (M : Masks) (j : ℕ) : CFld :=
  D.F.act M (D.G.sub D.G.lo j) D.Y

abbrev Shot.sample (D : Shot) (M : Masks) (i : ℕ) : VecFld :=
  sliceAt (D.out M i) (D.G.time i)

theorem Shot.read_def (D : Shot) (M : Masks) :
    D.read M = pair D.X (D.out M D.G.hi) := rfl

abbrev Shot.transfer (D : Shot) (M : Masks) (i j : ℕ) (t : ℝ) : SpK :=
  D.F.chain M false (spanGrid D.G i j (D.G.time i) t)

private theorem Shot.split {C : Studio} (D : Shot) {M : Masks} {i j : ℕ} {t : ℝ}
    (lo : D.G.lo < i) (ij : i < j)
    (before : D.F.Well 0 C M (D.G.sub D.G.lo i))
    (after : D.F.Well 0 C M (D.G.sub D.G.lo j))
    (hy : Foot 0 D.Y)
    (fi : (D.G.sub D.G.lo i).Feeds C D.Y (D.G.time i))
    (fj : (D.G.sub D.G.lo j).Feeds C D.Y t)
    (tail : (D.transfer M i j t).Nice) (x : V 3) :
    D.out M j (tx t x) = (D.transfer M i j t).send (D.sample M i) x := by
  simp only [SpK.send_apply, sample, out, sliceAt, Sym.act_apply, mulVec_intV]
  rw [intV_swap]
  · refine intV_congr fun q => ?_
    by_cases h : D.Y q = 0
    · simp only [h, Matrix.mulVec_zero, intV_zero]
    simp only [Sym.bridge, sp_tx, tx_zero]
    have eq := split_chain lo ij ((after.ends ..).nice true (fj _ (sliceActive h)))
    unfold spanGrid at eq
    rw [eq, SpK.comp_apply, intV_mulVec]
    exact intV_congr fun y => (Matrix.mulVec_mulVec ..).symm
  · refine Continuous.integrable_of_hasCompactSupport
      ((tail.ct continuous_const continuous_fst).matrix_mulVec ?_)
      (compact_zero (SpK.compact_disk.prod hy.compact) ?_)
    · refine continuous_iff_continuousAt.mpr fun p =>
        (before.act_integrand hy (p := tx (D.G.time i) p.1) fi p.2).continuousAt.comp
        (f := fun z : V 3 × V 4 => (tx (D.G.time i) z.1,z.2)) (x := p)
        ((continuousAt_const.tx continuousAt_fst).prodMk_nhds continuousAt_snd)
    · intro p hp
      dsimp only [Function.uncurry]
      by_cases h : p.1 ∈ SpK.disk
      · rw [image_eq_zero_of_notMem_tsupport (fun h' => hp ⟨h,h'⟩), Matrix.mulVec_zero,
          Matrix.mulVec_zero]
      rw [tail.right h, Matrix.zero_mulVec]

/-! ## Meshed shots -/

def Fenced (G : Grid) (C : Studio) (d : ℝ) : Prop :=
  G.lo < G.hi ∧
  C.lo + d ≤ G.start ∧ G.stop ≤ C.hi - d ∧
  ∀ i j, G.lo ≤ i → i ≤ j → j ≤ G.hi →
    G.time j - G.time i ∈ Icc (d * (j - (i : ℝ))) ((C.step-d) * (j - (i : ℝ)))

def Mesh (G : Hy Grid) (C : Hy Studio) : Prop :=
  ∃ d : Hy ℝ, Std YY d ∧ Ev (0 < d ∧ Fenced G C d)

/-- Infinitely close, at the YY scale. -/
def Snug (x y : Hy ℝ) : Prop := x - y ≺[ly] 1

namespace Snug

variable {x y z : Hy ℝ}

theorem of_eq (h : Ev (x = y)) : Snug x y := by
  have e : Ev (x-y = 0) := h.mono sub_eq_zero.mpr
  unfold Snug
  ugrow [e]

theorem rfl : Snug x x := of_eq (.of_forall (Eq.refl _))

theorem symm (h : Snug x y) : Snug y x := by
  have e : Ev (y-x = -(x-y)) := .of_forall (neg_sub ..).symm
  unfold Snug at *
  ugrow [e, h]

theorem trans (h : Snug x y) (g : Snug y z) : Snug x z := by
  have e : Ev (x-z = x-y + (y-z)) := .of_forall (sub_add_sub_cancel ..).symm
  unfold Snug at *
  ugrow [e, h, g]

end Snug

namespace Fenced

variable {G : Grid} {C : Studio} {d s t : ℝ} (h : Fenced G C d)
include h

theorem inner (hd : 0 < d) (i) (hi : G.lo ≤ i) (hj : i ≤ G.hi) :
    C.lo + d ≤ G.time i ∧ G.time i ≤ C.hi - d := by
  refine ⟨h.2.1.trans (sub_nonneg.mp (le_trans ?_ (h.2.2.2 _ i le_rfl hi hj).1)),
    le_trans (sub_nonneg.mp (le_trans ?_ (h.2.2.2 _ _ hi hj le_rfl).1)) h.2.2.1⟩ <;>
    exact mul_nonneg hd.le (sub_nonneg.mpr (by exact_mod_cast ‹_›))

theorem fits (hd : 0 < d) : G.Fits C ∧ (∀ i ∈ G.steps, G.time i < G.time (i+1)) := by
  rw [Grid.Fits, and_assoc, ← forall_and]
  refine ⟨h.1, fun i => forall_and.mp fun hi => ?_⟩
  obtain ⟨il, ir⟩ := G.mem_steps.mp hi
  obtain ⟨l,r⟩ := h.2.2.2 _ _ il (Nat.le_add_right _ 1) ir
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, mul_one] at l r
  have lt : G.time i < G.time (i+1) := sub_pos.mp (hd.trans_le l)
  refine ⟨⟨?_, lt.le, ?_, by linarith⟩, lt⟩
  · linarith [(h.inner hd i il ir.le).1]
  · linarith [(h.inner hd (i+1) (Nat.le_succ_of_le il) ir).2]

set_option backward.isDefEq.respectTransparency.types false in
theorem part (hd : 0 < d) {a b : ℕ} (hp : G.Piece a b)
    (hs : |s - G.time a| ≤ d/4) (ht : |t - G.time b| ≤ d/4) :
    Fenced (spanGrid G a b s t) C (d/2) := by
  obtain ⟨ha, hab, hb⟩ := hp
  refine ⟨hab, ?_, ?_, ?_⟩
  · rw [spanGrid, Grid.ends_start]
    linarith [(abs_le.mp hs).1, (h.inner hd a ha (hab.le.trans hb)).1]
  · rw [spanGrid, Grid.ends_stop _ _ _ hab]
    linarith [(abs_le.mp ht).2, (h.inner hd b (ha.trans hab.le) hb).2]
  · have cmp (i) : |(spanGrid G a b s t).time i - G.time i| ≤ d/4 := by
      simp only [spanGrid, Grid.ends_time, Grid.sub_lo, Grid.sub_hi, Grid.sub_time]
      split_ifs with h h'
      · rwa [h]
      · rwa [h']
      · rw [sub_self, abs_zero]; positivity
    intro i j hi hij hj
    obtain rfl|lt := hij.eq_or_lt
    · simp
    have gap : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt
    obtain ⟨l,r⟩ := h.2.2.2 _ _ (ha.trans hi) hij (le_trans hj hb)
    have de : d ≤ d * (j - (i : ℝ)) := le_mul_of_one_le_right hd.le (by linarith)
    obtain ⟨li,ri⟩ := abs_le.mp (cmp i)
    obtain ⟨lj,rj⟩ := abs_le.mp (cmp j)
    constructor
    · linarith only [l,de,ri,lj]
    · linarith only [r,de,li,rj]

end Fenced

namespace Mesh

variable {G : Hy Grid} {C : Hy Studio} (h : Mesh G C) {i j : Hy ℕ} {s t : Hy ℝ}
include h

theorem span (hp : Ev (G.Piece i j)) (hs : Snug s (G.time i)) (ht : Snug t (G.time j)) :
    Mesh (spanGrid G i j s t) C := by
  obtain ⟨d,sd,h⟩ := h
  refine ⟨d/2, sd.map (· / 2), ?_⟩
  have c : Ev (|s - G.time i| ≤ d/4 ∧ |t - G.time j| ≤ d/4) := by
    unfold Snug at *
    ugrow [hs, ht, (sd.map (·⁻¹)).level_bound, h.left]
  filter_upwards [hp, h, c] with _ hp h c
  exact ⟨half_pos h.1, h.2.part h.1 hp c.1 c.2⟩

theorem good : Grid.Good G C := by
  obtain ⟨d,sd,h⟩ := h
  refine ⟨h.mono (fun h => (h.2.fits h.1).1), ?_⟩
  intro i j hij
  have b : Ev (d * ↑(j-i) ≤ G.time j - G.time i + 1) := by
    filter_upwards [h, hij] with _ h hij
    rw [Nat.cast_sub hij.2.1]
    exact ((h.2.2.2.2 i j hij.1 hij.2.1 hij.2.2).1).trans (le_add_of_nonneg_right zero_le_one)
  have nn : Ev (0 ≤ (↑(j-i) : ℝ)) := .of_forall (Nat.cast_nonneg _)
  ugrow [nn, b, h.left, (sd.map (·⁻¹)).level_bound]

theorem strict : Ev (∀ i ∈ G.steps, G.time i < G.time (i+1)) :=
  h.elim fun _ hd => hd.2.mono fun h => (h.2.fits h.1).2

theorem ends (hs : Snug s G.start) (ht : Snug t G.stop) :
    Grid.Good (G.ends s t) C :=
  (h.span (h.good.lt.mono fun h => ⟨le_rfl, h, le_rfl⟩) hs ht).good

end Mesh

variable [Scale]

theorem snug_time {σ : Hy ℝ} {b x : Hy (V 4)} (h : Mic σ b x) : Snug (x 0) (b 0) := by
  have e : Ev (|x 0 - b 0| ≤ ‖x - b‖) := .of_forall (norm_le_pi_norm (x-b) 0)
  unfold Snug
  ugrow [e, h.1]

theorem snug_slice [TestAPI] {σ : Hy ℝ} {B : Hy Beam} {Y : Hy CFld}
    (h : BoxTest σ B Y) {s : Hy ℝ} (hs : Ev (sliceAt Y s ≠ 0)) :
    Snug s B.time := by
  obtain ⟨_, hx⟩ := ev_exists.mp (hs.mono Function.ne_iff.mp)
  exact snug_time (h.supp hx)

/-- Calibration in time. -/
structure Timed [Gait] (D : Hy Shot) : Prop where
  mesh : Mesh D.G D.C
  srcTime : Snug D.b.time D.G.start
  dstTime : Snug D.b'.time D.G.stop

theorem Timed.grid [Gait] [TestAPI] {D : Hy Shot} (h : Timed D)
    (src : Focused D.σ D.u D.b D.Y) (tgt : Focused D.σ' D.u' D.b' D.X) :
    Grid.Welcomes D.G D.C D.X D.Y :=
  fun _ _ hs ht => h.mesh.ends ((snug_slice src.test hs).trans h.srcTime)
    ((snug_slice tgt.test ht).trans h.dstTime)

variable [Clock] [Drum] [Gait]

/-- A chain equipped for splitting into pieces at intermediate cuts. -/
structure Stitch (D : Hy Shot) (M : Hy Masks) : Prop extends Timed D, Rolling D where
  allows : Allows D.C M D.G

/-- Proper, nonempty piece of the grid (whole piece allowed). -/
abbrev Piece (D : Hy Shot) (i j : Hy ℕ) : Prop :=
  Ev (D.G.Piece i j)

/-- Boundary index after at least one step. -/
abbrev Cut (D : Hy Shot) (j : Hy ℕ) : Prop :=
  Piece D D.G.lo j

variable {D : Hy Shot} {M : Hy Masks} {i j : Hy ℕ} {t : Hy ℝ}

omit [Scale] [Gait] [Clock] [Drum] in
theorem Piece.cut (h : Piece D i j) : Cut D j :=
  h.mono fun hp => ⟨le_rfl, hp.1.trans_lt hp.2.1, hp.2.2⟩

namespace Stitch

variable (h : Stitch D M)
include h

theorem full : Cut D D.G.hi := h.mesh.good.lt.mono fun hp => ⟨le_rfl,hp,le_rfl⟩

variable [TestAPI]

theorem foot : Ev (Foot 0 D.Y) := by
  filter_upwards [h.src.test.smooth, h.src.test.hasCompactSupport] with _ s k
  exact ⟨s.of_le (by simp), k⟩

theorem feeds (hj : Cut D j) (ht : Snug t (D.G.time j)) :
    Ev ((D.G.sub D.G.lo j).Feeds D.C D.Y t) :=
  ev_forall.mpr fun _ => ev_imp.mpr fun hs =>
    (h.mesh.span hj ((snug_slice h.src.test hs).trans h.srcTime) ht).good.fits

variable [EngineTheory]

omit [TestAPI] in
theorem well (p : Piece D i j) :
    Ev (D.F.Well 0 D.C M (D.G.sub i j)) :=
  h.engine.well (h.allows.sub p) (.const 0)

omit [TestAPI] in
theorem nice (p : Piece D i j) (ht : Snug t (D.G.time j)) :
    Ev ((D.transfer M i j t).Nice) :=
  filter_all _ =>
    (((¡(h.well p)).ends _ _).nice _ ¡((h.mesh.span p .rfl ht).good.fits)).chain

theorem join (hi : Cut D i) (p : Piece D i j) (ht : Snug t (D.G.time j)) :
    Ev (sliceAt (D.out M j) t = (D.transfer M i j t).send (D.sample M i)) :=
  filter_all _ =>
    funext (D.split (¡hi).2.1 (¡p).2.1 ¡(h.well hi) ¡(h.well p.cut) ¡h.foot
      ¡(h.feeds hi .rfl) ¡(h.feeds p.cut ht) ¡(h.nice p ht))

theorem continuous {x : Hy (V 4)} (hi : Cut D i) (ht : Snug (x 0) (D.G.time i)) :
    Ev (ContinuousAt (D.out M i) x) :=
  filter_all _ => ((¡(h.well hi)).act ¡h.foot ¡(h.feeds hi ht)).continuousAt

end Stitch

/-! ## Expense of exterior segments -/

section
omit [Gait] [Scale] [Clock] [Drum]

theorem bound_mv {B : Budget} (A : Hy Mtx) (v : Hy (Ten ℂ)) :
    ‖A *ᵥ v‖ ≲[B] ‖A‖ * ‖v‖ := by
  obtain ⟨c, _, h⟩ := bil_mulVec.bound
  refine .trans (.of_le (.of_forall (norm_nonneg _)) (.of_forall (h A v))) ?_
  exact .mul (.mul_left (.const _) .rfl) .rfl

variable {X E : Type} [NormedAddCommGroup X] [ProperSpace X] [MeasureSpace X]
  [BorelSpace X] [Measure.IsAddHaarMeasure (volume (α := X))]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Budget}
  {f : Hy (X → E)} {r : Hy ℝ} {c : Hy X}

theorem bound_int (hb : ly ≤ B) (rs : Std YY r) {q : Hy ℝ}
    (h : ∀ x : Hy X, Ev (f x ≠ 0) → Ev (‖x-c‖ ≤ r) ∧ ‖f x‖ ≲[B] q) :
    ‖∫ x, f x‖ ≲[B] q := by
  have e : Ev (‖∫ x, f x‖ = ‖∫ x, f (x+c)‖) :=
    .of_forall (congrArg norm (integral_add_right_eq_self f c).symm)
  refine .trans (.of_ev_eq e) ?_
  refine .norm_integral (.of_forall ((isCompact_closedBall (0 : X) r).measure_lt_top)) ?_ ?_
  · refine ev_forall.mpr fun y => ev_imp.mpr fun hy => ?_
    by_contra bad
    obtain ⟨_, hy, h⟩ := (hy.and (h (y+c) (ev_not.mpr bad)).1).exists
    rw [Metric.mem_closedBall, dist_zero_right] at hy
    exact hy (by simpa only [add_sub_cancel_right] using h)
  · intro y _
    refine .mul_left (((rs.map fun r => volume.real (Metric.closedBall (0 : X) r))
      |>.level_bound).mono hb) ?_
    by_cases hy : Ev (f (y+c) = 0)
    · have : Ev (‖f (y+c)‖ = 0) := hy.mono fun h => by rw [h,norm_zero]
      ugrow [this]
    exact (h (y+c) (ev_not.mpr hy)).2

end

/-- Sharp engine cost for exterior segments. -/
def rent [UIdx] (s t : ℝ) :=
  Real.exp ((1 + 1/Splan) * (t-s)) * hh ^ (-16 : ℝ)

abbrev Shot.rent [UIdx] (D : Shot) (i j : ℕ) := Paths.rent (D.G.time i) (D.G.time j)

section
omit [Clock] [Drum] [Gait]

omit [Scale] in
theorem exp_lim {x y : Hy ℝ} (h : x-y ≲[ly] 1) : Real.exp x ≲[ly] Real.exp y := by
  obtain ⟨c, sc, _, h⟩ := Budget.bound_level_iff.mp h
  refine Budget.bound_level_iff.mpr ⟨Real.exp c, sc.map _, .of_forall (Real.exp_pos _), ?_⟩
  filter_upwards [h] with _ h
  rw [abs_one, mul_one] at h
  rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (sub_le_iff_le_add.mp ((le_abs_self _).trans h))

theorem exp_moderate (ok : Scale.Ok) {x : Hy ℝ} (h : x ≲[ly] L) :
    Real.exp x ≲[powb] 1 := by
  obtain ⟨c, sc, _, h⟩ := Budget.bound_level_iff.mp h
  refine ok.powb_iff.mpr ⟨-c, sc.map _, ?_⟩
  filter_upwards [h, ok.L_pos, ok.pos] with _ h lp hp
  rw [abs_of_pos lp, L, Real.log_inv, mul_neg, mul_comm, ← mul_neg] at h
  rw [abs_of_pos (Real.exp_pos _), Real.rpow_def_of_pos hp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans h)

omit [Scale] in
theorem rate_cost : (1 + 1/Splan) ≲[ly] 1 := by
  exact (by upar : Std YY (1 + 1/Splan)).level_bound

theorem rent_snug {s s' t t' : Hy ℝ} (hs : Snug s s') (ht : Snug t t') :
    rent s t ≲[sub] rent s' t' := by
  refine .mul ((exp_lim ?_).mono level_le_sub) .rfl
  have e : Ev ((1 + 1/Splan)*(t-s) - (1 + 1/Splan)*(t'-s') =
      (1 + 1/Splan)*((t-t') - (s-s'))) := .of_forall (by intro; ring)
  unfold Snug at *
  ugrow [e,hs,ht,rate_cost]

end

namespace Stitch
variable (h : Stitch D M)
include h

theorem rent_moderate (p : Piece D i j) : D.rent i j ≐[powb] 1 := by
  have a := p.right
  have hi := h.engine.valid.near_of (s := D.G.time i) (filter_all _ =>
    (¡h.mesh.good.fits).time_mem (¡p).1 ((¡a).1.le.trans (¡a).2))
  have hj := h.engine.valid.near_of (s := D.G.time j) (filter_all _ =>
    (¡h.mesh.good.fits).time_mem ((¡p).1.trans (¡a).1.le) (¡a).2)
  let x : Hy ℝ := (1 + 1/Splan) * (D.G.time j-D.G.time i)
  have hx : x ≲[ly] L := by
    refine .mul_left rate_cost ?_
    have e : Ev (D.G.time j-D.G.time i = (D.G.time j-D.C.lo) - (D.G.time i-D.C.lo)) :=
      .of_forall (sub_sub_sub_cancel_right ..).symm
    unfold NearTime at *
    ugrow [hi,hj,e]
  have same : Real.exp x ≐[powb] 1 := by
    have neg := exp_moderate h.ok (x := -x) (by ugrow [hx])
    simp only [Real.exp_neg] at neg
    have : Ev (0 < Real.exp x) := .of_forall (Real.exp_pos _)
    ugrow [exp_moderate h.ok hx,neg,this]
  change Real.exp x * hh ^ (-16 : ℝ) ≐[powb] 1
  ugrow [same,h.ok.powb_rpow (.const (-16))]

variable [EngineTheory]

theorem chain_cost (p : Piece D i j) {s : Hy ℝ} (hs : Snug s (D.G.time i))
    (ht : Snug t (D.G.time j)) (imp : Hy Bool) (x y : Hy (V 3)) :
    ‖D.F.chain M imp (spanGrid D.G i j s t) x y‖ ≲[sub] D.rent i j := by
  refine .trans (h.engine.cost h.sharp (h.mesh.span p hs ht).good
    ((h.allows.sub p).ends s t) imp x y) ?_
  refine .trans (.of_ev_eq ?_) (rent_snug hs ht)
  filter_upwards [p] with _ p
  rw [spanGrid, Grid.span, Grid.ends_start, Grid.ends_stop _ _ _ p.2.1]
  rw [show -10 * D.C.top = -16 by norm_num [Shot.C, stage]]
  rfl

variable [TestAPI]

theorem out_cost (hi : Cut D i) {x : Hy (V 4)} (ht : Snug (x 0) (D.G.time i)) :
    ‖D.out M i x‖ ≲[sub] D.rent D.G.lo i := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  let f : Hy (V 4 → Ten ℂ) := fun y =>
    D.F.bridge M (D.G.sub D.G.lo i) x y *ᵥ D.Y y
  have e : Ev (‖D.out M i x‖ = ‖∫ y, f y‖) :=
    filter_all _ => congrArg norm ((¡(h.well hi)).act_eq ¡h.foot ¡(h.feeds hi ht))
  refine .trans (.of_ev_eq e) (bound_int level_le_sub (.const 1) (c := D.b.x) ?_)
  intro y hy
  have mic := h.src.test.supp (y := y) (hy.mono fun hy e => hy (by
    dsimp only [f]; rw [e, Matrix.mulVec_zero]))
  constructor
  · ugrow [mic.1]
  · exact .trans (bound_mv _ _) (.mul_right (h.chain_cost hi
      ((snug_time mic).trans h.srcTime) ht true (sp x) (sp y)) (h.src.test.value y))

theorem audible (hi : Cut D i) : Audible (D.sample M i) := by
  constructor
  · simp only [continuous_iff_continuousAt, ev_forall]
    intro y
    exact (h.continuous (x := tx (D.G.time i) y) hi .rfl).mono fun g =>
      g.comp (f := tx (D.G.time i)) (continuousAt_const.tx continuousAt_id)
  · intro y _
    exact .trans ((h.out_cost hi (x := tx _ y) .rfl).mono sub_le_powb) (h.rent_moderate hi).1

theorem finish {q : Hy ℝ}
    (hq : ∀ x : Hy (V 4), Mic D.σ' D.b'.x x → ‖D.out M D.G.hi x‖ ≲[sub] q) :
    ‖D.read M‖ ≲[sub] q := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  exact h.tgt.test.pair_bound (fun _ mic => h.continuous h.full
    ((snug_time mic).trans h.dstTime)) hq

/-- Finish by an exterior segment. -/
theorem exterior (hi : Cut D i) (p : Piece D i D.G.hi) {q : Hy ℝ}
    (hq : ∀ x : Hy (V 3), ‖D.sample M i x‖ ≲[sub] q) :
    ‖D.read M‖ ≲[sub] D.rent i D.G.hi * q := by
  apply h.finish
  intro x mic
  have ht := (snug_time mic).trans h.dstTime
  let f : Hy (V 3 → Ten ℂ) := fun y =>
    D.transfer M i D.G.hi (x 0) (sp x) y *ᵥ D.sample M i y
  have k := h.nice p ht
  have e : Ev (‖D.out M D.G.hi x‖ = ‖∫ y, f y‖) := by
    filter_upwards [h.join hi p ht, k, (h.audible hi).continuous] with _ e k c
    refine congrArg norm (Eq.trans ?_ (k.send_eq c (sp x)))
    rw [← e, sliceAt, tx_sp]
  refine .trans (.of_ev_eq e) (bound_int level_le_sub (.const 0.5) (c := 0) ?_)
  intro y hy
  constructor
  · filter_upwards [hy, k] with _ hy k
    rw [sub_zero, ← SpK.mem_disk]
    exact by_contra fun out => hy (by dsimp only [f]; rw [k.right out, Matrix.zero_mulVec])
  · exact .trans (bound_mv _ _) (.mul (h.chain_cost p .rfl ht false (sp x) y) (hq y))

end Stitch

/-! ## Single passage -/

open Pass

/-- A passage, with through image already chosen. -/
structure Crossing extends Scan where
  image : Image
  η : ℝ
  deriving Inhabited

/-- A spatial clip after the passage. -/
abbrev Clip := V 3 → ℝ

namespace Crossing

variable (c : Crossing)

/-- Clock at the exit plus offset. -/
abbrev clock (t : ℝ) := c.dst.center 0 + t

/-- Kernel operation on a field at the input cut (input data in the
spatial chart; center time). -/
def transmit (f : VecFld) : Msg :=
  c.D • relay c.K c.δ c.image.B 0 f

/-- Impulse operation (input message already clipped). -/
def launch (g : Msg) : Msg :=
  c.D • send c.K c.δ c.image.B g

def clip (l : Clip) : Masks :=
  fun i => if i = c.G.hi - 1 then fun _ _ x _ => l x else 1

/-- Masks to add on top of the passage's premasks. -/
def restrict (l : Clip) : Masks :=
  c.clip l * c.image.m

end Crossing

/-- The passage coincides with a piece of our grid. -/
structure Slotted (D : Shot) (c : Crossing) (i j : ℕ) : Prop where
  piece : D.G.Piece i j
  grid : c.G = D.G.sub i j
  imp : c.imp = (i == D.G.lo)
  sym : c.F = D.F
  start : c.src.center 0 = D.G.time i
  stop : c.dst.center 0 = D.G.time j

def FitsMasks (c : Crossing) (l : Clip) (M : Masks) : Prop :=
  ∀ i ∈ c.G.steps, M i = (c.M * c.restrict l) i

structure Scoped (D : Hy Shot) (c : Hy Crossing) (i j : Hy ℕ) : Prop where
  slot : Ev (Slotted D c i j)
  ready : ∃ ε R : Hy ℝ, ImageOK c.toScan ε R c.η c.image

structure Scheduled (D : Hy Shot) (M : Hy Masks) (c : Hy Crossing)
    (i j : Hy ℕ) (l : Hy Clip) : Prop extends Scoped D c i j where
  masks : Ev (FitsMasks c l M)
  clip : Ev (∀ x, |l x| ≤ 1)

/-- A model message represents the output: before clipping, with the
actual price (no normalization). -/
structure Carries (D : Hy Shot) (M : Hy Masks) (c : Hy Crossing) (j : Hy ℕ)
    (l : Hy Clip) (g : Hy Msg) : Prop where
  silent {t : Hy ℝ} : Snug t 0 →
    ∀ x : Hy (V 3), Ev (l x = 0) → Ev (D.out M j (tx (c.clock t) x) = 0)
  model {t : Hy ℝ} : Snug t 0 →
    ∀ z : Hy (V 3), Ev (‖z‖ ≤ c.η) →
      ‖D.out M j (tx (c.clock t) (c.dst.pos t z)) -
        l (c.dst.pos t z) • g (z 0) (tx t (sp z))‖ ≺[powb] 1

/-! ### Clipped masks pull through -/

section
omit [Scale] [Gait] [Clock] [Drum]

theorem FitsMasks.send {c : Crossing} {l : Clip} {M : Masks} (h : FitsMasks c l M)
    (s t : ℝ) (f : VecFld) (x : V 3) :
    (c.F.chain M c.imp (c.toScan.grid s t)).send f x =
      l x • (c.toScan.ker c.image s t).send f x := by
  simp only [Scan.ker, SpK.send_apply, ← intV_smul_real]
  let a := c.G.hi - 1
  let N := c.M * c.image.m
  let m := c.clip l a * N a
  have mask : ∀ i ∈ (c.toScan.grid s t).steps, M i = N.put a m i := by
    intro i hi
    rw [h i hi, Crossing.restrict, mul_left_comm]
    obtain rfl|ne := eq_or_ne i a
    · rw [Masks.put_eq]
      rfl
    · rw [Masks.put_ne _ _ _ ne, Pi.mul_apply, Crossing.clip, ite_eq_right ne, one_mul]
  rw [(c.F.chain_site ..).congr mask]
  refine intV_congr fun y => ?_
  rw [← Matrix.smul_mulVec]
  refine congrArg (· *ᵥ f y) (c.F.chain_factor _ _ _ _ _ _ _ ?_)
  intro _ k
  simp only [m, Pi.mul_apply, Crossing.clip, ite_eq_left (show a = c.G.hi - 1 from rfl)]
  rfl

def splitSource (f : VecFld) : Source := fun u x => f (tx u x)

/-- The expression in ImageOK is our relay. -/
theorem synth_eq (c : Crossing) {r : ℝ} (h : Round r c.image.B)
    (s t : ℝ) (f : VecFld) (hf : Cpt f) (v : ℝ) (y : V 2) :
    c.toScan.synth c.image s t (splitSource f) v y =
      c.D • relay c.K c.δ c.image.B s f v (tx t y) := by
  rw [Scan.synth, relay_apply, intV_eq, integral_tx]
  · simp only [splitSource, tx_zero, sp_tx]
  all_goals exact (hf.mulVec (h.beam_cont continuous_const continuous_const
    (continuous_apply _) (continuous_const.tx continuous_id.sp))).integrable

end

/-- Field in the input chart representing a spatial source at a
fixed time. We only use small support. -/
structure Records (c : Hy Crossing) (s : Hy ℝ) (f g : Hy VecFld) : Prop where
  cont : Ev (Continuous g)
  supp : Ev (∀ x, g x ≠ 0 → ‖x‖ ≤ 1)
  loud (x : Hy (V 3)) : ‖g x‖ ≲[powb] 1
  data (z : Hy (V 3)) : Ev (‖z‖ ≤ c.η / 10) →
    ‖f (c.src.pos s z) - g z‖ ≺[powb] 1

variable {c : Hy Crossing} {l : Hy Clip}

namespace Records
omit [Clock] [Drum] [Gait]

variable {s : Hy ℝ} {f g : Hy VecFld} (h : Records c s f g)
include h

theorem reads : Reads c.toScan s c.η f (splitSource g) where
  continuous := h.cont.mono fun h => h.comp (continuous_fst.tx continuous_snd)
  supp u x hn := by
    have e : Ev (|u| ≤ 1 ∧ ‖x‖ ≤ 1) := by
      filter_upwards [hn,h.supp] with _ hn hs
      rw [← max_le_iff, ← Real.norm_eq_abs, ← norm_tx]
      exact hs _ hn
    ugrow [e]
  moderate u x := h.loud _
  data u x hx := h.data _ (hx.mono fun hx => by rw [norm_tx]; exact max_le hx.1 hx.2)

theorem cpt : Ev (Cpt g) :=
  filter_all _ => ⟨¡h.cont, .of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (¡h.supp) z hz)⟩

end Records

namespace Scoped

omit [Clock] [Drum] [Gait]
variable (a : Scoped D c i j)
include a

theorem piece : Piece D i j := a.slot.mono Slotted.piece
theorem cut : Cut D j := a.piece.cut

theorem spool : SpoolOK c.image.B := by obtain ⟨_,_,h⟩ := a.ready; exact h.spool

theorem time (ht : Snug t 0) : Snug (c.clock t) (D.G.time j) := by
  have e : Ev (c.clock t - D.G.time j = t - 0) :=
    a.slot.mono fun s => by rw [Crossing.clock,s.stop,add_sub_cancel_left,sub_zero]
  unfold Snug at *
  ugrow [e,ht]

theorem send {s : Hy ℝ} {f g : Hy VecFld} (hs : Snug s 0) (ht : Snug t 0)
    (hf : Audible f) (rec' : Records c s f g)
    {z : Hy (V 3)} (hz : Ev (‖z‖ ≤ c.η)) :
    ‖(c.toScan.ker c.image s t).send f (c.dst.pos t z) -
      c.D • relay c.K c.δ c.image.B s g (z 0) (tx t (sp z))‖ ≺[powb] 1 := by
  obtain ⟨_,_,h⟩ := a.ready
  simp only [Snug, sub_zero] at hs ht
  obtain ⟨_,_,hr⟩ := (Spin.of_spool h.spool).round
  have hz' : Ev (|z 0| ≤ c.η ∧ ‖sp z‖ ≤ c.η) :=
    hz.mono fun hz => by rw [← max_le_iff, ← Real.norm_eq_abs, ← norm_tx, tx_sp]; exact hz
  intro b
  refine h.send hs ht hf rec'.reads hz' (b.trans (.of_ev_eq ?_))
  filter_upwards [hr, rec'.cpt] with _ hr cpt
  rw [synth_eq _ hr _ _ _ cpt,tx_sp]

end Scoped

section
omit [Clock] [Drum] [Gait]

theorem negligible_clip {x y z : Hy (Ten ℂ)} {u : Hy ℝ}
    (h : ‖y-z‖ ≺[powb] 1) (e : Ev (x = u • y)) (b : Ev (|u| ≤ 1)) :
    ‖x - u • z‖ ≺[powb] 1 := by
  have g : Ev (‖x-u • z‖ = ‖u‖*‖y-z‖) :=
    e.mono fun e => by rw [e, ← smul_sub, norm_smul]
  simp only [Real.norm_eq_abs] at g
  ugrow [g,h,b]

end

namespace Scheduled

variable [TestAPI] [EngineTheory] (a : Scheduled D M c i j l) (h : Stitch D M)
include a h

/-- Spatial cut leads into a passage. -/
theorem out_eq (hi : Cut D i) (ht : Snug t 0) (x : Hy (V 3)) :
    Ev (D.out M j (tx (c.clock t) x) =
      l x • (c.toScan.ker c.image 0 t).send (D.sample M i) x) := by
  filter_upwards [a.slot, hi, h.join hi a.piece (a.time ht), a.masks] with _ s hi eqn mask
  refine (congrFun eqn x).trans ?_
  rw [← mask.send]
  rw [Scan.grid,s.grid,add_zero,s.start,s.sym,s.imp,
    show (i == D.G.lo) = false by simp [hi.2.1.ne']]
  rfl

theorem transmit (hi : Cut D i) {g : Hy VecFld} (rec' : Records c 0 (D.sample M i) g) :
    Carries D M c j l (c.transmit g) where
  silent ht x hx := by
    filter_upwards [hx,a.out_eq h hi ht x] with _ hx e
    rw [e,hx,zero_smul]
  model {t} ht z hz := by
    have negl := a.send .rfl ht (h.audible hi) rec' hz
    exact negligible_clip negl (a.out_eq h hi ht _) (a.clip.mono fun h => h _)

theorem active (hi : Cut D i) (x : Hy (V 3)) (ht : Snug t 0)
    (nx : 1 ≲[powb] ‖D.out M j (tx (c.clock t) x)‖) :
    Ev (∃ z, ‖z‖ ≤ c.η / 10 ∧ x = c.dst.pos t z) := by
  obtain ⟨_, _, rd⟩ := a.ready
  have e := a.out_eq h hi ht x
  simp only [Snug, sub_zero] at ht
  refine rd.active (s := 0) (by ugrow []) ht (h.audible hi) x (nx.trans ?_)
  refine .of_le (.of_forall (norm_nonneg _)) ?_
  filter_upwards [e, a.clip] with _ e b
  rw [e, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (b x)

omit h [TestAPI] [EngineTheory] [Clock] [Drum] [Gait] in
theorem pull {g : Hy Msg} (car : Carries D M c j l g)
    (z : Hy (V 3)) (hz : Ev (‖z‖ ≤ c.η)) :
    ‖D.sample M j (c.dst.pos 0 z) - l (c.dst.pos 0 z) • g (z 0) (tx 0 (sp z))‖ ≺[powb] 1 := by
  intro nn
  refine car.model .rfl z hz (nn.trans (.of_ev_eq ?_))
  exact a.slot.mono fun s => by rw [Crossing.clock,s.stop,add_zero]; rfl

omit h [TestAPI] [EngineTheory] [Clock] [Drum] [Gait] in
theorem quiet {g : Hy Msg} (car : Carries D M c j l g)
    {x : Hy (V 3)} (hx : Ev (l x = 0)) : Ev (D.sample M j x = 0) := by
  filter_upwards [a.slot,car.silent .rfl x hx] with _ s e
  rw [Crossing.clock,s.stop,add_zero] at e
  exact e

/-- For a proper passage following a nonempty prefix, model bounds
give global bounds after the prefix extended through that passage. -/
theorem bound_sample (hi : Cut D i) {g : Hy Msg} (car : Carries D M c j l g)
    {q : Hy ℝ} (mq : 1 ≲[powb] q)
    (hq : ∀ (v : Hy ℝ) (y : Hy (V 3)), ‖g v y‖ ≲[sub] q)
    (x : Hy (V 3)) : ‖D.sample M j x‖ ≲[sub] q := by
  by_cases negl : ‖D.sample M j x‖ ≺[powb] 1
  · ugrow [negl,mq,sub_le_powb]
  have nn : 1 ≲[powb] ‖D.sample M j x‖ := not_not.mp negl
  obtain ⟨z,hz⟩ := ev_exists.mp (a.active h hi x .rfl <| nn.trans (.of_ev_eq
    (a.slot.mono fun s => by rw [Crossing.clock,s.stop,add_zero]; rfl)))
  refine .trans (.of_ev_eq (hz.right.mono (congrArg fun x => ‖D.sample M j x‖))) ?_
  have b : Ev (|l (c.dst.pos 0 z)| ≤ 1) := a.clip.mono fun h => h _
  have e := a.pull car z (hz.left.mono fun hz => by linarith [norm_nonneg z])
  vgrow! [b,e,hq (z 0) (tx 0 (sp z)),mq,sub_le_powb]

end Scheduled

/-! ### Launching -/

section
omit [Scale] [Clock] [Drum] [Gait]

/-- Integrable and with this integral. -/
def Superpose (f : ℝ → Ten ℂ) (x : Ten ℂ) : Prop :=
  Integrable f ∧ x = ∫ s, f s

namespace Superpose

variable {f g : ℝ → Ten ℂ} {x y : Ten ℂ}

theorem congr (h : Superpose f x) (e : ∀ s, f s = g s) : Superpose g x :=
  funext e ▸ h

theorem sub (h : Superpose f x) (k : Superpose g y) : Superpose (fun s => f s-g s) (x-y) :=
  ⟨h.1.sub k.1, by rw [h.2, k.2, integral_sub h.1 k.1]⟩

theorem smul (h : Superpose f x) (d : ℝ) : Superpose (fun s => d • f s) (d • x) :=
  ⟨h.1.smul d, by rw [h.2,integral_smul]⟩

theorem shift (h : Superpose f x) (d : ℝ) : Superpose (fun s => f (d+s)) x :=
  ⟨h.1.comp_add_left _, by rw [integral_add_left_eq_self,h.2]⟩

theorem disintegrate {f : V 4 → Ten ℂ} (h : Integrable f) :
    Superpose (fun s => intV (fun x => f (tx s x))) (intV f) :=
  ⟨(integrable_tx h).integral_prod_left.congr
    ((integrable_tx h).prod_right_ae.mono fun _ h => (intV_eq h).symm), intV_tx h⟩

end Superpose

namespace Crossing

variable (c : Crossing)

def loadSlice (D : Shot) (s : ℝ) : VecFld := sliceAt D.Y (c.src.center 0 + s)

/-- Actual-chain integrand after final mask. -/
def component (D : Shot) (l : Clip) (t : ℝ) (x : V 3) (s : ℝ) :=
  l x • (c.toScan.ker c.image s t).send (c.loadSlice D s) x

/-- Model-message integrand without final mask. -/
def sim (g : Msg) (v : ℝ) (y : V 3) (s : ℝ) :=
  c.D • relay c.K c.δ c.image.B s (sliceAt (readAt g) s) v y

theorem disintegrate_sim {r : ℝ} (hr : Round r c.image.B)
    (g : Msg) (hg : Cpt (readAt g)) (v : ℝ) (y : V 3) :
    Superpose (c.sim g v y) (c.launch g v y) := by
  refine Superpose.smul (f := fun s => relay _ _ _ s (sliceAt (readAt g) s) v y)
    (x := send c.K c.δ c.image.B g v y) ?_ _
  rw [send_apply]
  refine (Superpose.disintegrate ?_).congr ?_
  · exact (hg.mulVec (hr.beam_cont continuous_const continuous_const
      label_cont transverse_cont)).integrable
  intro s
  rw [relay_apply]
  simp only [label, transverse, sliceAt, readAt, tx_zero, sp_tx]

theorem disintegrate_out {D : Shot} {M : Masks} {j : ℕ} {l : Clip} {t : ℝ} {C : Studio}
    (s : Slotted D c D.G.lo j) (m : FitsMasks c l M)
    (well : D.F.Well 0 C M (D.G.sub D.G.lo j)) (foot : Foot 0 D.Y)
    (feed : (D.G.sub D.G.lo j).Feeds C D.Y (c.clock t)) (x : V 3) :
    Superpose (c.component D l t x) (D.out M j (tx (c.clock t) x)) := by
  refine ((Superpose.disintegrate
    (well.act_integrable foot (p := tx (c.clock t) x) feed)).shift (c.src.center 0)).congr ?_
  intro a
  rw [component, ← m.send, Scan.grid, s.grid, s.sym, s.imp]
  simp only [Sym.bridge, tx_zero, sp_tx, beq_self_eq_true]
  rfl

end Crossing

end

structure Payload (D : Hy Shot) (c : Hy Crossing) (g : Hy Msg) : Prop where
  cpt : Ev (Cpt (readAt g))
  active {s : Hy ℝ} : Ev (sliceAt (readAt g) s ≠ 0) → Snug s 0
  records {s : Hy ℝ} : Snug s 0 → Records c s (c.loadSlice D s) (sliceAt (readAt g) s)

omit [Clock] [Drum] [Gait] in
theorem negligible_superpose (ok : Scale.Ok) {f : Hy (ℝ → Ten ℂ)} {x : Hy (Ten ℂ)}
    (h : Ev (Superpose f x))
    (b : ∀ s : Hy ℝ, Ev (f s ≠ 0) → Snug s 0 ∧ ‖f s‖ ≺[powb] 1) :
    ‖x‖ ≺[powb] 1 := by
  refine ok.negl_iff.mpr fun p sp => .trans (.of_ev_eq (h.mono fun h => congrArg norm h.2)) ?_
  refine bound_int level_le_sub (.const 1) (c := 0) ?_
  intro s hs
  obtain ⟨h,negl⟩ := b s hs
  exact ⟨by unfold Snug at h; ugrow [h], ok.negl_iff.mp negl p sp⟩

namespace Scheduled

variable [TestAPI] [EngineTheory] (a : Scheduled D M c D.G.lo j l) (h : Stitch D M)
include a h

omit [EngineTheory] in
theorem launch_active {s : Hy ℝ} (hs : Ev (c.loadSlice D s ≠ 0)) : Snug s 0 := by
  have u := (snug_slice h.src.test hs).trans h.srcTime
  have e : Ev (s - 0 = c.src.center 0 + s - D.G.start) :=
    a.slot.mono fun s => by rw [s.start,Grid.start,add_sub_cancel_left,sub_zero]
  unfold Snug at *
  ugrow [u,e]

omit a [EngineTheory] in
theorem launch_audible (s : Hy ℝ) : Audible (c.loadSlice D s) := by
  let : Fact Scale.Ok := ⟨h.ok⟩
  exact ⟨h.foot.mono (fun foot => foot.slice _),
    fun x _ => (h.src.test.value _).mono sub_le_powb⟩

theorem superpose (ht : Snug t 0) (x : Hy (V 3)) :
    Ev (Superpose (c.component D l t x) (D.out M j (tx (c.clock t) x))) :=
  filter_all _ => c.disintegrate_out ¡a.slot ¡a.masks ¡(h.well a.cut) ¡h.foot
    ¡(h.feeds a.cut (a.time ht)) _

theorem launch {g : Hy Msg} (pay : Payload D c g) :
    Carries D M c j l (c.launch g) where
  silent ht x hx := by
    filter_upwards [hx,a.superpose h ht x] with _ hx p
    rw [p.2]
    simp only [Crossing.component,hx,zero_smul,integral_zero]
  model {t} ht z hz := by
    let x : Hy (V 3) := c.dst.pos t z
    obtain ⟨_,_,hr⟩ := (Spin.of_spool a.spool).round
    let r : Hy (ℝ → Ten ℂ) := c.sim g (z 0) (tx t (sp z))
    have sim : Ev (Superpose r (c.launch g (z 0) (tx t (sp z)))) :=
      filter_all _ => c.disintegrate_sim ¡hr _ ¡pay.cpt _ _
    refine negligible_superpose h.ok (f := fun s => c.component D l t x s - l x • r s)
      (filter_all _ => (¡(a.superpose h ht x)).sub ((¡sim).smul _)) ?_
    intro s ne
    have hs : Snug s 0 := by
      by_contra bad
      have u : Ev (sliceAt (readAt g) s = 0) :=
        by_contra fun ne => bad (pay.active (ev_not.mpr ne))
      have v : Ev (c.loadSlice D s = 0) :=
        by_contra fun ne => bad (a.launch_active h (ev_not.mpr ne))
      obtain ⟨_,⟨u,v⟩,ne⟩ := ((u.and v).and ne).exists
      simp only [Crossing.component,r,Crossing.sim,v,u,map_zero,Pi.zero_apply,smul_zero,
        sub_zero,ne_eq,not_true_eq_false] at ne
    exact ⟨hs, negligible_clip (a.send hs ht (launch_audible h _) (pay.records hs) hz)
      (.of_forall rfl) (a.clip.mono fun h => h _)⟩

end Scheduled

/-! ## Message magnitude -/

open scoped _root_.ContDiff

/-- Transverse control at a single label. -/
def Readable (g : Hy Msg) (v A : Hy ℝ) : Prop :=
  ∀ y : Hy (V 3), JetAt sub (giant 1400) A (g v) y

/-- Global transverse bounds. -/
structure Clear (g : Hy Msg) (A : Hy ℝ) : Prop where
  smooth : Ev (ContDiff ℝ ∞ (Function.uncurry g))
  at_label (v : Hy ℝ) : Readable g v A

variable {g : Hy Msg} {v A B : Hy ℝ}

section
omit [Clock] [Drum] [Gait]

theorem Readable.mono (h : Readable g v A) (b : A ≲[sub] B) : Readable g v B :=
  fun y => (h y).mono b

theorem Readable.smul (h : Readable g v A) (r : Hy ℝ) : Readable (r • g) v (r * A) :=
  fun y => (h y).const_smul .rfl

theorem Readable.feed {Ψ : Hy Clip} {p : Hy (V 3)} (h : Readable g (p 0 + Ψ p) A) :
    Feed Ψ g A p :=
  (h _).of_le (by upar)

theorem Clear.mono (h : Clear g A) (b : A ≲[sub] B) : Clear g B :=
  ⟨h.smooth, fun v => (h.at_label v).mono b⟩

theorem Clear.smul (h : Clear g A) (r : Hy ℝ) : Clear (r • g) (r * A) :=
  ⟨h.smooth.mono (fun h => h.const_smul r), fun v => (h.at_label v).smul r⟩

theorem Clear.val (h : Clear g A) (u : Hy ℝ) (x : Hy (V 3)) : ‖g u x‖ ≲[sub] A :=
  (h.at_label u x).val

/-- Input data in unit aperture. -/
structure Loaded {n : ℕ} (f : Hy (V n → Ten ℂ)) (q : Hy ℝ) : Prop where
  cont : Ev (Continuous f)
  supp : Ev (∀ x, f x ≠ 0 → ‖x‖ ≤ 1)
  cost (x : Hy (V n)) : ‖f x‖ ≲[sub] q

theorem Loaded.cpt {n : ℕ} {f : Hy (V n → Ten ℂ)} (h : Loaded f A) : Ev (Cpt f) :=
  filter_all _ => ⟨¡h.cont, .of_support_subset_isCompact (isCompact_closedBall 0 1) fun z hz =>
    Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (¡h.supp) z hz)⟩

private theorem clear_of_beam {n : ℕ} {f : Hy (V n → Ten ℂ)} (hf : Loaded f A)
    (u : Hy (V n → ℝ)) (X : Hy (V n → V 3)) (hu : Ev (Continuous u)) (hx : Ev (Continuous X))
    {B : Hy Spool} (b : SpoolOK B) (K δ : Hy ℝ)
    (smooth : Ev (ContDiff ℝ ∞ (Function.uncurry g)))
    (eqn : ∀ (l : Hy (List (Fin 3))) (v : Hy ℝ) (y : Hy (V 3)),
      Ev (pds l (g v) y = intV fun p => beam K δ (pds (l.map Arg.dst) B) v y (u p) (X p) *ᵥ f p)) :
    Clear g (K * A) := by
  refine ⟨smooth, fun v y => JetAt.of_pds (transverse_sm smooth _ _ _)
    (fun l hl => ?_) depth_powClosed⟩
  have sp := spin_deriv b l hl
  obtain ⟨_, _, hr⟩ := sp.round
  have e : Ev (‖pds l (g v) y‖ =
      ‖∫ p, beam K δ (pds (l.map Arg.dst) B) v y (u p) (X p) *ᵥ f p‖) :=
    filter_all _ => congrArg norm ((¡(eqn l v y)).trans (intV_eq
      ((¡hf.cpt).mulVec ((¡hr).beam_cont continuous_const continuous_const ¡hu ¡hx)).integrable))
  refine .trans (.of_ev_eq e) (bound_int level_le_sub (.const 1) (c := 0)
    fun p hp => ⟨?_, .trans (bound_mv _ _) (.mul sp.beam_cost (hf.cost p))⟩)
  filter_upwards [hf.supp, hp] with _ supp hp
  rw [sub_zero]
  exact supp p (fun h => hp (by rw [h,Matrix.mulVec_zero]))

theorem Loaded.send {B : Hy Spool} (h : Loaded (readAt g) A)
    (b : SpoolOK B) (K δ : Hy ℝ) : Clear (send K δ B g) (K * A) := by
  obtain ⟨_,_,hr⟩ := (Spin.of_spool b).round
  refine clear_of_beam h label transverse (.of_forall label_cont) (.of_forall transverse_cont)
    b K δ (filter_all _ => (¡hr).send_smooth ¡h.cpt) ?_
  intro l v y
  exact filter_all _ => ((¡hr).send_pds ¡h.cpt l).trans (send_apply ..)

theorem Loaded.relay {B : Hy Spool} {f : Hy VecFld} (h : Loaded f A)
    (b : SpoolOK B) (K δ : Hy ℝ) : Clear (relay K δ B 0 f) (K * A) := by
  obtain ⟨_,_,hr⟩ := (Spin.of_spool b).round
  refine clear_of_beam h (fun p => p 0) (fun p => tx 0 (sp p)) (.of_forall (continuous_apply _))
    (.of_forall (continuous_const.tx continuous_id.sp)) b K δ
    (filter_all _ => (¡hr).relay_smooth ¡h.cpt) ?_
  intro l v y
  exact filter_all _ => ((¡hr).relay_pds ¡h.cpt l).trans (relay_apply ..)

theorem Loaded.launch (h : Loaded (readAt g) A) (c : Hy Crossing)
    (b : SpoolOK c.image.B) :
    Clear (c.launch g) (c.D * (c.K * A)) :=
  (h.send b _ _).smul _

theorem Loaded.transmit {f : Hy VecFld} (h : Loaded f A)
    (c : Hy Crossing) (b : SpoolOK c.image.B) :
    Clear (c.transmit f) (c.D * (c.K * A)) :=
  (h.relay b _ _).smul _

end

/-! ## Junction -/

structure Screen where
  /-- Spatial clip. -/
  clip : Clip
  /-- Clip in new coordinates. -/
  χ : Clip
  /-- From new to old coordinates: phase defect. -/
  Ψ : Clip
  deriving Inhabited

namespace Screen

variable (P : Screen)

/-- Operation through the lens and through the next passage,
including passage price. -/
def sendOn (c : Crossing) (g : Msg) : Msg :=
  c.transmit (shiftLabel P.χ P.Ψ g)

def back (z : V 3) := tx (z 0 + P.Ψ z) (sp z)

def Joins (a b : Face) (η η' : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ η'/10 →
    P.clip (b.pos 0 z) = P.χ z ∧
    (P.χ z ≠ 0 → ‖P.back z‖ ≤ η ∧ b.pos 0 z = a.pos 0 (P.back z))

end Screen

variable {P : Hy Screen} {c' : Hy Crossing} {Y : Hy ℝ}

omit [Clock] [Drum] [Gait] in
theorem Clear.shift {K : Hy ℝ} (h : Clear g A)
    (sf : Surface K Y P.χ P.Ψ) : Loaded (shiftLabel P.χ P.Ψ g) A where
  cont := (sf.shift (h.smooth.mono fun h => h.continuous)).mono Cpt.cont
  supp := sf.small.mono fun h x hx =>
    h x (subset_tsupport _ (show P.χ x ≠ 0 from fun e => hx (by
      change P.χ x • (_ : Ten ℂ) = _
      rw [e,zero_smul])))
  cost x := by
    have b : P.χ x ≲[sub] 1 := by
      by_cases e : Ev (P.χ x = 0)
      · ugrow [e]
      exact sf.val ((ev_not.mpr e).mono (fun a => subset_tsupport _ a))
    change ‖P.χ x • g (x 0 + P.Ψ x) (tx 0 (sp x))‖ ≲[sub] A
    simp only [norm_smul, Real.norm_eq_abs]
    ugrow [b, h.val (x 0 + P.Ψ x) (tx 0 (sp x))]

namespace Carries

variable (car : Carries D M c j P.clip g)
  (a : Scheduled D M c i j P.clip)
  (joins : Ev (P.Joins c.dst c'.src c.η c'.η))
  (sf : Surface c'.K Y P.χ P.Ψ) (hg : Clear g A) (m : A ≲[powb] 1)
include car a joins sf hg m

omit [Clock] [Drum] [Gait] in
theorem records :
    Records c' 0 (D.sample M j) (shiftLabel P.χ P.Ψ g) := by
  have next := hg.shift sf
  refine ⟨next.cont, next.supp, fun x => ((next.cost x).mono sub_le_powb).trans m, ?_⟩
  intro z hz
  by_cases e : Ev (P.χ z = 0)
  · have clip : Ev (P.clip (c'.src.pos 0 z) = 0) :=
      filter_all _ => ((¡joins) z ¡hz).1.trans ¡e
    have v : Ev (‖D.sample M j (c'.src.pos 0 z) - shiftLabel P.χ P.Ψ g z‖ = 0) := by
      filter_upwards [a.quiet car clip,e] with _ q e
      change ‖(_ : Ten ℂ) - P.χ z • (_ : Ten ℂ)‖ = _
      rw [q,e,zero_smul,sub_self,norm_zero]
    ugrow [v]
  have back := (ev_not.mpr e)
  have ha : Ev (‖P.back z‖ ≤ c.η) := filter_all _ => (((¡joins) z ¡hz).2 ¡back).1
  intro nn
  refine a.pull car _ ha (nn.trans (.of_ev_eq ?_))
  filter_upwards [joins,hz,back] with _ joins hz ne
  rw [← ((joins z hz).2 ne).2,(joins z hz).1,Screen.back,sp_tx]
  rfl

/-- A junction step of model evolution. -/
theorem sendOn [TestAPI] [EngineTheory] (h : Stitch D M)
    {k : Hy ℕ} (b : Scheduled D M c' j k l) :
    Carries D M c' k l (P.sendOn c' g) :=
  b.transmit h a.cut (car.records a joins sf hg m)

end Carries

/-- Passage and lens gain hypothesis at an output label.
Includes the price of the passage. -/
def Paid (c : Hy Crossing) (P : Hy Screen) (k Y v q : Hy ℝ) : Prop :=
  ∃ r m : Hy ℝ, LensGain k c.K r Y P.χ P.Ψ (v+c.δ) m ∧ c.D*m ≲[sub] q

namespace Clear
omit [Clock] [Drum] [Gait]

variable [Fact Scale.Ok] {k q : Hy ℝ}
  (h : Clear g A) (m : A ≲[powb] 1) (pk : Pitch k c.K)
  (b : SpoolOK c.image.B) (sf : Surface c.K Y P.χ P.Ψ)
include h m pk b sf

/-- With improved input cost locally (B). -/
theorem sendOn_local (mb : 1 ≲[powb] B) (pay : Paid c P k Y v q)
    (near : ∀ p : Hy (V 3), Ev (p ∈ tsupport P.χ) →
      CloseLabel k (v+c.δ) (p 0) → Readable g (p 0+P.Ψ p) B) :
    Readable (P.sendOn c g) v (B*q) := by
  obtain ⟨r,d,gain,cost⟩ := pay
  have light : Light k P.χ P.Ψ (v+c.δ) g B :=
    ⟨h.smooth.mono (fun h => h.of_le (by simp)), mb, fun hp cl => (near _ hp cl).feed,
      fun _ => ⟨A,m,(h.at_label _).feed⟩⟩
  have raw : Readable (refract c.K c.δ c.image.B P.χ P.Ψ g) v (B*d) :=
    gain.estimate pk sf light b
  exact (raw.smul c.D).mono (by ugrow [cost])

omit m in
theorem sendOn (ma : A ≐[powb] 1) (pay : ∀ v : Hy ℝ, Paid c P k Y v q) :
    Clear (P.sendOn c g) (A*q) where
  smooth := (sf.refract_smooth (δ := c.δ) b (h.smooth.mono fun h => h.continuous)).mono
    fun h => h.const_smul c.D
  at_label v := h.sendOn_local ma.1 pk b sf ma.2 (pay v) fun _ _ _ => h.at_label _

end Clear

/-! ### Locality -/

section
open scoped Ultra.LocalTactic Ultra.LocalTools
omit [Scale] [Clock] [Drum] [Gait]

@[local_rule] theorem local_carries :
    Local YY (fun x : Hy (ℝ × Shot × Masks × Crossing × ℕ × Clip × Msg) =>
      @Carries ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2.1 x.2.2.2.2.2.2) := by
  local_fields
  show_local

@[local_rule] theorem local_jetAt_sub {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Local YY (fun x : Hy (ℝ × ℕ × ℝ × (E → F) × E) =>
      letI : Scale := ⟨x.1⟩
      JetAt sub x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) := by
  local_fields
  show_local

@[local_rule] theorem local_readable :
    Local YY (fun x : Hy (ℝ × Msg × ℝ × ℝ) =>
      @Readable ⟨x.1⟩ x.2.1 x.2.2.1 x.2.2.2) := by
  show_local

@[local_rule] theorem local_clear :
    Local YY (fun x : Hy (ℝ × Msg × ℝ) => @Clear ⟨x.1⟩ x.2.1 x.2.2) := by
  local_fields
  show_local

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.Paths
