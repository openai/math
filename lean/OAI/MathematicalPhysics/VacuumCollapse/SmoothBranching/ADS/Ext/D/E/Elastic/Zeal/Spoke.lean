module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.Ore.Wager
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.WageMac.Award
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseElementary
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Engine.Kiln.ClaspLatch

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcBasic
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.ElasticZealSandwich
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Session.Eligible.ElasticZealTitle

/-!
# An input to aim the bite

For the compact solver in F.D8 (actual-chamber compact response),
at the fiber of pair type. The pilot pulse hits a TT using two
columns of the hard-edge symbol. We are after a joint transaction
that approximately hits a prescribed petal.

Here we prepare its white input. We extend data from the full
incidence diagonal. We only need value there (no jets), but we still
have to enforce support of this input and holomorphic tests in two
different sets of widths. For this we read the booth coordinates
from a pair of the intercepts. Use the passive variables of just
the first of these. We'll compactify at day scale in directions off
the diagonal, i.e., on the increments from the intercepts of the
read-back point; compactifying using the center itself instead
could intrude on diagonal data. We handle the session table all at
once, using liftability of the rail slopes and their gap on the basket.

We use pilot badge estimates to pick which such data to feed
at each of the two edges. Finally we upgrade approximate aiming
into an exact hit for the bite at pilot; we can use this for
exactly paying for a session family of packets on the parent
ray (`child`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal

set_option autoImplicit false

-- Profiles carry many curried arguments.

set_option synthInstance.maxSize 2048
set_option genSizeOf false
set_option genInjectivity false

noncomputable section

section

open ZoomCalc Place ScopeGlass WageMac
open scoped Matrix ZoomCalc.Tablet

variable [Zoom]

namespace Spoke

/-! ## Day-size walks and bumps -/

def Day (w : ℝ) : (K → K) → Prop := (Tests.discK w).walk

namespace Day
variable {w r u : ℝ} {f g : K → K}

theorem const (x : K) : Day w (fun _ => x) := (Tests.discK w).const x

theorem add (hf : Day w f) (hg : Day w g) : Day w (fun i => f i + g i) := by
  refine ⟨hf.1.add hg.1, fun t ht => ?_⟩
  rw [add_sub_add_comm]
  exact (hf.2 _ ht).add (hg.2 _ ht)

theorem sub (hf : Day w f) (hg : Day w g) : Day w (fun i => f i - g i) := by
  refine ⟨hf.1.sub hg.1, fun t ht => ?_⟩
  rw [sub_sub_sub_comm]
  exact (hf.2 _ ht).sub (hg.2 _ ht)

theorem scale (hf : Day w f) {x} (hx : Price u x) (h : r ≤ u + w) :
    Day r (fun i => x * f i) := by
  refine ⟨(Arc.const _).mul hf.1, fun t ht => ?_⟩
  rw [← mul_sub]
  exact (hx.mul_high (hf.2 _ ht)).mono h

theorem bump [ElemTheory] (hf : Day 0 f) : Arc (fun i => (f i).smoothTransition) :=
  hf.1.smoothTransition fun _ ht => (hf.2 _ ht).price

end Day

def cap (w : ℝ) (y : K) : K :=
  (1 - mon (-w) * y).smoothTransition * (1 + mon (-w) * y).smoothTransition

theorem Day.cap [ElemTheory] {w : ℝ} {y} (h : Day w y) :
    Arc (fun i => cap w (y i)) := by
  have hy := h.scale (Price.mon (-w)) (neg_add_cancel w).ge
  exact (((Day.const 1).sub hy).bump).mul (((Day.const 1).add hy).bump)

theorem lift_cap {A R : Type} [Reps A R] {W : Set A} {y : A → K}
    (h : LiftsOn y W) (w : ℝ) :
    LiftsOn (fun i => cap w (y i)) W := by
  have hy := (LiftsOn.const (mon (-w))).mul h
  exact ((LiftsOn.const 1).sub hy).smoothTransition.mul
    ((LiftsOn.const 1).add hy).smoothTransition

@[simp] theorem cap_zero (w) : cap w 0 = 1 := by simp [cap]

theorem cap_price (w) (y) : Price 0 (cap w y) :=
  ((Price.smoothTransition _).mul (Price.smoothTransition _)).mono (by rw [add_zero])

theorem cap_support {w y} (h : cap w y ≠ 0) : Price w y := by
  obtain ⟨hp, hm⟩ := mul_ne_zero_iff.mp h
  have h₁ := lt_of_not_ge (mt K.smoothTransition.zero_of_nonpos hp)
  have h₂ := lt_of_not_ge (mt K.smoothTransition.zero_of_nonpos hm)
  have h₀ : Price 0 (mon (-w) * y) :=
    Price.one.of_abs_le (by rw [abs_one, abs_le]; constructor <;> linarith)
  simpa only [add_zero, ← mul_assoc, ← mon_add, add_neg_cancel, mon_zero, one_mul] using
    (Price.mon w).mul h₀

/-! ## Incidence readback -/

variable [Request] [Design] [Forecast]
variable {b : Book} (a : Atlas b) (n : Node b.page) (e : Edge n.kind)

local notation "d" => (n.date.val + 0.2 : ℝ)
local notation "ray" => (fun j => n.ray (dims.hit e j))
local notation "Y" => (Part → YT)

def dx (c : a.Cell) (j : Part) := (a.line c (ray j)).vX

def tilt (c : a.Cell) (j : Part) :=
  let l := a.line c (ray j)
  l.vZ - a.lamp.τ ^ 3 * l.cost

def diag (c : a.Cell) (z : Booth) : Y := fun j =>
  a.scores c (ray j) z

section
variable (j k : Part)

def reach (c : a.Cell) : K := (dx a n e c j - dx a n e c k)⁻¹

def back (c : a.Cell) (y : Y) : Booth :=
  let t := reach a n e j k c * ((y k).1 0 - (y j).1 0)
  (![ (y j).1 1 + tilt a n e c j * t,
      (y j).1 0 + dx a n e c j * t, t],
    (y j).2)

end

variable {a n} {c : a.Cell} (hv : a.Venue)
include hv

theorem dx_price (hc : a.works c n.job) (j) : Price 0 (dx a n e c j) :=
  ((hv.turf hc).line (r := ray j) rfl).x

theorem tilt_price (hc : a.works c n.job) (j) : Price b.narrow (tilt a n e c j) := by
  let l := a.line c (ray j)
  have hl := (hv.turf hc).line (r := ray j) rfl
  have hf : 0 < b.f := by eprice [b.yr.pos]
  have hz : Price 0 l.vZ := hl.z.mono (by eprice [hf])
  have hs : Price 0 (l.vZ ^ 2 + l.vX ^ 2) := ((hz.pow 2).add (hl.x.pow 2)).mono (by simp)
  have hc : Price 0 l.cost :=
    hs.of_abs_le (by
      rw [Line.cost, abs_div, abs_of_pos (by norm_num : (0 : K) < 2)]
      exact div_le_self (abs_nonneg _) (by norm_num))
  exact hl.z.sub (((hv.clear.price.price.pow 3).mul hc).mono (by eprice [hf]))

variable {j k : Part}

theorem slope_low (hc : a.works c n.job) (hjk : j ≠ k) :
    Low 0 (dx a n e c j - dx a n e c k) :=
  (hv.turf hc).slope rfl rfl fun h =>
    (dims.hit_inj e).ne hjk (eq_of_heq (Ray.mk.inj h).2)

theorem back_diag (hc : a.works c n.job) (hjk : j ≠ k) (z : Booth) :
    back a n e j k c (diag a n e c z) = z := by
  have sub :
      (diag a n e c z k).1 0 - (diag a n e c z j).1 0 =
      (dx a n e c j - dx a n e c k) * z.1 2 := by
    rw [sub_mul]
    exact sub_sub_sub_cancel_left _ _ _
  simp only [back, reach, sub, inv_mul_cancel_left₀ (slope_low e hv hc hjk).ne_zero]
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i
  · exact sub_add_cancel _ _
  · exact sub_add_cancel _ _
  · rfl

local notation "wi" => b.dayX d
local notation "bwi" => (b.dayX d + b.clock)
local notation "sz" => b.py d
local notation "bsz" => (b.pp d + b.clock)

theorem back_walk (hc : a.works c n.job) (hjk : j ≠ k) {y}
    (hy : ((layout a n).W e).tests.walk y) :
    (b.checks d).walk (fun r => back a n e j k c (y r)) := by
  have ts (j : Part) : Day wi (fun r => (y r j).1 0) := (hy j).1 0
  have hp : Price 0 (reach a n e j k c) := (slope_low e hv hc hjk).inv.mono (by simp)
  have ht := ((ts k).sub (ts j)).scale hp (zero_add wi).ge
  refine ⟨fun i => ?_, (hy j).2⟩
  have ws := widths (shift n)
  have wb : bwi ≤ b.narrow + wi := ws.narrow.le.trans <|
    le_add_of_nonneg_right (((ws.py.trans ws.pp).trans ws.dayX).le)
  fin_cases i
  · exact Day.add ((hy j).1 1) (ht.scale (tilt_price e hv hc j) wb)
  · exact Day.add ((hy j).1 0) (ht.scale (dx_price e hv hc j) (zero_add wi).ge)
  · exact ht

theorem diag_walk (hc : a.works c n.job) {z}
    (hz : (b.checks d).walk z) :
    ((layout a n).W e).tests.walk (fun r => diag a n e c (z r)) := by
  have ht : Day wi (fun r => (z r).1 2) := hz.1 2
  refine fun j => ⟨fun i => ?_, hz.2⟩
  have ws := widths (shift n)
  have wb : bwi ≤ b.narrow + wi := ws.narrow.le.trans <|
    le_add_of_nonneg_right (((ws.py.trans ws.pp).trans ws.dayX).le)
  fin_cases i
  · exact Day.sub (hz.1 1) (ht.scale (dx_price e hv hc j) (zero_add wi).ge)
  · exact Day.sub (hz.1 0) (ht.scale (tilt_price e hv hc j) wb)

theorem diag_support (s : PS a) (hc : a.works s.1.cell n.job)
    {z} (hz : a.Wax s.1.cell n d z) :
    ((layout a n).W e).fits s (diag a n e s.1.cell z) := by
  obtain ⟨hb, hx, ht⟩ := (a.wax_iff ..).mp hz
  have ws := widths (shift n)
  have pt : Price 0 (z.1 2) :=
    by simpa [Atlas.center] using (ht.mono ws.py.le).add (((hv.turf hc).center (n := n) rfl).apply 3)
  refine fun j => ⟨fun i => ?_, trivial⟩
  fin_cases i
  · change Price sz ((z.1 1 - _ * _) - (_ - _ * _))
    rw [sub_sub_sub_comm, ← mul_sub]
    exact hx.sub (((dx_price e hv hc j).mul ht).mono (zero_add sz).ge)
  · change Price bsz ((z.1 0 - _ * _) - 0)
    rw [sub_zero]
    exact hb.sub (((tilt_price e hv hc j).mul pt).mono (by rw [add_zero]; exact ws.pulse.le))

section
variable {A R : Type} [Reps A R] {W : Set A} {C : A → a.Cell}

theorem lift_dx (hc : LiftsOn C W) (j) : LiftsOn (fun p => dx a n e (C p) j) W :=
  (hv.read.vX.apply _).comp hc (Set.mapsTo_univ ..)

theorem lift_tilt (hc : LiftsOn C W) (j) : LiftsOn (fun p => tilt a n e (C p) j) W := by
  have x := lift_dx e hv hc j
  have z := (hv.read.vZ.apply (ray j)).comp hc (Set.mapsTo_univ ..)
  exact z.sub ((LiftsOn.const _).mul (((z.pow _).add (x.pow _)).div
    (LiftsOn.const 2) (by intros; norm_num)))

theorem lift_diag (hc : LiftsOn C W) {z : A → Booth} (hz : LiftsOn z W) :
    LiftsOn (fun p => diag a n e (C p) (z p)) W := by
  refine .pi fun j => LiftsOn.pair (.pi fun i => ?_) hz.snd
  fin_cases i
  · exact (hz.fst.apply 1).sub ((lift_dx e hv hc j).mul (hz.fst.apply 2))
  · exact (hz.fst.apply 0).sub ((lift_tilt e hv hc j).mul (hz.fst.apply 2))

theorem lift_back (hw : ∀ p ∈ W, a.works (C p) n.job) (hjk : j ≠ k)
    (hc : LiftsOn C W) {y : A → Y} (hy : LiftsOn y W) :
    LiftsOn (fun p => back a n e j k (C p) (y p)) W := by
  have ht := (((lift_dx e hv hc j).sub (lift_dx e hv hc k)).inv
    (fun p hp => (slope_low e hv (hw p hp) hjk).ne_zero)).mul
    (((hy.apply k).fst.apply 0).sub ((hy.apply j).fst.apply 0))
  refine LiftsOn.pair (.pi fun i => ?_) (hy.apply j).snd
  fin_cases i
  · exact ((hy.apply j).fst.apply 1).add ((lift_tilt e hv hc j).mul ht)
  · exact ((hy.apply j).fst.apply 0).add ((lift_dx e hv hc j).mul ht)
  · exact ht

end

/-! ## Compactification -/

omit hv

variable (b n) in
def mask (J : Finset Part) (y z : Y) : K :=
  ∏ i ∈ J, cap wi ((y i).1 0 - (z i).1 0) * cap bwi ((y i).1 1 - (z i).1 1)

@[simp] theorem mask_diag (J) (y) : mask b n J y y = 1 := by simp [mask]

theorem mask_price (J) (y z) : Price 0 (mask b n J y z) := by
  unfold mask
  induction J using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact .one
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi]
    exact (((cap_price _ _).mul (cap_price _ _)).mul ih).mono (by simp)

theorem mask_congr {y y' z z' : Y}
    (hy : ∀ i, (y i).1 = (y' i).1) (hz : ∀ i, (z i).1 = (z' i).1) (J) :
    mask b n J y z = mask b n J y' z' := by simp only [mask, hy, hz]

theorem mask_arc [ElemTheory] (J) {y z}
    (hy : ((layout a n).W e).tests.walk y)
    (hz : ((layout a n).W e).tests.walk z) :
    Arc (fun r => mask b n J (y r) (z r)) := by
  unfold mask
  induction J using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const 1
  | @insert i J hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((Day.sub ((hy i).1 0) ((hz i).1 0)).cap.mul
      (Day.sub ((hy i).1 1) ((hz i).1 1)).cap).mul ih

theorem lift_mask {A R : Type} [Reps A R] {W : Set A} {y z : A → Y}
    (hy : LiftsOn y W) (hz : LiftsOn z W) (J) :
    LiftsOn (fun p => mask b n J (y p) (z p)) W := by
  unfold mask
  induction J using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact .const 1
  | @insert i J hi ih =>
    simp only [Finset.prod_insert hi]
    exact ((lift_cap (((hy.apply i).fst.apply 0).sub ((hz.apply i).fst.apply 0)) wi).mul
      (lift_cap (((hy.apply i).fst.apply 1).sub ((hz.apply i).fst.apply 1)) bwi)).mul ih

theorem mask_support (s : PS a) {y z} (h : mask b n Finset.univ y z ≠ 0)
    (hz : ((layout a n).W e).fits s z) :
    ((layout a n).W e).fits s y := by
  refine fun j => ⟨fun i => ?_, trivial⟩
  obtain ⟨hx, hb⟩ := mul_ne_zero_iff.mp
    (Finset.prod_ne_zero_iff.mp h j (Finset.mem_univ _))
  rw [← sub_add_sub_cancel _ ((z j).1 i)]
  refine Price.add ?_ ((hz j).1 i)
  have w := widths (shift n)
  fin_cases i
  · exact (cap_support hx).mono (w.pp.trans w.dayX).le
  · exact (cap_support hb).mono (add_le_add_left w.dayX.le _)

/-! ## Extension -/

abbrev Flower (a : Atlas b) := Session a → Booth → KC

def puff (j k : Part) (F : Flower a) (s : Session a) (y : Y) : KC :=
  let z := back a n e j k s.cell y
  (mask b n Finset.univ y (diag a n e s.cell z) : KC) * F s z

theorem puff_price {F : Flower a} {q} (h : Price q F) :
    Price q (puff e j k F) := fun s _ =>
  ((mask_price ..).ofK.mul ((h.apply s).apply _)).mono (zero_add q).ge

include hv

theorem puff_diag {F : Flower a} {s : Session a}
    (hc : a.works s.cell n.job) (hjk : j ≠ k) (z) :
    puff e j k F s (diag a n e s.cell z) = F s z := by
  simp [puff, back_diag e hv hc hjk]

variable {U : Set (Session a)} {F : Flower a} (hF : Petal n U F)
include hF

omit hv in
theorem puff_off {s} (hs : s ∉ U) : puff e j k F s = 0 := by
  funext y
  simp [puff, hF.mask hs]

omit hv in
theorem puff_tie (s) {y y'} (hy : ((layout a n).W e).tests.tie y y') :
    puff e j k F s y = puff e j k F s y' := by
  have eq (i) : (y i).1 = (y' i).1 := (hy i).1
  have ez : (back a n e j k s.cell y).1 = (back a n e j k s.cell y').1 := by
    simp only [back, eq]
  unfold puff
  exact congrArg₂ _ (congrArg _ (mask_congr eq (by intro i; simp only [diag, Atlas.scores, ez]) _))
    ((hF.ready s).tie ⟨ez, (hy j).2⟩)

variable {g : G.Head.Roll b.page K}

theorem puff_comfy [ElemTheory] (hb : Basket g n U) (hjk : j ≠ k) :
    Comfy (layout a n).tests ((layout a n).W e) (fun p => puff e j k F p.1) where
  lift := by
    refine (hb.lift.comp LiftsOn.id.fst.fst (Set.mapsTo_univ ..)).split ?_ ?_
    · let W := {p : PS a × Y | p ∈ Set.univ ∧ p.1.1 ∈ U}
      have hc : LiftsOn (fun p => p.1.1.cell) W := LiftsOn.id.fst.fst.fst
      have hz := lift_back e hv (fun _ h => (hb.eligible h.2).works)
        hjk hc LiftsOn.id.snd
      exact (lift_mask LiftsOn.id.snd (lift_diag e hv hc hz) _).ofK.mul
        (hF.lift.comp (LiftsOn.id.fst.fst.pair hz) (Set.mapsTo_univ ..))
    · exact (LiftsOn.const 0).congr fun p hp => (congrFun (puff_off e hF hp.2) p.2).symm
  arc {p y} hp hy := by
    rw [show _ = _ from hp]
    by_cases hs : (p 0).1 ∈ U
    · have hc := (hb.eligible hs).works
      have hz := back_walk e hv hc hjk hy
      exact (mask_arc e _ hy (diag_walk e hv hc hz)).ofK.mul
        ((hF.ready _).arc hz)
    · simp only [puff_off e hF hs]
      exact .const 0
  tie hp hy := by
    rw [show _ = _ from hp]
    exact puff_tie e hF _ hy
  supp {p y} hy := by
    by_cases hs : p.1 ∈ U
    · obtain ⟨hm, hz⟩ := mul_ne_zero_iff.mp hy
      refine mask_support e p ?_
        (diag_support e hv p (hb.eligible hs).works ((hF.ready _).supp hz))
      exact fun h => hm (by rw [h]; simp)
    exact (hy (congrFun (puff_off e hF hs) y)).elim
  slow y := by
    rintro ⟨s, _, _, rfl⟩
    exact (layout a n).tests.code.const (puff e j k F s y)

end Spoke

namespace Spoke

/-! ## Two columns -/

theorem lift_inverse {A R : Type} [Reps A R]
    {U : Set A} {M : A → KMat 2 2} (h : LiftsOn M U)
    (hne : ∀ p ∈ U, (M p).det ≠ 0) :
    LiftsOn (fun p => ((M p)⁻¹).map KC.ofK) U := by
  have det : LiftsOn (fun p => (M p).det) U := by
    simp only [Matrix.det_fin_two]
    exact ((h.entry _ _).mul (h.entry _ _)).sub ((h.entry _ _).mul (h.entry _ _))
  have adj : LiftsOn (fun p => (M p).adjugate) U := by
    simp only [Matrix.adjugate_fin_two]
    refine .matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact h.entry 1 1
    · exact (h.entry 0 1).neg
    · exact (h.entry 1 0).neg
    · exact h.entry 0 0
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  exact .matrix fun i j => ((det.inv hne).mul (adj.entry i j)).ofK

variable [Request] [Design] [Forecast]
variable {b : Book} {a : Atlas b} {n : Node b.page}

abbrev Note (a : Atlas b) := Session a → Booth → Fin 2 → KC

def inputs (n : Node b.page) (F : Note a) : Note a :=
  fun s z => ((a.pennant s.cell n none)⁻¹).map KC.ofK *ᵥ F s z

variable {U : Set (Session a)} {g : G.Head.Roll b.page K}
variable [Symbol.Boards]
variable (hp : Prints a n) (hn : n.kind = .pair) (hb : Basket g n U)
include hp hn hb

theorem verified {s} (hs : s ∈ U) : Verified a s.cell n none :=
  hp.verified (hb.eligible hs).works trivial (.inr hn)

variable {F : Note a}

theorem inputs_response {s} (hs : s ∈ U) (z) :
    (a.pennant s.cell n none).map KC.ofK *ᵥ inputs n F s z = F s z := by
  unfold inputs
  rw [show KC.ofK = (algebraMap K KC : K → KC) from rfl]
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ ?_,
    Matrix.map_one, Matrix.one_mulVec]
  · exact map_zero _
  · exact map_one _
  exact isUnit_iff_ne_zero.mpr (verified hp hn hb hs).det.ne_zero

theorem inputs_price (h : Petal n U F) {q} (p : Price q F) :
    Price (q - 10 * b.i 10) (inputs n F) := by
  intro s z
  by_cases hs : s ∈ U
  · have pm : Price (-(10 * b.i 10)) (((a.pennant s.cell n none)⁻¹).map KC.ofK) :=
      price_matrix_iff.mpr fun i j =>
        (price_matrix_iff.mp (verified hp hn hb hs).inv i j).ofK
    exact (pm.mulVec ((p.apply s).apply z)).mono (by rw [sub_eq_add_neg, add_comm])
  rw [inputs, h.mask hs, Pi.zero_apply, Matrix.mulVec_zero]
  exact .zero

theorem inputs_petal (h : Petal n U F) : Petal n U (inputs n F) where
  ready s := (h.ready s).linear ((Matrix.mulVecLin _).restrictScalars K)
  mask hs := funext fun z => by rw [inputs, h.mask hs, Pi.zero_apply, Matrix.mulVec_zero]
  lift := by
    refine (hb.lift.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).split ?_ ?_
    · let W := {p : Session a × Booth | p ∈ Set.univ ∧ p.1 ∈ U}
      have col side : LiftsOn (fun p => a.badge p.1.cell n none (dims.corner _ side) 0) W :=
        (hp.looks (.inr hn) side 0).comp LiftsOn.id.fst.fst fun _ h => (hb.eligible h.2).works
      have lm : LiftsOn (fun p => a.pennant p.1.cell n none) W := by
        refine .matrix fun i j => ?_
        fin_cases j
        · exact (col false).apply i
        · exact (col true).apply i
      exact (lift_inverse lm (fun _ h => (verified hp hn hb h.2).det.ne_zero)).mulVec
        (h.lift.mono (Set.subset_univ _))
    · refine (LiftsOn.const 0).congr fun p hs => ?_
      simp only [Function.uncurry, inputs, h.mask hs.2, Pi.zero_apply, Matrix.mulVec_zero]

end Spoke

namespace Spoke

/-! ## Joint white feed -/

open scoped Classical

variable [Request] [Design] [Forecast]
variable {b : Book} {a : Atlas b} {n : Node b.page}

def side (e : Edge n.kind) : Fin 2 :=
  if e = dims.corner n.kind false then 0 else 1

def feed (n : Node b.page) (j k : Part) (F : Note a) : Sw a n :=
  fun e w => if dims.Feature e ∧ w = 0 then
    fun p => puff e j k (fun s z => inputs n F s z (side (n := n) e)) p.1
  else 0

variable {j k : Part} {F : Note a}

theorem feed_white : White n (feed n j k F) := by
  intro e w h
  by_contra he
  exact h (ite_eq_right he)

variable [Symbol.Boards]
variable {U : Set (Session a)} {g : G.Head.Roll b.page K}
variable (hv : a.Venue) (hp : Prints a n) (hn : n.kind = .pair) (hb : Basket g n U)
include hp hn hb

theorem feed_price (h : Petal n U F) {q} (p : Price q F) :
    Price (q - 10 * b.i 10) (feed n j k F) := by
  intro e w
  unfold feed
  split
  · intro z
    exact (puff_price e (fun _ _ => (inputs_price hp hn hb h p) _ _ _)).apply z.1
  · exact .zero

include hv

theorem feed_ok [ElemTheory] (hjk : j ≠ k) (h : Petal n U F) :
    SpanOK n U (feed n j k F) := by
  have hi := inputs_petal hp hn hb h
  constructor
  · intro e w
    unfold feed
    split
    · exact puff_comfy e hv (hi.apply _) hb hjk
    · exact .zero
  · intro e w z hz
    unfold feed
    split
    · exact puff_off e (hi.apply _) hz
    · rfl

theorem feed_lead (hjk : j ≠ k) {s} (hs : s ∈ U) (z) :
    leading n (feed n j k F) s z = F s z := by
  let e := dims.corner n.kind
  have he t : dims.Feature (e t) :=
    (dims.feature_iff_corner _).mpr ⟨hn, _, rfl⟩
  have ne : e false ≠ e true :=
    (dims.corner_injective (.inr hn)).ne (by decide)
  have pair : (Finset.univ : Finset (Edge n.kind)).filter dims.Feature = {e false, e true} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, dims.feature_iff_corner,
      and_iff_right hn, Bool.exists_bool, Finset.mem_insert, Finset.mem_singleton, e]
  have feed_corner t :
      feed n j k F (e t) 0 (s, 0) (diag a n (e t) s.cell z) =
        inputs n F s z (side (n := n) (e t)) := by
    rw [feed, ite_eq_left ⟨he t, rfl⟩]
    exact puff_diag _ hv (hb.eligible hs).works hjk z
  have sf : side (n := n) (e false) = 0 := ite_eq_left rfl
  have st : side (n := n) (e true) = 1 := ite_eq_right (Ne.symm ne)
  unfold diag at feed_corner
  rw [leading, pair, Finset.sum_pair ne, feed_corner, feed_corner, sf, st]
  refine Eq.trans ?_ (inputs_response hp hn hb hs z)
  funext α
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two]
  exact congrArg₂ _ (mul_comm ..) (mul_comm ..)

omit hv in
theorem lead_price {W : Sw a n} {q} (h : Price q W) {s} (hs : s ∈ U) (z) :
    Price (q - 2 * b.i 10) (leading n W s z) := by
  refine Price.sum fun e he => ?_
  obtain ⟨-, t, rfl⟩ := (dims.feature_iff_corner _).mp (Finset.mem_filter.mp he).2
  rw [sub_eq_add_neg]
  exact ((((h.apply _).apply _).apply _).apply _).smul fun α =>
    (((verified hp hn hb hs).badge t 0).apply α).ofK

end Spoke

/-! ## Aiming the bite -/

open Spoke

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket]
variable {b : Book} {o : Engine.Office b} {n : Node b.page}
variable {U : Set (Session o.a)}

variable [ElemTheory] [Symbol.Boards]
variable (hv : o.a.Venue) (hp : Prints o.a n) (hn : n.kind = .pair) (hb : Basket o.g n U)
include hv hp hn hb

theorem aim {d : WageMac.Desk o n} (law : Law d U)
    {F : Note o.a} (h : Petal n U F) {q : ℝ} (p : Price q F) :
    ∃ W, SpanOK n U W ∧ White n W ∧ Price (q - 10 * b.i 10) W ∧ d.bite W = F := by
  have firm : Firm (fun W => SpanOK n U W ∧ White n W) :=
    let fw := firm_white (a := o.a) n
    let fs := firm_span n U
    ⟨⟨fs.zero, fw.zero⟩, fun x y => ⟨fs.add x.1 y.1, fw.add x.2 y.2⟩,
      fun x => ⟨fs.neg x.1, fw.neg x.2⟩,
      fun f => ⟨fs.close fun r => let ⟨_, x, p⟩ := f r; ⟨_, x.1, p⟩,
        fw.close fun r => let ⟨_, x, p⟩ := f r; ⟨_, x.2, p⟩⟩⟩
  have hf : 0 < b.f := by eprice [b.yr.pos]
  have low : 0 < b.i 10 := by eprice [hf]
  have gap : 11 * b.i 10 < 0.9 * b.i 11 := by eprice [hf]
  have here (F : Note o.a) (h : Petal n U F) {r}
      (pay : ∀ s ∈ U, ∀ z, o.a.Wax s.cell n (n.date.val + 0.2) z → Price r (F s z)) :
      Price r F := by
    intro s z
    by_cases hs : s ∈ U
    · by_cases hz : o.a.Wax s.cell n (n.date.val + 0.2) z
      · exact pay _ hs _ hz
      rw [(h.ready s).out hz]
      exact .zero
    rw [h.mask hs, Pi.zero_apply]
    exact .zero
  suffices ∃ W, (SpanOK n U W ∧ White n W) ∧ Price (q - 10 * b.i 10) W ∧ d.bite W = F by
    simpa only [and_assoc]
  refine correct_price firm d.bite (fun _ _ v w => law.bite_add hn v.1 v.2 w.1 w.2)
    ?_ (Petal n U) _ low ?_ F h p
  · refine fun t => ⟨t + 2 * b.i 10, fun W hw p =>
      here _ (law.bite_petal hn hw.1 hw.2) fun s hs z hz => ?_⟩
    have a := (law.bite_near hn hw.1 hw.2 p s hs z hz).mono (q := t) (by linarith only [low, gap])
    have b := (lead_price hp hn hb p hs z).mono (q := t) (by linarith only)
    simpa only [sub_add_cancel] using a.add b
  · intro r _ G hG pG
    obtain ⟨j, k, hjk⟩ := exists_pair_ne Place.Part
    have h := feed_ok hv hp hn hb hjk hG
    have pw := feed_price (j := j) (k := k) hp hn hb hG pG
    have hr := hG.sub (law.bite_petal hn h feed_white)
    refine ⟨_, ⟨h, feed_white⟩, pw, hr, here _ hr (fun s hs z hz => ?_)⟩
    have out := law.bite_near hn h feed_white pw s hs z hz
    rw [feed_lead hv hp hn hb hjk hs] at out
    exact out.sub_symm.mono (by linarith only [gap])

end

/-!
## Read session packet families

Preparation for paying a ray bill: sandwiched, readable petal.
-/

open ZoomCalc Place Engine Engine.Kiln
open scoped ZoomCalc.Tablet

theorem lifts_by_reindex {A R B S C T : Type} [Reps A R] [Reps B S] [Reps C T] [Zero C]
    {U : Set A} {f : A × B → C} (hu : Lifts U) (mask : ∀ z, z.1 ∉ U → f z = 0)
    (on : ∀ i : A → A, Lifts i → (∀ a, i a ∈ U) → Lifts (fun z : A × B => f (i z.1, z.2))) :
    Lifts f := by
  classical
  have u' : Lifts (fun a => a ∈ U) := hu
  by_cases e : U.Nonempty
  · obtain ⟨a, ha⟩ := e
    let i := fun x => if x ∈ U then x else a
    have hi := on i (u'.if_then_else .id (.const _)) (fun x => by
      by_cases h : x ∈ U <;> simp [i, h, ha])
    refine ((LiftsOn.id.fst.post u').if_then_else hi (.const 0)).congr ?_
    intro z _
    by_cases h : z.1 ∈ U
    · simp only [i, ite_eq_left h]
    · simp only [mask z h, ite_eq_right h]
  exact (LiftsOn.const 0).congr fun z _ => (mask z (fun hz => e ⟨_, hz⟩)).symm

variable [Request] [Design] [Forecast] [E.Size] [Place.Socket] [Zoom]
variable {b : Book} {o : Office b} {n : Node b.page} {r : Ray b.page}
  {f : Session o.a → Packet b.page} {q : ℝ}

omit [Place.Socket] in
private theorem restrict_packs (h : o.a.toSheet.Readable) (ha : b.ann.a ≠ 0)
    (hf : LiftsPacket f) (how : ∀ s, f s ≠ 0 → s.Eligible o.g n) :
    ∃ U, Basket o.g n U ∧ ∀ s, s ∉ U → f s = 0 := by
  let g := fun s => Function.uncurry (f s)
  have eq (s) : g s = 0 ↔ f s = 0 :=
    ⟨fun e => funext fun _ => funext fun _ => congrFun e (_, _),
     fun e => funext fun z => congrFun (congrFun e z.1) z.2⟩
  obtain ⟨_, hb, hm⟩ := exists_basket (n := n) h ha (f := g) hf
    (fun s he => (eq s).mpr (by_contra fun hn => he (how s hn)))
  exact ⟨_, hb, fun s hn => (eq s).mp (hm s hn)⟩

theorem read_sessions [Wire] (clasp : Clasp o)
    (h : o.a.toSheet.Readable) (ha : b.ann.a ≠ 0) (hp : 0 < b.f)
    {arm} (hr : n.prev? = some (r, arm)) (hk : n.kind = .pair)
    (pf : Price q f) (lf : LiftsPacket f)
    (how : ∀ s, let p : Pod o.toJar := s.pod n
      (f s ≠ 0 → s.Eligible o.g n) ∧ Packs o p (p.stem r s.parent).word (f s)) :
    ∃ U G, Basket o.g n U ∧ Petal n U G ∧ Price (q - handle o) G ∧
      ∀ s : Session o.a, rollTT o (s.pod n) r s.parent (G s) = f s := by
  obtain ⟨U, hb, hm⟩ := restrict_packs h ha lf (fun s => (how s).1)
  let P : Session o.a → Pod o.toJar := fun s => s.pod n
  have pos : 0 < n.date.val := Nat.zero_lt_of_lt (Node.prior_lt hr)
  have file {s} (hs : s ∈ U) : File o (P s) r s.parent :=
    clasp.file ((hb.eligible hs).right pos (.inr hk)) ((hb.eligible hs).title_parent pos hp hr)
  let G := fun s => readTT o (P s) r s.parent (f s)
  have mask {s} (hs : s ∉ U) : G s = 0 := by
    dsimp only [G]
    rw [hm s hs, readTT_zero]
  refine ⟨U, G, hb, ⟨?_, ?_, mask⟩, ?_, ?_⟩
  · apply lifts_by_reindex hb.lift (fun z hn => congrFun (mask hn) _)
    intro i hi hu
    have coil : Coil o n (fun s => P (i s)) :=
      ⟨Session.lifts_cell hi, Session.lifts_cash hi, fun _ => rfl,
       fun s => (file (hu s)).pin.right⟩
    exact (clasp.looped coil).readTT_lift
      (r := r) (x := fun s => (i s).parent) (f := fun s => f (i s))
      (fun s => (file (hu s)).title)
      (Session.lifts_parent hi) (fun s => (how (i s)).2)
      (((LiftsOn.id.fst.post hi).pair LiftsOn.id.snd).post lf)
  · intro s
    by_cases hs : s ∈ U
    · exact (file hs).open_pack (how s).2
    · rw [mask hs]
      exact .zero
  · intro s
    by_cases hs : s ∈ U
    · exact (file hs).read_price (how s).2 (pf.apply s)
    · rw [mask hs]
      exact .zero
  · intro s
    by_cases hs : s ∈ U
    · exact (file hs).roll_read (how s).2
    · rw [mask hs, hm s hs, rollTT_zero]

/-! ## Paying a family via a single child -/

open WageMac Spoke ScopeGlass

private theorem normalize (mine : Ore.Mine o n) (hk : n.kind = .pair)
    {U} (hb : Basket o.g n U) {G : Note o.a} (h : Petal n U G) (p : Price q G) :
    ∃ F : Note o.a, Petal n U F ∧ Price (q - Ore.rubbing b) F ∧
      ∀ s ∈ U, (KC.ofK (s.normer n))⁻¹ • F s = G s := by
  let F : Note o.a := fun s => KC.ofK (s.normer n) • G s
  have mask {s} (hn : s ∉ U) : F s = 0 := by
    dsimp only [F]
    rw [h.mask hn, smul_zero]
  refine ⟨F, ⟨?_, fun s => (h.ready s).smul _, mask⟩, ?_, ?_⟩
  · refine (hb.lift.comp LiftsOn.id.fst (Set.mapsTo_univ ..)).split ?_ ?_
    · exact (((mine.lifts hk).comp LiftsOn.id.fst (fun _ he => hb.eligible he.2)).ofK).smul
        (h.lift.mono (Set.subset_univ _))
    · exact (LiftsOn.const 0).congr fun _ he => (congrFun (mask he.2) _).symm
  · intro s
    by_cases hs : s ∈ U
    · rw [sub_eq_add_neg, add_comm]
      exact (mine.price hk (hb.eligible hs)).ofK.smul (p.apply s)
    · rw [mask hs]
      exact .zero
  · exact fun _ hs => inv_smul_smul₀
      (mt (KC.ofK_eq_zero _).mp (mine.low hk (hb.eligible hs)).ne_zero) _

public theorem child [Wire] [ElemTheory] [Symbol.Boards]
    (hv : o.a.Venue) (hp : Prints o.a n) (ha : b.ann.a ≠ 0)
    (clasp : Clasp o) (mine : Ore.Mine o n)
    {d : WageMac.Desk o n} (coupon : Coupons d) (law : ∀ {U}, Basket o.g n U → Law d U)
    (pilot : Incumbent o n.date.val 0)
    {arm} (hr : n.prev? = some (r, arm)) (hk : n.kind = .pair)
    (pf : Price q f) (lf : LiftsPacket f)
    (how : ∀ s, let p : Pod o.toJar := s.pod n
      (f s ≠ 0 → s.Eligible o.g n) ∧ Packs o p (p.stem r s.parent).word (f s)) :
    ∃ U W, Basket o.g n U ∧ SpanOK n U W ∧ White n W ∧
      Price (q - handle o - Ore.rubbing b - 10 * b.i 10) W ∧
      ∀ s, d.pay 0 (W, 0) (s, 0) = f s := by
  obtain ⟨U, _, hb, g, p, eq⟩ :=
    read_sessions clasp hv.read.toReadable ha (by eprice [b.yr.pos]) hr hk pf lf how
  obtain ⟨_, h, p, cancel⟩ := normalize mine hk hb g p
  obtain ⟨W, ok, w, p, bite⟩ := aim hv hp hk hb (law hb) h p
  refine ⟨_, _, hb, ok, w, p, fun s => ?_⟩
  rw [← eq s]
  by_cases hs : s ∈ U
  · rw [(law hb).bite_roll hk ok w s hs _ _ hr, bite, cancel s hs]
  · rw [coupon.mask hb (x := (W, 0)) ⟨ok, .zero⟩ pilot _ hs, g.mask hs, rollTT_zero]

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.D.E.Elastic.Zeal
