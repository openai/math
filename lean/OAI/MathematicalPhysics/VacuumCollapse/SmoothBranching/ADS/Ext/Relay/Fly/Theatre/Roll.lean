module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Cinema
import Mathlib.Analysis.Real.Pi.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseSupNorm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.KSolve.Solver
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseOpens
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseFixedWeak

/-!
# Camera: tools

The film in view coordinates will be an interpolation of the
displacements from `Cruise`. Here:

* facts about those displacements on a slightly smaller domain,
  including rendering, a Lipschitz estimate, and compatibility
  with both deck shifts and reversal on short legs
  (the precise equality of projected rides, `Z_across`);
* inversion of a near-identity displacement field (`Light`);
* using chart lifts, also in rendering (`frame_reads`).

We work with a small package of geometry data (`Booth`, `Rig`).
The estimates on displacement will use regularity of the
stationary routes (`Routes`), handled separately.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Theatre

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Ultra.Auction

open ZoomCalc Geod DSL T.Glide Ultra
open ZoomCalc.Cart (size)
open Filter Set
open scoped Matrix ZoomCalc.Fast

variable [Zoom]

/-! ## Reversal

On short legs we really have *one* congruence; switching partners
just reverses its parametrization. We'll want a precise identity for
the displacement despite the possibly perturbed shooting metric.
This only needs checking at the launch. Two columns of the launch
frame and the transverse column change sign; the restricted
covector vanishes on the remaining column.
-/

section
variable (r : K)

private def signs (i : Fin 4) := if i = 2 then 1 else r

variable {r} (hr : r*r = 1)
include hr
private lemma signs_sq (i) : signs r i * signs r i = 1 := by
  unfold signs; split <;> simp [hr]

open Matrix Geod.Socket in
private theorem signed_root (d d' : Socket K) (hg : d'.g = d.g)
    (hE : d'.E = d.E * diagonal (signs r)) (hk : d'.k = d.k) (hz : d.k 2 = 0) :
    d'.root = r • d.root := by
  have hinv : (diagonal (signs r))⁻¹ = diagonal (signs r) := by
    apply inv_eq_left_inv
    rw [diagonal_mul_diagonal]
    simp [signs_sq hr]
  have key (l : Launch K) (hl : l 2 = 0) (t : K) :
      d'.E⁻¹ᵀ *ᵥ pack l t = r • (d.E⁻¹ᵀ *ᵥ pack l t) := by
    rw [hE, Matrix.mul_inv_rev, hinv, transpose_mul, diagonal_transpose,
      ← mulVec_mulVec, ← mulVec_smul]
    congr 1
    ext i
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = 2
    · subst i
      change _ * l 2 = r * l 2
      rw [hl, mul_zero, mul_zero]
    · simp [signs, hi]
  have hP : d'.P = r • d.P := by rw [P, hk]; exact key _ hz _
  have hn : d'.n = r • d.n := key _ rfl _
  have hb (x y : K4) : Geod.bil d'.g⁻¹ (r • x) (r • y) = Geod.bil d.g⁻¹ x y := by
    unfold Geod.bil; rw [hg, mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_smul, hr, one_smul]
  rw [root_def, root_def]
  simp only [rootWith, Socket.delta, Socket.a, Socket.b, Socket.c, hn, hP, hb]
  rw [smul_add, smul_comm _ r]

/-- The relation on labels, including an optional axial deck shift. -/
def Across (r : K) (l j : Launch K) : Prop :=
  j 2 = l 2 ∧ j 1 = r * l 1 ∧ Turn (j 0 - r * l 0)

private lemma across_add {l j} (h : Across r l j) {u v : Launch K}
    (hu : ∀ i, u i = signs r i.castSucc * v i) :
    Across r (l+u) (j+v) := by
  have hv (i) : v i = signs r i.castSucc * u i := by
    rw [hu, ← mul_assoc, signs_sq hr, one_mul]
  unfold Across
  simp only [Pi.add_apply, hv]
  change j 2 + 1 * _ = _ ∧ j 1 + r * _ = _ ∧ Turn (j 0 + r * u 0 - r * (l 0 + u 0))
  rw [h.1, h.2.1, one_mul, mul_add, mul_add, add_sub_add_right_eq_sub]
  exact ⟨rfl, rfl, h.2.2⟩

variable [ArcTheory] [MatchAPI]

private theorem signed_flight {w θ} {g g' : Guide K} {a b : Coord K}
    (re : g.Ready w θ a) (hg : g'.g = g.g) (hab : Across r a.1 b.1)
    (ht : b.2 = r * a.2)
    (hq : ∀ᶠ l in nhdsZ a.1, ∀ j, Across r l j → g'.q j = g.q l)
    (hl : g'.lead b.1 = r • g.lead a.1)
    (hj : g'.j b.1 = g.j a.1) (hz : g.j a.1 2 = 0) :
    g'.Z b = g.Z a := by
  have holo : HolAt g.q a.1 := by
    simpa [Guide.probe] using re.wide.holAt.fst.add (HolAt.const (g.q a.1))
  have col (i : Fin 3) :
      difZ g'.q b.1 (Pi.single i 1) =
        signs r i.castSucc • difZ g.q a.1 (Pi.single i 1) := by
    apply HasDifZ.difZ
    apply ((holo.hasDifZ (Pi.single i 1)).dir_smul (signs r i.castSucc)).congr_line
    filter_upwards [(limZ_line _ _).tendsto.eventually hq] with t ht'
    symm
    apply ht'
    apply across_add hr hab
    intro k
    by_cases e : k = i <;> simp [e, mul_comm t]
  have frame : g'.frame b.1 = g.frame a.1 * Matrix.diagonal (signs r) := by
    ext i j
    rw [Matrix.mul_diagonal]
    induction j using Fin.lastCases with
    | last =>
      simp only [Guide.frame, basis4, Matrix.of_apply, pack, Fin.snoc_last, hl]
      exact mul_comm _ _
    | cast i =>
      simp only [Guide.frame, basis4, Matrix.of_apply, pack, Fin.snoc_castSucc, col]
      exact mul_comm _ _
  have hbase : g'.q b.1 = g.q a.1 := of_eventually_nhdsZ hq _ hab
  have start : g'.start b.1 (g'.j b.1) = retime r (g.start a.1 (g.j a.1)) := by
    refine Prod.ext hbase (signed_root hr (g.target a) (g'.target b) ?_ frame hj hz)
    exact congrArg₂ (· <| ·) hg hbase
  have hr0 : r ≠ 0 := left_ne_zero_of_mul (hr.symm ▸ one_ne_zero)
  have he : b.2 = a.2 / r := by
    rw [ht, eq_div_iff hr0, mul_comm r, mul_assoc, hr, mul_one]
  unfold Guide.Z Guide.ride Guide.run
  rw [hg, start, he, (re.safe.reach.scale hr0).2]
  rfl

end

lemma exists_fine (w : ℝ) : ∃ τ, Fine w τ :=
  ⟨_, max w 1, mon _, reads_reprK _, .mon _, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    le_max_left ..⟩

lemma noTurn : Turn 0 := by unfold Turn; rw [zero_div]; exact IntK.zero

lemma turnNeg {x} (hx : Turn x) : Turn (-x) := by
  unfold Turn; rw [neg_div]; exact IntK.neg hx

lemma turnSign {x} (hx : Turn x) (e) : Turn (Wing.sign e * x) := by
  cases e <;> simp [Wing.sign, hx, turnNeg hx]

abbrev ratio (e f : Bool) : K := Wing.sign e * Wing.sign f

lemma ratio_sq (e f) : ratio e f * ratio e f = 1 := by
  cases e <;> cases f <;> norm_num [ratio, Wing.sign]

lemma sign_sq (e) : (Wing.sign e : K) * Wing.sign e = 1 := by
  cases e <;> norm_num [Wing.sign]

lemma sign_abs (e) : |(Wing.sign e : K)| = 1 := by
  cases e <;> norm_num [Wing.sign]

lemma ratio_left (e f) : ratio e f * Wing.sign e = Wing.sign f := by
  rw [ratio, mul_right_comm, sign_sq, one_mul]

lemma ratio_right (e f) : Wing.sign f * ratio e f = Wing.sign e := by
  rw [ratio, mul_left_comm, sign_sq, mul_one]

/-! ## Standing geometry -/

section
variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
variable {h : Hall K} {dw w : ℝ} {g : Background K} {m : Model} {e f : Bool}

local notation "tabs" => Table.of h
local notation "A" => h.ann

structure Booth (h : Hall K) (dw : ℝ) : Prop where
  flights : Station h dw FlightTheory.threshold
  dial : 0 < h.d ∧ h.d ≤ 0.5
  near {p} : |h.ann.x p| ≤ 5 * tip h → h.ann.Near p

namespace Booth

variable (z : Booth h dw)
include z

lemma weight : 0 ≤ dw := by
  obtain ⟨_,_,_,hw,_⟩ := z.flights.data
  exact hw.weight

lemma price_d : ExactPrice dw h.d := by
  obtain ⟨_,_,_,hw,he,_⟩ := z.flights.data
  simpa only [he, mul_one] using hw.exactPrice 1

lemma price_slot (q) : ExactPrice (dw * s q) (h.d ^ s q) := by
  simpa only [mul_comm] using z.price_d.pow (s q)

lemma reg : (A).Regular (dw * s 602) := by
  obtain ⟨_,_,_,_,_,_,hw,echo⟩ := z.flights.data
  exact echo.regular.mono hw

lemma op (m) : Operates h dw m (tabs m) := FlightTheory.operates z.flights m

lemma a_pos : 0 < (A).a := z.reg.a.pos
lemma a_ne : (A).a ≠ 0 := z.a_pos.ne'

lemma wide {p} (hp : |(A).x p| ≤ 5 * tip h) : (A).Wide p :=
  z.reg.near_wide (z.near hp)

lemma tip_pos : 0 < tip h := pow_pos z.dial.1 _

lemma fare_nn : 0 ≤ fare dw := mul_nonneg z.weight (Nat.cast_nonneg _)

lemma pays (hg : Reel h dw w g) : fare dw ≤ w := by
  linarith only [z.fare_nn, hg.fare]

lemma ready (hg : Reel h dw w g) (m e) {a : Coord K}
    (ha : Base h a.1) (ht : |a.2| ≤ 10) :
    ((tabs m).unit h e g).Ready w (scale h) a := by
  refine ((z.op m).shoot e ⟨hg.fare, ha, ht, hg.toAir, ?_, ?_⟩).ready
  · have hw : 0 ≤ w / 10 := by linarith [z.pays hg, z.fare_nn]
    exact FairZ.const hw (Price.one.mono (neg_nonpos.mpr hw))
  · norm_num

lemma level_lip (l j : Launch K) :
    |level A l - level A j| ≤ |l 2 - j 2| := by
  have hlin : level A l - level A j = (A).a * -(l 2 - j 2) := by
    unfold level Ann.x; ring
  rw [hlin, abs_mul, abs_of_pos z.a_pos, abs_neg]
  exact mul_le_of_le_one_left (abs_nonneg _) z.reg.a_le

lemma base_disc {l j : Launch K} (hl : |level A l| ≤ 4 * tip h)
    (hw : fare dw ≤ w) (hj : j ∈ disc w l) : Base h j := by
  have cmp : dw * s 612 ≤ w := le_trans (mul_le_mul_of_nonneg_left (by price []) z.weight) hw
  have : |j 2 - l 2| < tip h := by
    rw [← abs_of_pos z.tip_pos]
    exact ((High.apply hj 2).mono cmp).abs_lt (z.price_slot _).low
  unfold Base
  linarith only [hl, (z.level_lip j l).trans_lt this, abs_sub_abs_le_abs_sub (level A j) (level A l)]

lemma base {l : Launch K} (hl : |level A l| ≤ 4 * tip h) : Base h l :=
  hl.trans (by linarith only [z.tip_pos])

/-! ## Same-position laws -/

lemma shift_factor (hef : m.leg f = m.leg e) (x) :
    ratio e f * (tabs m).shiftT x = (tabs m).shiftT x ∧
    ratio e f * (tabs m).shiftZ x = (tabs m).shiftZ x := by
  by_cases hm : m = .long
  · have he : f = e := by subst m; cases e <;> cases f <;> simp_all [Model.leg]
    rw [he, ratio, sign_sq]
    simp
  · obtain ⟨ht, hz⟩ := (z.op m).clipped.short hm
    simp [ht, hz]

local notation "src" =>
  fun m e => Table.origin (tabs m) A e (Leg.hinge (Model.leg m e))

lemma src_diff (hef : m.leg f = m.leg e) (l j : Launch K) (hp : j 2 = l 2) :
    src m f j - src m e l =
      ![Wing.sign f * (j 1 - ratio e f * l 1), Wing.sign f * (j 0 - ratio e f * l 0), 0, 0] := by
  have hlev : level A j = level A l := by rw [level, level, hp]
  have key (x y s : K) (hs : ratio e f * s = s) :
      Wing.sign f * (x + s) - Wing.sign e * (y + s) = Wing.sign f * (x - ratio e f * y) := by
    rw [← ratio_right e f, mul_assoc, mul_add (ratio e f), hs, ← mul_sub, add_sub_add_right_eq_sub]
  obtain ⟨ht, hz⟩ := z.shift_factor hef (level A l)
  ext i
  fin_cases i <;> simp [Table.origin, hp, hef, hlev, key _ _ _ ht, key _ _ _ hz]

lemma src_deck (hef : m.leg f = m.leg e) (l j) :
    Deck (src m f j - src m e l) ↔ Across (ratio e f) l j := by
  constructor
  · intro hd
    have hp : j 2 = l 2 := neg_inj.mp (sub_eq_zero.mp hd.2.2.1)
    rw [z.src_diff hef _ _ hp] at hd
    obtain ⟨ht, hz, -⟩ := hd
    change Wing.sign f * (j 1 - _) = 0 at ht
    change Turn (Wing.sign f * (j 0 - _)) at hz
    have ht' := congrArg (Wing.sign f * ·) ht
    rw [← mul_assoc, sign_sq, one_mul, mul_zero] at ht'
    exact ⟨hp, sub_eq_zero.mp ht', by simpa [← mul_assoc, sign_sq] using turnSign hz f⟩
  · rintro ⟨hp, ht, hz⟩
    rw [z.src_diff hef _ _ hp, ht, sub_self, mul_zero]
    exact ⟨rfl, turnSign hz f, rfl, noTurn⟩

omit z [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] in
lemma level_across {r l j} (ha : Across r l j) : level A j = level A l := by
  rw [level, level, ha.1]

lemma src_mem (m e) {l} (hl : Base h l) : src m e l ∈ (A).band := z.wide hl

lemma q_across (hef : m.leg f = m.leg e) {l j} (hl : Base h l)
    (ha : Across (ratio e f) l j) : (tabs m).q f j = (tabs m).q e l := by
  have hj : Base h j := by rwa [Base, level_across ha]
  rw [(z.op m).clipped.q _ _ hj, (z.op m).clipped.q _ _ hl,
      z.reg.chart_eq (z.src_mem _ _ hj) (z.src_mem _ _ hl), z.src_deck hef]
  exact ha

lemma heading_deck {q q'} (hq : q ∈ (A).band) (hq' : q' ∈ (A).band) (hd : Deck (q'-q)) :
    difZ (A).chart q' ((A).vel q') = difZ (A).chart q ((A).vel q) := by
  apply difZ_congr_line
  apply Eventually.of_forall
  intro t
  have stays {p} (hp : p ∈ (A).band) : p + t • (A).vel p ∈ (A).band := by
    change (A).Wide (p 2 + t * (A).vel p 2)
    rwa [z.reg.vel_p hp, mul_zero, add_zero]
  rw [z.reg.chart_eq (stays hq') (stays hq)]
  have he := z.reg.vel_deck hq hd
  rw [add_sub_cancel] at he
  rwa [he, add_sub_add_right_eq_sub]

lemma Z_across [ArcTheory] [MatchAPI] (hg : Reel h dw w g)
    (hef : m.leg f = m.leg e) {a b : Coord K}
    (ha : Across (ratio e f) a.1 b.1) (ht : b.2 = ratio e f * a.2)
    (hb : |level A a.1| ≤ 4 * tip h) (ht' : |a.2| ≤ 10) :
    ((tabs m).unit h f g).Z b = ((tabs m).unit h e g).Z a := by
  have ha' := z.base hb
  refine signed_flight (ratio_sq ..) (z.ready hg _ _ ha' ht') rfl ha ht ?_ ?_ ?_ ?_
  · filter_upwards [disc_mem_nhdsZ (fare dw)] with l hl j hab
    exact z.q_across hef (z.base_disc hb le_rfl hl) hab
  · have hb' : Base h b.1 := by rwa [Base, level_across ha]
    change (tabs m).lead _ _ = _ • (tabs m).lead _ _
    rw [(z.op m).clipped.lead _ _ hb', (z.op m).clipped.lead _ _ ha',
      smul_smul, ratio_left, z.heading_deck (z.src_mem _ _ ha') (z.src_mem _ _ hb')
        ((z.src_deck hef ..).mpr ha)]
  · simp [Table.unit, Table.guide, level_across ha]
  · simp [Table.unit, Table.guide]

lemma raw_exists : ∃ r : Hy (Hall ℝ), Reads h.d r.d ∧ (A).Link r.ann := by
  obtain ⟨_,r,_,_,_,_,_,he⟩ := z.flights.data
  exact ⟨⟨.main, reprK h.d, 0,0,0,r,0,0,0⟩, reads_reprK _, he.link⟩

end Booth

/-! ## Smoothness and rendering -/

/-- Domain for displacement estimates. -/
def circle (h : Hall K) : Set (Coord K) :=
  {a | |level h.ann a.1| ≤ 4 * tip h ∧ |a.2| ≤ 10}

def route (h : Hall K) (m : Model) (e : Bool) : Coord K → K4 :=
  (Table.of h m).track h.ann e (m.leg e).hinge

structure Routes (h : Hall K) : Prop where
  hol (m : Model) (e : Bool) {a} : a ∈ circle h → HolAt (route h m e) a
  lifts (m : Model) (e : Bool) : LiftsOn (route h m e) (circle h)

def drift (h : Hall K) (g : Background K) (m : Model) (e : Bool) (a : Coord K) : K4 :=
  ((Table.of h m).displacement h m e g a).1

def rawZ (τ : ℝ) (r : Hall ℝ) (g : Background ℝ) (m : Model) (e : Bool) :=
  Raw.Z τ ((FlightTheory.printer.raw τ r m).guide r.ann g e 1)

namespace Booth

variable (z : Booth h dw)
include z

lemma route_in {a} (ha : a ∈ circle h) : route h m e a ∈ (A).band :=
  z.wide (z.base ha.1)

lemma table_link {r : Hy (Hall ℝ)} (rd : Reads h.d r.d)
    (link : (A).Link r.ann) (hw : fare dw ≤ w) {τ : Hy ℝ} (hf : Fine w τ) (m) :
    Table.Link h (tabs m) (FlightTheory.printer.raw τ r m) := by
  refine FlightTheory.link z.flights rd link ?_ m
  obtain ⟨p,σ,hr,hp,hpos,hle⟩ := hf
  exact ⟨p,σ,hr,hp,hpos,hw.trans hle⟩

variable [ShootAPI]

lemma Z_reads (hg : Reel h dw w g) {r : Hy (Hall ℝ)} (rd : Reads h.d r.d)
    (link : (A).Link r.ann) {g' : Hy (Background ℝ)} (model : Models g g')
    {τ : Hy ℝ} (hf : Fine w τ) (m e) :
    ModelsOn ((tabs m).unit h e g).Z (rawZ τ r g' m e) (circle h) := by
  intro a ha x hx
  refine ((z.ready hg m e (z.base ha.1) ha.2).ride_reads ?_ hf hx).fst
  have tab := z.table_link rd link (z.pays hg) hf m
  refine ⟨fun _ hl => tab.q e (z.base_disc ha.1 (z.pays hg) hl),
          fun _ hl => tab.lead e (z.base_disc ha.1 (z.pays hg) hl), ?_,
          fun _ _ _ _ => model trivial⟩
  intro l _ j hj
  have L : Reads (level A l) (level r.ann j) :=
    link.a.mul ((hj.apply 2).neg.sub link.pdag)
  have S : Reads (slope A (level A l)) (slope r.ann (level r.ann j)) :=
    (link.uz.add ((link.pdag.add (L.div link.a z.a_ne)).mul link.vz)).div link.ut
      z.reg.ut.pos.ne'
  refine (Reads.one.mul (tab.axial trivial L)).smul ?_
  rw [reads_pi_iff]; intro i; fin_cases i
  · exact .one
  · exact S.neg
  · exact .zero

lemma lifts (hg : Reel h dw w g) (rt : Routes h) (m e) :
    LiftsOn (drift h g m e) (circle h) := by
  obtain ⟨_,rd,link⟩ := z.raw_exists
  obtain ⟨_,model⟩ := hg.width.lifts
  obtain ⟨_,hf⟩ := exists_fine w
  have hZ : LiftsOn ((tabs m).unit h e g).Z (circle h) :=
    ⟨_, z.Z_reads hg rd link model hf m e⟩
  exact hZ.sub (z.reg.chart_reg.lifts.comp (rt.lifts m e) (fun _ => z.route_in))

variable [ArcTheory]

omit [ShootAPI] in
lemma ref_hol (rt : Routes h) (m e) {a} (ha : a ∈ circle h) :
    HolAt ((tabs m).ref h m e) a := by
  let y := route h m e
  have hy : HolAt y a := rt.hol _ _ ha
  have hb : y a ∈ (A).band := z.route_in ha
  have chart : HolAt (A).chart (y a) := ⟨_, z.reg.chart_reg.hol _ hb⟩
  have metric : HolAt (A).gCart ((A).chart (y a)) :=
    ⟨_, z.reg.cart_reg.hol _ (z.reg.toCharted.into hb)⟩
  have k : HolAt (Function.uncurry (A).k) (y a 2, y a 3) :=
    ⟨_, z.reg.k_reg.hol _ hb⟩
  have hv : HolAt (fun b => (A).vel (y b)) a :=
    k.comp (f := fun x => (y x 2, y x 3)) ((hy.apply 2).pair (hy.apply 3))
  exact (chart.comp hy).pair ((metric.comp (f := fun x => (A).chart (y x)) (chart.comp hy)).mulVecZ
    ((HolAt.const (-Wing.sign e : K)).smul ((chart.holAt_difZ _).comp
       (f := fun x => (y x, (A).vel (y x))) (hy.pair hv))))

lemma hol (hg : Reel h dw w g) (rt : Routes h) (m e) {a} (ha : a ∈ circle h) :
    HolAt ((tabs m).displacement h m e g) a := by
  refine HolAt.sub ?_ (z.ref_hol rt m e ha)
  let d := (tabs m).unit h e g
  have re := z.ready hg m e (z.base ha.1) ha.2
  simpa [Guide.report, d] using re.ride_fair.holAt.fst.add (.const (d.Z a, 0))

lemma joint {G : K → Background K} (hg : ∀ v, Reel h dw w (G v))
    (fair : ∀ x, FairZ w x (Function.uncurry G)) (rt : Routes h)
    (m e v) {a} (ha : a ∈ circle h) :
    HolAt (fun u => drift h (G u.1) m e u.2) (v, a) := by
  let d t := (tabs m).unit h e (G t)
  have re := z.ready (hg v) m e (z.base ha.1) ha.2
  have j : Guide.Joint w d v a :=
    ⟨re.wide.pull Hol.id.snd (fun _ h => High.snd h),
     fun _ _ => fair _, fun v' _ => (hg v').width.lifts.mono (subset_univ _)⟩
  have hr : HolAt (fun u => (d u.1).ride u.2) (v,a) := by
    simpa [Guide.report] using (re.ride_joint (d := d) j).holAt.fst.add (.const ((d v).Z a, 0))
  exact (hr.sub ((z.ref_hol rt m e ha).comp (x := (v,a)) (f := Prod.snd) HolAt.id.snd)).fst

end Booth
end

/-! ## Integrating estimates -/

section

section
variable {A B R S : Type}
    [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    [AddCommGroup B] [Module K B] [Prices B] [Arcs B] [Cart B]

section
variable [GenericAPI.SizeTheory]
lemma first_size (x : A × B) : size x.1 ≤ size x :=
  Cart.size_le_iff.mpr ⟨Cart.size_nonneg _, fun i => by
    have h := Cart.abs_coord_le_size x (Sum.inl i); exact h⟩

lemma last_size (x : A × B) : size x.2 ≤ size x :=
  Cart.size_le_iff.mpr ⟨Cart.size_nonneg _, fun i => by
    have h := Cart.abs_coord_le_size x (Sum.inr i); exact h⟩

lemma prod_size {x : A × B} {c} (h : size x.1 ≤ c) (k : size x.2 ≤ c) : size x ≤ c :=
  Cart.size_le_iff.mpr ⟨(Cart.size_nonneg _).trans h, by
    rintro (i|i)
    · exact (Cart.abs_coord_le_size x.1 i).trans h
    · exact (Cart.abs_coord_le_size x.2 i).trans k⟩

lemma apply_size {n} (x : KV n) (i) : |x i| ≤ size x :=
  by have h := Cart.abs_coord_le_size x (show Cart.Index (KV n) from ⟨i, ()⟩); exact h

lemma vec_size {n} [NeZero n] {x : KV n} {c} (h : ∀ i, |x i| ≤ c) : size x ≤ c :=
  Cart.size_le_iff.mpr ⟨(abs_nonneg _).trans (h 0), fun ⟨i,_⟩ => h i⟩
end

variable [Reps A R] [AddCommGroup R] [Module ℝ R] [RepsCart A R]
    [Reps B S] [AddCommGroup S] [Module ℝ S] [RepsCart B S]
    [ArcTheory] [IntegrationTheory] [GenericTheory]

lemma secant {s : Set A} {f : A → B} {c : K} (hc : 0 ≤ c) (lf : LiftsOn f s)
    (hol : ∀ z ∈ s, HolAt f z)
    (der : ∀ z ∈ s, ∀ v, size v ≤ 1 → size (difZ f z v) ≤ c)
    {x y : A} (seg : ∀ t ∈ Icc (0:K) 1, y + t • (x-y) ∈ s) :
    size (f x - f y) ≤ c * size (x-y) := by
  by_cases he : x = y
  · rw [he, sub_self, sub_self, Cart.size_zero, Cart.size_zero, mul_zero]
  let r := size (x-y)
  have hr : 0 < r := (Cart.size_nonneg _).lt_of_ne (Ne.symm (by
    exact mt Cart.size_eq_zero.mp (sub_ne_zero.mpr he)))
  refine Opens.segment lf seg (mul_nonneg hc hr.le) fun z hh => ⟨_, (hol _ hh).hasDifZ _, ?_⟩
  have hd := der _ hh (r⁻¹ • (x-y)) (by
    rw [Cart.size_smul, abs_inv, abs_of_pos hr]; exact (inv_mul_cancel₀ hr.ne').le)
  rw [(hol _ hh).difZ_dir_smul, Cart.size_smul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr] at hd
  exact hd.trans_eq (mul_comm ..)

end

private lemma mix {x y c : K} (hx : |x| ≤ c) (hy : |y| ≤ c) {t} (ht : t ∈ Icc 0 1) :
    |y + t * (x-y)| ≤ c := by
  rw [show y + t * (x-y) = t*x + (1-t)*y by ring]
  apply (abs_add_le ..).trans
  have h := sub_nonneg.mpr ht.2
  rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg h]
  linarith only [mul_le_mul_of_nonneg_left hx ht.1, mul_le_mul_of_nonneg_left hy h]

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
variable {h : Hall K} {dw w : ℝ} {g : Background K} {m : Model} {e f : Bool}

local notation "tabs" => Table.of h
local notation "A" => h.ann

namespace Booth

variable (z : Booth h dw)
include z

lemma cruise (hg : Reel h dw w g) (m e) {a} (ha : a ∈ circle h) :
    Cruise h m (tabs m) e g a :=
  (z.op m).cruise e hg.toAir (z.pays hg) (z.base ha.1) (ha.2.trans (by norm_num))

lemma small [GenericAPI.SizeTheory] (hg : Reel h dw w g) (m e) {a} (ha : a ∈ circle h) :
    size (drift h g m e a) ≤ h.d ^ s 641 :=
  (first_size _).trans (z.cruise hg m e ha).small

variable [ShootAPI] [ArcTheory] [IntegrationTheory] [GenericTheory]

lemma lip (hg : Reel h dw w g) (rt : Routes h) (m e) {a b}
    (ha : a ∈ circle h) (hb : b ∈ circle h) :
    size (drift h g m e a - drift h g m e b) ≤ h.d ^ s 641 * size (a-b) := by
  refine secant (pow_nonneg z.dial.1.le _) (z.lifts hg rt m e)
    (fun _ hc => (z.hol hg rt m e hc).fst) ?_ ?_
  · intro c hc v hv
    unfold drift
    rw [(z.hol hg rt m e hc).difZ_fst]
    exact (first_size _).trans ((z.cruise hg m e hc).drift v hv)
  · intro t ht
    refine ⟨?_, mix ha.2 hb.2 ht⟩
    rw [show level A (b + t • (a-b)).1 =
        level A b.1 + t * (level A a.1 - level A b.1) by
          simp only [level, Ann.x, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, Pi.add_apply,
            Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          ring]
    exact mix ha.1 hb.1 ht

/-- The displacement estimate relative to depth comes free:
compare with a stationary line at depth zero. -/
lemma rel (hg : Reel h dw w g) (rt : Routes h) (m e) {a} (ha : a ∈ circle h) :
    size (drift h g m e a) ≤ h.d ^ s 641 * (|level A a.1| / (A).a) := by
  let b : Coord K := (![a.1 0, a.1 1, -(A).pdag], a.2)
  have lb : level A b.1 = 0 := by simp [level, Ann.x, b]
  have hb : b ∈ circle h := ⟨by rw [lb, abs_zero]; linarith [z.tip_pos], ha.2⟩
  have diff : size (a-b) ≤ |level A a.1| / (A).a := by
    rw [level, Ann.x, abs_mul, abs_of_pos z.a_pos, mul_div_cancel_left₀ _ z.a_ne]
    apply prod_size
    · apply vec_size
      intro i
      fin_cases i <;> simp [b]
      rw [← abs_neg (a.1 2 + _), neg_add, ← sub_eq_add_neg]
    · simp [b, Cart.size_zero]
  obtain ⟨r,hr,hc⟩ := hg.center
  have still : Still h g b.1 := ⟨_, by rwa [lb, abs_zero], hc⟩
  have ez : drift h g m e b = 0 := by
    unfold drift; rw [(z.cruise hg m e hb).still still]; rfl
  simpa only [ez, sub_zero] using
    (z.lip hg rt m e ha hb).trans (mul_le_mul_of_nonneg_left diff (pow_nonneg z.dial.1.le _))

end Booth
end

/-! ## Running the film backwards -/

/-- Make a lens from a displacement. -/
def lens (D : K4 → K4) : LensMap K where
  fwd x := x + D x
  rev y := fixedZ (fun x => y - D x) univ

def lensRaw (D : Vec4 ℝ → Vec4 ℝ) : LensMap ℝ where
  fwd x := x + D x
  rev y := Render.fixed (fun x => y - D x) y

/-- Conditions on a displacement ensuring invertibility. -/
structure Light (D : K4 → K4) : Prop where
  small (x) : size (D x) ≤ 1
  lip : SizeLip (K.real (1/2)) D univ
  lifts : Lifts D

namespace Light

variable [GenericTheory] {D : K4 → K4}

omit [GenericTheory] in
private lemma half_lt : K.real (1/2) < 1 := by
  norm_num [map_ofNat]

private lemma flip_lip (h : Light D) (y) :
    SizeLip (K.real (1/2)) (fun x => y - D x) univ := by
  intro x _ x' _
  rw [sub_sub_sub_cancel_left, ← neg_sub, Cart.size_neg]
  exact h.lip x trivial x' trivial

private lemma guard (h : Light D) (y) :
    GuardZ ((fun x => y - D x) '' univ) univ := by
  refine ((GuardZ.ball y 2).mono_left ?_).mono_right (subset_univ _)
  rintro _ ⟨x,_,rfl⟩
  change size (y - D x - y) < _
  rw [sub_right_comm, sub_self, zero_sub, Cart.size_neg]
  exact (h.small x).trans_lt (by norm_num)

private lemma fixed (h : Light D) (y) : y - D ((lens D).rev y) = (lens D).rev y :=
  (((h.flip_lip y).shrinks half_lt).spec_guard ⟨y,trivial⟩ (h.guard y)
    ((LiftsOn.const _).sub h.lifts)).2

lemma right (h : Light D) : Function.RightInverse (lens D).rev (lens D).fwd := fun y =>
  (sub_eq_iff_eq_add.mp (h.fixed y)).symm

lemma left (h : Light D) : Function.LeftInverse (lens D).rev (lens D).fwd := fun x =>
  ((h.flip_lip _).shrinks half_lt).eq trivial (add_sub_cancel_right x (D x))

lemma link (h : Light D) {d : Hy (Vec4 ℝ → Vec4 ℝ)} (model : Models D d) :
    Models (lens D).fwd (lensRaw d).fwd ∧ Models (lens D).rev (lensRaw d).rev := by
  refine ⟨fun _ _ _ hx => hx.add (model trivial hx), ?_⟩
  intro y _ u hy
  exact ((h.flip_lip y).shrinks half_lt).render (g := fun x => u - d x) (h.guard y)
    (fun _ _ _ hx => hy.sub (model trivial hx)) trivial hy

variable [ArcTheory]

private lemma hol_fixed {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : A → K4 → K4} (lifts : ∀ x, Lifts (f x))
    (lip : ∀ x, SizeLip (K.real (1/2)) (f x) univ)
    {g : A → K4} (eqn : ∀ x, f x (g x) = g x)
    {x} (hol : HolAt (Function.uncurry f) (x, g x)) :
    HolAt g x := by
  obtain ⟨p,hp⟩ := hol
  have hc : HolAt (fun t => f t (g x)) x :=
    HolAt.comp (f := fun t => (t, g x)) (by exact ⟨p,hp⟩) (.pair .id (.const _))
  obtain ⟨q,hq⟩ := mem_nhdsZ.mp (hc.contAtZ.tendsto (disc_mem_nhdsZ p))
  have wd : ∀ t ∈ disc (max p q) x, WeakDisc p (f t) (g x) := by
    intro t ht
    apply WeakDisc.of_real ((lifts t).mono (subset_univ _)) ((lip t).mono (subset_univ _))
        (by norm_num) (by norm_num)
    have : f t (g x) ∈ disc p (f x (g x)) := hq (High.mono ht (le_max_right ..))
    rwa [eqn] at this
  have h' : Hol (Function.uncurry f) {u | u.1 ∈ disc (max p q) x ∧ u.2 ∈ disc p (g x)} :=
    hp.mono (fun _ h => (High.mono h.1 (le_max_left ..)).pair h.2)
  refine ⟨_, (WeakDisc.hol_fixedZ wd (.const _) h').congr fun t ht =>
    ((lip t).shrinks half_lt).uniq trivial trivial (wd t ht).fixed (eqn t)⟩

lemma hol_rev (h : Light D) (hol : ∀ x, HolAt D x) (y) : HolAt (lens D).rev y :=
  hol_fixed (fun _ => (LiftsOn.const _).sub h.lifts) h.flip_lip h.fixed
    (HolAt.id.fst.sub (HolAt.comp (hol _) HolAt.id.snd))

lemma joint_rev {d : K → K4 → K4} (h : ∀ t, Light (d t))
    (hol : ∀ x, HolAt (Function.uncurry d) x) (y : K × K4) :
    HolAt (fun x : K × K4 => (lens (d x.1)).rev x.2) y := by
  apply hol_fixed (f := fun x z => x.2 - d x.1 z)
  · exact fun x => (LiftsOn.const _).sub (h x.1).lifts
  · exact fun x => (h x.1).flip_lip x.2
  · exact fun x => (h x.1).fixed x.2
  · refine HolAt.id.fst.snd.sub ?_
    exact (hol _).comp (f := fun z : (K × K4) × K4 => (z.1.1,z.2)) (HolAt.id.fst.fst.pair HolAt.id.snd)

end Light

/-! ## Projecting a position

In K, any lift to annular chart coordinates can be recentered within
π of the hinge and with bounded longitude. For rendering, this can
be done without resolving a branch cut. Try four branch centers in
the raw coordinates; at least one does lift (since π/2 < 2),
so minimizing the chart residual gets a lift. We must be careful even
to read the residual: use clamped angles, the known pitch and time.
-/

lemma pi_reads : Reads K.pi Real.pi := .real _
lemma pi_lt : K.pi < 4 := by
  simpa only [K.pi, map_ofNat] using K.real_strictMono Real.pi_lt_four

private lemma center_angle (s c : K) : ∃ t, |t - c| ≤ K.pi ∧ Turn (s - t) := by
  have p : 0 < 2 * K.pi := by linarith [K.pi_pos]
  obtain ⟨z,hz,e⟩ := IntK.exists_nearest ((s-c)/(2*K.pi))
  refine ⟨s-z*(2*K.pi), ?_, by rwa [Turn, sub_sub_cancel, mul_div_cancel_right₀ _ p.ne']⟩
  rw [div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p] at e
  rw [sub_right_comm, mul_comm z]
  linarith only [e]

/-- A fit in chart coordinates. -/
structure Fit (b : Spine K) (c : K) (x q : K4) : Prop where
  mem : q ∈ b.band
  chart : b.chart q = x
  angle : |q 3 - c| ≤ K.pi
  longitude : |q 1| ≤ K.pi

lemma exists_fit {b : Spine K} {w} (reg : b.Regular w) (c) {x} (hx : x ∈ b.tube) :
    ∃ q, Fit b c x q := by
  obtain ⟨q,hq,rfl⟩ := reg.onto hx
  obtain ⟨z,hz,tz⟩ := center_angle (q 1) 0
  obtain ⟨s,hs,ts⟩ := center_angle (q 3) c
  rw [sub_zero] at hz
  refine ⟨![q 0,z,q 2,s], hq, Eq.symm ?_, hs, hz⟩
  rw [reg.chart_eq hq (by exact hq)]
  exact ⟨sub_self _,tz,sub_self _,ts⟩

private def cap (x : ℝ) := min Real.pi (max (-Real.pi) x)

private lemma cap_fixed {x} {u : Hy ℝ} (r : Reads x u) (h : |x| ≤ K.pi) :
    Reads x (cap u) := by
  simpa only [cap, max_eq_right (abs_le.mp h).1, min_eq_right (abs_le.mp h).2]
    using pi_reads.min (pi_reads.neg.max r)

private lemma cap_readable (u : Hy ℝ) : ∃ x, |x| ≤ K.pi ∧ Reads x (cap u) := by
  have b (x) : |cap x| ≤ Real.pi :=
    abs_le.mpr ⟨le_min (neg_le_self Real.pi_pos.le) (le_max_left ..), min_le_left ..⟩
  have m : Moderate (cap u) :=
    pi_reads.moderate.of_bound (.of_abs_le (.of_forall ((b _).trans (le_abs_self _))))
  exact ⟨_, m.reads.abs.le pi_reads (.of_forall (b _)), m.reads⟩

private def aim (i : Bool) := if i then Real.pi/2 else -(Real.pi/2)

private lemma center_exists {x} (hx : |x| ≤ K.pi) :
    ∃ i c, Reads c (aim i) ∧ |x-c| < (2 : K) := by
  rw [abs_le] at hx
  have r : Reads (K.pi/2) (Real.pi/2) :=
    pi_reads.div (.ofNat 2) (by norm_num)
  rcases le_total 0 x with h|h
  · refine ⟨true, _, r, abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith [pi_lt]
  · refine ⟨false, _, r.neg, abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith [pi_lt]

section
variable (r : Spine ℝ) (c : ℝ) (x : Vec4 ℝ)

private def attempt (i : Bool × Bool) : Vec4 ℝ :=
  let p := r.unchart (aim i.1, aim i.2 + c) x
  ![x 0, cap (p 1), r.pitch x, cap (p 3 - c) + c]

private def best : Bool × Bool :=
  (Finite.exists_min fun i => ‖r.chart (attempt r c x i) - x‖).choose

@[no_expose]
def frameRaw : Vec4 ℝ :=
  attempt r c x (best r c x)

end

lemma frame_reads [GenericAPI.SizeTheory] {b : Spine K} {r : Hy (Spine ℝ)}
    (link : b.Link r) {w} (reg : b.Regular w)
    {c} {d : Hy ℝ} (rd : Reads c d)
    {x} (hx : x ∈ b.tube) {y : Hy (Vec4 ℝ)} (ry : Reads x y) :
    ∃ q, Fit b c x q ∧ Reads q (frameRaw r d y) := by
  have pitch := link.pitch trivial ry
  obtain ⟨p,hp⟩ := exists_fit reg c hx
  -- There is a successful attempt.
  obtain ⟨i,z,rz,hz⟩ := center_exists hp.longitude
  obtain ⟨j,s,rs,hs⟩ := center_exists hp.angle
  have close : |p 3 - (s+c)| < 2 := by rwa [add_comm, ← sub_sub]
  have bo : ((z,s+c),x) ∈ b.branches := ⟨p,hp.mem,hz,close,hp.chart⟩
  have lift := link.unchart bo ((rz.pair (rs.add rd)).pair ry)
  rw [Function.uncurry_apply_pair, ← hp.chart, reg.unchart_chart hp.mem hz close] at lift
  have good : Reads p (attempt r d y (i,j)) := by
    apply reads_pi_iff.mpr; intro k; fin_cases k
    · change Reads (p 0) (y 0); rw [← reg.time hp.mem, hp.chart]; exact ry.apply 0
    · exact cap_fixed (lift.apply 1) hp.longitude
    · change Reads (p 2) (r.pitch y); rw [← reg.pitch_chart hp.mem, hp.chart]; exact pitch
    · change Reads (p 3) (attempt r d y (i,j) 3)
      rw [← sub_add_cancel (p 3) c]
      exact (cap_fixed ((lift.apply 3).sub rd) hp.angle).add rd
  -- Therefore the selected candidate also attains zero residual in K.
  let raw : Hy (Vec4 ℝ) :=
    r.unchart (aim (best r d y).1, aim (best r d y).2 + d) y
  obtain ⟨u,hu,ru⟩ := cap_readable (raw 1)
  obtain ⟨v,hv,rv⟩ := cap_readable (raw 3 - d)
  let q := ![x 0, u, b.pitch x, v+c]
  have rq : Reads q (frameRaw r d y) := by
    rw [reads_pi_iff]
    intro k
    fin_cases k
    · exact ry.apply 0
    · exact ru
    · exact pitch
    · exact rv.add rd
  refine ⟨q, ⟨hx, ?_, by change |v+c-c| ≤ _; rwa [add_sub_cancel_right], hu⟩, rq⟩
  have le : size (b.chart q - x) ≤ size (b.chart p - x) :=
    ((link.chart (show q ∈ b.band from hx) rq).sub ry).size.le
      ((link.chart hp.mem good).sub ry).size
      (.of_forall ((Finite.exists_min fun k => ‖r.chart (attempt r d y k) - y‖).choose_spec _))
  rw [hp.chart, sub_self, Cart.size_zero] at le
  exact sub_eq_zero.mp (Cart.size_eq_zero.mp (le.antisymm (Cart.size_nonneg _)))

/-! ## Localizing a fit -/

lemma pi_inside : K.pi < 7/2 := by
  have h : Real.pi < 7/2 := by linarith [Real.pi_lt_d2]
  simpa only [K.pi, map_div₀, map_ofNat] using K.real_strictMono h

lemma pi_gt : 3 < K.pi := by
  simpa only [K.pi, map_ofNat] using K.real_strictMono Real.pi_gt_three

lemma small_turn {x} (hx : Turn x) (e : |x| ≤ 6) : x = 0 := by
  have p : 0 < 2 * K.pi := by linarith [pi_gt]
  have lt : |x / (2 * K.pi)| < 1 := by
    rw [abs_div, abs_of_pos p, div_lt_one p]; linarith [pi_gt]
  rcases lt_trichotomy (x/(2*K.pi)) 0 with h | h | h
  · linarith [(abs_lt.mp lt).1, IntK.add_one_le hx .zero h]
  · simpa using (div_eq_iff p.ne').mp h
  · linarith [(abs_lt.mp lt).2, IntK.add_one_le .zero hx h]

open Classical in
def frame (b : Spine K) (c : K) (x : K4) : K4 :=
  if h : ∃ q, Fit b c x q then h.choose else 0

lemma frame_fit {b : Spine K} {w} (reg : b.Regular w) (c) {x} (hx : x ∈ b.tube) :
    Fit b c x (frame b c x) := by
  have h := exists_fit reg c hx
  rw [frame, dite_eq_left h]
  exact h.choose_spec

variable [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory]
variable {h : Hall K} {dw w : ℝ} {g : Background K} {m : Model} {e f : Bool}

local notation "tabs" => Table.of h
local notation "A" => h.ann

attribute [local price_def] tip gap toll tax

/-- Region of interest. -/
def Scene (h : Hall K) (x : K4) : Prop := |h.level x| ≤ 4 * tip h

/-- Usable lift. -/
structure Window (h : Hall K) (k : Leg) (x q : K4) : Prop where
  scene : Scene h x
  mem : q ∈ h.ann.band
  eq : h.ann.chart q = x
  angle : |q 3 - k.hinge| ≤ 4

def center (h : Hall K) (k : Leg) (x : K4) :=
  frame h.ann.toSpine k.hinge x

/-- Local scale for changing lifts. -/
def radius (h : Hall K) : K := h.d ^ s 614

attribute [local price_def] radius

def left (h : Hall K) (k : Leg) (θ : K) : K := h.ann.a * (θ - k.lo h.ann)
def right (h : Hall K) (k : Leg) (θ : K) : K := h.ann.a * (k.hi h.ann - θ)
def margin (h : Hall K) (k : Leg) (θ : K) : K := min (left h k θ) (right h k θ)

/-- Further elementary facts that will go into the camera. -/
structure Rig (h : Hall K) (dw : ℝ) : Prop extends Booth h dw where
  len : 100/h.ann.len ≤ toll h
  dep : h.ann.a⁻¹ ≤ toll h
  lo (k : Leg) : k.hinge - 2 ≤ k.lo h.ann
  hi (k : Leg) : k.hi h.ann ≤ k.hinge + 2
  unique {k k' θ θ'} : 0 < margin h k θ → 0 < margin h k' θ' → Turn (θ-θ') →
    k = k' ∧ θ = θ'

namespace Rig
open scoped KSolve

variable (z : Rig h dw) {x y q q' : K4} {θ : K} {k : Leg}
include z

lemma gap_pos : 0 < gap h := pow_pos z.dial.1 _
lemma radius_pos : 0 < radius h := pow_pos z.dial.1 _
lemma toll_pos : 0 < toll h := inv_pos.mpr (pow_pos z.dial.1 _)
lemma tax_pos : 0 < tax h := inv_pos.mpr (pow_pos z.dial.1 _)

lemma tube (hx : Scene h x) : x ∈ (A).tube :=
  z.wide (hx.trans (by linarith only [z.tip_pos]))

omit [Forecast] [T.Ridge] [Loop] [Cap] [FlightTheory] z in
lemma window (hx : Scene h x) (hf : Fit (A).toSpine k.hinge x q) :
    Window h k x q :=
  ⟨hx, hf.mem, hf.chart, hf.angle.trans pi_lt.le⟩

lemma center_window (hx : Scene h x) (k) : Window h k x (center h k x) :=
  window hx (frame_fit z.reg.toRegular _ (z.tube hx))

lemma level_eq (hq : Window h k x q) : (A).x (q 2) = h.level x := by
  rw [← hq.eq, ← z.reg.pitch_chart hq.mem]; rfl

lemma deck (hq : Window h k x q) {k'} (hq' : Window h k' x q') : Deck (q-q') :=
  (z.reg.chart_eq hq.mem hq'.mem).mp (hq.eq.trans hq'.eq.symm)

lemma angle (hm : 0 < margin h k θ) : |θ - k.hinge| ≤ 2 := by
  unfold margin left right at hm
  rw [lt_min_iff, mul_pos_iff_of_pos_left z.a_pos, mul_pos_iff_of_pos_left z.a_pos] at hm
  exact abs_le.mpr ⟨by linarith [z.lo k], by linarith [z.hi k]⟩

lemma locked (hq : Window h k x q) (hm : 0 < margin h k (q 3))
    (hq' : Window h k x q') : q 3 = q' 3 := by
  apply sub_eq_zero.mp
  apply small_turn (z.deck hq hq').2.2.2
  rcases abs_le.mp (z.angle hm) with ⟨_,_⟩
  rcases abs_le.mp hq'.angle with ⟨_,_⟩
  rw [Pi.sub_apply]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma margin_upper : margin h k θ ≤ 2 := by
  unfold margin left right
  have l : k.hi A - k.lo A ≤ 4 := by linarith only [z.lo k, z.hi k]
  by_contra! hm
  rw [lt_min_iff] at hm
  linarith only [hm.1, hm.2, mul_le_mul_of_nonneg_left l z.a_pos.le, z.reg.a_le]

variable [GenericAPI.SizeTheory]

lemma level_lip (x y : K4) : |h.level x - h.level y| ≤ toll h * size (x-y) := by
  change |(A).a * (_ - _) - (A).a * (_ - _)| ≤ _
  rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, abs_of_pos z.a_pos]
  apply (mul_le_of_le_one_left (abs_nonneg _) z.reg.a_le).trans
  apply (z.reg.pitch_lip _ _ _ (apply_size _)).trans
  rw [mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right z.len (Cart.size_nonneg _)

omit [GenericAPI.SizeTheory] in
lemma scale_room : toll h * radius h ≤ tip h / 2 ∧ toll h * radius h ≤ 1/2 := by
  ksolve (dial := z.dial) []

lemma level_step (e : size (y-x) ≤ radius h) :
    abs (|h.level y| - |h.level x|) ≤ tip h / 2 :=
  (abs_abs_sub_abs_le_abs_sub ..).trans ((z.level_lip ..).trans
    ((mul_le_mul_of_nonneg_left e z.toll_pos.le).trans z.scale_room.1))

omit [GenericAPI.SizeTheory] in
lemma scene (hx : |h.level x| ≤ 7/2 * tip h) : Scene h x :=
  hx.trans (by linarith only [z.tip_pos])

/-- Use one branch for the whole short hop. -/
lemma patch [ArcTheory] (hx : |h.level x| ≤ 7/2 * tip h) (k : Leg) :
    ∃ f : K4 → K4, HolAt f x ∧ Window h k x (f x) ∧
      ∀ y, size (y-x) ≤ radius h → Window h k y (f y) ∧
        size (f y - f x) ≤ toll h * size (y-x) := by
  obtain ⟨q,hq⟩ := exists_fit z.reg.toRegular k.hinge (z.tube (z.scene hx))
  let c := (q 1,q 3)
  have bo : (c,x) ∈ (A).branches :=
    ⟨q,hq.mem, by simp [c], by simp [c],hq.chart⟩
  have e : (A).unchart c x = q := by
    rw [← hq.chart]; exact z.reg.unchart_chart hq.mem (by simp [c]) (by simp [c])
  refine ⟨(A).unchart c, ?_, by rw [e]; exact window (z.scene hx) hq, ?_⟩
  · have hol : HolAt (Function.uncurry (A).unchart) (c,x) :=
      ⟨_, z.reg.unchart_reg.hol _ bo⟩
    exact hol.comp (.pair (.const c) .id)
  intro y hy
  have hsy : Scene h y := by
    unfold Scene; linarith only [hx,(abs_le.mp (z.level_step hy)).2]
  have c₁ : 100 * size (y-x)/(A).len ≤ toll h * size (y-x) := by
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right z.len (Cart.size_nonneg _)
  have c₂ := c₁.trans ((mul_le_mul_of_nonneg_left hy z.toll_pos.le).trans z.scale_room.2)
  obtain ⟨p,hp,ep,cp⟩ := z.reg.branch_near _ hq.mem (z.tube hsy)
    (by rw [hq.chart]; exact apply_size (y-x))
    ((div_lt_one z.reg.len.pos).mp (c₂.trans_lt (by norm_num)))
  have e' : (A).unchart c y = p := by
    rw [← ep]
    apply z.reg.unchart_chart hp <;> exact ((cp _).trans c₂).trans_lt (by norm_num)
  rw [e,e']
  refine ⟨⟨hsy,hp,ep, ?_⟩, vec_size (fun i => (cp i).trans c₁)⟩
  linarith only [abs_sub_le (p 3) (q 3) k.hinge, (cp 3).trans c₂, hq.angle.trans pi_inside.le]

lemma small_hops (x : K4) : ∀ᶠ y in nhdsZ x, size (y-x) ≤ radius h := by
  filter_upwards [disc_mem_nhdsZ (dw * s 614)] with y hy
  rw [← abs_of_pos z.radius_pos]
  exact (le_abs_self _).trans ((Cart.high_size.mpr hy).abs_lt (z.price_slot _).low).le

end Rig

/-! ## Views -/

def view (h : Hall K) (k : Leg) (q : K4) : View :=
  ⟨k,h.ann.unpocket q⟩

def ofView (h : Hall K) (v : View) := h.ann.pocket v.q

namespace Rig

variable (z : Rig h dw) {x q : K4} {k : Leg}
include z

lemma view_back (v : View) : view h v.leg (ofView h v) = v := by
  rw [view, ofView, z.reg.unpocket_pocket]

lemma of_view (k) (q) : ofView h (view h k q) = q := z.reg.pocket_unpocket _

lemma view_cart (k) (q) : (view h k q).cart A = (A).chart q := by
  change (A).chart (ofView h _) = _
  rw [z.of_view]

omit [Request] [Design] [Forecast] [Block] [T.Ridge] [Loop] [Cap] [FlightTheory] z in
lemma view_margin (k) (q) : (view h k q).margin A = margin h k (q 3) := by
  unfold View.margin margin left right
  rw [show (view h k q).Y = q 3 * (A).a from rfl, mul_comm (q 3), ← mul_sub, ← mul_sub]
  rfl

lemma ofView_margin (v : View) : margin h v.leg (ofView h v 3) = v.margin A := by
  rw [← view_margin, z.view_back]

lemma view_level (hq : Window h k x q) : (view h k q).x = h.level x :=
  z.level_eq hq

lemma span_window {v : View} (hs : v.Span h) :
    Window h v.leg (v.cart A) (ofView h v) := by
  have hm : 0 < margin h v.leg (ofView h v 3) := by rw [z.ofView_margin]; exact hs.2
  have lev : (A).x (ofView h v 2) = v.x := (A).x_atDepth z.a_ne _
  have hb : ofView h v ∈ (A).band :=
    z.wide (lev ▸ hs.1.trans (by linarith only [z.tip_pos]))
  refine ⟨?_,hb,rfl,(z.angle hm).trans (by norm_num)⟩
  change |(A).x ((A).pitch ((A).chart (ofView h v)))| ≤ _
  rw [z.reg.pitch_chart hb, lev]
  exact hs.1.trans (by linarith only [z.tip_pos])

lemma span_level {v : View} (hs : v.Span h) : h.level (v.cart A) = v.x := by
  rw [← z.view_level (z.span_window hs), z.view_back]

lemma rules : ViewRules h where
  level := z.span_level
  uniq := by
    intro u v hu hv eq
    have w := z.span_window hu
    rw [eq] at w
    have ⟨k,s⟩ := z.unique (k := u.leg) (k' := v.leg)
      (θ := ofView h u 3) (θ' := ofView h v 3) (by rw [z.ofView_margin]; exact hu.2)
      (by rw [z.ofView_margin]; exact hv.2) (z.deck w (z.span_window hv)).2.2.2
    exact ⟨k, by rw [← z.span_level hu, ← z.span_level hv, eq], (div_left_inj' z.a_ne).mp s⟩

end Rig

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Relay.Fly.Theatre
