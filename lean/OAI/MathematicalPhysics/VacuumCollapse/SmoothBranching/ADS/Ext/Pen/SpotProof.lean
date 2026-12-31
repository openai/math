module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkKit
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.KSlotTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BAxisShade
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.BLinkCompilerKeyPrice
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMatrix
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.Fast
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing

/-!
# Slot readings and payments

Working toward `SpotTheory`, verify badge properties, price estimates,
moment formulas and payment, and deck consistency. In particular:

* Lane location via centered fractions: on the taper the lane is
  unambiguous, readings backed by confidence and the sample point
  integer-aligned on lit spots.
* The payment matrix includes sampling corrections. We verify *exact*
  payment and also the approximation of that payment by the simple
  chirp phase.
* The deck calculations include motion of the sample point (very
  small launch shift but potentially long ruling-distance), so give
  consistency on atoms used for program evaluation.

See ADS bchirp on payment and sampling; see `K.Slot.Theory` for the
claims.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.SpotProof

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Work in a single context throughout.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

open scoped ZoomCalc.KRing
open ZoomCalc DSL Stave SlotAperture
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

variable [Zoom]

/-- Context for proving spot lemmas. One joint family. -/
class Desk where
  [arcAPI : ArcTheory]
  [elemAPI : ElemTheory]
  [staveAPI : Stave.Theory]
  [shadeAPI : ShadeTheory]
  ρ : Type
  [fin : Finite ρ]
  staff : Staff
  key : Key
  gear : Gear
  mill : Mill staff K
  staves : (ρ → K) → Stave K
  noms : (ρ → K) → K4 → Wing.M4
  glasses : (ρ → K) → Glass K
  badged : mill.Badged key gear
  qual : Quality gear noms staves

attribute [scoped instance] Desk.fin Desk.arcAPI Desk.elemAPI Desk.staveAPI Desk.shadeAPI

open Desk
variable [Desk]

abbrev Lane := staff.Lane
abbrev V := ρ → K

def snap (v : V) : Snap staff K := ⟨mill, staves v, noms v, glasses v⟩

abbrev wing (v) (e) := (snap v).wing e

theorem rich (v) : (snap v).stave.Rich gear (snap v).nom := qual.rich v
theorem pen (v e) : (wing v e).Rich gear (snap v).nom := (rich v).pen e
theorem valid : gear.Valid := (rich 0).valid
theorem b_nonneg : 0 ≤ gear.b := valid.cost_nonneg.trans valid.cost_le

theorem regular (e) : Wing.Quality gear (fun v => wing v e) := qual.wing e
theorem varies (e) : Wing.Varies gear noms (fun v => wing v e) := qual.varies e

/-! ## The readings -/

variable (v : V) (e : Bool) (i : Lane) (q : Spot)
local notation "W" => wing v e
local notation "S" => snap v
local notation "B" => Snap.badge (snap v) e i q

def lanePos (i : Lane) (q : Spot) : K := q.t - Badge.center i
def tick := mill.slot * (B).v
def tooth : Launch K := fun j => (W).knit q.l j + mill.off j * (B).v0
def teeth : Launch K := fun j => trim (tooth v e i q j)
def ruler := clipMat mill.clip ((W).mesh q.l)

theorem v_eq : (B).v = trim (lanePos i q) / Badge.step staff.lanes := rfl

theorem v0_eq : (B).v0 = (B).v - trim (tick v e i q) / mill.slot := rfl

theorem trust_eq : (B).trust = trust (lanePos i q) * trust (tick v e i q) *
    ∏ j, trust (tooth v e i q j) := rfl

theorem r0_eq : (B).r 0 = trim (tick v e i q) := rfl

theorem rs_eq (j : Fin 3) : (B).r j.succ = trim (tooth v e i q j) :=
  Fin.cons_succ (α := fun _ : Fin 4 => K) (trim (tick v e i q)) (teeth v e i q) _

theorem l0_eq : (B).l0 = q.l - (ruler v e q).mulVec (teeth v e i q) := rfl

theorem z0_eq : (B).z0 = q.z + ((W).theta (B).l0 - (W).theta q.l) := rfl

theorem psi_eq : (B).psi = mill.ψ * (B).v0 := rfl

/-! ## Confidence -/

theorem step_pos (n) : 0 < Badge.step n := by unfold Badge.step; positivity

theorem step_low (n) : Low 0 (Badge.step n) := by
  have h := (ExactPrice.real (show 1 / (32 * ((n:ℕ) + 1:ℝ)) ≠ 0 by positivity)).low
  simpa only [Badge.step, map_div₀, map_one, map_mul, map_ofNat, map_add, map_natCast] using h

theorem step_le (n) : Badge.step n ≤ 1 / 32 := by
  apply one_div_le_one_div_of_le (by norm_num)
  simpa only [mul_one] using mul_le_mul_of_nonneg_left
    (show 1 ≤ (n : K) + 1 from le_add_of_nonneg_left (by positivity)) (show (0 : K) ≤ 32 by norm_num)

/-- Conditions true on all three active regions of interest. -/
structure Clear : Prop where
  fresh : (B).trust ≠ 0
  slope : |(B).v| ≤ 2.5
  slots (j) : |(B).r j| ≤ 0.40

section
variable {v e i q}

namespace Clear

variable (h : Clear v e i q)
include h

theorem trusted : trust (lanePos i q) ≠ 0 ∧ trust (tick v e i q) ≠ 0 ∧
    ∀ j, trust (tooth v e i q j) ≠ 0 := by
  simpa only [trust_eq, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left, and_assoc] using h.fresh

theorem lane : cfrac (lanePos i q) = (B).v * Badge.step staff.lanes := by
  rw [v_eq, div_mul_cancel₀ _ (step_pos _).ne', trim_of_trust h.trusted.1]

theorem num : cfrac (tick v e i q) = (B).r 0 :=
  (trim_of_trust h.trusted.2.1).symm

theorem mesh (j : Fin 3) : cfrac (tooth v e i q j) = (B).r j.succ := by
  rw [rs_eq, trim_of_trust (h.trusted.2.2 j)]

theorem sure : (B).trust = 1 := by
  have hd (j) := (h.slots j).trans (show (0.40:K) ≤ 0.43 by norm_num)
  rw [trust_eq, Finset.prod_eq_one, trust_eq_one, trust_eq_one, one_mul, one_mul]
  · rw [h.num]
    exact hd _
  · rw [h.lane, abs_mul, abs_of_pos (step_pos _)]
    exact (mul_le_mul h.slope (step_le _) (step_pos _).le (by norm_num)).trans (by norm_num)
  · exact fun j _ => trust_eq_one (by rw [h.mesh]; exact hd _)

theorem not_second {j} (g : Clear v e j q) : ¬ i.val < j.val := by
  intro hij
  have hi := (int_sub_cfrac (lanePos i q)).sub (int_sub_cfrac (lanePos j q))
  rw [h.lane, g.lane] at hi
  let y := (j.val:K) - i.val + (((S).badge e j q).v - (B).v) / 32
  have hy : IntK (y / ((staff.lanes:K) + 1)) := by
    convert hi using 1
    unfold y lanePos Badge.center Badge.step
    kring +merge
  have hn : (0:K) < staff.lanes + 1 := by positivity
  have hpos : 0 < y := by
    have ha : (i.val:K) + 1 ≤ j.val := by exact_mod_cast hij
    unfold y
    linarith only [ha, (abs_le.mp h.slope).2, (abs_le.mp g.slope).1]
  have hle := (le_div_iff₀ hn).mp (IntK.zero.add_one_le hy (div_pos hpos hn))
  have hj : (j.val:K) < staff.lanes := by exact_mod_cast j.isLt
  unfold y at hle
  linarith only [hle, hj, (abs_le.mp h.slope).1, (abs_le.mp g.slope).2,
    Nat.cast_nonneg (α := K) i.val]

theorem unique {j} (g : Clear v e j q) : i = j :=
  Fin.ext (le_antisymm (not_lt.mp (g.not_second h)) (not_lt.mp (h.not_second g)))

theorem aligned : IntK (mill.slot * (B).v0) := by
  rw [v0_eq, trim_of_trust h.trusted.2.1, mul_sub,
    mul_div_cancel₀ _ badged.slot.low.ne_zero]
  exact int_sub_cfrac _

end Clear

theorem taper_clear (ha : (B).taper ≠ 0) : Clear v e i q := by
  simp only [Badge.taper, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left] at ha
  exact ⟨ha.1.1, (lt_of_cap ha.1.2 (by norm_num)).le,
    fun j => (lt_of_cap (ha.2 j) (by norm_num)).le⟩

theorem glow_ok (ha : (B).glow ≠ 0) : (B).OK := by
  simp only [Badge.glow, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    forall_true_left] at ha
  have hv := (lt_of_cap ha.1.2 (by norm_num)).le
  have hr (j) := (lt_of_cap (ha.2 j) (by norm_num)).le
  have h : Clear v e i q :=
    ⟨ha.1.1, hv.trans (by norm_num), fun j => (hr j).trans (by norm_num)⟩
  exact ⟨.of_le h.sure.ge, .of_le (hv.trans (by norm_num)),
    fun j => .of_le ((hr j).trans (by norm_num))⟩

theorem ok_clear (ha : (B).OK) : Clear v e i q :=
  ⟨(ha.trust.pos bright_one).ne', (ha.v.lt (.milli (by norm_num))).le,
    fun j => ((ha.r j).lt (.milli (by norm_num))).le⟩

theorem taper_one (ha : (B).OK) : (B).taper = 1 := by
  rw [Badge.taper, (ok_clear ha).sure, one_mul,
    cap_eq_one (by norm_num) (ha.v.lt (.milli (by norm_num))).le, one_mul]
  exact Finset.prod_eq_one fun j _ =>
    cap_eq_one (by norm_num) ((ha.r j).lt (.milli (by norm_num))).le

end

theorem prod_in {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ j, f j ∈ Set.Icc 0 1) :
    (∏ j, f j) ∈ Set.Icc 0 1 :=
  Finset.prod_induction f (fun x => x ∈ Set.Icc 0 1) (fun _ _ => mul_mem)
    ⟨zero_le_one, le_rfl⟩ fun j _ => h j

theorem trust_in : (B).trust ∈ Set.Icc 0 1 :=
  mul_mem (mul_mem (trust_mem _) (trust_mem _)) (prod_in fun _ => trust_mem _)

/-! ## Geometry of the sample -/

theorem v_price : Price 0 (B).v :=
  ((price_trim _).div (step_low _)).mono (by norm_num)

theorem r_price : Price 0 (B).r := by
  apply price_pi_iff.mpr
  intro j
  cases j using Fin.cases with
  | zero => rw [r0_eq]; exact price_trim _
  | succ j => rw [rs_eq]; exact price_trim _

theorem v0_sub : Price (key.w 100000) ((B).v0 - (B).v) := by
  rw [v0_eq, sub_right_comm, sub_self, zero_sub]
  exact ((price_trim _).div badged.slot.low).neg.mono (by penfee [])

theorem v0_price : Price 0 (B).v0 := by
  simpa only [sub_add_cancel] using
    ((v0_sub v e i q).mono (key.pos _).le).add (v_price v e i q)

/-- Work at a lit spot (portal not required). -/
def Here : Prop := (W).Lit q.a

namespace Here

variable {v e q}
variable (h : Here v e q)
include h

theorem lit : (W).Lit q.a := h

theorem mesh : (W).Mesh gear q.l := (pen v e).mesh h.lit

theorem ruler_eq : ruler v e q = ((W).mesh q.l)⁻¹ :=
  clipMat_of_le
    (((badged.clip.price.high (by penfee [badged.b, badged.stitch])).abs_lt h.mesh.det_low).le)

theorem l0_sub : Price (gear.stitch - gear.b) ((B).l0 - q.l) := by
  rw [l0_eq, h.ruler_eq, sub_right_comm, sub_self, zero_sub]
  have ry : Price 0 (teeth v e i q) := price_pi_iff.mpr fun _ => price_trim _
  exact (h.mesh.inv.mulVec ry).neg.mono (by penfee [])

theorem motion :
    Wing.Motion gear W q.a W ((B).l0, q.r) (gear.stitch - gear.b) :=
  have ha : Price (gear.stitch - gear.b) (((B).l0, q.r) - q.a) :=
    (h.l0_sub i).pair (show Price _ (q.r - q.r) by rw [sub_self]; exact .zero)
  (pen v e).motion h.lit (ha.high (by penfee [badged.b, badged.stitch])) ha

theorem z0_sub :
    Price (gear.stitch - gear.b - gear.pitch - gear.b) ((B).z0 - q.z) := by
  rw [z0_eq, add_sub_cancel_left]
  exact (h.motion i).theta

theorem knit_eq :
    (W).knit (B).l0 = (W).knit q.l - teeth v e i q := by
  have hk := h.mesh.knit ((h.l0_sub i).high (by penfee [badged.b, badged.stitch]))
  rw [add_sub_cancel] at hk
  rw [hk, l0_eq, h.ruler_eq, sub_right_comm, sub_self, zero_sub, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.mesh.det_low.ne_zero.isUnit, Matrix.one_mulVec]
  exact (sub_eq_add_neg ..).symm

theorem aligned (ha : Clear v e i q) (j) :
    IntK ((W).knit (B).l0 j + mill.off j * (B).v0) := by
  rw [h.knit_eq, Pi.sub_apply, sub_add_eq_add_sub]
  have ht := int_sub_cfrac (tooth v e i q j)
  rw [ha.mesh, rs_eq] at ht
  exact ht

end Here

/-- Real flare used in records. -/
def flash (x : K) := K.smoothTransition (2 ^ (2:ℕ) * x - 1)

theorem record_flare :
    ((S).record e i q).flare = flash ((W).chart.light ((S).sample e i q).2) := by
  simp only [Snap.record, flare, KC.ofK_re, flash, wing]

theorem flash_in (x) : flash x ∈ Set.Icc 0 1 :=
  ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩

theorem flash_bright {x} (h : flash x ≠ 0) : Bright x := by
  apply Bright.milli
  by_contra! h'
  exact h (K.smoothTransition.zero_of_nonpos (by linarith only [h']))

theorem badge : (S).SpotBadge key e i q where
  glow := mul_mem (mul_mem (trust_in ..) (cap_mem ..)) (prod_in fun _ => cap_mem ..)
  taper := mul_mem (mul_mem (trust_in ..) (cap_mem ..)) (prod_in fun _ => cap_mem ..)
  trust := trust_in ..
  flare := by rw [record_flare]; exact flash_in _
  lit h := flash_bright (by rwa [← record_flare])
  glow_ok := glow_ok
  taper_one := taper_one
  on ha :=
    have h := taper_clear ha
    ⟨h.sure, h.slope, h.slots, h.lane, h.num, h.mesh, h.aligned,
      fun hl => (show Here v e q from hl).aligned i h,
      fun ha' => h.unique (taper_clear ha')⟩
  v_price := v_price ..
  r_price := r_price v e i q
  v0_price := v0_price ..
  v0_sub := v0_sub ..

/-! ## Sampling costs -/

def mark := (q.l, (B).v)
def mark0 := ((B).l0, (B).v0)

def dye (a : Coord K) :=
  mill.B • ((W).p a.1 - a.2 • (W).q a.1) + (mill.paint i).D

theorem mix_eq : (S).mix e i q = dye v e i (mark0 v e i q) := rfl

namespace Here

variable {v e q} (h : Here v e q)
include h

theorem span : Price (gear.stitch - gear.b) (mark0 v e i q - mark v e i q) :=
  (h.l0_sub i).pair ((v0_sub v e i q).mono (by penfee [badged.stitch, b_nonneg]))

theorem near : mark0 v e i q ∈ disc gear.b (mark v e i q) :=
  (h.span i).high (by penfee [badged.stitch, badged.b])

variable {i}

omit h in
theorem near_v {a} (ha : a ∈ disc gear.b (mark v e i q)) : Price 0 a.2 := by
  have hp : Price 0 (a.2 - (B).v) := (mem_disc.mp ha).price.snd.mono b_nonneg
  simpa only [sub_add_cancel] using hp.add (v_price v e i q)

theorem near_cal {a} (ha : a ∈ disc gear.b (mark v e i q)) :
    (W).Calibration gear (S).nom (a.1, q.r) :=
  (pen v e).calibration ((pen v e).lit_disc h.lit ((mem_disc.mp ha).fst.pair
    (show High _ (q.r - q.r) by rw [sub_self]; exact .zero)))

theorem dye_price {a} (ha : a ∈ disc gear.b (mark v e i q)) :
    Price (-key.w 1001) (dye v e i a) :=
  have hc := h.near_cal ha
  have hu := hc.p.sub (((near_v ha).smul hc.q).mono (by penfee []))
  ((badged.B.price.smul hu).mono (by penfee [badged.b])).add
    ((badged.D i).mono (by penfee []))

variable (i)

theorem leg : Price (key.w 44999) ((W).leg (mark0 v e i q) - (W).leg (mark v e i q)) :=
  (((pen v e).smooth.leg.hol _).price_sub_disc
    (fun _ h => (pen v e).leg_price _ (near_v h)) (h.near i) mem_disc_self (h.span i)).mono
      (by penfee [badged.b, badged.stitch])

theorem mix_symm : ((S).mix e i q).IsSymm :=
  have hc := h.near_cal (h.near i)
  ((hc.p_symm.sub (hc.q_symm.smul _)).smul _).add (badged.symm i)

theorem mix_price : Price (-key.w 1001) ((S).mix e i q) := by
  rw [mix_eq]
  exact h.dye_price (h.near i)

theorem mix_sub : Price (key.w 44999) ((S).mix e i q - dye v e i (mark v e i q)) := by
  have hf : Hol (dye v e i) (disc gear.b (mark v e i q)) := by
    have sm := (pen v e).smooth
    have pre : Set.MapsTo Prod.fst (disc gear.b (mark v e i q)) (disc gear.b q.l) :=
      fun _ hx => (mem_disc.mp hx).fst
    have hp := (sm.p.hol _).comp Hol.id.fst pre
    have hq := (sm.q.hol _).comp Hol.id.fst pre
    exact ((Hol.const _).smul (hp.sub (Hol.id.snd.smul hq))).add (Hol.const _)
  rw [mix_eq]
  exact (hf.price_sub_disc (fun _ => h.dye_price)
    (h.near i) mem_disc_self (h.span i)).mono (by penfee [badged.b, badged.stitch])

end Here

/-! ## Moment algebra -/

section
variable (t : Velocity K) (w : Weights K)

theorem sum_dot (y : Fin 2 → K) :
    dotProduct (momentT t w) y = ∑ j, w j * dotProduct (t j) y := by
  simp only [momentT, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

def tensor (x : Fin 2 → K) : Mat K := Matrix.of fun a b => x a * x b

theorem sum_contract (g : Mat K) :
    contract g (momentL t w) = ∑ j, w j * contract g (tensor (t j)) := by
  simp only [contract, momentL, tensor, Matrix.of_apply, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..

theorem momentA_shift (c : K) (x : Weights K) :
    momentA (w + c • x) = momentA w + c * momentA x := by
  simp [momentA, Finset.sum_add_distrib, Finset.mul_sum]

theorem momentT_shift (c : K) (x : Weights K) :
    momentT t (w + c • x) = momentT t w + c • momentT t x := by
  funext j
  simp [momentT, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem momentL_shift (c : K) (x : Weights K) :
    momentL t (w + c • x) = momentL t w + c • momentL t x := by
  ext
  simp [momentL, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem momentH_shift (c : K) (x : Weights K) :
    momentH (w + c • x) = momentH w + c * momentH x := by
  rw [momentH, momentH, momentH, ← momentA_shift]
  congr 1
  funext j
  simp [counts, mul_add, mul_left_comm c]

end

def path := (W).u q.z q.l - (W).u (B).z0 (B).l0
def across : Fin 2 → K := fun j => q.l j.succ - (B).l0 j.succ

theorem travel_eq (y) :
    (S).travel e i y q =
      path v e i q / mill.α ^ 2 + dotProduct y (across v e i q) / mill.α +
        contract ((W).w q.z q.a) (tensor y) := rfl

theorem phases_eq (j) : (S).phases e i q j =
    mill.n * (S).weights e i q j * (S).travel e i ((mill.paint i).t j) q := rfl

theorem expand (w : Weights K) :
    (∑ j, mill.n * w j * (S).travel e i ((mill.paint i).t j) q) =
      mill.n * (momentA w * path v e i q / mill.α ^ 2 +
        dotProduct (momentT (mill.paint i).t w) (across v e i q) / mill.α +
        contract ((W).w q.z q.a) (momentL (mill.paint i).t w)) := by
  rw [sum_dot, sum_contract, momentA, Finset.sum_mul, div_eq_mul_inv, div_eq_mul_inv,
    Finset.sum_mul, Finset.sum_mul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [travel_eq]
  kring

theorem phase_counts (c) : (S).phase e i c q =
    ∑ j, mill.n * counts ((S).weights e i q) c j * (S).travel e i ((mill.paint i).t j) q :=
  Finset.sum_congr rfl fun _ _ => by rw [phases_eq, counts]; kring +merge

theorem charges : (S).SpotCharges e i q where
  expand c := (phase_counts v e i q c).trans (expand v e i q _)
  add c d := by simp [Snap.phase, add_mul, Finset.sum_add_distrib]
  sub c d := by simp [Snap.phase, sub_mul, Finset.sum_sub_distrib]
  sub_label {c d} he := by
    simp only [Snap.phase, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have l : c j - c 0 = d j - d 0 := by
      simpa only [Label.miss_label] using congrArg (fun x => Label.miss 0 x j) he
    rw [← sub_mul, ← Int.cast_sub, show c j - d j = c 0 - d 0 by omega]

/-! ## Payment -/

theorem weights_eq : (S).weights e i q =
    (mill.paint i).wt + mill.n⁻¹ • repair (mill.paint i).solve ((S).mix e i q) := by
  funext j
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  rfl

theorem solo (h : staff.solo i = true) : (S).weights e i q = (mill.paint i).wt := by
  rw [weights_eq, badged.solo i h]
  have : repair 0 ((S).mix e i q) = 0 := by funext j; simp [repair, contract]
  rw [this, smul_zero, add_zero]

namespace Here

variable {v e q} (h : Here v e q)
include h

theorem weights_sub :
    Price (key.w 199999) ((S).weights e i q - (mill.paint i).wt) := by
  have hp : Price (-key.w 101 + -key.w 1001)
      (repair (mill.paint i).solve ((S).mix e i q)) :=
    price_pi_iff.mpr fun j => price_contract ((badged.solve i) j) (h.mix_price i)
  rw [weights_eq, add_sub_cancel_left]
  exact (badged.n.low.inv.smul hp).mono (by penfee [])

theorem weights_price : Price 0 ((S).weights e i q) := by
  simpa only [sub_add_cancel] using
    ((h.weights_sub i).mono (key.pos _).le).add (badged.wt i)

theorem balance (ht : staff.solo i = false) :
    Balance (mill.paint i).t ((S).weights e i q) (mill.n⁻¹ • (S).mix e i q) := by
  have h1 := badged.balance i ht
  have h2 := (badged.repairs i ht).balance _ (h.mix_symm i)
  rw [weights_eq]
  constructor
  · rw [momentA_shift, h1.scalar, h2.scalar, mul_zero, add_zero]
  · rw [momentT_shift, h1.vector, h2.vector, smul_zero, add_zero]
  · rw [momentL_shift, h1.matrix, h2.matrix, zero_add]

theorem half (ho : (mill.paint i).optic = true) :
    momentH ((S).weights e i q) = momentH (mill.paint i).wt := by
  cases ht : staff.solo i
  · rw [weights_eq, momentH_shift, (badged.repairs i ht).half _ (h.mix_symm i) ho, mul_zero, add_zero]
  · rw [solo v e i q ht]

theorem total (ht : staff.solo i = false) :
    (∑ j, (S).phases e i q j) = contract ((W).w q.z q.a) ((S).mix e i q) := by
  have pay := h.balance i ht
  simp only [phases_eq, expand]
  rw [pay.scalar, pay.vector, pay.matrix, zero_mul, zero_div, zero_dotProduct, zero_div,
    zero_add, zero_add, contract_smul_right, mul_inv_cancel_left₀ badged.n.low.ne_zero]

theorem payment : (S).SpotPayment key e i q where
  mesh := h.ruler_eq
  l0_sub := (h.l0_sub i).mono (by penfee [badged.stitch, badged.b])
  lit := (h.motion i).lit
  z0_sub := (h.z0_sub i).mono (by penfee [badged.stitch, badged.pitch, badged.b])
  leg := h.leg i
  mix_symm := h.mix_symm i
  mix := h.mix_price i
  mix_sub := h.mix_sub i
  weights := h.weights_price i
  weights_sub := h.weights_sub i
  solo := solo v e i q
  balance := h.balance i
  half := h.half i
  total := h.total i

/-! ## Phase costs -/

theorem path_price : Price 0 (path v e i q) :=
  (((h.motion i).u (B).z0).mono (by penfee [badged.stitch, badged.b])).sub_trans
    (((pen v e).u_motion h.lit (h.z0_sub i)).mono (by penfee [badged.stitch, badged.b]))
    |>.sub_symm

theorem across_price : Price 0 (across v e i q) :=
  price_pi_iff.mpr fun j => (((h.payment i).l0_sub.mono (key.pos _).le).sub_symm j.succ)

variable (hz : q.z ∈ gear.band (-1) 1)
include hz

theorem pose : (W).Posed gear (S).nom q.z q.a := (pen v e).posed hz h.lit

theorem travel {y} (hy : Price 0 y) : Price (-2 * key.w 400000) ((S).travel e i y q) := by
  rw [travel_eq]
  have yy : Price (0+0) (tensor y) := fun j k => (hy j).mul (hy k)
  apply Price.add
  · exact (((h.path_price i).div (badged.α.low.pow 2)).mono (by penfee [])).add
      (((hy.dotZ (h.across_price i)).div badged.α.low).mono (by penfee []))
  · exact (price_contract (h.pose hz).w yy).mono (by penfee [badged.b])

theorem phase (c) : Price (-key.w 400001) ((S).phase e i c q) := by
  unfold Snap.phase
  refine Price.sum fun j _ => ?_
  rw [phases_eq]
  exact ((Price.intCast _).mul ((badged.n.price.mul (h.weights_price i j)).mul
    (h.travel i hz (badged.t i j)))).mono (by penfee [])

omit h hz in
theorem contract_sub_left (a b c : Mat K) :
    contract (a - b) c = contract a c - contract b c := by
  simp [contract, sub_mul, Finset.sum_sub_distrib]

omit h hz in
theorem contract_add_right (a b c : Mat K) :
    contract a (b + c) = contract a b + contract a c := by
  simp [contract, mul_add, Finset.sum_add_distrib]

theorem approximate :
    Price (key.w 19999)
      (contract ((W).w q.z q.a) ((S).mix e i q) -
        contract ((W).w 0 q.a) (dye v e i (mark v e i q))) := by
  have e₁ := price_contract (h.pose hz).w (h.mix_sub i)
  rw [contract_sub_right] at e₁
  have e₂ := price_contract (h.pose hz).w_small (h.dye_price (i := i) mem_disc_self)
  rw [contract_sub_left] at e₂
  exact (e₁.mono (by penfee [badged.b])).sub_trans (e₂.mono (by penfee [badged.pitch, badged.b]))

omit hz in
theorem calibrated :
    let a := (W).warp.bend q.a
    contract ((W).w 0 q.a) (dye v e i (mark v e i q)) =
      mill.B * ((a.2 - (B).v) * (W).warp.g a - (W).leg a) +
      contract ((W).w 0 q.a) (mill.paint i).D := by
  dsimp only [dye, mark]
  have hc := (pen v e).calibration h.lit
  rw [contract_add_right, contract_smul_right, contract_sub_right, contract_smul_right]
  have hp : contract ((W).w 0 q.a) ((W).p q.l) =
      ((W).warp.bend q.a).2 * (W).warp.g ((W).warp.bend q.a) - (W).leg ((W).warp.bend q.a) := hc.wp
  have hq : contract ((W).w 0 q.a) ((W).q q.l) = (W).warp.g ((W).warp.bend q.a) := hc.wq
  rw [hp, hq]
  kring

theorem rates : (S).SpotRates key e i q where
  travel hy := (h.travel i hz hy).mono (by penfee [])
  phase := h.phase i hz
  approximate := by
    have hp := h.approximate i hz
    rw [h.calibrated] at hp
    exact hp

end Here

/-! ## Same spots and deck transformations -/

theorem sample_eq : (S).sample e i q =
    if staff.solo i then (q.z, q.a) else ((B).z0, (W).warp.unbend (mark0 v e i q)) := rfl

def maskTerm := (W).mask mill.ratio q.z q.l

theorem clkM_eq : (S).clkM e q = q.t - maskTerm v e q := rfl

theorem clkT_eq : (S).clkT e q = Wing.sign e * (q.z - (W).theta q.l) := rfl

variable (q' : Spot)
local notation "B'" => Snap.badge (snap v) e i q'

/-- Two spots at same position with same tile clock, in the lit region. -/
structure SameLeaf : Prop where
  mate : (W).Mate q.a q'.a
  z : IntK (q.z - q'.z)

/-- Two such spots also with same mask clock. -/
structure Same : Prop extends SameLeaf v e q q' where
  time : IntK (q.t - q'.t)

theorem int_swap {x y : K} (h : IntK (x - y)) : IntK (y - x) := by
  simpa only [neg_sub] using h.neg

theorem periodic {α : Type} {f : K → α} (h : PeriodicZ f) {x y} (he : IntK (x-y)) :
    f x = f y := by simpa only [add_sub_cancel] using h y (x-y) (cartInt_k.mpr he)

variable {v e q q'}

namespace SameLeaf

variable (h : SameLeaf v e q q')
include h

theorem here : Here v e q := h.mate.left

theorem twins : (W).Twins gear q.a q'.a := (pen v e).twins h.mate

theorem symm : SameLeaf v e q' q :=
  ⟨⟨h.mate.right, h.mate.left, h.mate.same.symm⟩, int_swap h.z⟩

theorem face_imp (hf : (S).face e q) : (S).face e q' :=
  have t : (S).stave.Through ((S).clkT e q) e q.z q.a :=
    ⟨hf, show IntK ((S).clkT e q - (S).clkT e q) by rw [sub_self]; exact .zero⟩
  ((rich v).mate_through t h.mate h.z).face

theorem face : (S).face e q ↔ (S).face e q' := ⟨h.face_imp, h.symm.face_imp⟩

theorem clkT : IntK ((S).clkT e q - (S).clkT e q') := by
  have int : IntK (Wing.sign e) := by cases e; exact .one; exact IntK.one.neg
  rw [clkT_eq, clkT_eq, ← mul_sub, sub_sub_sub_comm]
  exact int.mul (h.z.sub h.twins.theta)

theorem mask_int : IntK (maskTerm v e q - maskTerm v e q') := by
  have he := h.twins.mask q'.z
  rw [badged.ratio] at he
  unfold maskTerm Wing.mask
  rw [periodic (pen v e).periods.u h.z]
  exact he

end SameLeaf

namespace Same

variable (h : Same v e q q')
include h

theorem symm : Same v e q' q := ⟨h.toSameLeaf.symm, int_swap h.time⟩

theorem clkM : IntK ((S).clkM e q - (S).clkM e q') := by
  rw [clkM_eq, clkM_eq, sub_sub_sub_comm]
  exact h.time.sub h.mask_int

theorem lane : IntK (lanePos i q - lanePos i q') := by
  simpa only [lanePos, sub_sub_sub_cancel_right] using h.time

theorem vel : (B).v = (B').v := by rw [v_eq, v_eq, trim_int (h.lane i)]

theorem tick_eq : tick v e i q = tick v e i q' := by unfold tick; rw [h.vel i]

theorem v0 : (B).v0 = (B').v0 := by rw [v0_eq, v0_eq, h.vel i, h.tick_eq i]

theorem tooth_int (j) : IntK (tooth v e i q j - tooth v e i q' j) := by
  unfold tooth
  rw [h.v0 i, add_sub_add_right_eq_sub]
  exact h.twins.knit j

theorem trust_eq' : (B).trust = (B').trust := by
  rw [trust_eq, trust_eq, trust_int (h.lane i), h.tick_eq i]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => trust_int (h.tooth_int i j))

theorem r : (B).r = (B').r := by
  funext j
  cases j using Fin.cases with
  | zero => rw [r0_eq, r0_eq, h.tick_eq i]
  | succ j => rw [rs_eq, rs_eq, trim_int (h.tooth_int i j)]

theorem ok_imp (ha : (B).OK) : (B').OK where
  trust := h.trust_eq' i ▸ ha.trust
  v := h.vel i ▸ ha.v
  r := h.r i ▸ ha.r

theorem ok : (B).OK ↔ (B').OK := ⟨h.ok_imp i, h.symm.ok_imp i⟩

theorem psi : (B).psi = (B').psi := by rw [psi_eq, psi_eq, h.v0 i]

theorem l0 : (B).l0 - (B').l0 = q.l - q'.l := by
  have ht : teeth v e i q = teeth v e i q' := funext fun j => trim_int (h.tooth_int i j)
  have hu : ruler v e q = ruler v e q' := congrArg (clipMat mill.clip) h.twins.mesh
  rw [l0_eq, l0_eq, hu, ht, sub_sub_sub_cancel_right]

/-- Sampled launch moves in lockstep. -/
theorem shift :
    ∃ d, High gear.b d ∧ q.a.1 + d = (B).l0 ∧ q'.a.1 + d = (B').l0 :=
  ⟨_, ((h.here.payment i).l0_sub.high (by penfee [badged.b])),
    add_sub_cancel .., by
      have hl := h.l0 i
      rw [sub_eq_sub_iff_sub_eq_sub] at hl
      rw [hl]
      exact add_sub_cancel ..⟩

theorem z0 : (B).z0 - (B').z0 = q.z - q'.z := by
  obtain ⟨d, hd, l, l'⟩ := h.shift i
  have he : (W).theta ((B).l0) - (W).theta q.l =
      (W).theta ((B').l0) - (W).theta q'.l := by
    rw [← l, ← l']; exact h.twins.theta_shift hd
  rw [z0_eq, z0_eq, he, add_sub_add_right_eq_sub]

theorem shiftedTwins :
    (W).Twins gear ((B).l0, q.r) ((B').l0, q'.r) := by
  obtain ⟨d, hd, l, l'⟩ := h.shift i
  have hm := h.twins.mate_shift (hd.pair (show High _ (0 : K) from .zero))
  apply (pen v e).twins
  simpa only [Prod.mk_add_mk, Prod.add_def, add_zero, l, l', Spot.r] using hm

theorem mix : (S).mix e i q = (S).mix e i q' := by
  have hp : (W).p (B).l0 = (W).p (B').l0 := (h.shiftedTwins i).p
  have hq : (W).q (B).l0 = (W).q (B').l0 := (h.shiftedTwins i).q
  rw [mix_eq, mix_eq]
  simp only [dye, mark0, hp, hq, h.v0 i]

theorem weights : (S).weights e i q = (S).weights e i q' := by
  rw [weights_eq, weights_eq, h.mix i]

theorem path_eq : path v e i q = path v e i q' := by
  obtain ⟨d, hd, l, l'⟩ := h.shift i
  have ha : (W).u q.z q.l - (W).u 0 q.l = (W).u q'.z q'.l - (W).u 0 q'.l := by
    rw [periodic (pen v e).periods.u h.z]
    simpa only [add_zero, Spot.l] using (h.twins.u_shift High.zero q'.z)
  have hb : (W).u (B).z0 (B).l0 - (W).u 0 q.l =
      (W).u (B').z0 (B').l0 - (W).u 0 q'.l := by
    have hp : IntK ((B).z0 - (B').z0) := by rw [h.z0 i]; exact h.z
    rw [periodic (pen v e).periods.u hp, ← l, ← l']
    exact h.twins.u_shift hd _
  simpa only [path, sub_sub_sub_cancel_right] using congrArg₂ (· - ·) ha hb

theorem across_eq : across v e i q = across v e i q' := by
  have hl := (sub_eq_sub_iff_sub_eq_sub.mp (h.l0 i).symm)
  exact funext fun j => congrFun hl j.succ

theorem travel (y) : (S).travel e i y q = (S).travel e i y q' := by
  rw [travel_eq, travel_eq, h.path_eq i, h.across_eq i, h.twins.w,
    periodic (pen v e).periods.w h.z]

theorem phases : (S).phases e i q = (S).phases e i q' := by
  funext j
  rw [phases_eq, phases_eq, h.weights i, h.travel i]

theorem phase (c) : (S).phase e i c q = (S).phase e i c q' := by
  unfold Snap.phase
  rw [h.phases i]

theorem copy (c) : (S).copy e i c q = (S).copy e i c q' :=
  congrArg KC.phase (h.phase i c)

theorem sample_z :
    ((S).sample e i q).1 - ((S).sample e i q').1 = q.z - q'.z := by
  rw [sample_eq, sample_eq]
  split
  · rfl
  · exact h.z0 i

theorem sample : (W).Lit ((S).sample e i q).2 →
    (W).Mate ((S).sample e i q).2 ((S).sample e i q').2 := by
  rw [sample_eq, sample_eq]
  split
  · exact fun _ => h.mate
  · simp only [mark0, h.v0 i]
    exact (h.shiftedTwins i).along_slope

theorem flare_of_ne (hf : ((S).record e i q).flare ≠ 0) :
    ((S).record e i q).flare = ((S).record e i q').flare := by
  have m := h.sample i ((badge v e i q).lit hf)
  have hc := (pen v e).chart
  rw [record_flare, record_flare, ← hc.pad_at m.same.left,
    m.same.pos, hc.pad_at m.same.right]

theorem record :
    ((S).record e i q).Matches ((S).record e i q') where
  flare := by
    by_cases ha : ((S).record e i q).flare = 0
    · by_cases hb : ((S).record e i q').flare = 0
      · rw [ha, hb]
      · exact (h.symm.flare_of_ne i hb).symm
    · exact h.flare_of_ne i ha
  leg := by
    change mill.B * (W).leg ((B).l0, (B).v0) = mill.B * (W).leg ((B').l0, (B').v0)
    rw [h.v0 i]
    exact congrArg (mill.B * ·) ((h.shiftedTwins i).leg _)
  psi := h.psi i
  offset _ := by
    change IntK (((S).sample e i q).1 - ((S).sample e i q').1)
    rw [h.sample_z i]
    exact h.z
  pos hf := (h.sample i ((badge v e i q).lit hf)).same.pos

theorem deckLane : (S).SpotDeckLane e i q q' where
  trust := h.trust_eq' i
  v := h.vel i
  r := h.r i
  ok := h.ok i
  live := and_congr h.face (h.ok i)
  taper := by rw [Badge.taper, Badge.taper, h.vel i, h.r i, h.trust_eq' i]
  glow := by rw [Badge.glow, Badge.glow, h.vel i, h.r i, h.trust_eq' i]
  v0 := h.v0 i
  l0 := h.l0 i
  z0 := h.z0 i
  psi := h.psi i
  mix := h.mix i
  weights := h.weights i
  travel := h.travel i
  phases := h.phases i
  phase := h.phase i
  copy := h.copy i
  rep _ := h.copy i _
  sample_z := h.sample_z i
  sample := h.sample i
  record := h.record i

theorem deck : (S).SpotDeck e q q' where
  mate := h.mate
  z := h.z
  t := h.time
  clkT := h.clkT
  clkM := h.clkM
  hit := h.twins.hit h.z
  center := h.mate.same.pos
  face := h.face
  lane := h.deckLane

end Same

/-! ## Footprints -/

theorem band (hf : (S).stave.Face e q.z q.a) : q.z ∈ gear.band 0.25 0.75 := by
  unfold Gear.band
  split
  · rename_i ht
    have hoff : |(S).stave.offset q.z| ≤ 0.25 := (hf.offset.lt (.milli (by norm_num))).le
    rw [offset, (rich v).tiled, (rich v).port, ite_eq_left ht, abs_div, abs_of_pos valid.port_pos] at hoff
    obtain ⟨hlo, hhi⟩ := abs_le.mp ((div_le_iff₀ valid.port_pos).mp hoff)
    refine ⟨_, int_sub_cfrac (q.z - gear.port / 2), ?_, ?_⟩
    · linarith only [hlo]
    · linarith only [hhi]
  · trivial

theorem face (hf : (S).face e q) : (S).SpotFace gear e q := by
  have h := (rich v).face_lit hf
  have hp := (rich v).face_port hf
  have hc := Face.canvas_pos hf
  exact {
    face := hf
    lit := h
    light := (pen v e).aperture.light hc
    pad := (pen v e).canvas_pad hc _
    positive := hp.1
    band := band hf
    window := hp.2.1
    posed := (pen v e).posed hp.2.2 h
  }

variable {x : K4} {ct cm : K}

theorem same_leaf (hl : (W).Lit q.a) (hx : x = (S).hit e q)
    (ht : IntK (ct - (S).clkT e q))
    (hl' : (W).Lit q'.a) (hx' : x = (S).hit e q')
    (ht' : IntK (ct - (S).clkT e q')) :
    SameLeaf v e q q' :=
  have h := (rich v).leaf_mate (clk := ct) (e := e) ht hl ht' hl' (hx.symm.trans hx')
  ⟨h.1, h.2⟩

theorem compare (hf : (S).fit e x ct cm q) (hl : (W).Lit q.a)
    (hf' : (S).fit e x ct cm q') (hl' : (W).Lit q'.a) :
    (S).SpotDeck e q q' := by
  have h := same_leaf hl hf.1 hf.2.1 hl' hf'.1 hf'.2.1
  refine Same.deck ⟨h, ?_⟩
  have ht := (hf'.2.2.sub hf.2.2).add h.mask_int
  rw [sub_sub_sub_cancel_left, clkM_eq, clkM_eq,
    sub_sub_sub_comm, sub_add_cancel] at ht
  exact ht

theorem face_iff (hl : (W).Lit q.a) (hx : x = (S).hit e q)
    (ht : IntK (ct - (S).clkT e q)) :
    (S).face e q ↔ (S).maskFoot e x ct := by
  refine ⟨fun hf => ⟨q, hx, ht, hf⟩, ?_⟩
  rintro ⟨q', hx', ht', hf'⟩
  exact (same_leaf hl hx ht (face hf').lit hx' ht').face.mpr hf'

theorem live_iff (hl : (W).Lit q.a) (hf : (S).fit e x ct cm q) :
    (S).live e i q ↔ (S).hardFoot e i x ct cm := by
  refine ⟨fun h => ⟨q, hf, h⟩, ?_⟩
  rintro ⟨q', hf', h'⟩
  exact ((compare hf hl hf' (face h'.1).lit).lane i).live.mpr h'

theorem places (hl : (W).Lit q.a) (hx : x = (S).hit e q) (ht : IntK (ct - (S).clkT e q)) :
    (W).Places e ct x ((W).leaf e ct q.l) q.a := by
  subst x; exact (rich v).leaf_places (e := e) ht hl

theorem positive (ht : IntK (ct - (S).clkT e q)) (hp : q.z ∈ gear.positive) :
    (W).leaf e ct q.l ∈ gear.positive := by
  have h : IntK (q.z - (W).leaf e ct q.l) :=
    (ShadeTheory.leaf_iff (s := (S).stave)).mp ht
  unfold Gear.positive at hp ⊢
  split
  · rename_i he
    rw [ite_eq_left he] at hp
    obtain ⟨k, hk, he⟩ := hp
    exact ⟨_, hk.sub h, by
      rw [show (W).leaf e ct q.l - (k - (q.z - (W).leaf e ct q.l)) = q.z - k by kring]
      exact he⟩
  · trivial

theorem separate (mast : Split gear (S).stave)
    (hl : (W).Lit q.a) (hp : q.z ∈ gear.positive)
    (hx : x = (S).hit e q) (ht : IntK (ct - (S).clkT e q))
    {e'} (hl' : (wing v e').Lit q'.a) (hp' : q'.z ∈ gear.positive)
    (hx' : x = (S).hit e' q') (ht' : IntK (ct - (S).clkT e' q')) : e = e' :=
  (rich v).separate mast (places hl hx ht) (places hl' hx' ht')
    (positive ht hp) (positive ht' hp')

theorem exact_fit (hl : (W).Lit q.a) (hf : (S).fit e x ct cm q) :
    ∃ q', (S).SpotDeck e q q' ∧ q.a = q'.a ∧
      x = (S).hit e q' ∧ ct = (S).clkT e q' ∧ cm = (S).clkM e q' := by
  let z := (W).leaf e ct q.l
  let t := (W).mask mill.ratio z q.l
  let y : Spot := (z, q.a, cm+t)
  have hx : x = (S).hit e y := (places hl hf.1 hf.2.1).hit.symm
  have ht : (S).clkT e y = ct := by
    change Wing.sign e * (z - (W).theta q.l) = ct
    rw [show z = (W).theta q.l + Wing.sign e * ct from rfl, add_sub_cancel_left]
    cases e <;> simp [Wing.sign]
  have hm : (S).clkM e y = cm := add_sub_cancel_right cm t
  have f : (S).fit e x ct cm y := ⟨hx, by simp [ht], by simp [hm]⟩
  exact ⟨y, compare hf hl f hl, rfl, hx, ht.symm, hm.symm⟩

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.SpotProof
