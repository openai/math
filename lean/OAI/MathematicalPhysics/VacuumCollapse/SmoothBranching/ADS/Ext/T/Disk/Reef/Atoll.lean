module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Reef.Certificate
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.ReefAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.StageContrib
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Stage.Scenario
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.RSiloBinderPassportRegistry
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.MenuPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Rotate.Iso.Axial
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.KRing
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.WaveTrig

/-!
# Warming up private-disk beams

We prove the power contract (`Reef`) for the geometry. See also

* `Reef.API` (recipes as seen by users)
* `Reef.Certificate` (the quadratic stress certificate)
* Cf. ADS `tprivate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Reef

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

section
open scoped KBnd ZoomCalc.KRing KArith
open Ultra ZoomCalc
open Glide Stage Silo
open Bow ZoomCalc.Cart
open scoped Matrix Matrix.Norms.Elementwise
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast

/-!
## A global scanner for the polar belt

A finite branched inverse of the belt chart, with a smooth
partition. Cut spatial output (azimuthal and meridional, not
temporal) off at large radius.
-/

section
open scoped ZoomCalc.ZRead
open DSL (Branch)

namespace Scanner

/-! ## Smooth partition and masks -/

def zR (i : Branch) :=
  if i = 0 then 0 else if i = 1 then Real.pi else if i = 2 then Real.pi/2 else -(Real.pi/2)

def dR (x : V 4) := (Ax.srad x - 3)^2 + x 3 ^ 2
def hR (i : Branch) (x : V 4) := Ax.rot (-(zR i)) x 1
def argR (i : Branch) (x : V 4) := Ax.longitude (zR i) x
def maskR (i : Branch) (x : V 4) :=
  Real.smoothTransition (2 - 100 * dR x) * Real.smoothTransition (2 * hR i x - 1)
def gateR (i : Branch) (x : V 4) :=
  Real.smoothTransition (2 - 200 * dR x) * Real.smoothTransition (2 * hR i x - 2)
def totalR (x : V 4) := ∑ i, gateR i x
def denomR (x : V 4) := totalR x + Real.smoothTransition (2 - 2 * totalR x)
def shareR (i : Branch) (x : V 4) := gateR i x / denomR x

variable [Zoom]

def z (i : Branch) := K.real (zR i)
local notation "σ" => K.smoothTransition

def d (x : KV 4) := (AxK.srad x - 3)^2 + x 3 ^ 2
def h (i : Branch) (x : KV 4) := AxK.rot (-(z i)) x 1
def arg (i : Branch) (x : KV 4) := AxK.longitude (z i) x
def mask (i : Branch) (x : KV 4) :=
  σ (2 - 100 * d x) * σ (2 * h i x - 1)
def gate (i : Branch) (x : KV 4) :=
  σ (2 - 200 * d x) * σ (2 * h i x - 2)
def total (x : KV 4) := ∑ i, gate i x
def denom (x : KV 4) := total x + σ (2 - 2 * total x)
def share (i : Branch) (x : KV 4) := gate i x / denom x

variable {x : KV 4} {i : Branch}
open ZoomCalc.K.smoothTransition (one_of_one_le zero_of_nonpos)

theorem low {a : K} (ha : 1/2 ≤ a) : Low 0 a := by
  have hl := (ExactPrice.real (c := 1/2) (by norm_num)).low
  rw [map_div₀, map_one, map_ofNat] at hl
  exact hl.of_abs_le (by rw [abs_of_pos (by karith), abs_of_pos (by karith [ha])]; exact ha)

private theorem fires {a : K} (ha : σ a ≠ 0) : 0 < a :=
  lt_of_not_ge (ha <| zero_of_nonpos ·)

theorem safe (ha : mask i x ≠ 0) : d x ≤ 0.02 ∧ 1/2 ≤ h i x := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp ha
  exact ⟨by karith [fires h₁], by karith [fires h₂]⟩

theorem masked (ha : gate i x ≠ 0) : mask i x = 1 := by
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp ha
  rw [mask, one_of_one_le, one_of_one_le, mul_one]
  · karith [fires h₂]
  · karith [fires h₁]

theorem active (ha : share i x ≠ 0) : mask i x = 1 :=
  masked (fun eqn => ha (by rw [share, eqn, zero_div]))

theorem g0 (x i) : 0 ≤ gate i x :=
  mul_nonneg (K.smoothTransition.nonneg _) (K.smoothTransition.nonneg _)

theorem single (x i) : gate i x ≤ total x :=
  Finset.single_le_sum (f := fun j => gate j x) (fun _ _ => g0 ..) (Finset.mem_univ i)

theorem pad (x) : total x ≤ denom x :=
  le_add_of_nonneg_right (K.smoothTransition.nonneg _)

theorem floor (x) : 1/2 ≤ denom x := by
  rcases le_total (1/2) (total x) with h|h
  · exact h.trans (pad _)
  rw [denom, one_of_one_le (by karith [h])]
  karith [(g0 x 0).trans (single ..)]

theorem range (i x) : share i x ∈ Set.Icc 0 1 := by
  have hd : 0 < denom x := by karith [floor x]
  exact ⟨div_nonneg (g0 ..) hd.le, (div_le_one hd).mpr ((single ..).trans (pad _))⟩

private theorem dom (x) (hx : 1 ≤ total x) : ∑ i, share i x = 1 := by
  rw [show (∑ i, share i x) = total x / denom x from (Finset.sum_div _ _ _).symm]
  rw [denom, zero_of_nonpos (by karith [hx]), add_zero, div_self (by karith [hx])]

private theorem axes (x) :
    h 0 x = x 1 ∧ h 1 x = -x 1 ∧ h 2 x = x 2 ∧ h 3 x = -x 2 := by
  have ha : z 0 = 0 := map_zero K.real
  have hb : z 1 = K.pi := rfl
  have hc : z 2 = K.pi / 2 := show K.real (Real.pi / 2) = _ by rw [map_div₀, map_ofNat]; rfl
  have hd : z 3 = -(K.pi / 2) := (map_neg K.real _).trans (congrArg Neg.neg hc)
  simp [h, AxK.rot, ha, hb, hc, hd, K.cos_neg, K.sin_neg, K.cos_pi, K.sin_pi,
    K.cos_pi_div_two, K.sin_pi_div_two]

theorem collar (hd : d x ≤ 0.02) : |AxK.srad x - 3| ≤ 0.2 := by
  unfold d at hd
  apply (sq_le_sq₀ (abs_nonneg _) (by karith)).mp
  karith [sq_abs (AxK.srad x - 3), hd, sq_nonneg (x 3)]

theorem side [AxK.Theory] (hd : d x ≤ 0.02) : 7 ≤ AxK.cylrad x ^2 := by
  have he := abs_le.mp (collar hd)
  unfold d at hd
  karith [he.1, hd, sq_nonneg (AxK.srad x - 3), AxK.srad_sq' x]

theorem room [AxK.Theory] (hd : d x ≤ 0.02) : x ∈ Belt.room :=
  ⟨(collar hd).trans (by karith),
    (sq_le_sq₀ (by karith) (AxK.cylrad_nonneg x)).mp (by karith [side hd])⟩

private theorem view [AxK.Theory] (hd : d x ≤ 0.02) : ∃ i, 1.5 ≤ h i x := by
  obtain ⟨a, b, c, e⟩ := axes x
  by_contra! hn
  have u : |x 1| ≤ 1.5 := abs_le.mpr ⟨by karith [b, hn 1], by karith [a, hn 0]⟩
  have v : |x 2| ≤ 1.5 := abs_le.mpr ⟨by karith [e, hn 3], by karith [c, hn 2]⟩
  have t : AxK.cylrad x ^2 < 7 := by kbnd [AxK.cylrad_sq x, u, v]
  exact (side hd).not_gt t

theorem partition [AxK.Theory] (hd : d x ≤ 0.001) : ∑ i, share i x = 1 := by
  obtain ⟨i, hi⟩ := view (hd.trans (by karith))
  refine dom _ (le_trans ?_ (single x i))
  rw [gate, one_of_one_le (by karith [hd]), one_of_one_le (by karith [hi]), mul_one]

theorem target (ha : 1/2 ≤ h i x) : x ∈ AxK.polarTarget (z i) :=
  show 0 < h i x by karith [ha]

section
variable [AxK.Theory] {X : Hy (V 4)} (r : Reads x X)
include r

theorem read_d : Reads (d x) (dR X) := by
  unfold d dR
  zread [r, AxK.model_srad]

theorem read_h (i) : Reads (h i x) (hR i X) :=
  (AxK.model_rot (Set.mem_univ _) ((Reads.real (zR i)).neg.pair r)).apply 1

theorem read_mask (i) : Reads (mask i x) (maskR i X) := by
  unfold mask maskR
  zread [read_d r, read_h r i]

theorem read_gate (i) : Reads (gate i x) (gateR i X) := by
  unfold gate gateR
  zread [read_d r, read_h r i]

theorem read_arg (ha : 1/2 ≤ h i x) : Reads (arg i x) (argR i X) :=
  AxK.model_longitude (target ha) ((Reads.real (zR i)).pair r)

theorem read_share (i) : Reads (share i x) (shareR i X) := by
  have t : Reads (total x) (totalR X) := by
    unfold total totalR
    zread [read_gate r]
  have s : Reads (denom x) (denomR X) := by
    unfold denom denomR
    zread [t]
  exact (read_gate r i).div s (low (floor x)).ne_zero

theorem masked_out (hh : ¬ (d x ≤ 0.02 ∧ 1/2 ≤ h i x)) :
    mask i x = 0 ∧ Ev (maskR i X = 0) := by
  refine ⟨not_ne_iff.mp (mt safe hh), ?_⟩
  by_cases hd : d x ≤ 0.02
  · have ha := (read_h r i).ev_lt (show Reads (1/2:K) (fun [UIdx] => (1/2:ℝ)) by zread; karith)
      (lt_of_not_ge (fun ha => hh ⟨hd, ha⟩))
    refine ha.mono fun ha' => ?_
    exact mul_eq_zero_of_right _ (Real.smoothTransition.zero_of_nonpos (by karith [ha']))
  · have ha := (show Reads (1/50:K) (fun [UIdx] => (1/50:ℝ)) by zread; karith).ev_lt
      (read_d r) (by karith [lt_of_not_ge hd])
    refine ha.mono fun ha' => ?_
    exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (by karith [ha'])) _

end

section

/-- To prove a width-zero local bound on a masked function, it suffices
to consider points of the support. -/
theorem via {A : Type} [Prices A] [Arcs A] [AddCommGroup A] [PriceGroup A]
    (i) {f : KV 4 → A} (edge : ∀ y, mask i y = 0 → f y = 0)
    (core : ∀ y, d y ≤ 0.02 → 1/2 ≤ h i y → FairZ 0 y f) :
    FairZ 0 x f := by
  by_cases hh : ∃ y ∈ disc 0 x, mask i y ≠ 0
  · obtain ⟨y, hy, hm⟩ := hh
    exact (core y (safe hm).1 (safe hm).2).center (High.sub_symm hy)
  exact FairZ.zero.congr fun y hy => (edge y (not_ne_iff.mp (fun w => hh ⟨y, hy, w⟩))).symm

variable {f g : KV 4 → K}

theorem sq (hf : FairZ 0 x f) : FairZ 0 x (fun y => f y ^ 2) := by
  simpa only [mul_zero] using hf.pow 2
theorem product (hf : FairZ 0 x f) (hg : FairZ 0 x g) : FairZ 0 x (fun y => f y * g y) := by
  simpa only [add_zero] using hf.mul hg
theorem σfair [ArcTheory] [ElemTheory] (hf : FairZ 0 x f) : FairZ 0 x (fun y => σ (f y)) := by
  simpa only [mul_zero] using hf.smoothTransition
theorem lit (n : ℕ) [n.AtLeastTwo] : FairZ 0 x (fun _ => (OfNat.ofNat n : K)) :=
  FairZ.const₀ (Price.ofNat n)

theorem coord {j} (hj : Price 0 (x j)) : FairZ 0 x (fun y => y j) := by
  refine ⟨le_rfl, Hol.id.apply j, fun y hy => ?_⟩
  simpa only [Pi.sub_apply, sub_add_cancel, neg_zero] using
    ((mem_disc.mp hy).price.apply j).add hj

variable [AxK.Theory]

theorem fair_pair (hd : d x ≤ 0.02) (j) : FairZ 0 x d ∧ FairZ 0 x (h j) := by
  have ha := abs_le.mp (collar hd)
  have hp : Price 0 (AxK.srad x) :=
    (show Price 0 (4:K) from Price.ofNat _).of_le (by karith [ha.1]) (by karith [ha.2])
  have hr : FairZ 0 x AxK.srad := by
    refine ⟨le_rfl, AxK.hol_srad (low (by karith [ha.1])), fun y hy => ?_⟩
    simpa only [sub_add_cancel, neg_zero] using (AxK.price_srad_sub (mem_disc.mp hy).price).add hp
  have hs := AxK.price_srad_iff.mp hp
  constructor
  · exact (sq (hr.sub (lit 3))).add (sq (coord (j := 3) (hs.apply 2)))
  · exact (product (.const₀ (Price.cos _)) (coord (j := 1) (hs.apply 0))).sub
      (product (.const₀ (Price.sin _)) (coord (j := 2) (hs.apply 1)))

theorem fair_arg [ArcTheory] (hd : d x ≤ 0.02) (hh : 1/2 ≤ h i x) : FairZ 0 x (arg i) := by
  refine ⟨le_rfl, AxK.hol_longitude (low hh), fun y hy => ?_⟩
  rw [neg_zero]
  have t : y ∈ AxK.polarTarget (z i) :=
    (fair_pair hd i).2.pos (by karith [hh]) (low hh) (by simpa only [mul_zero, add_zero])
  have a : |arg i y - z i| < K.pi / 2 := (AxK.polarInv_maps t).2
  have p : Price 0 (arg i y - z i) :=
    (show Price 0 K.pi from Price.real _).of_abs_le (by
      karith [le_abs_self K.pi, a, abs_nonneg (arg i y - z i)])
  simpa only [sub_add_cancel] using p.add (show Price 0 (z i) from Price.real _)

variable [ArcTheory] [ElemTheory]

theorem fair_mask (hd : d x ≤ 0.02) (i) : FairZ 0 x (mask i) :=
  product (σfair ((lit 2).sub (product (lit 100) (fair_pair hd i).1)))
    (σfair ((product (lit 2) (fair_pair hd i).2).sub .one))

theorem fair_gate (hd : d x ≤ 0.02) (i) : FairZ 0 x (gate i) :=
  product (σfair ((lit 2).sub (product (lit 200) (fair_pair hd i).1)))
    (σfair ((product (lit 2) (fair_pair hd i).2).sub (lit 2)))

theorem fair_share (x i) : FairZ 0 x (share i) := by
  refine via i (fun y hm => by
    by_contra ne
    exact one_ne_zero ((active ne).symm.trans hm)) ?_
  intro y hd _
  have ht : FairZ 0 y total := .sum le_rfl (fun i _ => fair_gate hd i)
  have hn : FairZ 0 y denom := ht.add (σfair ((lit 2).sub (product (lit 2) ht)))
  unfold share
  simpa only [mul_zero, add_zero] using (fair_gate hd i).div hn (low (floor y))

end

/-! ## Inverting the chart -/

def angR (i : Branch) (x : V 4) := maskR i x * argR i x
def ang (i : Branch) (x : KV 4) := mask i x * arg i x

variable [AxK.Theory]

theorem fair_ang [ArcTheory] [ElemTheory] (x i) : FairZ 0 x (ang i) :=
  via i (fun _ m => by rw [ang, m, zero_mul]) fun _ hd hh =>
    product (fair_mask hd _) (fair_arg hd hh)

theorem read_ang {X : Hy (V 4)} (r : Reads x X) (i) : Reads (ang i x) (angR i X) := by
  by_cases u : d x ≤ 0.02 ∧ 1/2 ≤ h i x
  · exact (read_mask r i).mul (read_arg r u.2)
  obtain ⟨m, e⟩ := masked_out r u
  rw [ang, m, zero_mul]
  exact Reads.zero.congr (e.mono (fun t => by rw [angR, t, zero_mul]))

variable [Request] [Design] [Block] [Ridge] [Loop]

def posR (b : BeltR) (i : Branch) (x : V 4) := maskR i x • b.find x
def pos (b : Belt) (i : Branch) (x : KV 4) := mask i x • b.find x

omit [AxK.Theory] in
theorem far (b : Belt) (i) (hx : 4 ≤ AxK.srad x) :
    share i x = 0 ∧ ang i x = 0 ∧ pos b i x = 0 := by
  have m : mask i x = 0 := by
    by_contra ne
    karith [(abs_le.mp (collar (safe ne).1)).2, hx]
  rw [ang, pos, m, zero_mul, zero_smul]
  refine ⟨?_, rfl, rfl⟩
  by_contra ne
  exact one_ne_zero ((active ne).symm.trans m)

variable {b : Belt} {w : ℝ} (rb : b.Regular w)
include rb

theorem read_pos {B : Hy BeltR} (link : b.Link B)
    {X : Hy (V 4)} (r : Reads x X) (i) : Reads (pos b i x) (posR B i X) := by
  by_cases u : d x ≤ 0.02 ∧ 1/2 ≤ h i x
  · exact (read_mask r i).smul ((rb.transfer link).find (room u.1) r)
  obtain ⟨m, e⟩ := masked_out r u
  rw [pos, m, zero_smul]
  exact Reads.zero.congr (e.mono (fun t => by rw [posR, t, zero_smul]))

theorem fair_pos [ArcTheory] [ElemTheory] (x i) : FairZ 0 x (fun y => b.len • pos b i y) := by
  refine via i (fun _ m => by rw [pos, m, zero_smul, smul_zero]) ?_
  intro y hd _
  have f := rb.find_adapted.hol y (room hd)
  have m := fair_mask hd i
  refine ⟨le_rfl, (Hol.const _).smul (m.hol.smul f), fun z hz => ?_⟩
  unfold pos
  simpa only [neg_zero, zero_add, add_neg_cancel] using
    rb.len_price.price.smul ((m.bound z hz).smul (rb.find_price y (room hd) z hz))

theorem send (ha : share i x ≠ 0) :
    b.send (x 0) (ang i x) (pos b i x) = x := by
  obtain ⟨hd, hh⟩ := safe (ne_zero_of_eq_one (active ha))
  rw [ang, pos, active ha, one_mul, one_smul]
  rw [Belt.send, Belt.polar, Belt.find, rb.toPolar_ofPolar (room hd).1]
  exact AxK.polar_polarInv (target hh)

variable {t v : K} {p : KV 2}

theorem cover (t v) (hp : size p ≤ 20) : ∑ i, share i (b.send t v p) = 1 := by
  apply partition
  obtain ⟨a, _, e⟩ := rb.send_near t v hp
  unfold d
  kbnd [a, e]

theorem recover (hp : size p ≤ 20) (hx : x = b.send t v p) (ha : share i x ≠ 0) :
    x 0 = t ∧ pos b i x = p ∧ ∃ k, IntK k ∧ ang i x = v + k * (2 * K.pi) := by
  have hx0 : x 0 = t := by rw [hx, Belt.send, AxK.polar_zero]; rfl
  have eqn : pos b i x = p := by
    rw [pos, active ha, one_smul, hx, rb.find_send t v hp]
  have eqx := send rb ha
  rw [hx0, eqn] at eqx
  obtain ⟨k, hk, e⟩ :=
    (AxK.polar_eq_polar_iff (rb.polar_mem t v hp) (rb.polar_mem t (ang i x) hp)).mp
      (hx.symm.trans eqx.symm)
  exact ⟨hx0, eqn, k, hk, congrFun e 1⟩

end Scanner

/-! ## Restricting meridional coordinates -/

namespace Clamp
variable [Zoom]

def mask (u : KV 4) := K.smoothTransition (45 - (u 2^2 + u 3^2))
def clip (u : KV 4) := ![u 0, u 1, mask u * u 2, mask u * u 3]
def raw (u : V 4) :=
  let c := Real.smoothTransition (45 - (u 2^2 + u 3^2))
  ![u 0, u 1, c * u 2, c * u 3]

theorem renders : Models clip raw := by
  unfold clip raw mask
  zread

variable {u : KV 4}

theorem id (h : mer u ≤ 6) : clip u = u := by
  have hp := (K.sqrt_le_left (by karith)).mp h
  have e : mask u = 1 := K.smoothTransition.one_of_one_le (by karith [hp])
  rw [clip, e, one_mul, one_mul]
  funext i
  fin_cases i <;> rfl

theorem add (u t z) : clip (u + shift t z) = clip u + shift t z := by
  simp [clip, mask, shift]

theorem support (nz : mask u ≠ 0) : u 2^2 + u 3^2 ≤ 45 := by
  by_contra! h
  exact nz (K.smoothTransition.zero_of_nonpos (by karith [h]))

theorem bound (u) : mer (clip u) ≤ 7 := by
  apply (K.sqrt_le_left (by karith)).mpr
  change (mask u * u 2)^2 + (mask u * u 3)^2 ≤ _
  rw [mul_pow, mul_pow, ← mul_add]
  by_cases h : mask u = 0
  · rw [h]; karith
  have s : mask u ∈ Set.Icc 0 1 :=
    ⟨K.smoothTransition.nonneg _, K.smoothTransition.le_one _⟩
  kbnd [support h, sq_nonneg (u 2), sq_nonneg (u 3), s.1, s.2]

variable [ArcTheory] [ElemTheory]

private theorem fair (x : KV 4) (i) (hi : i = 2 ∨ i = 3) :
    FairZ 0 x (fun y => mask y * y i) := by
  by_cases h : ∃ y ∈ disc 0 x, mask y ≠ 0
  · obtain ⟨y, hy, m⟩ := h
    have c (j) (hj : j = 2 ∨ j = 3) : FairZ 0 y (fun v => v j) := by
      apply Scanner.coord
      apply (show Price 0 (7:K) from Price.ofNat _).of_abs_le
      apply sq_le_sq.mp
      rcases hj with rfl|rfl <;>
        karith [support m, sq_nonneg (y 2), sq_nonneg (y 3)]
    have e : FairZ 0 y mask :=
      Scanner.σfair ((Scanner.lit 45).sub
        ((Scanner.sq (c _ (.inl rfl))).add (Scanner.sq (c _ (.inr rfl)))))
    exact (Scanner.product e (c i hi)).center (High.sub_symm hy)
  push Not at h
  exact FairZ.zero.congr fun y hy => by rw [h y hy, zero_mul]

theorem rate : ShiftRate 0 Set.univ clip where
  lifts := ⟨_, renders⟩
  hol x _ := hol_pi_iff.mpr fun i => by
    fin_cases i
    · exact Hol.id.apply 0
    · exact Hol.id.apply 1
    · exact (fair x 2 (.inl rfl)).hol
    · exact (fair x 3 (.inr rfl)).hol
  diff x _ y hy := high_pi_iff.mpr fun i => by
    have p (j) (h) := (fair x j h).high_sub hy (mem_disc.mp hy)
    simp only [mul_zero, sub_zero] at p
    fin_cases i
    · exact (mem_disc.mp hy).apply 0
    · exact (mem_disc.mp hy).apply 1
    · exact p 2 (.inl rfl)
    · exact p 3 (.inr rfl)

end Clamp

end

/-!
## Scale checks for private disks
-/

section
section
variable [Zoom]

lemma positive {r : ℝ} (hr : 0 < r) : 0 < K.real r :=
  (map_zero K.real).symm.trans_lt (K.real_strictMono hr)

lemma small_real {x : K} {r : ℝ} (hx : High 0 x) (hr : 0 < r) : x < K.real r :=
  small hx (ExactPrice.real hr.ne').low (positive hr)

private lemma ev_small {x : K} {X : Hy ℝ} (hx : High 0 x) (h : Reads x X) {r} (hr : 0 < r) :
    Ev (X ≤ r) :=
  (h.ev_lt (Reads.real _) (small_real hx hr)).mono fun t => t.le

theorem base_valid : Magnitude.base.Valid 1 :=
  ⟨zero_le_one, fun t => by rw [one_mul]; exact ExactPrice.mon _,
    mon_pos, mon_zero, mon_add, mon_strictAnti⟩

end

variable [Request] [Design] [Block]

/-- Belt parameters of the real world, for a raw margin test. -/
def baseR (l : Lane) : Hy BeltR := fun [i : UIdx] => BeltR.world i l

theorem base_link (l : Lane) : (Belt.base l).Link (baseR l) :=
  ⟨fun t => (Reads.mon t).congr (.of_forall (stepR_eq t)), .of_forall rfl⟩

/-- Width for the saved (filtered) gauge. -/
def reserve : ℝ := s 476.6

section
variable [Zoom]

def resolution (b : Belt) := b.mag.pow reserve
def resolutionR (b : BeltR) := b.pow reserve

def allowance (b : Belt) := 2 * b.mag.pow (s 560)
def allowanceR (b : BeltR) := 2 * b.pow (s 560)

def epsR (b : BeltR) := b.pow (hVal/10000)

variable [Loop]

/-- The absolute window size: room for periods. -/
def radius (b : Belt) := 1000 / b.len
def radiusR (b : BeltR) := 1000 / b.len

/-- The beam radius parameter, in lane units. -/
def span (b : Belt) := b.mag.ε / K.real (Loop.L b.lane)
def spanR (b : BeltR) := b.pow εVal / Loop.L b.lane

variable {b : Belt} {B : Hy BeltR}

omit [Request] [Design] [Block] in
theorem reads_L (k : b.Link B) : Reads (K.real (Loop.L b.lane)) (Loop.L B.lane) :=
  (Reads.real _).congr (k.lane.mono fun h => congrArg _ h.symm)

theorem reads_len (k : b.Link B) : Reads b.len B.len :=
  (k.pow _).mul (reads_L k)

theorem reads_radius (k : b.Link B) (n : b.len ≠ 0) : Reads (radius b) (radiusR B) :=
  (Reads.ofNat 1000).div (reads_len k) n

theorem reads_span [Ridge] [Loop.Layout] (k : b.Link B) : Reads (span b) (spanR B) :=
  (k.pow _).div (reads_L k) (ExactPrice.real (Loop.Layout.L_pos _).ne').ne_zero

end

lemma scale_order :
    εVal < hVal/10000 ∧ hVal/10000 ≤ (s 476.7 : ℝ) ∧ DVal ≤ (s 476.7 : ℝ) :=
  ⟨by unfold εVal hVal; eprice [], by unfold hVal; eprice [], by unfold DVal εVal hVal; eprice []⟩

lemma exponent_pos : 0 < hVal/10000 := εVal_pos.trans scale_order.1

lemma cost_price {dw w} (h : 0 ≤ dw) (k : 0 ≤ w) :
    dw * (s 476.7 : ℝ) ≤ cost dw w ∧ w ≤ cost dw w :=
  ⟨le_add_of_nonneg_right k, le_add_of_nonneg_left (mul_nonneg h (by positivity))⟩

section

variable [Zoom] {b : Belt} {dw : ℝ} (v : b.mag.Valid dw)
include v

theorem eps_low {w} (hw : 0 ≤ w) : Low (cost dw w) (eps b) :=
  (v.exactPrice _).low.mono ((mul_le_mul_of_nonneg_left scale_order.2.1 v.weight).trans
    (cost_price v.weight hw).1)

theorem resolution_low {w} (hw : 0 ≤ w) : Low (cost dw w) (resolution b) :=
  (v.exactPrice _).low.mono ((mul_le_mul_of_nonneg_left
    (show reserve ≤ (s 476.7 : ℝ) by unfold reserve; eprice []) v.weight).trans
      (cost_price v.weight hw).1)

theorem allowance_price :
    Price (dw * s 560) (allowance b) := by
  simpa only [zero_add, allowance] using (Price.ofNat 2).mul (v.exactPrice (s 560)).price

theorem budget_price : Price 0 (allowance b) :=
  (allowance_price v).mono (mul_nonneg v.weight (by positivity))

end

/-! ### Raw checks -/

def GeometryCut [Ridge] [Loop] (c : ℝ) : Prop :=
  0 < c ∧ ∀ [Zoom] (b : Belt) (dw), b.mag.Valid dw → b.mag.ε ≤ K.real c →
    b.Regular (dw * DVal)

section
variable [Ridge] [Loop]

@[no_expose] def edge : ℝ := Classical.epsilon GeometryCut
theorem edge_good [Belt.Geometry] : GeometryCut edge :=
  Classical.epsilon_spec Belt.Geometry.small

variable [Forecast] [Net]

structure Margin (b : BeltR) : Prop where
  geo : b.pow εVal ≤ edge
  match_span : epsR b ≤ spanR b
  max_span : spanR b ≤ 0.001
  cut : epsR b ≤ cutoffValue
  abs : epsR b ≤ 1e-30
  gap : epsR b ≤ Net.gap * 1e-8

section
variable [Zoom]

structure Prepared (b : Belt) (dw : ℝ) : Prop where
  mag : b.mag.Valid dw
  reg : b.Regular (dw * DVal)
  match_span : eps b ≤ span b
  max_span : span b ≤ 0.001
  tiny : Tiny (eps b)

theorem margin_read [Loop.Layout] [Belt.Geometry] {b : Belt} {B : Hy BeltR} {dw}
    (h : Ev (Margin B)) (k : b.Link B) (v : b.mag.Valid dw) :
    Prepared b dw :=
  let s := reads_span k
  let e : Reads (eps b) (epsR B) := k.pow _
  ⟨v, edge_good.2 b dw v ((k.pow _).le (.real _) (h.mono (·.geo))),
    e.le s (h.mono (·.match_span)),
    s.le (readsDecimal ..) (h.mono (·.max_span)),
    e.le (.real _) (h.mono (·.cut)),
    e.le (readsDecimal ..) (h.mono (·.abs)),
    e.le ((Reads.real _).mul (readsDecimal ..)) (h.mono (·.gap))⟩

end

theorem margin_base [Loop.Layout] [Belt.Geometry] [Keel] (l : Lane) :
    Ev (Margin (baseR l)) := by
  have k := base_link l
  have e : Reads (eps (.base l)) (epsR (baseR l)) := k.pow _
  have cheap {p} (hp : p < hVal/10000) : High p (eps (.base l)) := (Price.mon _).high hp
  have s := reads_span k
  have u : ExactPrice εVal (span (.base l)) := by
    have t := (ExactPrice.mon εVal).div (ExactPrice.real (Loop.Layout.L_pos l).ne')
    rw [sub_zero] at t
    exact t
  have enough := small (cheap scale_order.1) u.low
    (div_pos (mon_pos _) (positive (Loop.Layout.L_pos l)))
  have tiny {r} (hr : 0 < r) := ev_small (cheap exponent_pos) e hr
  filter_upwards
    [ev_small ((show Price _ ((Belt.base l).mag.pow εVal) from Price.mon _).high εVal_pos)
      (k.pow _) edge_good.1,
     e.ev_lt s enough,
     ev_small (u.price.high εVal_pos) s (show 0 < 0.001 by karith),
     tiny cutoff_good.1, tiny (show 0 < 1e-30 by karith),
     tiny (mul_pos Net.pos (show 0 < 1e-8 by karith))] with i a b c d e f
  exact ⟨a, b.le, c, d, e, f⟩

theorem prepared_base [Loop.Layout] [Belt.Geometry] [Keel] (l : Lane) :
    Prepared (.base l) 1 :=
  margin_read (margin_base _) (base_link _) base_valid

end

/-! ### Ticket calculations -/

section
variable [Forecast]

def chartR (p : Print) := BeltR.world p.world p.hall.lane

/-- Scalar field used to taper at the wall. -/
def taperR (p : Print) (x : Space ℝ) := p.hall.level x / p.al.dial.Hdiam

section
variable [Zoom]

def taper (h : Hall K) (y : Slip) (x : Space K) := h.level x / y.dial.Hdiam

/-- Print data to generate one pen on the indicated belt. -/
structure Dated (b : Belt) (h : Hall K) (y : Slip) (dw : ℝ) (p : Hy Print) : Prop where
  link : b.Link (chartR p)
  odd : Ev (p.al.odd = y.odd)
  taper : Models (Reef.taper h y) (taperR p)
  year : y.toAlmanac.Link p.al
  good : y.leaflet.Good y.year
  mz : Reads h.mz p.hall.mz
  mz_int : IntK h.mz
  mz_ne : h.mz ≠ 0
  mz_price : Price (-(dw * s 476.7)) h.mz

end

section
open Stage.Scenario
attribute [local instance] Scenario.calendar

variable [Script] [Zoom] [Desk] [Desk.Compact] [Scenario]

theorem weight : Calendar.dw = magWt := by
  unfold magWt
  split
  · exact Calendar.dw_late ‹_›
  · exact Calendar.dw_early ‹_›

theorem valid : mag.Valid Calendar.dw := weight.symm ▸ mag_valid

variable [Aperture] [Vista]

/-- There is room in the stress budget for two times the drift. -/
theorem room (hd : lane ≠ .main) : 0 ≤ hall.err ∧ hall.err < allowance belt := by
  have eqn : hall.err = mag.pow (s 560) := by
    rw [Hall.err, show hall.lane = lane from rfl, ite_eq_right hd]
    exact (Calendar.scale_read.pow _).eq (mag_reads _) (.of_forall (Real.rpow_natCast _ _).symm)
  rw [eqn]
  exact ⟨(valid.pos _).le, lt_mul_of_one_lt_left (valid.pos _) one_lt_two⟩

variable [Early] [Bell] [AlmanacTables]

omit [Early] in
private theorem model_taper {y i} (e : Edition i y venue) :
    Models (taper y.hall y.slip) (taperR (diskPrint y.print)) := by
  have rd : D.Dial.Renders y.slip.dial y.print.year.dial := e.reads_dial
  have hpos : 0 < y.slip.dial.Hdiam :=
    mul_pos (half_pos (Nat.cast_pos.mpr (c_pos (by decide)))) (mon_pos _)
  intro x hx X hX
  have a := e.link.ann
  exact (a.a.mul ((a.pitch hx hX).sub a.pdag)).div
    (((Reads.natCast _).div (.ofNat 2) (show (2:K) ≠ 0 by karith)).mul rd.W) hpos.ne'

variable [FrontTheory]

theorem dated (hd : lane ≠ .main) (y : Ticket) (hy : y = nowTicket ∨ y = nextTicket) :
    Dated belt hall y.slip Calendar.dw (diskPrint y.print) := by
  obtain ⟨h, i, e⟩ : y.hall = hall ∧ ∃ i, Edition i y venue := by
    rcases hy with rfl|rfl
    · exact ⟨rfl, _, FrontTheory.now⟩
    · exact ⟨rfl, _, FrontTheory.next⟩
  have l := e.link
  have tap := model_taper e
  rw [h] at l tap
  have c := FrontTheory.conditions.coins
  refine ⟨⟨?_, l.lane⟩, e.date.odd, tap, e.date, ?_, l.mz, c.mz_int, c.mz.pos.ne', ?_⟩
  · intro t
    exact (mag_reads t).congr (e.world.mono fun eqn =>
      congrArg (fun i => (@Block.scale _ _ _ i)^t) eqn.symm)
  · rw [e.slip]; exact ⟨rfl, mon_pos _, ExactPrice.mon _⟩
  · apply c.mz.price.mono
    rw [show hall.lane = lane from rfl, ite_eq_right hd, mul_assoc]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (by eprice []) Calendar.dw_nonneg)

end

end

/-! ### The part of a venue we need -/

section
variable [Zoom]

structure Backdrop (dw : ℝ) (g : Metric K) (G : Hy (Metric ℝ)) : Prop where
  width : UniformZ (dw * s 474) g
  price (x) : Price 0 (g x)
  draws (x) : DrawsAt g G x
  time {t} : IntK (t / (2 * K.pi)) → ∀ x, g (AxK.shiftT t x) = g x

variable {dw w : ℝ} {g : Metric K} {G : Hy (Metric ℝ)}

theorem backdrop {m C l mz} (hd : l ≠ Lane.main) (v : Bridge.View m dw C l mz g G) :
    Backdrop dw g G where
  width := by cases l; exact (hd rfl).elim; exact v.firm.width
  draws _ := v.firm.models.drawsAt v.firm.tame .univ
  time := v.firm.time
  price x := price_matrix_iff.mpr fun i j =>
    (Price.ofNat 1000000).of_abs_le ((v.firm.wholes x |>.size i j).trans (by norm_num))

variable {h : Hall K} {f : K → Metric K}

/-- Tautness gives the ambient price of the new metric. -/
theorem Backdrop.taut_price (e : Backdrop dw g G)
    (ht : Taut w h g f) (he : Price 0 h.err) (v x) :
    Price 0 (f v x) := by
  have p : Price 0 (f v x - g x) := price_matrix_iff.mpr fun i j => by
    have k := ht.drift 0 (by decide) (v, x) ![] (fun j => Fin.elim0 j) (fun j => Fin.elim0 j) i j
    rw [iterZ_zero] at k
    exact he.of_abs_le (k.trans (le_abs_self _))
  simpa only [sub_add_cancel] using p.add (e.price x)

omit [Request] [Design] [Block] in
theorem project {w W} (ht : UniformZ w (Function.uncurry f)) (h : w ≤ W) :
    UniformZ W (fun y : Joint => f (y.1 2) y.2) where
  lifts := ht.lifts.comp (f := fun y : Joint => (y.1 2, y.2)) (U := Set.univ)
    ((LiftsOn.id.fst.apply 2).pair LiftsOn.id.snd) (Set.mapsTo_univ ..)
  hol x := (ht.hol (x.1 2, x.2)).comp (f := fun y : Joint => (y.1 2, y.2)) (U := disc W x)
    ((Hol.id.fst.apply 2).pair Hol.id.snd) fun _ hy =>
    ((mem_disc.mp hy).mono h).fst.apply 2 |>.pair ((mem_disc.mp hy).mono h).snd

end

/-! ### Belt periodicity -/

omit [Request] [Design] [Block] in
section
variable [Zoom]

private theorem reduce (l : K) (hl : 0 < l) (le : l ≤ 1)
    (c : K) (hc : l/3 ≤ c) (t : K) :
    ∃ d, IntK (d / (2*K.pi)) ∧ ∀ x, |x-t| ≤ 20 → |x+d/c| ≤ 100/l := by
  have p : 0 < 2*K.pi := mul_pos zero_lt_two K.pi_pos
  have hpi : K.pi ≤ 4 := (K.real_strictMono.monotone Real.pi_le_four).trans_eq (map_ofNat ..)
  have r : 0 < c := by karith [hc, hl]
  obtain ⟨z, hz, near⟩ := IntK.exists_nearest (c*t / (2*K.pi))
  let d := -(2*K.pi*z)
  have e : d / (2*K.pi) = -z := by unfold d; kring [p.ne']
  refine ⟨d, e.symm ▸ hz.neg, fun x hx => ?_⟩
  have ht : c*|t+d/c| ≤ 4 := by
    nth_rw 1 [← abs_of_pos r]
    rw [← abs_mul, show c*(t+d/c) = (c*t/(2*K.pi)-z)*(2*K.pi) by
      unfold d; kring [p.ne', r.ne'], abs_mul]
    kbnd [near, K.pi_pos, hpi]
  rw [show x+d/c = (x-t)+(t+d/c) by karith]
  refine (abs_add_le ..).trans ((le_div_iff₀ hl).mpr ?_)
  karith [mul_le_mul hx le hl.le (by karith),
    mul_le_mul_of_nonneg_right hc (abs_nonneg (t+d/c)), ht]

theorem crop [GenericTheory] (l : K) (hl : 0 < l) (le : l ≤ 1) (t z) :
    ∃ d e, IntK (d / (2*K.pi)) ∧ IntK (e / (2*K.pi)) ∧
      ∀ u, Box t z u → size (u + shift (d/(l * K.real (√3))) (e/(l/3))) < 1000/l := by
  have one : 1 ≤ K.real (√3) :=
    (map_one K.real).symm.trans_le (K.real_strictMono.monotone (by norm_num))
  obtain ⟨d, td, bd⟩ := reduce l hl le (l*K.real (√3))
    ((by karith [hl] : l/3 ≤ l).trans (le_mul_of_one_le_right hl.le one)) t
  obtain ⟨e, te, be⟩ := reduce l hl le _ le_rfl z
  refine ⟨d, e, td, te, fun u hu => lt_of_le_of_lt ?_ (show 100/l < 1000/l by
    rw [div_lt_div_iff_of_pos_right hl]; karith)⟩
  have h : mer u ≤ 100/l := hu.2.2.trans ((le_div_iff₀ hl).mpr (by karith [le]))
  refine BigZ.size_pi_le ((mer_nn u).trans h) (fun i => ?_)
  rw [size_k, Pi.add_apply]
  fin_cases i
  · exact bd _ hu.1
  · exact be _ hu.2.1
  · simpa [shift] using (xMer u).trans h
  · simpa [shift] using (yMer u).trans h

end

/-! ### Seat recipe -/

variable [Ridge] [Loop]

namespace SeatRaw

variable (b : BeltR) (a : Year.Cell)

def mer (u : Space ℝ) := (Net.axis a).mat *ᵥ bot2 u
def args (u : Space ℝ) :=
  stack2 (vec2 (b.len * √3 * u 0) (b.len / 3 * u 1)) (mer a u)
def map (u : Space ℝ) := b.send4 (args b a u)
def frame (u : Space ℝ) := b.frame4 (args b a u) * diag2 1 (Net.axis a).mat
def metric (g : Metric ℝ) (u : Space ℝ) :=
  (frame b a u)ᵀ * g (map b a u) * frame b a u
def enter (t z : ℝ) (p : V 2) :=
  stack2 (vec2 (t/(b.len * √3)) (z/(b.len/3))) ((Net.axis a).matᵀ *ᵥ p)
def mount [Forecast] [Net] (odd : Bool) : Mount ℝ :=
  ⟨Net.inner a, spanR b, Net.pitch odd a⟩

end SeatRaw

section
variable [Zoom]

variable [Forecast] [Net]

structure Sea (d : Seat) (dw : ℝ) : Prop extends Prepared d.belt dw

omit [Request] [Design] [Block] [Forecast] [Net] [Ridge] [Loop] in
lemma rot_period [AxK.Theory] {z : K} (hz : IntK (z / (2*K.pi))) : AxK.rotM z = 1 := by
  rw [← AxK.rotM_zero, ← div_mul_cancel₀ z (mul_ne_zero two_ne_zero K.pi_pos.ne')]
  unfold AxK.rotM
  rw [K.cos_int_mul_two_pi hz, K.sin_int_mul_two_pi hz, K.cos_zero, K.sin_zero]

namespace Sea

variable {d : Seat} {dw : ℝ} (sail : Sea d dw)
include sail

omit sail [Block] [Ridge] [Loop] [Forecast] [Net] in
theorem read_axis : Reads d.axis.mat (Net.axis d.cell).mat := by
  rw [Seat.axis, Net.Axis.k_mat]
  exact reads_matrix_iff.mpr fun _ _ => Reads.real _

omit sail [Block] [Ridge] [Loop] [Forecast] [Net] in
theorem read_rot : Reads d.rot (diag2 1 (Net.axis d.cell).mat) := by
  have a := reads_matrix_iff.mp (read_axis (d := d))
  apply reads_matrix_iff.mpr
  intro i j
  fin_cases i <;> fin_cases j
  · exact Reads.one
  · exact Reads.zero
  · exact Reads.zero
  · exact Reads.zero
  · exact Reads.zero
  · exact Reads.one
  · exact Reads.zero
  · exact Reads.zero
  · exact Reads.zero
  · exact Reads.zero
  · exact a 0 0
  · exact a 0 1
  · exact Reads.zero
  · exact Reads.zero
  · exact a 1 0
  · exact a 1 1

omit sail [Forecast] [Net] [Ridge] in
theorem draw_card {B : Hy BeltR} (k : d.belt.Link B) (u) :
    DrawsAt d.card (SeatRaw.args B d.cell) u := by
  have b : DrawsAt bot2 bot2 u := .pi fun i => by
    fin_cases i
    · exact DrawsAt.id.apply 2
    · exact DrawsAt.id.apply 3
  have mm := (DrawsAt.const (read_axis (d := d))).mulVec b
  apply DrawsAt.pi
  intro i
  fin_cases i
  · exact (DrawsAt.const ((reads_len k).mul (.real _))).mul (DrawsAt.id.apply 0)
  · exact (DrawsAt.const ((reads_len k).div (.ofNat 3) (show (3:K) ≠ 0 by karith))).mul (DrawsAt.id.apply 1)
  · exact mm.apply 0
  · exact mm.apply 1

omit sail [Request] [Design] [Block] [Forecast] [Net] [Ridge] [Loop] in
theorem patch [GenericTheory] {x} (h : size (bot2 x) ≤ 7) : NearZ x Belt.patch := by
  refine ⟨0, fun y hy => ?_⟩
  have w (i) (hx : |x i| ≤ 7) : |y i| ≤ 20 := by
    have j := (mem_disc.mp hy).apply i
    have n : High 0 (x i - y i) := by simpa only [Pi.sub_apply, neg_sub] using j.neg
    have a : y i - x i < 1 := small j ExactPrice.one.low one_pos
    have b := small n ExactPrice.one.low one_pos
    obtain ⟨c, d⟩ := abs_le.mp hx
    apply abs_le.mpr
    constructor <;> karith [a, b, c, d]
  exact Belt.size2 (w 2 (Belt.atom h 0)) (w 3 (Belt.atom h 1))

theorem draw [GenericTheory] {B : Hy BeltR} (k : d.belt.Link B) (u) (hu : mer u ≤ 7) :
    DrawsAt d.map (SeatRaw.map B d.cell) u ∧ DrawsAt d.frame (SeatRaw.frame B d.cell) u := by
  have p : NearZ (d.card u) Belt.patch := patch (by rw [d.card_bot]; exact (d.size_mer u).trans hu)
  have t := sail.reg.transfer k
  have c := draw_card k u
  rw [← funext d.card_send, ← funext d.card_frame]
  exact ⟨(t.send.drawsAt t.send_tame p).comp c,
    ((t.frame.drawsAt t.frame_tame p).comp c).matrix_mul (.const read_rot)⟩

theorem period [AxK.Theory] (u t z) (i : IntK (z / (2*K.pi))) :
    d.map (u + d.translate t z) = AxK.shiftT t (d.map u) ∧
    d.frame (u + d.translate t z) = d.frame u := by
  constructor
  · rw [Seat.map_translate sail.reg, ← AxK.rotM_mulVec, rot_period i, Matrix.one_mulVec]
  · rw [Seat.frame_translate sail.reg, rot_period i, one_mul]

theorem nonneg : 0 ≤ dw := sail.mag.weight

theorem width {w : ℝ} (hw : 0 ≤ w) : dw * DVal ≤ cost dw w :=
  (mul_le_mul_of_nonneg_left scale_order.2.2 sail.nonneg).trans (cost_price sail.nonneg hw).1

omit sail in
theorem read_mount [Loop.Layout] {B : Hy BeltR} (k : d.belt.Link B) (odd) :
    (d.mount odd).Renders (SeatRaw.mount B d.cell odd) :=
  ⟨.of_forall rfl, reads_span k, Reads.real _⟩

theorem ready {w : ℝ} (hw : 0 ≤ w) (odd) :
    (d.mount odd).Ready (cost dw w) (eps d.belt) := by
  refine ⟨?_, hw.trans (cost_price sail.nonneg hw).2, sail.mag.pos _, sail.match_span,
    sail.max_span, eps_low sail.mag hw⟩
  have b : Reads (d.mount odd).b (Net.pitch odd d.cell) := Reads.real _
  exact ⟨(readsDecimal ..).neg.le b (.of_forall (Net.range _ _).1),
    b.le (readsDecimal ..).neg (.of_forall (Net.range _ _).2)⟩

theorem pitch (odd) : |(d.mount odd).b| ≤ 1 := abs_le.mpr
  ⟨(le_trans (by karith) (sail.ready le_rfl odd).b.1), (sail.ready le_rfl odd).b.2.trans (by karith)⟩

end Sea
end

end

/-!
## Private disk port and recipe
-/

section
open DSL (Branch)
open Scanner

variable [Request] [Design] [Block] [Ridge] [Loop]

section
variable [Zoom]

def channel (d : Seat) (u : Space K) := d.map (Clamp.clip u)
def scan (d : Seat) (i : Branch) (x : Space K) :=
  d.enter (x 0) (ang i x) (pos d.belt i x)

def channelR (b : BeltR) (a : Year.Cell) (u : Space ℝ) :=
  SeatRaw.map b a (Clamp.raw u)
def scanR (b : BeltR) (a : Year.Cell) (i : Branch) (x : Space ℝ) :=
  SeatRaw.enter b a (x 0) (angR i x) (posR b i x)

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem root : ExactPrice 0 (K.real (√3)) :=
  ExactPrice.real (by positivity)

namespace Sea
variable [Forecast] [Net] {d : Seat} {dw : ℝ} (sail : Sea d dw)
include sail

theorem tcost : ExactPrice (dw * DVal) (d.belt.len * K.real (√3)) := by
  simpa only [add_zero] using sail.reg.len_price.mul root

theorem zcost : ExactPrice (dw * DVal) (d.belt.len / 3) := by
  have th : ExactPrice 0 (3 : K) := by
    rw [← map_ofNat K.real]; exact ExactPrice.real (by karith)
  simpa only [sub_zero] using sail.reg.len_price.div th

theorem model_channel [GenericTheory] {B : Hy BeltR} (k : d.belt.Link B) :
    Models (channel d) (channelR B d.cell) := by
  intro u hu U r
  exact (sail.draw k _ (Clamp.bound u)).1.reads (Clamp.renders hu r)

variable [AxK.Theory]

theorem model_scan {B : Hy BeltR} (k : d.belt.Link B) (i : Branch) :
    Models (scan d i) (scanR B d.cell i) := by
  intro x _ X r
  have a : Reads d.axis.matᵀ (Net.axis d.cell).matᵀ :=
    reads_matrix_iff.mpr fun _ _ => reads_matrix_iff.mp read_axis _ _
  have u := a.mulVec (read_pos sail.reg k r i)
  apply reads_pi_iff.mpr
  intro j
  fin_cases j
  · exact (r.apply 0).div ((reads_len k).mul (.real _)) sail.tcost.ne_zero
  · exact (read_ang r i).div ((reads_len k).div (.ofNat 3) (show (3:K) ≠ 0 by karith)) sail.zcost.ne_zero
  · exact u.apply 0
  · exact u.apply 1

variable [ArcTheory] [ElemTheory]

theorem scan_hol (x i) : Hol (scan d i) (disc 0 x) := by
  have hp : Hol (pos d.belt i) (disc 0 x) := by
    refine ((Hol.const d.belt.len⁻¹).smul (fair_pos sail.reg x i).hol).congr fun y _ => ?_
    exact inv_smul_smul₀ sail.reg.len_price.ne_zero _
  have u := (Hol.const d.axis.matᵀ).mulVecZ hp
  unfold scan Seat.enter Seat.translate
  simp only [div_eq_mul_inv]
  apply hol_pi_iff.mpr
  intro j
  fin_cases j
  · exact (Hol.id.apply 0).mul (.const _)
  · exact (fair_ang x i).hol.mul (.const _)
  · exact u.apply 0
  · exact u.apply 1

private theorem scale_pos (x i) :
    Price (-(dw * DVal)) (d.axis.matᵀ *ᵥ pos d.belt i x) := by
  have a : Price 0 d.axis.matᵀ := by
    rw [Seat.axis, Net.Axis.k_mat]
    exact price_matrix_iff.mpr fun _ _ => Price.real _
  simpa only [neg_zero, add_zero, zero_add, inv_smul_smul₀ sail.reg.len_price.ne_zero] using
    a.mulVec (sail.reg.len_price.inv.price.smul (fair_pos sail.reg x i).price)

private theorem scale_ang (x i) :
    Price (-(dw * DVal)) (ang i x / (d.belt.len/3)) := by
  simpa only [neg_zero, zero_sub] using (fair_ang x i).price.div sail.zcost.low

private theorem scan_diff {x} (i) (y) (hy : y ∈ disc 0 x) :
    Price (-(dw * DVal)) (scan d i y - scan d i x) := by
  have u := (sail.scale_pos y i).sub (sail.scale_pos x i)
  apply price_pi_iff.mpr
  intro j
  fin_cases j
  · change Price _ (y 0 / _ - x 0 / _)
    rw [← sub_div]
    simpa only [zero_sub, Pi.sub_apply] using
      ((mem_disc.mp hy).price.apply 0).div sail.tcost.low
  · exact (sail.scale_ang y i).sub (sail.scale_ang x i)
  · exact u.apply 0
  · exact u.apply 1

theorem scan_dif (i x) {h} (hh : Price 0 h) :
    Price (-(dw * DVal)) (difZ (scan d i) x h) := by
  have hol := sail.scan_hol x i
  have p := (hol.sub (.const (scan d i x))).price_difZ_disc
    (sail.scan_diff i) mem_disc_self hh
  rwa [(hol.at_disc mem_disc_self).difZ_sub (.const _), difZ_const,
    sub_zero, add_zero, sub_zero] at p

end Sea

omit [Request] [Design] [Block] [Ridge] [Loop] in
theorem mer_local {u} (hu : mer u ≤ 5) :
    ∀ᶠ y in nhdsZ u, mer y ^ 2 ≤ mer u ^ 2 + 1 := by
  filter_upwards [disc_mem_nhdsZ 0] with y hy
  have h (j) (hj : |u j| ≤ mer u) : High 0 (y j ^ 2 - u j ^ 2) := by
    have p := (show Price 0 (5:K) from Price.ofNat _).of_abs_le
      (hj.trans (hu.trans (le_abs_self _)))
    have r : High 0 (y j-u j) := (mem_disc.mp hy).apply j
    rw [show y j ^ 2 - u j ^ 2 = (y j-u j)*(y j-u j+u j+u j) by karith]
    simpa only [zero_add] using r.mul_price ((r.price.add p).add p)
  rw [merSq, merSq]
  karith [small ((h 2 (xMer u)).add (h 3 (yMer u))) ExactPrice.one.low one_pos]

theorem channel_eq (d : Seat) {u} (hu : mer u ≤ 6) : channel d u = d.map u := by
  rw [channel, Clamp.id hu]

theorem channel_jac (d : Seat) {u} (hu : mer u ≤ 5) :
    Bow.jac (channel d) u = Bow.jac d.map u := by
  have e : channel d =ᶠ[nhdsZ u] d.map := by
    filter_upwards [mer_local hu] with y hy
    apply channel_eq
    apply (sq_le_sq₀ (mer_nn _) (by karith)).mp
    kbnd [hu, hy, mer_nn u]
  unfold Bow.jac Bow.pd
  simp only [difZ_congr e]

namespace Sea
variable [Forecast] [Net] {d : Seat} {dw : ℝ} (sail : Sea d dw)
include sail

theorem channel_range [GenericTheory] (u) : AxK.srad (channel d u) ≤ 4 := by
  have k := sail.reg.send_near (d.time (Clamp.clip u)) (d.az (Clamp.clip u))
    ((d.size_mer _).trans ((Clamp.bound u).trans (by karith)))
  have h : AxK.srad (channel d u) - 3 ≤ 0.000001 := (abs_le.mp k.1).2
  karith [h]

theorem channel_fair [GenericTheory] [ArcTheory] [ElemTheory] (x) :
    FairZ 0 x (fun y => channel d y - channel d x) := by
  have maps : Set.MapsTo Clamp.clip (disc 0 x) (disc 0 (Clamp.clip x)) :=
    fun y hy => Clamp.rate.diff x (Set.mem_univ _) y hy
  have m := Seat.map_rate sail.reg
  have h : mer (Clamp.clip x) ≤ 20 := (Clamp.bound x).trans (by karith)
  exact ⟨le_rfl, ((m.hol _ h).comp
    (Clamp.rate.hol x (Set.mem_univ _)) maps).sub (.const _), fun y hy => by
      rw [neg_zero]; exact (m.diff _ h _ (maps hy)).price⟩

theorem channel_diff [GenericTheory] [ArcTheory] [ElemTheory] {r : ℝ} (hr : 0 ≤ r)
    {x y} (h : High r (x-y)) :
    High r (channel d x - channel d y) := by
  simpa only [sub_self, sub_zero, mul_zero] using (sail.channel_fair y).high_sub (h.mono hr) h

variable [AxK.Theory]

theorem channel_deck {z} (hz : z ∈ deck d.belt.len) (u) :
    channel d (u + shift 0 z) = channel d u := by
  have e : d.translate 0 (d.belt.len / 3 * z) = shift 0 z := by
    rw [Seat.translate, zero_div, mul_div_cancel_left₀ _ sail.zcost.ne_zero]
  rw [channel, Clamp.add, ← e, (sail.period _ _ _ hz).1, AxK.shiftT_zero]; rfl

theorem channel_shift (u t z) :
    channel d (u + shift (t / (K.real (√3) * d.belt.len)) (3*z/d.belt.len)) =
      (Rotate.Iso.az t z).pos (channel d u) := by
  have e : d.translate t z = shift (t / (K.real (√3) * d.belt.len)) (3*z/d.belt.len) := by
    rw [Seat.translate, mul_comm d.belt.len, show z/(d.belt.len/3) = 3*z/d.belt.len by kring]
  rw [Rotate.Iso.pos_az_eq, channel, Clamp.add, ← e, Seat.map_translate sail.reg, AxK.rot_shiftT]
  rfl

theorem total [GenericTheory] {u} (hu : mer u ≤ 3) : ∑ i, share i (channel d u) = 1 := by
  rw [channel_eq _ (hu.trans (by karith))]
  exact cover sail.reg _ _ ((d.size_mer _).trans (hu.trans (by karith)))

theorem recover [GenericTheory] {u i} (hu : mer u ≤ 3) (ha : 0 < share i (channel d u)) :
    ∃ z ∈ deck d.belt.len, scan d i (channel d u) = u + shift 0 z := by
  obtain ⟨e, f, k, hk, g⟩ := Scanner.recover sail.reg ((d.size_mer _).trans (hu.trans (by karith)))
    (channel_eq _ (hu.trans (by karith))) ha.ne'
  refine ⟨k * (2*K.pi) / (d.belt.len / 3), ?_, ?_⟩
  · change IntK (_ * (_ / _) / _)
    rw [mul_div_cancel₀ _ sail.zcost.ne_zero, mul_div_cancel_right₀ _
      (mul_ne_zero two_ne_zero K.pi_pos.ne')]
    exact hk
  · have l := Seat.enter_id sail.reg (u + d.translate 0 (k * (2*K.pi)))
    rw [Seat.time_add_translate sail.reg, add_zero, Seat.az_add_translate sail.reg,
      Seat.mer_translate, Seat.translate, zero_div] at l
    rw [scan, e, f, g]; exact l

theorem port_scan {i x} (hx : mer (scan d i x) ≤ 3) (ha : 0 < share i x) :
    channel d (scan d i x) = x := by
  rw [channel_eq _ (hx.trans (by karith)), scan, Seat.map_enter sail.reg]
  exact Scanner.send sail.reg ha.ne'

end Sea

variable [Forecast] [Net]

def settings (d : Seat) (odd awake : Bool) (tau : K) (m f : Fin 3 → K) : Setup K :=
  ⟨d.mount odd, d.belt.len, awake, channel d, scan d, share, tau, m, f⟩

theorem Sea.pier [GenericTheory] [AxK.Theory] [ArcTheory] [ElemTheory]
    {d : Seat} {dw : ℝ} (sail : Sea d dw) {B : Hy BeltR} (k : d.belt.Link B)
    {w} (hw : 0 ≤ w) (odd awake tau m f) :
    Pier (cost dw w) d (settings d odd awake tau m f) := by
  have hw' : 0 ≤ cost dw w := hw.trans (cost_price sail.nonneg hw).2
  have discs (x : Space K) : disc (cost dw w) x ⊆ disc 0 x :=
    fun _ hy => (mem_disc.mp hy).mono hw'
  have J {u} (hu : mer u ≤ 5) :
      (settings d odd awake tau m f).J u = d.frame u := by
    change d.belt.len⁻¹ • Bow.jac (channel d) u = _
    rw [channel_jac d hu]
    rw [Seat.jac_map sail.reg (hu.trans (by karith)),
      inv_smul_smul₀ sail.reg.len_price.ne_zero]
  refine {
    port := ?_
    width := ?_
    len := rfl
    len_pos := sail.reg.len_pos
    len_le := sail.reg.len_le.trans (by karith)
    len_low := sail.reg.len_price.low.mono (sail.width hw)
    map := fun hu => channel_eq _ (hu.trans (by karith))
    J := J
    J_price := ?_
    J_low := fun hu => (J hu).symm ▸ (Seat.frame_det sail.reg (hu.trans (by karith))).low
    range := sail.channel_range
    share := fun hx i => (far d.belt i hx).1
    far := ?_
    port_shift := sail.channel_shift
    shift' := fun hr h => sail.channel_diff hr h
  }
  · refine ⟨?_, ?_, fun i x _ hh => (sail.scan_dif i x hh).mono (neg_le_neg (sail.width hw)),
      ?_, range, sail.total, sail.channel_deck, sail.recover, sail.port_scan⟩
    · intro z z' h h'
      change IntK (_ * (z-z') / _)
      rw [mul_sub, sub_div]
      exact IntK.sub h h'
    · exact fun i => ⟨⟨_, sail.model_scan k i⟩, fun x => (sail.scan_hol x i).mono (discs _)⟩
    · intro i
      have r : Models (share i) (shareR i) := fun _ _ _ h => read_share h i
      exact ⟨⟨_, r⟩, fun x => (fair_share x i).hol.mono (discs _)⟩
  · refine ⟨⟨_, sail.model_channel k⟩, fun x => ?_⟩
    exact (((sail.channel_fair x).hol.add (.const (channel d x))).congr
      (g := channel d) (fun _ _ => sub_add_cancel ..)).mono (discs _)
  · intro u hu
    rw [J hu, ← neg_zero]
    exact (Seat.frame_rate sail.reg).val u (hu.trans (by karith)) u mem_disc_self
  · intro x y hx hy eqn i
    obtain ⟨_, a, b⟩ := far d.belt i hx
    obtain ⟨_, u, v⟩ := far d.belt i hy
    change scan d i x = scan d i y
    rw [scan, scan, a, b, u, v, eqn]
end

variable [Forecast] [Net]

def launch (p : Print) (a : Year.Cell) : Raft ℝ :=
  let b := chartR p
  let m := SeatRaw.mount b a p.al.odd
  { kit := ⟨m, b.len, false, channelR b a, scanR b a, shareR,
      p.al.leaflet.tau a, Mesh.diag p a, Mesh.fine p a m.b⟩
    zone := fun u => taperR p (channelR b a u) }

@[instance_reducible] def foundry : Foundry where
  raw := launch
  raft p a := Raft.shadow (launch p a)

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.T.Disk.Reef.foundry
attribute [local instance] foundry

section
variable [Zoom]

structure Ready (β : ℝ) (d : Seat) (h : Hall K) (y : Slip)
    (r : Raft K) (R : Hy (Raft ℝ)) : Prop where
  render : r.Renders R
  receipt (e) : Receipt β d h y (r.setup e)
  zone (e u) : r.zone u = taper h y ((r.setup e).port u)

omit [Request] [Design] [Block] [Ridge] [Loop] [Forecast] [Net] in
private theorem mount_congr {m : Mount K} {M M' : Hy (Mount ℝ)} (h : m.Renders M)
    (e : Ev (M = M')) : m.Renders M' :=
  ⟨(h.inner.and e).mono (fun ⟨a, b⟩ => b ▸ a),
    h.ℓ.congr (e.mono fun b => congrArg _ b),
    h.b.congr (e.mono fun b => congrArg _ b)⟩

theorem Sea.launch_ready [GenericTheory] [AxK.Theory] [ArcTheory] [ElemTheory] [Loop.Layout]
    {d : Seat} {dw : ℝ} (sail : Sea d dw)
    {h : Hall K} {y} {p : Hy Print} (date : Dated d.belt h y dw p) {w} (hw : 0 ≤ w) :
    Ready (cost dw w) d h y (Foundry.raft p d.cell) (Foundry.raw p d.cell) := by
  have m : (d.mount y.odd).Renders (SeatRaw.mount (chartR p) d.cell p.al.odd) :=
    mount_congr (Sea.read_mount date.link _) (date.odd.mono fun o => congrArg _ o.symm)
  have bp := cost_price sail.nonneg hw
  obtain ⟨rt, k, f, rk, rf, hit⟩ := Mesh.supply (hw.trans bp.2) date.good date.year
    date.mz (date.mz_price.mono (neg_le_neg bp.1)) date.mz_ne date.mz_int m.b d.cell
  let t := y.leaflet.tau d.cell
  let r : Raft K := ⟨settings d y.odd false t k f, fun u => taper h y (channel d u)⟩
  have a := sail.model_channel date.link
  have sh (i) : Models (share i) (shareR i) := fun _ _ _ h => read_share h i
  have rend : r.Renders (launch p d.cell) :=
    ⟨⟨m, reads_len date.link, .of_forall rfl, a, sail.model_scan date.link,
      sh, rt, rk, rf⟩, fun _ x _ h => date.taper (Set.mem_univ _) (a x h)⟩
  rw [show Foundry.raft p d.cell = r from Raft.shadow_eq rend]
  exact ⟨rend, fun e => ⟨sail.pier date.link hw _ (!e) t k f,
    hit _ rfl rfl rfl rfl, rfl, sail.ready hw _, sail.tiny⟩, fun _ _ => rfl⟩

end

end

/-!
## Private disk warm-up: installation and withdrawal of certificates
-/

section
variable [Request] [Design] [Forecast] [Block] [Ridge] [Loop] [Net]

/-- The cache payable in one world, at one heading and parity. -/
def plotR (b : BeltR) (a : Year.Cell) (g : Metric ℝ) : Plot ℝ where
  x := SeatRaw.map b a
  frame := SeatRaw.frame b a
  base := SeatRaw.metric b a g

def cached (b : BeltR) (g : Metric ℝ) (a : Year.Cell) (odd : Bool) :=
  Cache (plotR b a g) (SeatRaw.mount b a odd) (epsR b)
    (radiusR b) (allowanceR b) (resolutionR b)

section
variable [Vista]

/-- Our raw environment test: on each private lane, store
the certified geometry of the venue, in all headings. -/
def bank : EnvTest :=
  fun p => p.lane ≠ .main →
    let b := BeltR.world p.world p.lane
    Margin b ∧ ∀ a odd, cached b p.venue a odd

-- Generated obligation names.

set_option linter.dupNamespace false in
stage_ok bank

theorem bankMain [Script] [Play] [MainEnv] : bank.Main :=
  ⟨.of_forall (fun _ _ hd => (hd rfl).elim)⟩

end

section
variable [Zoom]

def plot (d : Seat) (g : Metric K) : Plot K :=
  ⟨d.map, d.frame, d.metric g⟩

namespace Sea

variable {d : Seat} {dw : ℝ} (sail : Sea d dw)
include sail

theorem stage [GenericTheory] (g) {u} (hu : mer u ≤ 20) : (plot d g).Stage u where
  x := ⟨le_rfl, ((Seat.map_rate sail.reg).hol _ hu).sub (.const _), fun y hy => by
    rw [neg_zero]; exact ((Seat.map_rate sail.reg).diff _ hu y hy).price⟩
  frame := ⟨le_rfl, (Seat.frame_rate sail.reg).hol _ hu, (Seat.frame_rate sail.reg).val _ hu⟩

variable {g : Metric K} {G : Hy (Metric ℝ)} (bg : Backdrop dw g G)
include bg

theorem parallel [GenericTheory] [Loop.Layout] {B : Hy BeltR} (k : d.belt.Link B) (odd) :
    Matches (plot d g) (plotR B d.cell G) (d.mount odd) (SeatRaw.mount B d.cell odd)
      (eps d.belt) (radius d.belt) (allowance d.belt)
      (epsR B) (radiusR B) (allowanceR B) := by
  refine ⟨?_, read_mount k odd, k.pow _, sail.mag.pos _,
    reads_radius k sail.reg.len_pos.ne', (Reads.ofNat 2).mul (k.pow _)⟩
  intro u hu
  obtain ⟨x, j⟩ := sail.draw k u (hu.trans (by karith))
  exact ⟨x, j, (j.transpose.matrix_mul ((bg.draws _).comp x)).matrix_mul j⟩

theorem covered [GenericTheory] [AxK.Theory] :
    Covered (plot d g) (radius d.belt) := by
  intro t z
  obtain ⟨a, b, ta, zb, inside⟩ :=
    crop _ sail.reg.len_pos (sail.reg.len_le.trans (by karith)) t z
  have go (u) := sail.period u a b zb
  refine ⟨d.translate a b, rfl, rfl, inside, ?_, fun u => (go u).2, _, fun u =>
    ((go u).1.trans (AxK.shiftT_eq_add_smul ..))⟩
  intro u
  change d.metric g _ = d.metric g _
  rw [Seat.metric, (go u).1, (go u).2, bg.time ta]
  rfl

variable [Loop.Layout] [GenericTheory] [AxK.Theory] [TransferTheory] [FilterTheory]

theorem pass {B : Hy BeltR} (k : d.belt.Link B) {odd : Bool}
    (h : Ev (cached B G d.cell odd)) {w} (hw : 0 ≤ w) :
    Approval (plot d g) (d.mount odd) (eps d.belt) (allowance d.belt) (cost dw w) :=
  approve (k.pow reserve) (sail.mag.pos _) (resolution_low sail.mag hw)
    (sail.parallel bg k odd) (sail.ready hw _) (sail.covered bg) h

theorem power [ArcTheory] [ElemTheory] {B : Hy BeltR} (k : d.belt.Link B)
    {h : Hall K} (err : 0 ≤ h.err ∧ h.err < allowance d.belt)
    {y : Slip} (c : Ev (cached B G d.cell y.odd)) {w} (hw : 0 ≤ w)
    {r : Raft K} {R : Hy (Raft ℝ)} (done : Ready (cost dw w) d h y r R) :
    Powered dw w d h y g r R := by
  refine ⟨done.render, done.receipt, done.zone, sail.reg, ?_⟩
  intro e m f eqn ht
  have ep := (budget_price sail.mag).of_le err.1 err.2.le
  have receipt := done.receipt e
  have ew : (fun q : Joint => (m q.1).g q.2) = fun q => f (q.1 2) q.2 := by
    funext q; rw [eqn]
  refine receipt.toPier.warm ?_ ?_ ?_ ?_
  · rw [receipt.mount]
    refine (sail.pass bg k c hw).bounds (fun v u hu => ?_)
    refine strain_of_drift (budget_price sail.mag) err.1 err.2 ht.drift
      ((ht.width.hol _).at_disc mem_disc_self) ((bg.width.hol _).at_disc mem_disc_self)
      (sail.stage g (hu.trans (by karith))) (.of_forall fun _ => rfl) ?_
    filter_upwards [mer_local (hu.trans (by karith))] with t ht v
    rw [receipt.toPier.metric _ (by
      apply (sq_le_sq₀ (mer_nn _) (by karith)).mp
      kbnd [hu, ht, mer_nn u]), eqn]
    rfl
  · rw [ew]
    exact project ht.width (cost_price sail.nonneg hw).2
  · intro v x; rw [eqn]; exact ht.symm ..
  · intro v x; rw [eqn]; exact bg.taut_price ht ep _ _

end Sea
end

/-! ### Withdrawal -/

section

variable [Aperture] [Vista] [Bell] [Early] [AlmanacTables] [Script]
attribute [local instance] foundry Scenario.calendar
open Stage.Scenario

theorem withdraw [Loop.Layout] [Belt.Geometry] [AxK.Theory] [ArcTheory] [ElemTheory]
    [GenericTheory] [TransferTheory] [FilterTheory]
    [Bridge.Outlook] [Bridge.Survey] [FrontTheory] [bank.Read] : Reef where
  get y a _ hd hy hw := by
    let d : Seat := ⟨belt, a⟩
    have k := mag_link lane
    have h := point_good.mono fun q => bank.Read.get point q hd
    have pr := margin_read (h.mono (·.1)) k valid
    have sail : Sea d Calendar.dw := ⟨pr⟩
    exact sail.power (backdrop hd Bridge.Survey.view) k (room hd) (h.mono (·.2 _ _)) hw
      (sail.launch_ready (dated hd y hy) hw)
end

/-! ### Installation -/

section
variable [Vista]

def working : ℝ := s 476.5

omit [Forecast] [Vista] [Ridge] [Loop] [Net] in
section

lemma depth : 0 < hVal := by unfold hVal; eprice []

private lemma bundle {A : Type} [AddCommGroup A] [Module K A] [Prices A] [Arcs A] [Cart A]
    {f : Space K → A} {x c tight p}
    (a : Price (0.62*hVal) (f x - c))
    (b : ∀ i, Price (0.62*hVal) (Bow.pd i f x))
    (d : ∀ i j, Price p (Bow.pd i (Bow.pd j f) x))
    (hp : ddFee tight hVal < p) :
    Strong tight hVal (jot f x c) :=
  ⟨(a.pair (price_pi_iff.mpr b)).high (by karith [depth]),
   (price_pi_iff.mpr (fun i => price_pi_iff.mpr (d i))).high hp⟩

private lemma prepay {m : Mount K} {g : Metric K}
    (k : Kino m g) (h : ∀ x, mer x ≤ 3.52 → FairZ working x g) (r : 0 < m.ℓ) :
    ∃ f, UniformZ working f ∧ (∀ x, |f x| ≤ 1) ∧
      ∀ i u, mer u ≤ 3.52 → Label (· ≤ ·) m u i →
        Witness working hVal m i u g f := by
  obtain ⟨f, w, p, calm⟩ : ∃ f, UniformZ (s 476) f ∧ Price (0.62*hVal) f ∧
      (m.inner = true → ∀ u, mer u ≤ 3.6 → |u 3| ≤ 0.61*m.ℓ → Calm m g f u) := by
    by_cases t : m.inner = true
    · obtain ⟨f, w, p, a⟩ := k.inner t
      exact ⟨f, w, p, fun _ => a⟩
    · exact ⟨fun _ => 0, ⟨.const _, fun _ => .const _⟩, fun _ => Price.zero,
        fun e => (t e).elim⟩
  have w0 : 0 ≤ working := by unfold working; positivity
  have room : (s 476 : ℝ) ≤ working := by unfold working; eprice []
  have big : 0 < 0.62*hVal := by karith [depth]
  have width : UniformZ working f :=
    ⟨w.lifts, fun x => (w.hol x).mono fun _ hy => (mem_disc.mp hy).mono room⟩
  refine ⟨f, width, fun x => ?_, fun i u hu l => ?_⟩
  · simpa using (((p.apply x).high big).abs_lt ExactPrice.one.low).le
  have fee : ddFee false hVal < -0.36*hVal := by change -0.4 * hVal < _; karith [depth]
  have highFee : ddFee true hVal < 0.62*hVal := by change 0.55 * hVal < _; karith [depth]
  have hv := hu.trans (show (3.52:K) ≤ 3.6 by karith)
  have ci (e : i = .inner) : Calm m g f u := by
    subst i; exact calm l.1 _ hv (l.2.2.trans (by karith [r]))
  refine ⟨h u hu, ?_, fun _ => ?_, fun e => ?_, fun e => ?_⟩
  · have a := bundle (k.metric hv) (k.deriv hv) (k.second hv) fee
    cases i with
    | outer =>
      have far : 1.25*m.ℓ ≤ |u 3| := le_trans (by karith [r]) l.2
      exact bundle (k.metric hv) (k.deriv hv) (k.outer hv far) highFee
    | _ => exact a
  · exact ⟨w0, width.hol u, fun y _ => (p.apply y).mono (by karith [w0, big])⟩
  · exact bundle (by rw [sub_zero]; exact (ci e).shift) (ci e).deriv (ci e).second fee
  · exact bundle (by rw [sub_zero]; exact (ci e).error)
      (ci e).error_deriv (ci e).error_second highFee

end

variable [ArcTheory] [Bridge.Outlook] [GenericTheory]

theorem sea_metric {d : Seat} (hd : d.belt.lane ≠ .main)
    (sail : Sea d 1) {u} (hu : mer u ≤ 3.52) :
    FairZ working u (d.metric (Bridge.venue d.belt.lane)) := by
  let g := Bridge.venue d.belt.lane
  have bg := backdrop hd (Bridge.Outlook.view _)
  have w : 0 ≤ (1:ℝ) * s 474 := by positivity
  have ub := hu.trans (show (3.52:K) ≤ 20 by karith)
  have st := sail.stage g ub
  have mid : FairZ (1 * s 474) u (fun y => g (d.map y)) := by
    have m : disc _ u ⊆ disc 0 u := fun _ hy => (mem_disc.mp hy).mono w
    have mm : Set.MapsTo d.map (disc (1 * s 474) u) (disc (1 * s 474) (d.map u)) := by
      intro y hy
      have t := st.x.high_sub (m hy) (mem_disc.mp hy)
      simp only [sub_self, sub_zero, mul_zero] at t
      exact t
    exact ⟨w, (bg.width.hol _).comp (((Seat.map_rate sail.reg).hol _ ub).mono m) mm,
      fun y _ => (bg.price _).mono (neg_nonpos.mpr w)⟩
  exact ((st.frame.transpose.matMul mid).matMul st.frame).mono (by unfold working; eprice [])

variable [ElemTheory] [TransferTheory] [FilterTheory] [Belt.Geometry] [Loop.Layout] [Keel]

theorem bankDisk [Script] [Play] [DiskEnv] [KinoTheory] : bank.Disk := by
  have ha : 8*working + 0.55*hVal < 1 * s 560 := by unfold working hVal; eprice []
  have r : max working 0 < reserve := by
    unfold working reserve
    apply max_lt <;> eprice []
  refine ⟨fun i => ?_⟩
  let l := Lane.disk i
  have hd : l ≠ .main := nofun
  have pr := prepared_base l
  have pen (a) (odd) : Ev (cached (baseR l) (Vista.venue l) a odd) := by
    let d : Seat := ⟨.base l, a⟩
    have sail : Sea d 1 := ⟨pr⟩
    obtain ⟨f, hf, hb, h⟩ := prepay (KinoTheory.here d hd rfl odd) (fun _ => sea_metric hd sail)
      ((sail.ready le_rfl odd).pos.trans_le sail.match_span)
    have bg := backdrop hd (Bridge.Outlook.view l)
    have k := base_link l
    refine save (k.pow reserve) (mon_pos _) (ExactPrice.mon _) r (sail.parallel bg k odd) hf hb ?_
    exact install depth ha (mon_pos _) (ExactPrice.mon _) (sail.pitch odd)
      (allowance_price sail.mag) (fun u hu => sail.stage _ (hu.trans (by karith))) h
  have all : Ev (∀ a odd, cached (baseR l) (Vista.venue l) a odd) :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr (pen a)
  exact ((margin_base l).and all).mono fun both _ _ _ => both

end

end

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  SmoothBranching.ADS.Ext.T.Disk.Reef.bankDisk SmoothBranching.ADS.Ext.T.Disk.Reef.bankMain
  SmoothBranching.ADS.Ext.T.Disk.Reef.withdraw

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Disk.Reef
