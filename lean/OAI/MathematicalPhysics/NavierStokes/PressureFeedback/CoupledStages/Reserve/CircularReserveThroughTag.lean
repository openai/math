module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Album
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Pulse.Circle
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tension
public import OAI.Analysis.AsymptoticField.MovingDomain.ChebyshevExchange
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Tread

/-!
# Circular reserve through a tag

Paper III §§RO.s,r. One band of near-circular stress per tier of each script.
Pass the contributions up through the strong strokes. Correct for reversal
as in §RO.s2 (see `Reversal`); the corrections go in the very bands.

This is the *static* part, before paying for signed pulse weights.
It also sets the pool of allowable expenses per band, in time for
such weights and other charges.

```
tier       0     1    2    3    4
priority 398   384  378  372  366
```

Priority q:
* value = price[q]
* pot = capital of this and deeper tiers, of this tag;
  worth between value/price[330] and value
* slope width of this tier's circular reserve: value⁶
* each slope's base rate (before the slope cutoff)
  has norm between value/price[331] and value

Charges can be added or subtracted at **one slope** per band,
up to value/price[340]. We'll have room for the correction
to reverse what came up from deeper tiers; also for subtracting the
bill of the corresponding strong slot. At the last tier, instead,
there's room to add the signed pulse weight.

Every tag has the same total pot. We set that **first**;
no appended final overshoot band is needed. Across tags,
this will make the total circular coefficient (before spatial cutoff)
`Tension.fund`.
-/

open OAI.Analysis.AsymptoticField SeparatedParameters
open OAI.MathematicalPhysics.NavierStokes.HarmonicTransfer
open scoped Hyperfinite MovingDomain
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section
namespace PressureFeedback.CoupledStages.Reserve

open PressureFeedback PolarPhase Analysis.AsymptoticField MovingDomain Matrix Set
open scoped FastCol Matrix.Norms.Elementwise FastMatrix

open Journey Pulse Material Geo

private theorem tally {M : Type} [AddCommGroup M] (p f : Tier → M) (g : Step → M)
    (last : p 4 = f 4)
    (step : ∀ i : Step, p i.castSucc = f i.castSucc + (p i.succ + g i)) :
    p 0 = ∑ n, f n + ∑ i, g i := by
  apply add_right_cancel (b := ∑ i : Step, p i.succ)
  rw [← Fin.sum_univ_succ p, Fin.sum_univ_castSucc p, Fin.sum_univ_castSucc f]
  simp only [step, Finset.sum_add_distrib, show Fin.last 4 = (4 : Tier) from rfl, last]
  abel

variable [Scale] [p : Params]

/-! ## Wavelengths, priorities and slopes -/

/-- Weak slot assigned to the tier. Slot 2 left blank. -/
def weak (n : Tier) : ES := if n = 0 then 1 else E.weak n

/-- Slot wavelength in units of the nominal base wavelength. -/
def wage (i : ES) := Tension.freq * E.ell i

theorem wage_pos (i) : 0 < wage i := mul_pos (cpowN_pos _) (E.ell_pos i)

def priority : Tier → ℚ := ![398, 384, 378, 372, 366]
abbrev value (n) := pr (priority n)

abbrev latchCost (i : Step) := pr (E.row (E.strong i)).rel

abbrev reserveFee (n) := value n ^ 10

/-- Amount we can charge per tier. -/
abbrev allowance (n) := value n / pr 340

def radius (n) := cceil (grid.m * (unitAt (priority n)) ^ 6)

def slopes (n) := irange (-radius n) (radius n)

theorem radius_int (n) : radius n ∈ cInt := cceil_mem _

theorem radius_pos (n) : 0 < radius n :=
  (mul_pos E.meshInv_pos (pow_pos (cpowN_pos _) _)).trans_le (le_cceil _)

abbrev rim (n) := Circle.rim (radius n)

theorem rim_price (n j) : ‖rim n j‖ ≤ 1 := by
  obtain ⟨a, b⟩ := Circle.rim_bound (radius n) j
  exact (norm_mono a b).trans_eq norm_one

section
variable [Separated p]

theorem wage_eq (i) : ‖wage i‖ = pr (E.row i).rel := by
  rw [wage, norm_mul, E.norm_ell, norm_cpowN, ← Real.exp_add, E.w]
  congr 1
  ring

theorem bounds (n) : pr 366 ≤ value n ∧ value n ≤ pr 398 := by
  fin_cases n <;> constructor <;> tfast

theorem wage_room (n) : value n ^ 100 ≤ pr (E.row (weak n)).da := by
  fin_cases n <;> tfast

theorem latch_room (i : Step) :
    value i.succ ^ 100 ≤ latchCost i ∧ latchCost i ^ 100 ≤ value i.castSucc := by
  fin_cases i <;> constructor <;> tfast

theorem deeper (i : Step) : value i.succ ^ 100 ≤ value i.castSucc := by
  trop [latch_room i, bounds i.succ]

theorem radius_eq (n) : ‖radius n‖ = pr 329.5 * value n ^ 6 := by
  let a := grid.m * (unitAt (priority n)) ^ 6
  have ha : 0 < a := mul_pos E.meshInv_pos (pow_pos (cpowN_pos _) _)
  have he : ‖a‖ = pr 329.5 * value n ^ 6 := by
    rw [norm_mul, norm_pow, norm_cpowN, grid_good.mesh]
  exact (norm_cceil_eq ha.le (by trop [he, bounds n])).trans he

theorem span_bound (n) : ‖radius n‖ ≤ value n ^ 7 := by trop [radius_eq n, bounds n]

theorem range_ok (n) : Circle.Range grid (radius n) (value n ^ 6) (pr 329) := by
  refine ⟨by tfast, E.meshInv_pos, radius_pos n, ?_, ?_, ?_, ?_⟩
  · rw [grid_good.mesh]; tfast
  · trop [grid_good.mesh, radius_eq n, bounds n]
  · trop [bounds n]
  · change ‖E.ε‖ * _ < _
    trop [bounds n]

theorem inside (n) {j} (hj : j ∈ grid.keys) : |j| ≤ radius n / 4 :=
  (col_abs_lt (div_nonneg (radius_pos n).le (by norm_num))
    (by trop [norm_keys hj, radius_eq n, bounds n])).le

theorem slope_keys (n) : grid.keys ⊆ slopes n :=
  fun _ hj => ⟨hj.1, abs_le.mp ((inside n hj).trans
    (div_le_self (radius_pos _).le (by norm_num)))⟩

theorem plain_good {n j} (hj : j ∈ slopes n) : (plain j).Good :=
  ⟨(range_ok n).ν_unit j hj, .inl rfl⟩

theorem rim_key (n) {j} (hj : j ∈ grid.keys) : rim n j = 1 :=
  (range_ok n).rim_one (inside n hj)

private theorem slope_size (n) :
    ‖isize (-radius n) (radius n)‖ ≤ value n ^ 7 :=
  (norm_isize_centered (one_le_int (radius_int n) (radius_pos n))).trans (span_bound n)

/-- Accuracy through this tier. -/
abbrev tiny (n : Tier) := (pr (350 + n.val))⁻¹

theorem tiny_bounds (n : Tier) :
    (pr 354)⁻¹ ≤ tiny n ∧ tiny n ≤ (pr 350)⁻¹ := by
  fin_cases n <;> constructor <;> tfast

theorem tiny_next (i : Step) : pr 340 * tiny i.succ ≤ tiny i.castSucc := by
  fin_cases i <;> tfast

end

/-! ## Rate schedule -/

variable [Plan]

/-- Total number of tags. -/
def count := (book false).size + (book true).size

/-- Sum of the capital allocations from here onwards. -/
def pot (n) :=
  if n = 0 then Tension.fund / count else unitAt (priority n)

def capital : Tier → 𝓡 :=
  Fin.lastCases (pot 4) (fun i => pot i.castSucc - pot i.succ)

theorem pot_root : pot 0 = Tension.fund / count := rfl

theorem capital_cast (i : Step) : capital i.castSucc = pot i.castSucc - pot i.succ := by
  rw [capital, Fin.lastCases_castSucc]

theorem capital_last : capital 4 = pot 4 := rfl

def baseRate (n j) := capital n * Circle.rate grid j

/-- Including the rim cutoff. -/
def payment (n j) := rim n j ^ 2 * baseRate n j

section
variable [Farm] [Planned]

theorem count_pos : 0 < count := add_pos (Planned.valid _).pos (Planned.valid _).pos

theorem pot_pos (n) : 0 < pot n := by
  unfold pot
  split
  · exact div_pos (cpowN_pos _) count_pos
  · exact cpowN_pos _

variable [Separated p]

theorem count_bounds : 1 ≤ ‖count‖ ∧ ‖count‖ ≤ pr 330 := by
  constructor
  · have hi : count ∈ cInt := cInt.add_mem (Planned.valid _).integer (Planned.valid _).integer
    exact one_le_norm_int hi count_pos.ne'
  · unfold count
    trop [(Planned.valid true).size, (Planned.valid false).size]

theorem pot_bounds (n) : value n / pr 330 ≤ ‖pot n‖ ∧ ‖pot n‖ ≤ value n := by
  unfold pot
  split
  · subst n
    change pr 398 / _ ≤ _ ∧ _ ≤ pr 398
    constructor <;> trop [count_bounds]
  · constructor <;> trop [bounds n]

theorem pot_drop (i : Step) : ‖pot i.succ‖ < ‖pot i.castSucc‖ := by
  trop [pot_bounds i.succ, pot_bounds i.castSucc, deeper i, bounds i.succ]

theorem capital_pos (n) : 0 < capital n := by
  induction n using Fin.lastCases with
  | last => exact pot_pos 4
  | cast i =>
    rw [capital_cast]
    exact sub_pos.mpr (col_lt (pot_pos _).le (pot_drop i))

theorem capital_eq (n) : ‖capital n‖ = ‖pot n‖ := by
  induction n using Fin.lastCases with
  | last => rfl
  | cast i => rw [capital_cast]; trop [pot_drop i]

theorem capital_bounds (n) :
    value n / pr 330 ≤ ‖capital n‖ ∧ ‖capital n‖ ≤ value n := by
  rw [capital_eq]; exact pot_bounds n

theorem base_pos {n j} (hj : j ∈ slopes n) : 0 < baseRate n j :=
  mul_pos (capital_pos _) ((range_ok n).rate_stat _ hj).1

theorem base_bounds {n j} (hj : j ∈ slopes n) :
    value n / pr 331 ≤ ‖baseRate n j‖ ∧ ‖baseRate n j‖ ≤ value n := by
  rw [baseRate, norm_mul, ((range_ok n).rate_stat _ hj).2, grid_good.mesh]
  constructor <;> trop [bounds n, capital_bounds n]

theorem payment_price {n j} (hj : j ∈ slopes n) : ‖payment n j‖ ≤ value n := by
  unfold payment
  trop [bounds n, rim_price n j, base_bounds hj]

end

/-! ## Reserve by backward accumulation -/

/-- Circular band for this tier. -/
def plate (n : Tier) (F : History) : History :=
  fun x t => isum (-radius n) (radius n) fun b =>
    payment n b • unitProbe F (plain b) x t

def bandPay (n : Tier) (F : PairHistory) : PairHistory := fun j => plate n (F j)

namespace Tag
variable (d : Tag)

def band (n) := bandPay n (d.F n)

/-- The reserve here: pay for the band, pass what's still owed from the
next tier, correct for reversal. -/
def reserve : Tier → PairHistory :=
  Fin.reverseInduction (d.band 4)
    (fun i S => d.band i.castSucc + (d.stroke i).reverse (d.F i.castSucc) S)

/-- Charge to the band to reverse the error coming from the next tier. -/
def charge (i : Step) :=
  (d.stroke i).correction short (d.F i.castSucc short) (d.reserve i.succ short)

theorem final : d.reserve 4 = d.band 4 := by
  unfold reserve
  exact Fin.reverseInduction_last

theorem earlier (i : Step) : d.reserve i.castSucc =
    d.band i.castSucc + (d.stroke i).reverse (d.F i.castSucc) (d.reserve i.succ) := by
  unfold reserve
  rw [Fin.reverseInduction_castSucc]

end Tag

/-! ## Joint regularity -/

variable [Separated p]

theorem base_ni (n) : NearlyInternalOn (baseRate n) (slopes n) :=
  (NearlyInternalOn.const _).mul (range_ok n).rate_ni

theorem payment_ni (n) : NearlyInternalOn (payment n) (slopes n) :=
  (((range_ok n).rim_ni.mono (subset_univ _)).pow _).mul (base_ni n)

variable [Farm] [Planned] [Kit]

variable {j : Journey}

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X} {x : X → AsymptoticVector3}

theorem FrameNI.layer {F} (hf : FrameNI j D x F) (n) :
    PathsNI j (D ×ˢ slopes n) (fun q => x q.1)
      (fun q => unitProbe (F q.1) (plain q.2)) :=
  (hf.pull NearlyInternalOn.id.fst (fun _ h => h.1)).probe
    ⟨NearlyInternalOn.id.snd, .const _, fun _ h => plain_good h.2⟩

theorem FrameNI.layer_paid {F} (hf : FrameNI j D x F) (n) :
    PathsNI j (D ×ˢ slopes n) (fun q => x q.1)
      (fun q y t => payment n q.2 • unitProbe (F q.1) (plain q.2) y t) :=
  (hf.layer n).weighted (c := fun q _ => payment n q.2)
    (payment_ni n).liftRight

theorem FrameNI.plate_ni {F} (hf : FrameNI j D x F) (n) :
    PathsNI j D x (fun i => plate n (F i)) := by
  unfold plate PathsNI
  apply NearlyInternalOn.isum
  exact ((hf.layer_paid n).ni.comp
    (f := fun q : (X × 𝓡) × 𝓡 => ((q.1.1, q.2), q.1.2))
    ((NearlyInternalOn.id.fst.fst.prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst.snd)
    (fun _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩))

namespace Tags
variable (d : Tags D) (hx : Labels D x)
include hx

theorem band (hj : Trip j) (n) :
    PathsNI j D x (fun i => (d i).band n j) :=
  (d.frame hx hj n).plate_ni n

theorem charge_of_next (n : Step)
    (hn : PathsNI short D x (fun i => (d i).reserve n.succ short)) :
    NearlyInternalOn (fun i => (d i).charge n (x i)) D :=
  (d.frame hx short_trip n.castSucc).correction (d.stroke hx n) hn

theorem reserve (hj : Trip j) (n) :
    PathsNI j D x (fun i => (d i).reserve n j) := by
  induction n using Fin.reverseInduction generalizing j with
  | last =>
    simp only [show Fin.last 4 = (4 : Tier) from rfl, Tag.final]
    exact d.band hx hj _
  | cast n ih =>
    have hf := d.frame hx hj n.castSucc
    have through := hf.pass (d.stroke hx n) (ih hj)
    have back := (hf.probe (d.key n)).weighted (c := fun i => (d i).charge n)
      (d.charge_of_next hx n (ih short_trip))
    simp only [Tag.earlier]
    exact (d.band hx hj _).add (through.add back)

theorem charge (n : Step) : NearlyInternalOn (fun i => (d i).charge n (x i)) D :=
  d.charge_of_next hx n (d.reserve hx short_trip _)

end Tags
end

/-! ## Pricing the circular band -/

variable {fast : Bool}

namespace Track

variable {F : History}
variable (hf : Track j fast F) (n : Tier)
include hf

variable {l : Line} {r : ℝ} {x : AsymptoticVector3} {t : 𝓡}

theorem along_layer (hx : x ∈ Journey.W) (ht : t ∈ j.U) :
    NearlyInternalOn (fun b => unitProbe F (plain b) x t) (slopes n) :=
  ((hf.family.layer n).at_time ht).holdLeft hx

theorem plate_plane : Plane j (plate n F) := by
  intro x hx t ht
  have h := (payment_ni n).smul (hf.along_layer n hx ht)
  have map := isum_map h (L := fun M => Mᵀ *ᵥ j.axis x t)
    (NearlyInternalOn.id.transpose.mulVec (.const _)) (fun _ _ => by rw [transpose_sub, sub_mulVec])
  refine map.symm.trans ((isum_congr (g := fun _ => 0) ?_).trans (by simp))
  intro b _
  dsimp only
  rw [transpose_smul, smul_mulVec, hf.probe_plane (w := plain b) rfl _ hx _ ht, smul_zero]

theorem plate_Q (hx : x ∈ Journey.W) (ht : t ∈ j.U) :
    plate n F x t = capital n • Circle.Q grid (radius n) (E.frame x) (F x) t := by
  have hr : NearlyInternalOn (rim n) (slopes n) :=
    (range_ok n).rim_ni.mono (subset_univ _)
  refine Eq.trans ?_ (isum_smul
    (((hr.pow 2).mul (range_ok n).rate_ni).smul (hf.along_layer n hx ht)) _)
  refine isum_congr (fun b _ => ?_)
  dsimp only [payment, baseRate]
  rw [smul_smul, mul_left_comm (rim n b ^ 2)]

variable [YardLaws] [SectorTheory]

-- R⁻⁴ decay, with a new price.
theorem plate_freight : Freight j fast (plate n F) (reserveFee n) := by
  refine ⟨hf.family.plate_ni n, by trop [bounds n], ?_⟩
  intro l r k
  refine (LineExtensionBound.isum (f := fun z b => payment n b •
    unitProbe F (plain b) (l.X z) (l.T z)) (A := value n ^ 2 / r ^ 4)
    ?_ (by trop [bounds n, k.one]) ?_).mono (by trop [bounds n, k.one, slope_size n])
  · refine (hf.family.layer_paid n).ni.comp
      (f := fun q : 𝓡 × 𝓡 => ((l.X q.1, q.2), l.T q.1)) ?_
      (fun _ h => ⟨⟨k.in_space h.1, h.2⟩, k.in_time h.1⟩)
    unfold Line.X Line.T
    fun_prop
  · exact fun b hb => ((LineExtensionBound.const _ _).smul
      ((hf.probe (plain_good hb)).fare k)).mono
        (by trop [payment_price hb, bounds n, k.one])

-- On temporal lines: handoff to the finite slope quadrature.
variable (k : Ticket j fast l r) (hv : l.v = 0)
include k hv

theorem shape : Circle.Shape (E.frame l.x) (fun z => F l.x (l.T z)) r (pr 329) := by
  refine ⟨k.one, frame_valid k.space, fun z hz => hf.det _ k.space _ (k.in_time hz),
    ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hf.vector k hv Polar.Z).bound MovingDomain.zero_mem_slit).trans
      (by trop [k.one, norm_arg_Z (zero_lt_one.trans_le k.one)])
  · exact ((hf.vector k hv _).bound MovingDomain.zero_mem_slit).trans
      (by trop [k.one, (y_arg k.one).bound k.space])
  · exact (hf.vector k hv _).mono (by trop [k.one, (d_arg k.one).bound k.space])
  · refine (k.base.circle.mono (by trop [k.one])).congr (fun z hz => ?_)
    rw [hf.axis _ k.space _ (k.in_time hz), ← l.temporal hv z]
    rfl
  · intro v
    have h := hf.fixed k hv v
    exact ⟨h.fare, by rw [inv_pow]; exact h.dot_inv⟩

theorem plate_error :
    Fare (fun z => plate n F (l.X z) (l.T z) - capital n • j.circle (l.X z) (l.T z))
      (tiny n) := by
  have e := (range_ok n).error (hf.shape k hv)
    (e := value n ^ 2) (by trop [bounds n]) (by trop [bounds n])
  refine (((LineExtensionBound.const _ (capital n)).smul e).mono
    (by trop [capital_bounds n, bounds n, tiny_bounds n])).congr (fun z hz => ?_)
  simp only [l.temporal hv]
  rw [hf.plate_Q n k.space (k.in_time hz), hf.axis _ k.space _ (k.in_time hz), smul_sub]
  rfl

end Track

variable [YardLaws] [SectorTheory]

theorem Twin.band {F} (hf : Twin fast F) (n) :
    Balance fast (bandPay n F) (capital n) (reserveFee n) (tiny n) := by
  refine ⟨Matches.of_eq (hf.far.plate_freight n) (hf.near.plate_freight n) ?_,
    hf.near.plate_plane n, by trop [tiny_bounds n], fun k hv => hf.near.plate_error n k hv⟩
  intro x hx t ht
  exact isum_congr (fun b _ =>
    congrArg (payment n b • ·) (hf.probes_agree (plain b) _ hx _ ht))

/-! ## Pricing the reserve -/

namespace Tag.Here
variable {d : Tag} (hd : d.Here)
include hd

theorem band (n) :
    Balance d.fast (d.band n) (capital n) (reserveFee n) (tiny n) :=
  (hd.twin n).band n

/-- The reserve approximates the circular term for what's still owed.
The loss from reversing fits the next accuracy budget. -/
theorem balance (n) :
    Balance d.fast (d.reserve n) (pot n) (reserveFee n) (tiny n) := by
  induction n using Fin.reverseInduction with
  | last =>
    rw [show Fin.last 4 = (4 : Tier) from rfl, d.final, ← capital_last]
    exact hd.band _
  | cast i ih =>
    have f := hd.twin i.castSucc
    have rev := f.reverse (hd.strong i) ih
    rw [d.earlier, ← sub_add_cancel (pot i.castSucc) (pot i.succ), ← capital_cast]
    refine ((hd.band i.castSucc).add rev).mono (max_le le_rfl ?_) (max_le le_rfl ?_)
    · trop [deeper i, bounds i.succ]
    · trop [tiny_next i, tiny_bounds i.succ]

theorem charge (i : Step) :
    MovingDomain.LineExtensionBound ground (d.charge i) (allowance i.castSucc) := by
  have f := hd.twin i.castSucc
  refine (f.near.correction (hd.strong i) (hd.balance i.succ).near).mono ?_
  trop [deeper i, bounds i.succ]

end Tag.Here

/-! ## The reserve, itemized

Take inventory of all the bands, and of all corrections,
after passing up through the preceding strokes.
Pure bookkeeping at one label; for prices, we already
handled the aggregate.
-/

namespace Tag
section
variable (d : Tag)

/-- One band, all the way up. -/
def shelf (n) := d.pull n long (d.band n long)

/-- One charge, all the way up. -/
def feePay (i : Step) : History :=
  fun x t => d.charge i x • d.atomPay i.castSucc (d.stroke i).key long x t

end

namespace Here

variable {d : Tag} {x : AsymptoticVector3} {t : 𝓡}

variable (hd : d.Here) (hx : x ∈ Journey.W)
include hd hx

variable {A B C : History}

theorem pull_add (n) (hA : NearlyInternalOn (A x) long.U) (hB : NearlyInternalOn (B x) long.U)
    (hc : EqOn (C x) (fun t => A x t + B x t) long.U) :
    EqOn (d.pull n long C x)
      (fun t => d.pull n long A x t + d.pull n long B x t) long.U := by
  induction n using Fin.induction generalizing A B C with
  | zero => exact hc
  | succ i ih =>
    have hs := (hd.far i.castSucc).stroke (d.stroke i) hx
    have he := Planned.long_ok.start
    rw [Tag.pull_succ]
    exact ih (hs.pass_ni he hA) (hs.pass_ni he hB) (hs.pass_add he hA hB hc)

theorem pull_scale (n) {a : 𝓡} (hA : NearlyInternalOn (A x) long.U)
    (hc : EqOn (C x) (fun t => a • A x t) long.U) :
    EqOn (d.pull n long C x)
      (fun t => a • d.pull n long A x t) long.U := by
  induction n using Fin.induction generalizing A C with
  | zero => exact hc
  | succ i ih =>
    have hs := (hd.far i.castSucc).stroke (d.stroke i) hx
    have he := Planned.long_ok.start
    rw [Tag.pull_succ]
    exact ih (hs.pass_ni he hA) (hs.pass_scale he hA hc)

theorem pull_parts (n) {l u} {f : 𝓡 → History}
    (h : Stroke.Parts long.U l u (A x) (fun b => f b x)) :
    Stroke.Parts long.U l u (d.pull n long A x) (fun b => d.pull n long (f b) x) := by
  induction n using Fin.induction generalizing A f with
  | zero => exact h
  | succ i ih =>
    rw [Tag.pull_succ]
    exact ih (h.pass ((hd.far i.castSucc).stroke _ hx) Planned.long_ok.start)

theorem shelf (n) :
    Stroke.Parts long.U (-radius n) (radius n) (d.shelf n x) fun b t =>
      payment n b • d.atomPay n (plain b) long x t := by
  let A b := unitProbe (d.F n long) (plain b)
  let f (b : 𝓡) : History := fun y t => payment n b • A b y t
  have g := hd.far n
  have h : Stroke.Parts long.U (-radius n) (radius n) (d.band n long x) (fun b => f b x) :=
    ⟨(g.family.layer_paid n).ni.comp
      (f := fun q : 𝓡 × 𝓡 => ((x, q.2), q.1))
      (((NearlyInternalOn.const x).prod NearlyInternalOn.id.snd).prod NearlyInternalOn.id.fst)
      (fun _ h => ⟨⟨hx, h.2⟩, h.1⟩), fun _ _ => rfl⟩

  have k := hd.pull_parts hx n (f := f) h
  have eq {t} (ht : t ∈ long.U) {b} (hb : b ∈ slopes n) :
      d.pull n long (f b) x t = payment n b • d.atomPay n (plain b) long x t :=
    hd.pull_scale hx n (A := A b) (C := f b)
      ((g.probe (plain_good hb)).joint.along hx) (fun _ _ => rfl) ht
  exact ⟨k.joint.congr fun _ hp => (eq hp.1 hp.2).symm,
    fun t ht => (k.eq t ht).trans (isum_congr fun _ hb => eq ht hb)⟩

variable (ht : t ∈ long.U)
include ht

theorem advance (i : Step) :
    d.pull i.castSucc long (d.reserve i.castSucc long) x t =
      d.shelf i.castSucc x t +
        (d.pull i.succ long (d.reserve i.succ long) x t + d.feePay i x t) := by
  let n := i.castSucc
  let A := d.band n long
  let B := (d.stroke i).pass long (d.F n long) (d.reserve i.succ long)
  let C := unitProbe (d.F n long) (d.stroke i).key
  let V : History := fun y u => d.charge i y • C y u
  let S : History := fun y u => B y u + V y u
  have g := hd.far n
  have a : NearlyInternalOn (A x) long.U := (hd.band n).far.joint.along hx
  have b : NearlyInternalOn (B x) long.U :=
    (g.pass (hd.strong i) (hd.balance i.succ).far).joint.along hx
  have c : NearlyInternalOn (C x) long.U := (g.probe (hd.stroke i).toGood).joint.along hx
  have v : NearlyInternalOn (V x) long.U := (NearlyInternalOn.const _).smul c
  have s : NearlyInternalOn (S x) long.U := b.add v
  rw [d.earlier, Tag.pull_succ]
  refine (hd.pull_add hx n a s (fun _ _ => rfl) ht).trans ?_
  refine congrArg (d.shelf n x t + ·) ((hd.pull_add hx n b v (C := S)
    (fun _ _ => rfl) ht).trans ?_)
  exact congrArg (d.pull n long B x t + ·)
    (hd.pull_scale hx n c (C := V) (fun _ _ => rfl) ht)

theorem inventory :
    d.reserve 0 long x t = ∑ n, d.shelf n x t + ∑ i, d.feePay i x t :=
  tally (fun n => d.pull n long (d.reserve n long) x t) _ _
    (by rw [d.final, Tag.shelf]) (hd.advance hx ht)

end Here
end Tag

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
