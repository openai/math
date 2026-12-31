module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Program
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Payout
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Weave
import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.CoupledStages.Reserve.Stake.PaverPlan

/-!
# Issuing the E slots

Paper III §§RO.s,r. At each band:

* At each slope, start with the base rate for the circular reserve.
* Last band: add the static pulse weight, possibly signed or very small;
  for a tilted pulse this is positive and we skip the base.
* Other bands: add the reversal correction, subtracting also the
  cost billed by the strong slot.

`Wish` records what we want for each trade (with a cutoff besides
the common spatial one). Positive stake — the amount requested in
the static trade, before cutoffs — lets us fund this exactly by
choosing amplitude and dial multipliers. We start with signed
but small requests. Adding to the base makes these solvent.

We give the seat choices, show joint near-internality, and check the
prices (including label jets through square roots and dial increments)
for emission by `Weave`.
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

open Journey Pulse Material Geo NonlinearStack
open Role (mark blank chop)

variable [Scale]

/-- Weak job request: veil (cutoff) and amount (sum wanted before cutoffs). -/
structure Wish where
  veil : AsymptoticVector3 → 𝓡
  amount : Trade → AsymptoticVector3 → 𝓡

namespace Wish

def ask (w : Wish) (q : Trade) (x) :=
  w.veil x ^ 2 * w.amount q x

/-- The amount for the static purchase.
We'll need this positive, and controlling the others. -/
def stake [Plan] (w : Wish) := w.amount Trade.static

def bid [Plan] (w : Wish) (q : Trade) (x) :=
  w.amount q x / w.stake x

end Wish

variable [p : Params]

/-- Secure a signed request (share `a`) by adding to the base rate. -/
def Wish.secure [Plan] (w : Wish) (n : Tier) (b a : 𝓡) : Wish where
  veil _ := rim n b
  amount q x := q.principal * baseRate n b + a * w.veil x ^ 2 * w.amount q x

namespace Tag
variable [Plan] (d : Tag)

def cost (g : Paver) (i : Step) (x) :=
  let r := chop i
  wage r.slot ^ 2 * g.mass r.slot * d.trim i x ^ 2

def special (g : Paver) : Tier → Wish :=
  Fin.lastCases ⟨d.taper, d.bill⟩
    fun i => ⟨1, fun q x => q.principal * (d.charge i x - d.cost g i x)⟩

@[simp] theorem special_cast (g) (i : Step) :
    d.special g i.castSucc =
      ⟨1, fun q x => q.principal * (d.charge i x - d.cost g i x)⟩ := by
  rw [special, Fin.lastCases_castSucc]

def wish (g : Paver) (n) (b : 𝓡) :=
  if b = d.attach n ∧ (d.spot n).c ≠ 0 then d.special g n
  else (d.special g n).secure n b (if b = d.attach n then 1 else 0)

end Tag

/-! ## Choices for emission -/

def reward (g : Paver) (n) :=
  (wage (weak n) * csqrt (g.mass (weak n)))⁻¹

/-- Horizontal dual for a key. -/
def Key.reply (w : Key) (x) := w.ν⁻¹ • (E.frame x).y

theorem Role.Fits.signal {i} {w} (h : (role i).Fits w) (x) :
    E.signal i w.j w.c x = w.k x := by
  dsimp only [E.signal, Key.k, Lattice.wave]
  congr 1
  · congr 1
    split
    · rename_i e; rw [h.marker ((slot_role _).trans e), zero_div, zero_smul]
    · rfl
  · split
    · rfl
    rename_i e
    rcases h.tilt_key with hz | hh
    · rw [hz, zero_mul, zero_smul]
    · rw [slot_role] at hh; exact (e hh).elim

/-- Weak amplitudes get the better price. -/
abbrev Role.headroom (r : Role) := if latch r.slot then roof else (pr 366)⁻¹

section
variable [Plan]

namespace Role

def bid (g : Paver) (q : Trade) (d : Tag) (b : 𝓡) : Role → AsymptoticVector3 → 𝓡
  | .band n => (d.wish g n b).bid q
  | _ => fun _ => q.principal

def item (r : Role) (d : Tag) (b : 𝓡) : History :=
  d.atomPay r.tier (r.key d b) long

end Role

def bid (g : Paver) (q : Trade) (i : ES) : Strip 𝓡 :=
  fun c => (role i).bid g q (tag c) (job c)

def script (i : ES) : Strip Pulse.Path :=
  fun c => (role i).item (tag c) (job c)

theorem Role.latch_bid (g q d b) (r : Role) (h : latch r.slot) (x) :
    r.bid g q d b x = q.principal := by
  cases r with
  | band n => exact (latch_band n h).elim
  | _ => rfl

theorem latch_bid (g q) (i) (h : latch i) (c x) : bid g q i c x = q.principal :=
  (role i).latch_bid g q _ _ (by rwa [slot_role]) x

variable [Farm]

def Role.amp (g : Paver) (d : Tag) (b : 𝓡) : Role → AsymptoticVector3 → 𝓡
  | .mark | .blank => 0
  | .chop i => (d.stroke i).a
  | .band n => fun x =>
      let w := d.wish g n b
      reward g n * gardenA x * w.veil x * csqrt (w.stake x)

def signal (g : Paver) (i : ES) : Signal where
  k c := (song i c).k
  r c := (song i c).reply
  amp c := (role i).amp g (tag c) (job c)

variable {g : Paver}

theorem reward_eq (hg : layout.Paves g) (n) :
    wage (weak n) ^ 2 * g.mass (weak n) * reward g n ^ 2 = 1 := by
  have hm := (hg.mass (weak n)).1
  rw [reward, inv_pow, mul_pow, sq_csqrt hm.le, mul_inv_cancel₀]
  exact mul_ne_zero (pow_ne_zero _ (wage_pos _).ne') hm.ne'

namespace Role
variable [Planned] {d : Tag} {b : 𝓡} {x : AsymptoticVector3}

theorem support (hd : d.Here)
    (r : Role) (hx : x ∈ Journey.W) (h : r.amp g d b x ≠ 0) :
    r.slot ≠ 0 ∧ x ∈ yard 6.01 := by
  cases r with
  | band n =>
    exact ⟨band_ne n, Planned.yard fun e => h (by simp [amp, e])⟩
  | chop i =>
    exact ⟨chop_ne i, Planned.yard fun e => h (by simp [amp, hd.amp i hx, e])⟩
  | _ => exact (h rfl).elim

end Role

end

/-! ## Directions for issuance -/

def size (v : AsymptoticVector3) := EP.plan.dx * v

theorem size_eq : size = StressInverse.cap (pr 407) (pr 412) := funext (spatial_cap 407 412)

theorem size_linear : IsLinearMap 𝓡 size :=
  size_eq.symm ▸ StressInverse.cap_linear _ _

variable [Separated p]

namespace Role
theorem headroom_max (r) : 0 ≤ headroom r ∧ headroom r ≤ roof := by
  unfold headroom; split <;> constructor <;> tfast
end Role

theorem room (n) : pr 365.5 ≤ allowance n := by trop [bounds n]

variable {v : AsymptoticVector3}

theorem inside_tips (h : ‖size v‖ < 1) : v ∈ tips := by
  rw [size_eq, StressInverse.cap_lt (by tfast) (by tfast)] at h
  exact ⟨h.1, h.2.trans (by tfast)⟩

theorem pin_size (h : ‖size v‖ < 1) : ‖v‖ < (pr 407)⁻¹ := (inside_tips h).1

theorem pin_ball (h : ‖size v‖ < 1) : v ∈ ball 406 :=
  tips_ball (inside_tips h)

variable [Farm]

def pin := MovingDomain.plate W {v | ‖size v‖ < 1}

theorem pin_tips : pin.Sub (land tips) := ⟨.rfl, fun _ _ h => inside_tips h⟩

theorem pin_ground : pin.Sub ground :=
  ⟨.rfl, fun _ _ h => (pin_size h).trans (by tfast)⟩

theorem pin_large : pin.Sub (land (ball 405)) :=
  ⟨.rfl, fun _ _ h => (pin_size h).trans (by tfast)⟩

theorem pin_ok [YardLaws] : pin.OK :=
  MovingDomain.plate_ok (MovingDomain.cap_nhds size_linear)
    fun _ hx _ hv _ => ride hx ((pin_size hv).trans (by tfast))

variable [Plan] {i : ES}

section
variable [YardLaws]

variable {B : Banner K 16} (hw : B.W = Journey.W) (hs : Surface EP.plan B)
include hw hs

theorem smooth
    {X : Type} {X₀ : ℕ → Type} [Model X X₀]
    [NormedAddCommGroup X] [NormedSpace 𝓡 X] [ModelVectorSpace X X₀] [FiniteDimensional 𝓡 X]
    {f : Strip X} {A : ℝ}
    (ha : 0 ≤ A)
    (hn : (layout.table i).Joint W f)
    (hf : ∀ c ∈ layout.seats i, MovingDomain.LineExtensionBound pin (f c) A) :
    layout.Smooth B i f A where
  ni := hw.symm ▸ hn
  reg c hc := hw.symm ▸ (hf c hc).reg pin_ok
  jet c hc x hx := by
    rw [Banner.xdirs, hs.dx]
    exact (hf c hc).cjet_cap pin_ok size_linear (hw ▸ hx)
  nn := ha

end

/-! ## Solvency and prices

We price amounts (through jets at issuance widths)
even for intermediate, signed requests. The stake controls
all amounts when solvent. We record its spot price: its center value
pays for its jets, even when it's tiny. -/
namespace Wish

structure Safe (w : Wish) (A : ℝ) : Prop where
  veil : MovingDomain.LineExtensionBound pin w.veil 1
  amount : ∀ {q : Trade}, q.Good → MovingDomain.LineExtensionBound pin (w.amount q) A

structure Solvent (w : Wish) : Prop where
  pos {x} : x ∈ Journey.W → 0 < w.stake x
  lower {x} : x ∈ Journey.W → (pr 365.5)⁻¹ ≤ ‖w.stake x‖
  spot_jet {x} : x ∈ Journey.W → JetBound {v | ‖size v‖ < 1} w.stake x ‖w.stake x‖
  relative {x} : x ∈ Journey.W → ∀ q, q.Good → ‖w.amount q x‖ ≤ pr 311.15 * ‖w.stake x‖

structure Funded (w : Wish) (n : Tier) : Prop extends Safe w (value n), Solvent w

variable {w : Wish} {n : Tier} {a b : 𝓡}

theorem funded (h : w.Safe (allowance n)) (s : w.Solvent) : w.Funded n :=
  ⟨{ h with amount := fun hq => (h.amount hq).mono (by trop [bounds n]) }, s⟩

variable [Planned] [YardLaws]

/-- Add to the base. The original request is then a
perturbation of the stake with no effect on its norm. -/
theorem Safe.secure (h : w.Safe (allowance n)) (hb : b ∈ slopes n) (ha : ‖a‖ ≤ 1) :
    (w.secure n b a).Funded n := by
  have hm : MovingDomain.LineExtensionBound pin (fun x => a * w.veil x ^ 2) 1 :=
    ((LineExtensionBound.const _ _).mul (h.veil.pow 2)).mono (by simpa)
  have all {q} (hq : q.Good) : MovingDomain.LineExtensionBound pin
    ((w.secure n b a).amount q) ‖baseRate n b‖ :=
    ((LineExtensionBound.const _ _).mono (by trop [hq.price])).add_same
      ((hm.mul (h.amount hq)).mono (by trop [base_bounds hb, bounds n]))
  have stake (x) :
      (w.secure n b a).stake x = baseRate n b + a * w.veil x ^ 2 * w.stake x :=
    congrArg (· + _) (one_mul _)
  have small {x} (hx : x ∈ Journey.W) : ‖a * w.veil x ^ 2 * w.stake x‖ < ‖baseRate n b‖ :=
    ((hm.mul (h.amount Trade.static_good)).bound hx).trans_lt (by trop [base_bounds hb, bounds n])
  have big {x} (hx : x ∈ Journey.W) : ‖(w.secure n b a).stake x‖ = ‖baseRate n b‖ := by
    rw [stake]
    trop [small hx]
  exact {
    veil := (LineExtensionBound.const _ _).mono (rim_price n b)
    amount hq := (all hq).mono (base_bounds hb).2
    pos hx := by
      rw [stake]
      exact neg_lt_iff_pos_add.mp (col_lt (base_pos hb).le ((norm_neg _).trans_lt (small hx)))
    lower hx := by trop [big hx, base_bounds hb, bounds n]
    spot_jet hx := by rw [big hx]; exact (all Trade.static_good).cjet pin_ok hx
    relative hx _ hq := ((all hq).bound hx).trans (by trop [big hx])
  }

end Wish

variable {n : Tier} {b : 𝓡} {g : Paver} {q : Trade} {x : AsymptoticVector3}

namespace Wish.Funded

variable [Planned] {w : Wish} (h : w.Funded n)
include h

theorem stake : MovingDomain.LineExtensionBound pin w.stake (value n) := h.amount Trade.static_good

variable [YardLaws]

theorem root : MovingDomain.LineExtensionBound pin (fun x => csqrt (w.stake x)) (value n) := by
  refine MovingDomain.lineExtensionBound_plate_of_cjet pin_ok
    (MovingDomain.cap_dilates size_linear) (Real.exp_pos _).le ?_ ?_
  · exact (h.stake.reg pin_ok).csqrt fun _ hx => h.pos hx
  intro x hx
  have hp := h.pos hx
  refine ((h.spot_jet hx).csqrt hp le_rfl).mono ?_
  rw [norm_csqrt hp.le]
  trop [bounds n, h.stake.bound hx]

theorem inverse : MovingDomain.LineExtensionBound pin (fun x => (w.stake x)⁻¹) (pr 365.5) := by
  refine MovingDomain.lineExtensionBound_plate_of_cjet pin_ok
    (MovingDomain.cap_dilates size_linear) (Real.exp_pos _).le ?_ ?_
  · exact (h.stake.reg pin_ok).inv fun _ hx => (h.pos hx).ne'
  intro x hx
  simpa using (h.spot_jet hx).inv_bounded (by tfast) (h.lower hx)

theorem ratio (hq : q.Good) : MovingDomain.LineExtensionBound pin (w.bid q) (pr 311.15) := by
  unfold Wish.bid
  simp only [div_eq_mul_inv]
  have a := (h.amount hq).mul h.inverse
  refine a.filed.improve_plate pin_ok (MovingDomain.cap_dilates size_linear) (Real.exp_pos _).le ?_
  intro x hx
  trop [h.relative hx q hq]

end Wish.Funded

/-! ## Tiers funded -/

section
variable [Planned] {d : Tag}

namespace Tag.Here
variable (hd : d.Here)
include hd

theorem cost (hg : layout.Paves g) (i : Step) :
    MovingDomain.LineExtensionBound pin (d.cost g i) (allowance i.castSucc) := by
  refine ((LineExtensionBound.const _ _).mul
    (((hd.trim i).restrict pin_large).pow 2)).mono ?_
  have hm := (hg.mass (chop i).slot).2.1
  have hw : ‖wage (chop i).slot‖ = latchCost i := wage_eq _
  have ha : pr (if d.fast then 328.1 else 325.1) ≤ pr 328.1 := by split <;> tfast
  trop [ha, hm, hw, latch_room i, bounds i.castSucc]

variable [YardLaws]

/-- Only tilted keys ask us to pay without adding to a base.
Even for those possibly tiny stakes we recover the spot price by
shrinking from the widths in `Planned.paid`. -/
theorem solvent_special (g : Paver) (hc : (d.spot n).c ≠ 0) :
    (d.special g n).Solvent := by
  obtain rfl := (d.spot_tilt n).resolve_left hc
  have h := Planned.positive _ _ hd hc
  refine ⟨fun hx => (h _ hx).1, fun hx => (h _ hx).2, ?_,
    fun hx q hq => (hq.pulse d.fast).relative _ hd hc _ hx⟩
  intro x hx
  have big (v) (hv : ‖size v‖ < 1) : unitAt 400 • v ∈ ball 406 := by
    change ‖_‖ < _
    trop [pin_size hv]
  have t := (((Planned.paid d.fast).loan _ hd).cjet (land_ball (by tfast)) hx).toOffset.shrink
    (cpowN_pos _).ne' (fun _ h => pin_ball h) big
  exact (t.mono (le_trans (by tfast) (h _ hx).2)).cjet le_rfl

variable [SectorTheory] [Kit]

theorem safe_special (hg : layout.Paves g) (n) :
    (d.special g n).Safe (allowance n) := by
  induction n using Fin.lastCases with
  | last => exact {
      veil := (Planned.taper_price d.fast).restrict pin_large
      amount hq := (((hq.pulse d.fast).paid.loan _ hd).restrict pin_tips).mono (room _)
    }
  | cast i =>
    rw [special_cast]
    exact {
      veil := (LineExtensionBound.const _ _).mono norm_one.le
      amount hq := ((LineExtensionBound.const _ _).mul
        (((hd.charge i).restrict pin_ground).sub_same (hd.cost hg i))).mono
          (by trop [hq.price, bounds i.castSucc])
    }

theorem funded (hg : layout.Paves g) (hb : b ∈ slopes n) : (d.wish g n b).Funded n := by
  rw [Tag.wish]
  have h := hd.safe_special hg n
  split
  · rename_i hc; exact Wish.funded h (hd.solvent_special _ hc.2)
  · exact h.secure hb (by split <;> simp)

end Tag.Here
end

/-! ## NI through a family of seats -/

section

variable {X : Type} {X₀ : ℕ → Type} [Model X X₀] {D : Set X}

structure Fleet (D : Set X) (r : Role) where
  tags : Tags D
  x : X → AsymptoticVector3
  b : X → 𝓡
  labels : Labels D x
  jobs : NearlyInternalOn b D
  room : MapsTo b D r.room

structure Wishes (D : Set X) (x : X → AsymptoticVector3) (w : X → Wish) : Prop where
  veil : NearlyInternalOn (fun i => (w i).veil (x i)) D
  amount : ∀ {q : Trade}, q.Good → NearlyInternalOn (fun i => (w i).amount q (x i)) D

omit [Separated p] in
theorem Wishes.branch {x f g} {c : X → Prop} [DecidablePred c] (hc : NearlyInternalOn c D)
    (hf : Wishes D x f) (hg : Wishes D x g) :
    Wishes D x (fun i => if c i then f i else g i) where
  veil := switch (fun i (w : Wish) => w.veil (x i)) hc hf.veil hg.veil
  amount hq := switch (fun i (w : Wish) => w.amount _ (x i)) hc (hf.amount hq) (hg.amount hq)

variable [Planned] [Kit]

theorem Tags.special (d : Tags D) {x} (hx : Labels D x) (g n) :
    Wishes D x (fun i => (d i).special g n) := by
  induction n using Fin.lastCases with
  | last => exact ⟨d.taper hx, d.bill hx⟩
  | cast n =>
    simp only [Tag.special_cast]
    refine ⟨.const _, fun _ => (NearlyInternalOn.const _).mul ((d.charge hx n).sub ?_)⟩
    exact (NearlyInternalOn.const (wage (chop n).slot ^ 2 * g.mass (chop n).slot)).mul
      ((d.trim hx n).pow 2)

namespace Fleet

theorem wish (h : Fleet D (.band n)) (g) :
    Wishes D h.x (fun i => (h.tags i).wish g n (h.b i)) := by
  have a := h.tags.attached h.jobs h.room
  have w := h.tags.special h.labels g n
  refine Wishes.branch (a.and (h.tags.untilted n).not) w ?_
  have m := (a.ni_ite .mv (.const (1 : 𝓡)) (.const 0)).mul (w.veil.pow 2)
  exact ⟨(range_ok n).rim_ni.comp h.jobs (fun _ _ => trivial),
    fun hq => ((NearlyInternalOn.const _).mul ((base_ni n).comp h.jobs h.room)).add
      (m.mul (w.amount hq))⟩

variable {r : Role} (h : Fleet D r)

omit [Kit] in
theorem key : KeyNI D (fun i => r.key (h.tags i) (h.b i)) :=
  h.tags.role_key r h.jobs h.room

theorem wave : NearlyInternalOn (fun i => (r.key (h.tags i) (h.b i)).k (h.x i)) D :=
  h.key.phase h.labels

theorem reply : NearlyInternalOn (fun i => (r.key (h.tags i) (h.b i)).reply (h.x i)) D :=
  (h.key.ν.inv (fun _ hi => (h.key.good _ hi).ν_ne)).smul
    ((Kit.axes.R_price.reg.ni.comp h.labels.ni (fun _ hi => Planned.zone (h.labels.mem hi))).neg)

theorem amp (g : Paver) : NearlyInternalOn (fun i => r.amp g (h.tags i) (h.b i) (h.x i)) D := by
  cases r with
  | chop n => exact (h.tags.stroke h.labels n).amp
  | band n =>
    have a := (NearlyInternalOn.const (reward g n)).mul
      (Planned.garden.ni.comp h.labels.ni h.labels.mem)
    exact (a.mul (h.wish g).veil).mul ((h.wish g).amount Trade.static_good).csqrt
  | _ => exact .const 0

theorem item {t} (ht : t ∈ long.U) :
    NearlyInternalOn (fun i => r.item (h.tags i) (h.b i) (h.x i) t) D :=
  (h.tags.atom_pay h.labels long_trip _ h.key).at_time ht

variable [SectorTheory] [YardLaws]

theorem bid (hg : layout.Paves g) (hq : q.Good) :
    NearlyInternalOn (fun i => r.bid g q (h.tags i) (h.b i) (h.x i)) D := by
  cases r with
  | band n =>
    exact ((h.wish g).amount hq).div ((h.wish g).amount Trade.static_good) fun i hi =>
      (((h.tags.here i hi).funded hg (h.room hi)).pos (h.labels.mem hi)).ne'
  | _ => exact .const _

end Fleet

end

variable [Planned]

/-- In particular, the parameter space for issuance. -/
def fleet_patch (i k) : Fleet (layout.patch i k ×ˢ Journey.W) (role i) where
  tags := ⟨k, fun p => p.1.1, NearlyInternalOn.id.fst.fst, fun p hp => tag_here (c := (k, p.1)) hp.1⟩
  x := Prod.snd
  b p := p.1.2
  labels := ⟨NearlyInternalOn.id.snd, fun _ h => h.2⟩
  jobs := NearlyInternalOn.id.fst.snd
  room _ h := h.1.2

/-! ## Wage norms and rates -/

theorem reward_price (hg : layout.Paves g) (n) :
    ‖reward g n‖ ≤ (value n ^ 50)⁻¹ := by
  let i := weak n
  obtain ⟨hp, _, hm⟩ := hg.mass i
  have hw : ‖layout.width i‖ ≤ value n ^ 7 := width_role (.band n)
  have hpos : 0 < layout.width i :=
    zero_lt_one.trans_le (Stake.wide layout_valid)
  have earn : value n ^ 100 ≤ ‖wage i‖ := by
    rw [wage_eq]
    refine (wage_room n).trans (show pr (E.row i).da ≤ _ from ?_)
    trop [E.rungs i]
  rw [reward, norm_inv, norm_mul, norm_csqrt hp.le]
  trop [bounds n, hm, hw, earn, norm_pos_iff.mpr hpos.ne']

variable [Kit]

namespace Key.Good
variable {w : Key} (h : w.Good)
include h

theorem dual (hx : x ∈ Journey.W) :
    w.k x ⬝ᵥ w.reply x = 1 ∧ w.reply x 2 = 0 := by
  rw [reply, dotProduct_smul, w.eval_y hx]
  simp [h.ν_ne, y_hor]

variable [YardLaws]

theorem wave_cost : MovingDomain.LineExtensionBound pin w.k (pr 291 * w.fee 1) := by
  simpa [cov, scale_one] using (h.wave le_rfl).restrict pin_large

theorem reply_cost : MovingDomain.LineExtensionBound pin w.reply (pr 291) :=
  ((LineExtensionBound.const _ _).smul
    (y_lineExtensionBound.restrict pin_large)).mono (by trop [h.ν])

end Key.Good

variable [YardLaws] [SectorTheory] {d : Tag}

namespace Role

theorem band_amp (hd : d.Here) (hg : layout.Paves g) (hb : b ∈ slopes n) :
    MovingDomain.LineExtensionBound pin ((Role.band n).amp g d b) (value n ^ 40)⁻¹ := by
  rw [Role.amp]
  have h := hd.funded hg hb
  refine ((((LineExtensionBound.const _ _).mul (Planned.garden.restrict pin_large)).mul
    h.veil).mul h.root).mono ?_
  trop [reward_price hg n, bounds n]

theorem bid_cost (hd : d.Here) (hg : layout.Paves g) (hq : q.Good)
    (r : Role) (hb : b ∈ r.room) :
    MovingDomain.LineExtensionBound pin (r.bid g q d b) (pr 311.15) := by
  have a := (LineExtensionBound.const pin q.principal).mono
    (hq.price.trans (show 1 ≤ pr 311.15 by tfast))
  cases r with
  | band n => exact (hd.funded hg hb).ratio hq
  | _ => exact a

theorem static_bid (hd : d.Here) (hg : layout.Paves g) (hx : x ∈ Journey.W)
    (r : Role) (hb : b ∈ r.room) :
    r.bid g Trade.static d b x = 1 := by
  cases r with
  | band n => exact div_self ((hd.funded hg hb).pos hx).ne'
  | _ => rfl

theorem amp_cost (hd : d.Here) (hg : layout.Paves g)
    (r : Role) (hb : b ∈ r.room) :
    MovingDomain.LineExtensionBound pin (r.amp g d b) (headroom r / (r.key d b).fee 1) := by
  have hf := (r.key d b).fee_one (r := 1) le_rfl
  have hp : 0 ≤ headroom r / (r.key d b).fee 1 := by trop [hf, headroom_max r]
  cases r with
  | band n =>
    rw [headroom, ite_eq_right (latch_band n)]
    refine (band_amp hd hg hb).mono ?_
    have a : ((band n).key d b).fee 1 ≤ value n ^ 7 := ((band n).fits hd hb).fee
    trop [a, hf, bounds n]
  | chop i =>
    rw [headroom, ite_eq_left (latch_chop i), key, (hd.stroke i).fee_eq le_rfl, div_one]
    exact (hd.strong i).amp.restrict pin_large
  | _ => exact (LineExtensionBound.zero _).mono hp

end Role

/-! ## Issue -/

variable {c : Seat}

theorem amp_cost (hg : layout.Paves g) (hc : c ∈ layout.seats i) :
    MovingDomain.LineExtensionBound pin ((signal g i).amp c) ((role i).headroom / (song i c).fee 1) :=
  (role i).amp_cost (tag_here hc) hg (seat_job hc)

theorem static_bid (hg : layout.Paves g) (hx : x ∈ Journey.W) (hc : c ∈ layout.seats i) :
    bid g Trade.static i c x = 1 :=
  (role i).static_bid (tag_here hc) hg hx (seat_job hc)

variable {B : Banner K 16} (hw : B.W = Journey.W) (hs : Surface EP.plan B)
include hw hs

theorem sends (hg : layout.Paves g) (i) :
    layout.Sends B i (signal g i) where
  k := smooth hw hs (Real.exp_pos _).le (fun k => (fleet_patch i k).wave)
    fun c hc => by
      have h := fits_song hc
      refine h.toGood.wave_cost.mono ?_
      have a := (role i).fee
      rw [slot_role] at a
      trop [h.fee, (song i c).fee_one (r := 1) le_rfl, a, E.rungs i]
  r := smooth hw hs (Real.exp_pos _).le (fun k => (fleet_patch i k).reply)
    fun _ hc => (fits_song hc).toGood.reply_cost.mono (by trop [E.rungs i])
  amp := smooth hw hs (Real.exp_pos _).le (fun k => (fleet_patch i k).amp g)
    fun c hc => (amp_cost hg hc).mono
      (by trop [(role i).headroom_max, (song i c).fee_one (r := 1) le_rfl])
  pitch _ hc x hx := ((Kit.ep hs).signalE i _ _ x hx).trans ((fits_song hc).signal x)
  dual _ hc _ hx := (fits_song hc).toGood.dual (hw ▸ hx)
  cheap c hc x hx := by
    have hx' : x ∈ Journey.W := hw ▸ hx
    have a := (amp_cost hg hc).bound hx'
    have k := (fits_song hc).toGood.wave_cost.bound hx'
    change ‖(song i c).k x‖ * _ ≤ _
    trop [k, a, (role i).headroom_max, (song i c).fee_one (r := 1) le_rfl]
  support _ hc _ hx h := by
    obtain ⟨a, b⟩ := (role i).support (tag_here hc) (hw ▸ hx) h
    rw [slot_role] at a
    exact ⟨a, b⟩

theorem bids (hg : layout.Paves g) (hq : q.Good) (i : ES) (y : 𝓡) :
    layout.Smooth B i (fun c x => y * bid g q i c x) (‖y‖ * pr 311.15) :=
  smooth hw hs (by positivity)
    (fun k => (NearlyInternalOn.const _).mul ((fleet_patch i k).bid hg hq))
    fun _ hc => (LineExtensionBound.const ..).mul
      ((role i).bid_cost (tag_here hc) hg hq (seat_job hc))

end PressureFeedback.CoupledStages.Reserve

end

end OAI.MathematicalPhysics.NavierStokes
