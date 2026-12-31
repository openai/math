module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysWardSeal
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pay.SysWardPenrose
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.AmberFountain
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseTransferFilterAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pod.Shared
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRawGhostFilm
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ZMove
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMore
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.T.Glide.RateTools
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseIntegrationDisc
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Panorama

/-!
# Preparing the delivery

First half of delivery in low junction recovery (see `Seal`).
* I: studio data, wages and exact comparisons.
* II: the axial Ward gain calculation.

`Meter` completes the recovery input, including verification
of needed physical transmission accuracies.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pay

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped XPay

/-!
## I. The data to deliver

Take the raw warm solve and prepare both it and the
reference 'through' terms for physical transmission.
In particular:

* `Voyage`: the two sets of data and their link to a
  take in the silent studio.
  `throne` is the pair of reference tables from the two
  sides; `T.g` the edited tables; `coal` the difference.
  `parcel` later inserts that difference back in Cartesian
  space. `scene` is the corresponding family of studio
  calls with spectator; `spill`, `rotor` play the
  restoration corrections (density, current) in the data.
* Positive-degree wages on the metric data. We use in
  particular the raw support rule excluding dry
  venue-only edits.
* Wages in the studio, also allowing a high additional
  cost per transaction stamp; the evaluated metric can
  go into the dry-call tests. These results apply with and
  without edits, using all rotations through the call.
* `bank`, `seam`: sum up insertions. Reality by the flip;
  placement to cost everywhere in the region ahead and to
  the future edit scale at the front.
* Exact postings: `lead`, `patched`, `doze`, `cargo`;
  agreement of sent references on the closed halves,
  `splice` agreement for edited data; final (pure-side)
  agreement for data and variation; load agreement
  `sent_spill`, `sent_rotor`.

Part of the proof of `WardLow`, ADS `jbelt`.
-/

section

open ZoomCalc D

open scoped ZoomCalc.ZMove
open Pod Ghost Recovery
open scoped Matrix ComplexConjugate ZoomCalc.Tablet FastAdd Classical

set_option synthInstance.maxSize 1000

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book}

section
variable (s b)
abbrev W := basicWage s b
end

section
variable (R : Drive s b) (c : Chamber) (T : Tree (Stamp c) b)

/-- Reference table. -/
abbrev throne : Data c b := R.through

def coal : Data c b := T.g - throne R c

abbrev draw := R.draw c (coal R c T)
abbrev spill := R.spill c (coal R c T)
abbrev rotor := R.rotor c (coal R c T)
abbrev defect : Sides (Stamp c) b MF := fun e d =>
  R.den (T.g e) d - R.den (throne R c e) d + spill R c T e d

/-- The data obtained from a warm solve. -/
structure Voyage (z : ℝ) (j : Metric) : Prop where
  run : R.Running c z j
  decks : Decks c s R.G z j
  wages : (W s b).Pays R.row
  cut : (R.stove c).Cut s.lastBand T.g
  plate (e d) : Pod.Plate s R.row s.lastBand e d (throne R c e d)
  ready : Amber.Ready R c (range s) s.lastBand (coal R c T)
  paid : Amber.Pay s c (W s b) (hotFee s / 8) (coal R c T)
  mirror : (Warm.mir c).HoldsTo (cap c) (coal R c T) (coal R c T)
  glow : R.Glow c (coal R c T) (spill R c T)
  theta (l e d) : T.theta l e d = R.bare T.g l e d + rotor R c T l e d
  tables {l} : Rot s b l → Tables s (cap c) (T.theta l)

end

variable {R : Drive s b} {c : Chamber} {T : Tree (Stamp c) b} {z : ℝ} {j : Metric}

theorem voyage [LoaderTheory] [RoomTheory] [ArcTheory] [CargoTheory] [PodTheory]
    (hr : R.Running c z j) (p : Report s R.row) : Voyage R c (R.tree c) z j := by
  have h := hr.warm.warrant
  have tier : s.Tier 0 (range s) s.lastBand :=
    ⟨Nat.zero_le _, by xpay [], by xpay [], by xpay s.weight_pos [], le_rfl⟩
  exact {
    run := hr
    decks := .build hr.grant hr.loader
    wages := p.basic
    cut := h.solution
    plate := hr.valid.through
    ready := Amber.ready hr.warm tier h.bundle
    paid := h.coal_paid p.basic
    mirror := fun e d _ => h.real hr.real e d
    glow := h.glow
    theta := R.theta_eq c
    tables := (h.story hr.pin).current
  }

/-! ### Wage lower bounds -/

variable {d : Degree (Stamp c)} {m : Ink b.Wave}

abbrev heat (c : Chamber) := Studio.hot c.z

abbrev tip (c : Chamber) (d : Degree (Stamp c)) : ℝ :=
  (c.silent.count c.silent.txn d : ℝ) * c.p

abbrev postage (c : Chamber) (d : Degree (Stamp c)) : ℝ :=
  0.97 * heat c * d.size + 0.995 * tip c d

abbrev post (s : Stage) (c : Chamber) (d : Degree (Stamp c)) (m : Ink b.Wave) : ℝ :=
  postage c d + s.volume * m.card

abbrev moist (c : Chamber) : ℝ := c.z.f * c.z.menu.v 233.99

abbrev medal (s : Stage) := s.fy (0.87 * s.cost)
abbrev net (s : Stage) (c : Chamber) (d : Degree (Stamp c)) (m : Ink b.Wave) :=
  (W s b).net s c d m

lemma tip_nonneg (d : Degree (Stamp c)) : 0 ≤ tip c d :=
  mul_nonneg (by positivity) (by simp only [Chamber.p, Year.p, Fin.val_zero, pow_zero]; xpay c.z.pos [])

lemma postage_min (nd : d ≠ 0) : 0.97 * heat c + 0.995 * tip c d ≤ postage c d :=
  add_le_add_left (le_mul_of_one_le_right (by xpay c.z.pos [])
    (by exact_mod_cast (MI.size_pos.mpr nd))) _

section
variable (k : c.Currency s.toParams)
include k

-- Additional wage. Gives a prize to each nonconstant edit
-- (dry edits must have no venue token to collect the prize).

private def bonus (s : Stage) (c : Chamber) (d : Degree (Stamp c)) :=
  medal s * ((d.size : ℝ) - d.grade .venue) + moist c * d.stamps.size

private lemma postage_plus (h : Count b d m) : post s c d m + bonus s c d ≤ net s c d m := by
  unfold post postage
  rw [add_right_comm _ (0.995 * _) (_ * _), add_assoc]
  refine Wage.net_ge _ _ _ _ _ (fun d => 0.995 * tip c d + bonus s c d) ?_ ?_ ?_ ?_ _ _ h
  · intro
    simp only [tip, bonus, Studio.count_add, Degree.grade_add, Degree.stamps_add, Pi.add_apply,
      MI.size_add, Nat.cast_add]
    intro
    ring
  · intro t ht
    simp only [tip, bonus, Degree.grade_ofToken, Degree.stamps_ofToken, Degree.ofToken,
      Studio.count_basis_inl, Wage.bill, W]
    cases t <;> try exact (ht _ rfl).elim
    all_goals simp [MI.basis, Wage.token, basicWage]
    all_goals xpay s.weight_pos [k.advance, k.future]
  · intro i
    simp only [tip, bonus, Degree.grade_ofStamp, Degree.stamps_ofStamp, Degree.ofStamp,
      Studio.count_basis_inr, stamp]
    split <;> simp [Chamber.p, Year.cheap, Year.p] <;> xpay s.weight_pos [k.advance, k.future]
  · intro a
    simp only [tip, bonus, toll, Degree.grade_ofToken, Degree.stamps_ofToken, Degree.ofToken,
      Studio.count_basis_inl, W, basicWage]
    simp [MI.basis]
    xpay s.weight_pos [k.advance, k.future]

def prize (s : Stage) (c : Chamber) (d : Degree (Stamp c)) :=
  if d.Dry then medal s else moist c

lemma prize_ge (d : Degree (Stamp c)) : medal s ≤ prize s c d := by
  unfold prize
  split
  · exact le_rfl
  · xpay s.weight_pos [k.advance, k.future]

omit k in
private lemma parts (d : Degree (Stamp c)) :
    0 ≤ medal s ∧ 0 ≤ moist c ∧ 0 ≤ (d.size : ℝ) - d.grade .venue :=
  ⟨by xpay s.weight_pos [], by xpay c.z.pos [],
    sub_nonneg.mpr (Nat.cast_le.mpr (MI.le_size d _))⟩

lemma post_le (h : Count b d m) : post s c d m ≤ net s c d m := by
  obtain ⟨a, b, t⟩ := parts (s := s) d
  exact le_trans (le_add_of_nonneg_right (add_nonneg (mul_nonneg a t)
    (mul_nonneg b (Nat.cast_nonneg _)))) (postage_plus k h)

lemma prize_le (nd : d ≠ 0) (h : Count b d m)
    (stock : d.Dry → d.grade .venue = 0) :
    post s c d m + prize s c d ≤ net s c d m := by
  apply le_trans _ (postage_plus k h)
  obtain ⟨a, b, t⟩ := parts (s := s) d
  gcongr
  unfold prize bonus
  split
  next hd =>
    rw [stock hd, Nat.cast_zero, sub_zero]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_right a (by exact_mod_cast MI.size_pos.mpr nd))
      (mul_nonneg b (Nat.cast_nonneg _))
  next wet =>
    have ne : d.stamps ≠ 0 := fun eq => wet (fun i => congrFun eq i)
    exact le_add_of_nonneg_of_le (mul_nonneg a t) (le_mul_of_one_le_right b
      (by exact_mod_cast MI.size_pos.mpr ne))

end

/-! ### Coefficients of the metric -/

section
variable (R c T)

abbrev parcel := Amber.insert R c (coal R c T)

end

namespace Voyage

variable (v : Voyage R c T z j)
include v

lemma prize_coal (hd : d.size ≤ cap c) (m) :
    Price (post s c d m + prize s c d + hotFee s / 8) (fun e => coal R c T e d m) := by
  refine price_pi_iff.mpr fun e => price_pi_iff.mpr fun i => ?_
  by_cases ne : coal R c T e d m i = 0
  · rw [ne]; exact .zero
  have nd : d ≠ 0 := by
    rintro rfl
    rw [v.ready.bundle.zero] at ne
    exact ne rfl
  have stock : Inventory s R.row s.lastBand e d m i := by
    by_cases hg : T.g e d m i = 0
    · exact (v.plate e d).stock m i fun ht => ne <| sub_eq_zero.mpr (hg.trans ht.symm)
    · exact (v.cut.fine e d).stock m i hg
  exact ((v.paid e d m hd).apply i).mono <|
    add_le_add_left (prize_le v.ready.currency nd stock.count stock.venue) _

lemma price_parcel (hd : d.size ≤ cap c) (m) :
    Price (post s c d m + prize s c d) (parcel R c T d m) :=
  (v.ready.harvest.price (v.ready.seeds hd m) (v.prize_coal hd m)).mono <|
    le_sub_iff_add_le.mpr (by gcongr; xpay s.weight_pos [])

lemma prize_nonneg (d : Degree (Stamp c)) : 0 ≤ prize s c d :=
  le_trans (by xpay s.weight_pos []) (prize_ge v.ready.currency d)

lemma post_draw (hd : d.size ≤ cap c) (nd : d ≠ 0) (m) :
    Price (post s c d m) ((draw R c T).g d m) := by
  refine price_pi_iff.mpr fun t => price_pi_iff.mpr fun a => iso_pull_price _ ?_
  rw [Amber.positive _ _ _ nd]
  refine Price.add ?_ ?_
  · split
    next hm =>
      obtain ⟨rfl, rfl⟩ := hm
      apply (v.decks.seed.extra_price t).mono
      simp [post, postage, tip, Degree.ofToken]
      xpay c.z.pos []
    · exact .zero
  · split
    · exact (v.price_parcel hd m).mono (le_add_of_nonneg_right (v.prize_nonneg d))
    · exact .zero

end Voyage

/-! ### Scenes -/

section
variable (R c T)

/-- Encoded call. Rotation weights `l` give the spectator frequencies. -/
abbrev scene (l : b.Wave → K) :=
  (draw R c T).scene (Drive.spin l)

def seat (t : Bool) : Seats := (t, dial 0 0 0)

abbrev take (t : Bool) := scene R c T 0 (seat t)

end

namespace Voyage
open scoped ZoomCalc.ZMove.Side

variable [IntegrationTheory] [GenericTheory] [RawTheory]
variable (v : Voyage R c T z j) {l : b.Wave → K}
include v

lemma postage_scene (hl : Rot s b l) (a : Seats) (hd : d.size ≤ cap c) (nd : d ≠ 0) :
    Price (postage c d) ((scene R c T l a).g d) := by
  rw [Draw.scene_g, ite_eq_left hd]
  refine price_pi_iff.mpr fun x => Ink.price_countZ (by xpay s.weight_pos [])
    v.run.book.wave_card ?_ ?_
  · zmove [(v.ready.spin hl).lifts_twist, v.ready.fine.lifts hd] <;> zside
  · intro m _
    rw [mul_comm, ← zero_add (postage c d + _)]
    exact (price_twist ..).smul ((v.post_draw hd nd m) _ _ _)

lemma warm (hl : Rot s b l) (a : Seats) : (scene R c T l a).Warm c.z where
  g hd nd := (v.postage_scene hl a hd nd).mono <|
    le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (by xpay c.z.pos []) (Nat.cast_nonneg _))
      (mul_nonneg (by norm_num) (tip_nonneg _))
  f _ := Price.zero

lemma express (hl : Rot s b l) (a : Seats) : (scene R c T l a).Paid (fun d => 0.995 * tip c d) where
  budget := by
    have eq : (fun d => 0.995 * tip c d) = c.silent.plus 0 c.silent.txn (0.995 * c.p) := by
      funext d
      rw [Studio.plus, Pi.zero_apply, zero_add, tip, mul_left_comm]
    rw [eq]
    refine (v.ready.mint.paid_zero (v.warm hl a)).budget.plus ?_
    intro i _ hi
    apply le_trans _ (v.ready.mint.txn_cost hi)
    simp only [Pi.zero_apply, v.ready.mint.fee, Chamber.p, Year.p, Fin.val_zero]
    xpay c.z.pos []
  g hd nd := (v.postage_scene hl a hd nd).mono <| by
    apply le_trans _ (postage_min nd)
    rw [add_comm, v.ready.mint.fee]
    apply add_le_add_left
    xpay c.z.pos []
  f _ := Price.zero

lemma dry [GhostTheory] (t) : c.Dry (take R c T t) :=
  let h : Rot s b 0 := Amber.Ready.stillness
  ⟨by simp [take, scene, Draw.scene_sky, view, seat],
    (v.ready.law h).valid.fine.at_seat _, (v.ready.law h).scene_sym _, v.warm h _⟩

lemma ward [GhostTheory] [WardTool] (hl : Rot s b l) : Ward.Law (scene R c T l) :=
  (v.ready.law hl).valid.law

end Voyage

lemma twist_seat (c : Chamber) (l : b.Wave → K) (t : Bool) (m : Ink b.Wave) :
    twist c.silent (Drive.spin l) m (seat t).2 = 1 := by
  simp [seat, twist_dial, ph_origin]

lemma seated (R : Drive s b) (c T) (l : b.Wave → K) (t) :
    scene R c T l (seat t) = take R c T t := by
  simp [scene, take, Draw.scene]
  unfold encode
  simp only [twist_seat]

/-! ### Physical posting

Sum in degrees and inks. This is used on both sides:
on the studio side for `encode` at zero parameters, and
on the station side after `pour`.
-/

namespace Posting

section
variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]

abbrev rows (c : Chamber) : Finset (Degree (Stamp c)) := MI.cap (cap c)

def tab (c : Chamber) (b : Book) (f : Degree (Stamp c) → Ink b.Wave → V) : V :=
  ∑ d ∈ rows c, ∫ᶻ m, f d m ∂Ink.countZ b.Wave (cap c)

variable (f g : Degree (Stamp c) → Ink b.Wave → V)

lemma zero : tab c b (fun _ _ => (0 : V)) = 0 := by simp [tab]

variable {f g} in
lemma congr (h : ∀ d : Degree (Stamp c), d.size ≤ cap c → ∀ m, f d m = g d m) :
    tab c b f = tab c b g :=
  Finset.sum_congr rfl fun d hd => by rw [funext (h d (MI.mem_cap.mp hd))]

lemma add : tab c b (fun d m => f d m + g d m) = tab c b f + tab c b g := by
  simp only [tab, integralZ_add, Finset.sum_add_distrib]

lemma sub : tab c b (fun d m => f d m - g d m) = tab c b f - tab c b g := by
  simp only [tab, integralZ_sub, Finset.sum_sub_distrib]

lemma map {U : Type} [AddCommGroup U] [Module K U] [Prices U] [Arcs U] [Cart U]
    (l : V →ₗ[K] U) :
    l (tab c b f) = tab c b (fun d m => l (f d m)) := by
  simp only [tab, map_sum, map_integralZ]

lemma smul (a : K) : a • tab c b f = tab c b (fun d m => a • f d m) :=
  map (c := c) (b := b) f (a • LinearMap.id)

variable [GenericTheory]

lemma pure {d : Degree (Stamp c)} (hd : d.size ≤ cap c) (x : V) :
    tab c b (fun a m => if a = d ∧ m = 0 then x else 0) = x := by
  unfold tab
  rw [Finset.sum_eq_single_of_mem d (MI.mem_cap.mpr hd)]
  · rw [Ink.countZ_single (m := 0) (by simp)]
    · simp
    · intro m _ hm
      simp [hm]
  · intro a _ ha
    simp [ha]

variable {S : Type} [Reps V S] [AddCommGroup S] [Module ℝ S] [RepsCart V S]

variable {f} in
lemma price (hb : b.Valid s) {p} (hf : ∀ d, d.size ≤ cap c → Lifts (f d))
    (hp : ∀ d, d.size ≤ cap c → ∀ m, Price (p + s.volume * m.card) (f d m)) :
    Price p (tab c b f) :=
  Price.sum fun d hd =>
    Ink.price_countZ (by xpay s.weight_pos []) hb.wave_card
      ((hf d (MI.mem_cap.mp hd)).mono (Set.subset_univ _))
      (fun m _ => by rw [mul_comm]; exact hp d (MI.mem_cap.mp hd) m)

variable {f} in
lemma mirror (ws : c.silent.Specs) (hf : ∀ d, d.size ≤ cap c → Lifts (f d)) :
    tab c b (fun d m => f (c.silent.flip d) m.flip) = tab c b f := by
  have maps {d} (hd : d ∈ rows c) : c.silent.flip d ∈ rows c :=
    MI.mem_cap.mpr ((ws.size_flip d).trans_le (MI.mem_cap.mp hd))
  exact Finset.sum_nbij' c.silent.flip c.silent.flip (fun _ => maps) (fun _ => maps)
    (fun d _ => ws.flip_twice d) (fun d _ => ws.flip_twice d)
    (fun d hd => Ink.countZ_flip ((hf _ (MI.mem_cap.mp (maps hd))).mono (Set.subset_univ _)))

lemma uniform [IntegrationTheory] [RawTheory]
    {X Y : Type} [AddCommGroup X] [Module K X] [Prices X] [Arcs X] [Cart X]
    [Reps X Y] [AddCommGroup Y] [Module ℝ Y] [RepsCart X Y]
    {g : Degree (Stamp c) → Ink b.Wave → X → V} {w : ℝ}
    (l : ∀ d, d.size ≤ cap c → Lifts (Function.uncurry (g d)))
    (h : ∀ d, d.size ≤ cap c → ∀ m, UniformZ w (g d m)) :
    UniformZ w (fun x => tab c b (fun d m => g d m x)) := by
  suffices UniformZ w (∑ d ∈ rows c, fun x => ∫ᶻ m, g d m x ∂Ink.countZ b.Wave (cap c)) by
    simpa only [tab, ← Finset.sum_fn] using this
  refine UniformZ.sum (fun d hd => uniform_integral ?_ (h d (MI.mem_cap.mp hd)))
  exact (LiftsOn.pair (.snd .id) (.fst .id)).post (l _ (MI.mem_cap.mp hd))

end

lemma hull [GenericTheory] {X Y : Type} [Prices X] [Reps X Y]
    {P : (Bool → X → KC) → Prop} (sP : Hull.Stable P)
    {f : Degree (Stamp c) → Ink b.Wave → Bool → X → KC}
    (hf : ∀ d, d.size ≤ cap c → ∀ m, P (f d m))
    (l : ∀ d, d.size ≤ cap c → ∀ t, Lifts (fun y : Ink b.Wave × X => f d y.1 t y.2)) :
    P (fun t x => tab c b (fun d m => f d m t x)) := by
  suffices P (∑ d ∈ rows c, fun t x => ∫ᶻ m, f d m t x ∂Ink.countZ b.Wave (cap c)) by
    convert this using 1; funext t x; simp [tab]
  exact sP.sum fun d hd => sP.integral (fun t => (l d (MI.mem_cap.mp hd) t).mono (Set.subset_univ _))
    fun m _ => hf d (MI.mem_cap.mp hd) m

end Posting

open Posting

def bank (R : Drive s b) (c : Chamber) (T : Tree (Stamp c) b) : MF :=
  fun x => tab c b (fun d m => parcel R c T d m x)

omit [Request] [Design] [Forecast] in
private def undo (a : Rotate.Iso) : KM →ₗ[K] KM where
  toFun := a.unmat
  map_add' _ _ := by simp [Rotate.Iso.unmat, mul_add, add_mul]
  map_smul' _ _ := by simp [Rotate.Iso.unmat]

variable (R c T) in
lemma bank_turn (a : Sky) (x) :
    a.turn.pull (bank R c T) x = tab c b (fun d m => a.turn.pull (parcel R c T d m) x) :=
  Posting.map _ (undo a.turn)

namespace Voyage

variable (v : Voyage R c T z j)
include v

lemma cut_bank [RawTheory] [GenericTheory] [IntegrationTheory] :
    c.Cut s (bank R c T) where
  wide := by
    simp_rw [bank_turn]
    exact Posting.uniform (fun _ hd => v.ready.lifts_turn hd)
      (fun _ hd m => (v.ready.inserted hd m).wide)
  periodic a ha := by
    funext x
    rw [bank_turn]
    exact Posting.congr fun _ hd m => congrFun ((v.ready.inserted hd m).periodic _ ha) x
  tail hx := by
    unfold bank
    rw [← Posting.zero (c := c) (b := b)]
    exact Posting.congr fun _ hd m => (v.ready.inserted hd m).tail hx

lemma sym_bank : SymF (bank R c T) := by
  intro x
  let L := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) K KC).toLinearMap
  change L (tab c b (fun d m => parcel R c T d m x)) = _
  rw [Posting.map]
  refine Posting.congr fun d hd m => ?_
  exact v.ready.harvest.sym (v.ready.seeds hd m)
    (fun e i => v.ready.bundle.sym _ _ _ _ hd) x

lemma lifts_parcel (x : K4) (d : Degree (Stamp c)) (hd : d.size ≤ cap c) :
    Lifts fun m => parcel R c T d m x :=
  (LiftsOn.pair .id (.const x)).post (v.ready.lifts_insert hd)

lemma real_bank [GenericTheory] : bar (bank R c T) = bank R c T := by
  funext x
  let starL : KM →ₗ[K] KM := {
    toFun := fun m => m.map conj
    map_add' := by intros; ext1; simp
    map_smul' := by intros; ext1; simp; simp [Algebra.smul_def]
  }
  change starL (tab c b (fun d m => parcel R c T d m x)) = _
  rw [Posting.map]
  refine Eq.trans ?_ (Posting.mirror v.ready.mint.toSpecs (v.lifts_parcel x))
  exact Posting.congr fun _ hd m => congrFun (v.ready.silver_insert v.mirror hd m) x

lemma cargo_bank [GenericTheory] [HullTheory] :
    c.Cargo s R.speed (cap c) (range s) s.lastBand (bank R c T) := by
  intro i k
  let f := fun d m t (y : Sky × K4) =>
    y.1.turn.pull (if t = true then parcel R c T d m else 0) y.2 i k
  have hz (d m y) : f d m false y = 0 := by simp [f, Chamber.turn_zero_field]
  unfold Chamber.Copper
  convert Posting.hull Chamber.Armor.stable (f := f) ?_ ?_ using 1
  · funext t y
    cases t
    · simp [hz, Posting.zero]
    · simp only [↓reduceIte, bank_turn]
      exact Posting.map _ (Matrix.entryLinearMap K KC i k)
  · intro d hd m
    exact (((v.ready.inserted hd m).bundle i k).mono hd le_rfl le_rfl).armor
  · intro d hd t
    cases t
    · simp only [hz]; exact .const _
    · change Lifts (fun z : Ink b.Wave × Sky × K4 => z.2.1.turn.pull (parcel R c T d z.1) z.2.2 i k)
      zmove [v.ready.lifts_turn hd]

variable {u : K4}

lemma pull_parcel (hd : d.size ≤ cap c) (m) (hu : u ∈ s.U) (hx : 0 ≤ c.depth s u) :
    c.pullG s (parcel R c T d m) u =
      (1 - s.hush u) • R.speed.pour s m (coal R c T (-1) d m) u +
        s.hush u • R.speed.pour s m (coal R c T 1 d m) u := by
  have h := v.ready.harvest.pull (v.ready.arm hd) (v.ready.seeds hd m) u hu
  unfold Chamber.depth at hx
  rw [Decks.χtail hx, one_smul] at h
  exact h

private lemma parcel_outside (hd : d.size ≤ cap c) (m) (hu : u ∈ s.U) (hx : 0 ≤ c.depth s u)
    (h : u ∉ Soft.gap s (lens s d).rim) :
    parcel R c T d m (c.pen s u) = 0 := by
  have hp (e) : R.speed.pour s m (coal R c T e d m) u = 0 := by
    have z (i) : coal R c T e d m i u = 0 :=
      by_contra fun ne => h ((v.cut.short e d m i).gap ne)
    simp only [Speed.pour, z, integralZ_zero, smul_zero]
  rw [← v.decks.kit.from_to_G hu (parcel R c T d m (c.pen s u))]
  change c.fromPenG s u (c.pullG s (parcel R c T d m) u) = _
  rw [v.pull_parcel hd m hu hx, hp, hp, smul_zero, smul_zero, add_zero, map_zero]

lemma prize_price_parcel (hd : d.size ≤ cap c) (m) :
    Price (prize s c d + s.volume * m.card) (parcel R c T d m) :=
  (v.price_parcel hd m).mono (by
    rw [add_comm _ (prize ..)]
    apply add_le_add_right
    apply le_add_of_nonneg_left
    unfold postage
    have : 0 ≤ heat c := by xpay c.z.pos []
    have : 0 ≤ tip c d := tip_nonneg _
    positivity)

lemma seam [GenericTheory] [IntegrationTheory] [RawTheory] [HullTheory] [RoomTheory] :
    Seam c s R.speed (bank R c T) where
  cut := v.cut_bank
  cargo := v.cargo_bank
  sym := v.sym_bank
  real := v.real_bank
  price := price_pi_iff.mpr fun x =>
    Posting.price v.run.book (v.lifts_parcel x) fun _ hd m =>
      ((v.prize_price_parcel hd m).apply x).mono (add_le_add_left
        (le_trans (by xpay s.weight_pos []) (prize_ge v.ready.currency _)) _)
  tether u hu lo hi := by
    refine (pull_price (p := moist c) v.decks hu ?_).mono ?_
    · apply Posting.price v.run.book (v.lifts_parcel _)
      intro d hd m
      by_cases dry : d.Dry
      · rw [v.parcel_outside hd m hu lo]
        · exact Price.zero
        intro h
        apply (v.decks.front hu lo hi).2
        exact h.mono (mul_le_mul_of_nonneg_left (radius_dry s dry _).1 s.weight_pos.le)
      · simpa only [prize, ite_eq_right dry] using (v.prize_price_parcel hd m).apply (c.pen s u)
    · xpay s.weight_pos [v.ready.currency.future, v.ready.currency.advance]

end Voyage

section
variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [Module KC V]

lemma seat_encode (c : Chamber) (l : b.Wave → K) (t : Bool)
    (f : Ink b.Wave → Bool → Sky → K4 → V) (x : K4) :
    encode c.silent (Drive.spin l) f (seat t) x =
      ∫ᶻ m, f m t 0 x ∂Ink.countZ b.Wave (cap c) := by
  simp only [encode, twist_seat, one_smul]
  rfl

lemma eval_tab {l : b.Wave → K} {t : Bool}
    {f : Degree (Stamp c) → Ink b.Wave → Bool → Sky → K4 → V}
    {F : Series (Tag (Stamp c)) (K4 → V)}
    (h : ∀ d, d.size ≤ cap c → F d = encode c.silent (Drive.spin l) (f d) (seat t)) (x : K4) :
    F.eval (cap c) x = tab c b (fun d m => f d m t 0 x) := by
  rw [Series.eval, Finset.sum_apply]
  exact Finset.sum_congr rfl fun _ hd => by rw [h _ (MI.mem_cap.mp hd), seat_encode]

end

namespace Voyage

variable (v : Voyage R c T z j)
include v

lemma depth : cap c = c.z.depth := v.ready.mint.cap

lemma one_le : 1 ≤ cap c := by
  rw [v.depth]
  rw [← Nat.cast_le (α := ℝ)]; xpay []

lemma ceiling : cap c ≤ s.m.v 241.26 := by
  rw [v.depth, ← Nat.cast_le (α := ℝ)]
  xpay [v.ready.currency.advance]

lemma shelves : cap c ≤ s.shelves :=
  v.ceiling.trans (by rw [← Nat.cast_le (α := ℝ)]; xpay [])

variable [GenericTheory]

private lemma value (t : Bool) :
    (take R c T t).g0 =
      if t then patch c s (bank R c T) else c.lead.g 0 := by
  funext x
  calc
    _ = tab c b (fun d m => (draw R c T).g d m t 0 x) :=
      eval_tab (fun d hd => Draw.scene_g_le (draw R c T) (Drive.spin 0) hd _) x
    _ = tab c b (fun d m =>
        (if d = 0 ∧ m = 0 then c.silent.venue 0 x else 0) +
        (if d = Degree.ofToken .venue ∧ m = 0 then c.extra s t x else 0) +
        if t then parcel R c T d m x else 0) := by
      refine Posting.congr fun _ _ m => ?_
      rw [draw, Amber.at_zero]
      simp only [Drive.wrap, Pi.add_apply, ite_apply, Pi.zero_apply]
      rfl
    _ = _ := by
      have hv : (Degree.ofToken .venue : Degree (Stamp c)).size ≤ cap c := by
        simpa only [Degree.ofToken, MI.size_basis] using v.one_le
      rw [Posting.add, Posting.add, Posting.pure (by simp), Posting.pure hv,
          v.run.grant.venue_eq, Chamber.extra]
      cases t <;> simp [Posting.zero, patch, bank, ← add_assoc]

lemma lead : (take R c T false).g0 = c.lead.g 0 := v.value false

lemma patched : (take R c T true).g0 = patch c s (bank R c T) := v.value true

variable [IntegrationTheory] [RawTheory]

section
variable [RoomTheory] [HullTheory]

lemma doze : c.Doze s R.G (take R c T true).g0 := by
  rw [v.patched]
  exact Pay.doze v.decks v.seam v.ready.harvest

lemma cargo :
    c.Cargo s R.speed (s.m.v 241.26) (0.343 * s.w) s.lastBand
      ((take R c T true).g0 - c.lead.g 0) := by
  rw [v.patched]
  exact (patch_cargo v.decks v.seam v.ready.harvest).mono v.ceiling (by xpay []) le_rfl

end

variable [GhostTheory]

lemma corr (t : Bool) (x) :
    (take R c T t).corr.eval (cap c) x =
      tab c b (fun d m => R.fuel c (coal R c T) d m t x) :=
  eval_tab (fun _ hd => (v.ready.law Amber.Ready.stillness).encode_corr hd (seat t)) x

lemma bonus {l} (hl : Rot s b l) (t : Bool) (x) :
    (Ward.bonus (scene R c T l) phi (seat t)).eval (cap c) x =
      tab c b (fun d m => R.oil c (coal R c T) l d m t x) :=
  eval_tab (fun _ hd => (v.ready.law hl).encode_fee hd (seat t)) x

end Voyage

omit [Request] [Design] [Forecast] in
lemma joint [RawTheory] {V S : Type} [Reps V S] [Arcs V] {w : ℝ}
    {f : Seats → K4 → V}
    (h : UniformZ w (fun z : (Axis → K) × K4 => f (true, z.1) z.2)) :
    UniformZ w (fun z : K × K4 => f (Ward.shift phi (seat true) z.1) z.2) := by
  simp_rw [seat, shift_phi_dial, zero_add]
  have alt (i : Axis) : (∀ z, dial 0 z 0 i = z) ∨ (∀ z, dial 0 z 0 i = 0) := by
    rcases i with _ | j
    · exact .inr (fun _ => rfl)
    · fin_cases j
      · exact .inl (fun _ => rfl)
      · exact .inr (fun _ => rfl)
  refine h.comp (f := fun z : K × K4 => (dial 0 z.1 0, z.2)) (.pair (.pi ?_) (.snd .id)) ?_
  · intro i
    rcases alt i with e | e <;> simp_rw [e]
    · exact .fst .id
    · exact .const _
  · rintro x y ⟨p, hp, hy⟩
    refine ⟨p, hp, fun i => ?_, hy.2⟩
    dsimp only [Prod.fst_sub, Pi.sub_apply]
    rcases alt i with e | e <;> simp_rw [e]
    · exact hy.1
    · simp

lemma gdot [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory] [ArcTheory]
    (v : Voyage R c T z j) {l} (hl : Rot s b l) (x : K4) :
    Ward.gDot (scene R c T l) phi (seat true) x =
      tab c b (fun d m => rollBy b l m • parcel R c T d m x) := by
  have g := v.ready.law hl
  simp only [Ward.gDot, Ward.dot, Studio.Take.g0, Series.eval, Finset.sum_apply]
  rw [HolAt.difZ_sum]
  · unfold tab
    refine Finset.sum_congr rfl fun d hd => ?_
    refine (g.vary (MI.mem_cap.mp hd) _ _).trans ?_
    rw [seat_encode]
    apply integralZ_congr
    intro m _
    simp only [Pi.smul_apply, Amber.at_zero]
    by_cases hm : m = 0
    · subst m
      have r0 : rollBy b l 0 = 0 := by simp [rollBy]
      change rollBy b l 0 • _ = _
      rw [r0, zero_smul, zero_smul]
    · simp only [Drive.wrap, hm, and_false, ↓reduceIte, add_zero, zero_add]
      rfl
  · intro d hd
    exact ((joint (f := fun i => (scene R c T l i).g d)
      (g.valid.fine.g_uniform (MI.mem_cap.mp hd) true)).fix_snd _).holAt _

/-! ### Posting at the pen

Modulo modulation and decoding, the positive-side loads are
the restored contributions to density and Ward current in tag
`true`; on the other side subtract those of tag `false`
(the lead call). In this lead call there is no dependence
on the spectator at all, and in particular neither bare
nor restored current contributes.

The reference metrics are exact on their halves. After
adding the edits, in general we must splice on the overlap;
the wing-current calculation will always take place off it.
-/

variable {e : ℤˣ} {u : K4} {l : b.Wave → K}

section
variable {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V] [Module KC V]

variable (R c)

abbrev sent (f : Degree (Stamp c) → Ink b.Wave → Beat → K4 → V) :=
  Recovery.send s (cap c) R.speed f

variable [IsScalarTower K KC V]

lemma sent_tab (f : Degree (Stamp c) → Ink b.Wave → Beat → K4 → V) (u : K4) :
    sent R c f u = tab c b (fun d m => R.speed.pour s m (f d m) u) := by
  simp only [sent, Recovery.send, hoist, total, Speed.pour, integralZ_csmul]
  rfl

end

namespace Voyage

lemma constant (R : Drive s b) (c T l) (y) :
    scene R c T l (Ward.shift phi (seat false) y) = scene R c T l (seat false) := by
  simp [seat, shift_phi_dial, scene, Draw.scene, view]
  ext d x : 2
  split
  · apply integralZ_congr
    intro m _
    by_cases hm : m = 0
    · subst m
      simp [twist, Drive.spin]
    · simp [draw, Amber.at_zero, Drive.wrap, hm]
  · rfl

private lemma decode {V : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
    [Module KC V] [IsScalarTower K KC V]
    {f : Degree (Stamp c) → Ink b.Wave → Beat → K4 → V}
    {g : Degree (Stamp c) → Ink b.Wave → Bool → K4 → V} {L : V →ₗ[KC] V}
    {F : Bool → V}
    (sum : ∀ t, F t = tab c b (fun d m => g d m t (c.pen s u)))
    (dec : ∀ d, d.size ≤ cap c → ∀ m, R.speed.pour s m (f d m) u =
      L ((if e = -1 then g d m true - g d m false else g d m true) (c.pen s u))) :
    sent R c f u = L (if e = -1 then F true - F false else F true) := by
  rw [sent_tab, Posting.congr dec, sum, sum]
  by_cases h : e = -1 <;> simp only [h, ↓reduceIte]
  · rw [← Posting.sub]
    exact (Posting.map _ (L.restrictScalars K)).symm
  · exact (Posting.map _ (L.restrictScalars K)).symm

variable (v : Voyage R c T z j)
include v

section
variable [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory] [HullTheory]

lemma sent_spill (hu : u ∈ half s c e) :
    sent R c (spill R c T e) u =
      let F t := (take R c T t).corr.eval (cap c) (c.pen s u)
      c.toPenD s u (if e = -1 then F true - F false else F true) :=
  decode (fun t => v.corr t _) fun _ hd m =>
    v.ready.harvest.decoderD.pull (v.ready.arm hd) (v.ready.bundled hd m) _ hu.1 e hu.2

lemma sent_rotor [WardTool] (hl : Rot s b l) (hu : u ∈ half s c e) :
    sent R c (rotor R c T l e) u =
      carry c s ((Ward.bonus (scene R c T l) phi (seat true)).eval (cap c)) u := by
  let F t := (Ward.bonus (scene R c T l) phi (seat t)).eval (cap c) (c.pen s u)
  have hz : F false = 0 := by
    simp only [F, Series.eval, Finset.sum_apply]
    exact Finset.sum_eq_zero fun d _ =>
      ((v.ward hl).constant (constant R c T l) d _).bonus
  calc
    _ = c.toPenB s u (if e = -1 then F true - F false else F true) :=
      decode (fun t => v.bonus hl t _) fun _ hd m =>
        v.ready.harvest.decoderB.pull (v.ready.arm hd) (v.ready.tied hl hd m) _ hu.1 e hu.2
    _ = _ := by rw [hz, sub_zero, ite_self]; rfl

end

end Voyage

lemma throne_cell (R : Drive s b) (c e d m i) :
    throne R c e d m i =
      (if d = 0 ∧ m = 0 ∧ i = 0 then R.pen.gc else 0) +
      (if e = -1 ∧ d = Degree.ofToken .reset ∧ m = 0 ∧ i = 0 then R.row.reset else 0) +
      (if d = Degree.ofToken .thru ∧ m = 0 then R.row.thru e i else 0) := by
  simp [throne, Drive.through, Drive.constant_def, Drive.active_def, Drive.exterior, ite_apply]

lemma throne_blank (R : Drive s b) (c e d) (hm : m ≠ 0) :
    throne R c e d m = 0 := by
  funext i
  simp [throne_cell, hm]

private lemma pour_throne [GenericTheory] (R : Drive s b) (c e d m u) :
    R.speed.pour s m (throne R c e d m) u =
      (if d = 0 ∧ m = 0 then R.pen.gc u else 0) +
      (if d = Degree.ofToken .reset ∧ m = 0 then (if e = -1 then R.row.reset u else 0) else 0) +
      (if d = Degree.ofToken .thru ∧ m = 0 then ∫ᶻ i, R.row.thru e i u ∂s.beats else 0) := by
  by_cases hm : m = 0
  · subst m
    simp [Speed.pour, throne_cell, integralZ_add, ite_apply]
    have hz : 0 ∈ s.beats.set := Stage.Allows.mem_beats (by simp) le_rfl
    rw [s.counts_beats.single hz, s.counts_beats.single hz]
    · congr 1
      · by_cases h : e = -1 <;> simp [h]
      · by_cases h : d = Degree.ofToken .thru <;> simp [h]
    all_goals intro i _ ne; simp [ne]
  · simp [throne_blank _ _ _ _ hm, hm, Speed.pour]

namespace Voyage

variable (v : Voyage R c T z j)
include v
variable [GenericTheory]

lemma sent_throne (e u) :
    sent R c (throne R c e) u = R.pen.gc u + (if e = -1 then R.row.reset u else 0) +
      ∫ᶻ i, R.row.thru e i u ∂s.beats := by
  have ho (t) : (Degree.ofToken t : Degree (Stamp c)).size ≤ cap c := by
    simpa [Degree.ofToken] using v.one_le
  simp only [sent_tab, pour_throne, Posting.add, Posting.pure (d := 0) (by simp),
    Posting.pure (ho _)]

lemma lead_sent (hu : u ∈ half s c (-1)) :
    sent R c (throne R c (-1)) u = c.pullG s (c.lead.g 0) u := by
  rw [v.sent_throne, ← v.run.thru.left hu.1 hu.2, ite_eq_left rfl, v.run.reset_eq hu.1.1,
    wash_add]
  rfl

lemma quiet_sent (hu : u ∈ half s c 1) :
    sent R c (throne R c 1) u = s.wash c.shh u := by
  rw [v.sent_throne, ← v.run.thru.right hu.1 hu.2, ite_eq_right (by decide), add_zero]
  rfl

omit v [GenericTheory] in
lemma sent_coal (e u) :
    sent R c (coal R c T e) u = sent R c (T.g e) u - sent R c (throne R c e) u :=
  send_sub _ _ _ _ _ _

lemma splice (hu : u ∈ c.lowΩ s) :
    c.pullG s (take R c T true).g0 u =
      Recovery.splice s (fun e => sent R c (T.g e)) u := by
  have ha : (1 - s.hush u) • c.pullG s (c.lead.g 0) u =
      (1 - s.hush u) • sent R c (throne R c (-1)) u := by
    by_cases h : 1 - s.hush u = 0
    · simp [h]
    rw [v.lead_sent ⟨hu, active_hush h⟩]
  have hb : s.hush u • s.wash c.shh u = s.hush u • sent R c (throne R c 1) u := by
    by_cases h : s.hush u = 0
    · simp [h]
    rw [v.quiet_sent ⟨hu, quiet_hush h⟩]
  have hc : c.pullG s (bank R c T) u =
      (1 - s.hush u) • sent R c (coal R c T (-1)) u + s.hush u • sent R c (coal R c T 1) u := by
    rw [sent_tab, sent_tab, Posting.smul, Posting.smul, ← Posting.add]
    refine (Posting.map _ ((c.toPenG s u (E := KC)).restrictScalars K)).trans ?_
    exact Posting.congr fun _ hd m => v.pull_parcel hd m hu.1 (Decks.depth_nonneg hu)
  rw [v.patched, v.decks.pull_patch hu.1 (Decks.depth_nonneg hu), ha, hb, hc,
    sent_coal, sent_coal, smul_sub, smul_sub, sub_add_sub_comm, add_sub_cancel]
  rfl

end Voyage

abbrev Far (s : Stage) (e : ℤˣ) (u : K4) :=
  2 < ((e : ℤ) : K) * Soft.lane s u

private lemma final_of_far (hf : Far s e u) (f : ℤˣ → KM) :
    (1 - s.hush u) • f (-1) + s.hush u • f 1 = f e := by
  rw [snap_far hf]
  rcases Int.units_eq_one_or e with rfl | rfl <;> simp

namespace Voyage
variable (v : Voyage R c T z j)
include v

lemma post_final [GenericTheory] (hu : u ∈ c.lowΩ s) (hf : Far s e u) :
    c.pullG s (take R c T true).g0 u = sent R c (T.g e) u :=
  (v.splice hu).trans (final_of_far hf (fun e => sent R c (T.g e) u))

lemma gdot_final [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory] [ArcTheory]
    (hl : Rot s b l) (hu : u ∈ c.lowΩ s) (hf : Far s e u) :
    c.pullG s (Ward.gDot (scene R c T l) phi (seat true)) u =
      tint s (cap c) R.speed T l e u := by
  change c.toPenG s u (Ward.gDot _ _ _ _) = sent R c (fun d m i =>
    rollBy b l m • T.g e d m i) u
  rw [gdot v hl, sent_tab]
  refine (Posting.map _ ((c.toPenG s u (E := KC)).restrictScalars K)).trans (Posting.congr ?_)
  intro d hd m
  rw [LinearMap.restrictScalars_apply, map_smul]
  change _ • c.pullG s (parcel R c T d m) u = _
  let f e := R.speed.pour s m (coal R c T e d m) u
  rw [v.pull_parcel hd m hu.1 (Decks.depth_nonneg hu), final_of_far hf f]

  by_cases hm : m = 0
  · subst m
    simp [rollBy, Speed.pour]
  · simp only [f, coal, Pi.sub_apply, throne_blank R c e d hm, sub_zero, Speed.pour,
      Pi.zero_apply, Pi.smul_apply, integralZ_csmul]
    rw [smul_comm]

open Cal Filter

omit v in
private lemma air {f : Data c b} (h : Amber.Bundle s c (range s) s.lastBand f)
    (hu : u 2 = left s) (e) :
    sent R c (f e) =ᶠ[hood u] 0 := by
  filter_upwards [left_air hu] with x hx
  rw [Pi.zero_apply, ← send_zero s (cap c) (σ := Tag (Stamp c)) R.speed x]
  exact send_congr fun _ hd m _ i _ => by_contra fun ne =>
    hx ((h.spray e _ m hd).stored i x ne)

lemma left_sent (hu : u 2 = left s) (e) :
    sent R c (T.g e) =ᶠ[hood u] sent R c (throne R c e) := by
  filter_upwards [air (R := R) v.ready.bundle hu e] with x hx
  exact sub_eq_zero.mp ((sent_coal e x).symm.trans hx)

lemma left_spill [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory] [HullTheory]
    (hu : u 2 = left s) (e) :
    sent R c (spill R c T e) =ᶠ[hood u] 0 :=
  air v.ready.spill hu e

variable [PlaneTheory]

lemma right_far (hu : u 2 = right s) : Far s 1 u := by
  simpa [Far] using Pay.right_far v.run.stage hu

lemma right_sent [GenericTheory] [ArcTheory] [ZoomTheory] (hu : u 2 = right s) :
    sent R c (throne R c 1) =ᶠ[hood u] s.wash c.b := by
  refine EventuallyEq.trans ?_ (v.decks.right_beacon hu)
  filter_upwards [v.decks.hood_low (v.decks.right_low hu), v.decks.lane_lt (v.right_far hu)] with x hx hf
  exact v.quiet_sent ⟨hx, half_of_far hf⟩

end Voyage

/-! ### Metric tables, packaged for calculation -/

abbrev Parcels (c : Chamber) (b : Book) (V : Type) :=
  Degree (Stamp c) → Ink b.Wave → Beat → K4 → V

/-- Input for a meter calculation. We will do the same
calculation on the reference metrics. -/
structure Clearance (R : Drive s b) (c : Chamber) (e : ℤˣ) (g : Parcels c b KM) : Prop where
  plate (d : _) : Pod.Plate s R.row s.lastBand e d (g d)
  base : g 0 = R.constant e (σ := Stamp c) 0
  pay {d : Degree (Stamp c)} (hd : d.size ≤ cap c) (m : _) : Price (net s c d m - s.fy 10) (g d m)

namespace Voyage
variable (v : Voyage R c T z j)
include v

lemma pilot_patch [RecoveryKit] (u) : Raw.Patch (s.fy 10) R.pen.gc u :=
  (RecoveryKit.uniform v.run.stage v.run.pilot.timber).2 u

lemma reference [RecoveryKit] (e) : Clearance R c e (throne R c e) where
  plate := v.plate e
  base := R.through_zero e
  pay {d} _ m := price_pi_iff.mpr fun i => by
    rw [throne_cell, net]
    refine .add (.add ?_ ?_) ?_
    · split
      next h =>
        rw [h.1, h.2.1, Wage.net_zero, zero_sub]
        exact price_pi_iff.mpr fun x => (v.pilot_patch x).price x (by simp)
      exact Price.zero
    · split
      next h =>
        rw [h.2.1, h.2.2.1, Wage.net_token]
        exact price_pi_iff.mpr fun x => (v.wages.reset x trivial).mono (by
          simp [Wage.bill, Wage.token, W, basicWage]
          xpay s.weight_pos [])
      exact Price.zero
    · split
      next h =>
        rw [h.1, h.2, Wage.net_token]
        exact ((v.wages.thru.apply e).apply i).mono (by
          simp [Wage.bill, Wage.token, W, basicWage]
          xpay s.weight_pos [])
      exact Price.zero

lemma cleared [RecoveryKit] (e) : Clearance R c e (T.g e) where
  plate := v.cut.fine e
  base := v.cut.base e
  pay {d} hd m := by
    rw [← sub_add_cancel (T.g e d m) (throne R c e d m)]
    refine Price.add ((v.paid e d m hd).mono ?_) ((v.reference e).pay hd m)
    rw [net, sub_eq_add_neg]
    gcongr
    xpay s.weight_pos []

lemma post_spill [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory] [HullTheory]
    (e) (hd : d.size ≤ cap c) (m) : Price (post s c d m) (spill R c T e d m) := by
  by_cases h : spill R c T e d m = 0
  · rw [h]; exact Price.zero
  exact ((v.ready.earns v.paid).spill e d m hd).mono <| le_add_of_le_of_nonneg
    (post_le v.ready.currency (v.ready.spill.count e d m hd h)) (by xpay c.z.pos [])

end Voyage

end

/-!
## II. Axial Ward gain in physical variables

ADS `jbelt`, recovery. Part of the proof of `WardLow`.

Given `Voyage` and the current calculation `Sail`, we prove the
axial-average Ward gain required in delivery (theorem `gain` here). We aim directly for the identity with
controlled currents; e.g., instead of marking individual
factors to test collar localization, we use the linear
structure of the current in the variation (see `Core` on the
collar law). Projection in time isn't needed yet.
The strategy:

* In the call, use one spectator (`phi`) for the variation.
  In equations, `dotG` is the metric variation and `wind`
  the Ward current in Cartesian space; `music` is the varied
  mean Lagrangian.
* Test through the junction geometry.
  - Localization and axial character rule on film.
  - `lull`: off-belt, current suppressed. Uses the tape lock
    through transaction degree 22 for vanishing through
    transaction degree 45; price for the residual.
  - `silent`: axial average of the variation of the mean
    Lagrangian is zero (the average before variation doesn't depend
    on that spectator).
    Here we can rotate first by covariance of the Ward system;
    in the axial test all nonconstant oscillations integrate out
    exactly; what remains doesn't depend on the spectator.
* `chorus`: Cartesian Ward law of the studio with prices.
* `match_final`, `velocity`, `pulse`: transform to Penrose
  coordinates and splice. Within a small disc the wing cutoff
  can be frozen, up to high cost in the currents, so no terms
  with its derivative enter.
* Integrate and get the gain.
-/

open ZoomCalc D

open Pod hiding wing
open Ghost Recovery Filter
open scoped Matrix ZoomCalc.Tablet FastAdd Classical

variable [Zoom] [Request] [Design] [Forecast]
variable {s : Stage} {b : Book} {R : Drive s b} {c : Chamber} {T : Tree (Stamp c) b}
variable {z : ℝ} {j : Metric} {e : ℤˣ} {u : K4} {l : b.Wave → K} {d : Degree (Stamp c)}

section
variable (R c T)
abbrev tape (l : b.Wave → K) :=
  film c.silent (Drive.spin l) (Amber.comb R c (range s) s.lastBand)
abbrev wind (l : b.Wave → K) :=
  (Ward.B (scene R c T l) phi (seat true)).eval (cap c)
abbrev dotG (l : b.Wave → K) :=
  Ward.gDot (scene R c T l) phi (seat true)
abbrev music (l : b.Wave → K) :=
  Ward.actDot (scene R c T l) phi (seat true)
end

def skyAxis (x : K) : Sky := ![0, x, 0]

def turn (x y : K) := dial (skyAxis x) y 0

omit [Request] [Design] [Forecast] in
lemma centered (y : K) : turn 0 y = dial 0 y 0 := by
  unfold turn
  congr 1
  ext i
  fin_cases i <;> rfl

abbrev Belt (s : Stage) (u : K4) :=
  ExactPrice (-s.belt) (Soft.lane s u)

namespace Voyage
variable (v : Voyage R c T z j)
include v

lemma thin (hd : d.size ≤ cap c) : d ∈ c.silent.thin Token := by
  rw [v.ready.silent.thin]; exact hd

/-! ### Localization and collar -/

variable [BookTheory] (hl : Rot s b l) (hu : u ∈ c.lowΩ s)
include hl hu

private lemma tune (hd : d.size ≤ cap c)
    {m : Ink b.Wave} (hm : m.card ≤ d.size)
    {f} (hf : Amber.comb R c (range s) s.lastBand d m f) :
    let q := (b.charge m.word).2
    let a := f true (0, c.pen s u)
    let ℓ := Drive.spin l m
    (a = 0 ∨ ℓ = 0 ∨ (q ≠ 0 ∧ Belt s u)) ∧
    ∀ x y, atom c.silent (Drive.spin l) m f true (turn x y, c.pen s u) =
      KC.phase (q*x) * (KC.phase (y*ℓ) * a) := by
  intro q a ℓ
  have arm := v.ready.arm hd
  have small := hm.trans (hd.trans v.shelves)
  constructor
  · by_cases ne : a = 0
    · exact .inl ne
    right
    obtain ⟨sect, energy⟩ := v.ready.harvest.active arm hf.1 u hu true 0 ne
    by_cases soft : q = 0
    · exact .inl (hl.ann m (v.run.book.toBalance.clear_of_sector sect
        (small.trans (by rw [← Nat.cast_le (α := ℝ)]; xpay [])) soft))
    · refine .inr ⟨soft, v.run.book.exact_energy v.run.stage small sect soft
        (δ := 0) Price.zero ?_⟩
      rw [Book.tine, Book.strand, Prod.mk_zero_zero, add_zero]
      exact energy
  · intro x y
    have spin := v.ready.harvest.spin arm hf.1 u hu true 0 x
    rw [zero_add] at spin
    simp only [atom, twist, turn, skyAxis, sky_dial, dial_phi, dial_key, ph_origin, one_mul, spin]
    rw [mul_left_comm]

variable [HullTheory]

lemma cold (hd : d.size ≤ cap c) (outside : ¬ Belt s u) :
    Ward.Cold phi (seat true) (tape R c l) d (c.pen s u) := by
  intro e he y g hg
  simp only [seat, shift_phi_dial, zero_add]
  simp only [← centered]
  refine (Hull.elim hg (Hull.stable_eqAt _ _ _ _) ?_).2
  rintro _ ⟨m, f, hm, hf, rfl⟩ good
  refine ⟨good, ?_⟩
  obtain ⟨alt, h⟩ := v.tune hl hu ((MI.size_mono he).trans hd) hm hf
  rw [h, h]
  rcases alt with z | z | ⟨-, belt⟩
  · simp [z]
  · simp [z]
  · contradiction

lemma lull [WardTool] [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory]
    (outside : ¬ Belt s u) :
    Price (43 * c.p) (wind R c T l (c.pen s u)) := by
  have a := v.ready.archive hl
  have w := (v.ward hl)
  simp only [wind, Series.eval, Finset.sum_apply]
  refine Price.sum fun d hd => ?_
  have hd := MI.mem_cap.mp hd
  by_cases low : c.silent.count c.silent.txn d ≤ 45
  · have fr := v.ready.mint.frozen v.ready.silent
    have cold := v.cold hl hu hd outside
    rw [(w.collar v.ready.well.recordable a.deck a.script (v.thin hd) low cold
      (cold.lock a.deck hd fr (by simp [seat, shift_phi_dial, view]))).B]
    exact Price.zero
  · refine ((w.price (fun _ => v.express hl _) hd).B.apply _).mono ?_
    have ne : d ≠ 0 := by rintro rfl; simp at low
    have mark : 45 * c.p ≤ tip c d :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_not_ge low)
        (by simp [Chamber.p, Year.p]; xpay c.z.pos [])
    rw [Ward.quote_of_ne _ ne, v.ready.mint.fee, v.ready.mint.w]
    calc
      43 * c.p ≤ 0.995 * (45 * c.p) + _ - 1000 * _ := ?_
      _ ≤ _ := by gcongr
    simp only [Chamber.p, Year.p, Fin.val_zero]
    xpay c.z.pos []

end Voyage

/-! ### The period test

We use an arbitrary positive integral multiple of the
axial period.
-/

def chord (s : Stage) (N x : K) :=
  x * (2 * K.pi / (s.α^2 * s.cu * s.axial)) * N

def height (s : Stage) (N x : K) :=
  s.α^2 * s.cu * chord s N x

def raise (s : Stage) (N : K) (u : K4) (x : K) :=
  u + shift4 0 (chord s N x) 0

lemma lifts_height (s : Stage) (N : K) : Lifts (height s N) :=
  .mul (.const _) (.mul (.mul .id (.const _)) (.const _))

lemma lifts_raise (s : Stage) (N : K) (u : K4) : Lifts (raise s N u) := by
  refine LiftsOn.add (.const _) (.pi ?_)
  intro i
  fin_cases i
  · exact .const _
  · exact .mul (.mul .id (.const _)) (.const _)
  · exact .const _
  · exact .const _

@[simp] lemma raise_fixed (s : Stage) (N : K) (u : K4) (x : K) :
    raise s N u x 2 = u 2 := by simp [raise, shift4]

section
variable {G : Rest} (D : Decks c s G z j) (hu : u ∈ c.lowΩ s) (N x : K)
include D hu

lemma Decks.raise_low : raise s N u x ∈ c.lowΩ s :=
  (D.inside.shift u hu _ _ _ IntK.zero).1

omit D hu [Request] [Design] [Forecast] in
private lemma turns (y : K) : Ext.T.Glide.Turn (shift4 0 y 0 3) := by
  simp [Ext.T.Glide.Turn, shift4]

lemma Decks.tick_raise : c.tick s (raise s N u x) = c.tick s u :=
  D.kit.tick_shift hu.1 rfl (turns _)

lemma Decks.pen_raise :
    c.pen s (raise s N u x) = (skyAxis (height s N x)).turn.pos (c.pen s u) := by
  unfold raise
  rw [D.kit.pen_shift hu.1 rfl (turns _)]
  simp [Frame.t, Frame.z, shift4, Sky.turn, skyAxis]
  rw [Rotate.Iso.pos_az]
  funext i; fin_cases i <;> rfl

end

private lemma phase_avg [IntegrationTheory] (hs : s.Valid) {N : K} (hN : IntK N) (hN' : 0 < N)
    {q} (hq : IntK (q / s.axial)) (hne : q ≠ 0) :
    ∫ᶻ x, KC.phase (q * height s N x) ∂unitZ = 0 := by
  have h := hs.clk.axial_pos.ne'
  calc
    _ = ∫ᶻ x, KC.wave (q / s.axial * N * x) ∂unitZ := by
      refine integralZ_congr fun x _ => congrArg KC.phase ?_
      have hu : s.cu ≠ 0 := hs.frame.drift.cu_ne
      have ha : s.α ≠ 0 := (mon_pos _).ne'
      unfold height chord
      field_simp
    _ = _ := Panorama.integral_wave (hq.mul hN) (mul_ne_zero (div_ne_zero hne h) hN'.ne')

/-- Test the field at fixed location but sky rotating
along the axial direction; compare two spectator values. -/
def discTest (s : Stage) (N : K) (X : K4) (f : Strip Bool Axis) (b : Bool) (y : K) : KC :=
  ∫ᶻ x, f b (turn (height s N x) y, X) ∂unitZ

lemma normal_test [HullTheory] [IntegrationTheory] (s : Stage) (N X) :
    Hull.IsNormal (discTest s N X) := by
  have h := Hull.normal_kernel unitZ (id : Bool → Bool)
    (k := fun _ _ _ => 1) (u := fun _ y x => (turn (height s N x) y, X))
    (fun _ => .const _) (fun _ => .pair (.pi ?_) (.const _))
  · simp only [one_mul] at h
    exact h
  rintro (i|i)
  · fin_cases i
    · exact .const _
    · exact (LiftsOn.snd .id).post (lifts_height s N)
    · exact .const _
  · fin_cases i
    · exact .fst .id
    · exact .const _

namespace Voyage

variable (v : Voyage R c T z j)
include v

lemma tested [HullTheory] [IntegrationTheory] [BookTheory]
    (hl : Rot s b l) (hu : u ∈ c.lowΩ s) {N} (hN : IntK N) (hN' : 0 < N)
    (hd : d.size ≤ cap c) {f : Strip Bool Axis} (hf : tape R c l d f) (y : K) :
    discTest s N (c.pen s u) f true y = discTest s N (c.pen s u) f true 0 := by
  refine (Hull.mapElim hf (Hull.stable_eqAt true y true 0) (normal_test ..) ?_).2
  rintro _ ⟨m, f, hm, hf, rfl⟩ good
  refine ⟨(normal_test ..).good good, ?_⟩
  obtain ⟨alt, h⟩ := v.tune hl hu hd hm hf
  simp only [discTest, h, integralZ_mul_const_c]
  rcases alt with z | z | ⟨hard, -⟩
  · simp [z]
  · simp [z]
  · have laws := BookTheory.laws v.run.book v.run.stage
    rw [phase_avg v.run.stage hN hN' (laws.charge_mesh _).2 hard, zero_mul, zero_mul]

variable [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory] [WardTool]
variable (hl : Rot s b l)
include hl

lemma act_cov (hd : d.size ≤ cap c) (a : Sky) (y X) :
    Ward.act (scene R c T l (true, dial a y 0)) d X =
      Ward.act (scene R c T l (true, dial 0 y 0)) d (a.turn.pos X) := by
  have S := v.ready.law hl
  refine ((S.valid.law.compare S.valid).cov (i := phi) (i' := phi)
    ?_ ?_ (fun _ => S.scene_sym _) hd).act X
  · intro x
    rw [shift_phi_dial, shift_phi_dial]
    simpa [Draw.scene_sky, view] using v.ready.sync a
  · intro x
    rw [shift_phi_dial, shift_phi_dial]
    refine Draw.scene_cov v.ready.well ?_ _ _ _ _
    intro d _ m t
    rw [Amber.at_zero]
    rfl

lemma wave_wide :
    UniformZ c.silent.w (fun y : K × K4 =>
      (Ward.act (scene R c T l (Ward.shift phi (seat true) y.1))).eval (cap c) y.2) := by
  refine joint (f := fun i => (Ward.act (scene R c T l i)).eval (cap c)) ?_
  simp only [Series.eval, Finset.sum_apply]
  exact UniformZ.sum' fun d hd =>
    ((v.ward hl).wide (MI.mem_cap.mp hd)).act true

variable [HullTheory] [BookTheory]
variable (hu : u ∈ c.lowΩ s) {N} (hN : IntK N) (hN' : 0 < N)
include hu hN hN'

private lemma strain_silent (hd : d.size ≤ cap c) (y y' : K) :
    let f y x := Ward.act (scene R c T l (Ward.shift phi (seat true) y)) d (c.pen s (raise s N u x))
    integralZ unitZ (f y) = integralZ unitZ (f y') := by
  let f := fun t (z : (Axis → K) × K4) => Ward.act (scene R c T l (t, z.1)) d z.2
  have archive := v.ready.archive hl
  have hf : tape R c l d f :=
    (v.ward hl).tape_act v.ready.well.recordable archive.deck
      archive.script (v.thin hd)
  simp only [seat, shift_phi_dial, zero_add, v.decks.pen_raise hu, ← v.act_cov hl hd]
  have e := v.tested hl hu hN hN' hd hf
  exact (e y).trans (e y').symm

lemma silent : ∫ᶻ x, music R c T l (c.pen s (raise s N u x)) ∂unitZ = 0 := by
  let f y x :=
    (Ward.act (scene R c T l (Ward.shift phi (seat true) y))).eval (cap c) (c.pen s (raise s N u x))
  have eq : (fun y => integralZ unitZ (f y)) = fun _ => integralZ unitZ (f 0) := by
    funext y
    simp only [f, Series.eval, Finset.sum_apply]
    rw [integralZ_sum, integralZ_sum]
    exact Finset.sum_congr rfl fun d hd => v.strain_silent hl hu hN hN' (MI.mem_cap.mp hd) y 0
  have h := v.wave_wide hl
  calc
    _ = difZ (fun y => integralZ unitZ (f y)) 0 1 := by
      symm
      refine (hasDifZ_integralZ_finite_hol (fun _ _ => (h.fix_snd _).hol 0) ?_ ?_ 1).difZ
      · intro y _
        have g : Lifts fun x => c.pen s (raise s N u x) :=
          v.decks.kit.pen_rate.lifts.comp (lifts_raise s N u) (fun x _ => (v.decks.raise_low hu N x).1)
        exact (g.post (h.fix_fst y).lifts).mono (Set.subset_univ _)
      · exact ⟨_, Set.Subset.rfl⟩
    _ = _ := by rw [eq, difZ_const]

end Voyage

/-! ### Wing cutoff, locally

At points where the current can be non-negligible we
are on the belt (`lull`); this makes the cutoff constant
on a whole disc. We'll use this to dispense with the
cutoff derivative in a divergence calculation.
-/

section
open Cal

lemma wing_disc [ZoomTheory] [ArcTheory] [PlaneTheory] [ElemTheory]
    (hs : s.Valid) (h : Belt s u) {x} (hx : x ∈ disc 0 u) :
    wing s e (x 2) = wing s e (u 2) := by
  have g : Hol (fun z : K4 => wing s e (z 2)) (disc 0 u) :=
    ((uniform_wing s e).hol _).comp (Hol.id.apply _) (fun _ hz => (mem_disc.mp hz).apply 2)
  exact g.eqOn_disc_of_eventuallyEq (.const _) (wing_local hs h) hx

omit [Request] [Design] [Forecast] in
lemma div_price [ArcTheory] {f g : VF} {a : K} {p r : ℝ}
    (hf : Hol f (disc r u)) (hg : Hol g (disc r u))
    (h : ∀ x ∈ disc r u, Price p (f x - a • g x)) :
    Price (p-r) (Recovery.div f u - a • Recovery.div g u) := by
  simp only [Recovery.div, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Price.sum fun i _ => ?_
  let dir := Pi.single (M := fun _ : Fin 4 => K) i 1
  have pf := hf.apply i
  have pg := hg.apply i
  have pag := (Hol.const a).smul pg
  have nu : NearZ u (disc r u) := ⟨_, Set.Subset.rfl⟩
  change Price _ (difZ (fun x => f x i) u dir - a • difZ (fun x => g x i) u dir)
  rw [← (pg.atZ nu).difZ_const_smul, ← (pf.atZ nu).difZ_sub (pag.atZ nu), ← add_zero p]
  exact (pf.sub pag).price_difZ_disc (fun x hx => (h x hx).apply i) mem_disc_self
    (price_pi_iff.mpr fun k => by by_cases k=i <;> simp [*, dir, Price.one])

omit [Request] [Design] [Forecast] in
lemma div_uniform [ArcTheory] [FilterTheory] [TransferTheory] {f : VF} {w}
    (h : UniformZ w f) : UniformZ w (Recovery.div f) :=
  UniformZ.sum' fun i _ => (h.apply i).difZ_dir _

end

abbrev canvasWidth (s : Stage) := s.fy (s.v 209)
abbrev jac (c : Chamber) (s : Stage) (u : K4) := c.norm s * c.tick s u

section
variable {G : Rest} (D : Decks c s G z j) (hu : u ∈ c.lowΩ s)

lemma tow (V : VF) (x : K4) (i) :
    carry c s V x i =
      jac c s x • ∑ k, c.lower s x i k • V (c.pen s x) k := by
  rw [carry, Room.toPenB_apply]
  simp [jac, Matrix.mulVec, dotProduct, Algebra.smul_def]

include D hu

lemma Decks.jac_price : Price (-s.fy 5) (jac c s u) :=
  (D.kit.norm_price.mul (D.kit.tick_price hu.1)).mono (by xpay s.weight_pos [])

lemma Decks.tow_price {V : VF} {p} (h : Price p (V (c.pen s u))) :
    Price (p - s.fy 10) (carry c s V u) := by
  refine price_pi_iff.mpr fun i => ?_
  rw [tow]
  refine ((D.jac_price hu).smul (Price.sum fun k _ =>
    ((D.kit.lower_price hu.1).entry i k).smul (h.apply k))).mono ?_
  have : -s.fy 10 ≤ -s.fy 5 + s.fy (-1) := by xpay s.weight_pos []
  linarith

lemma Decks.disc_low : disc (canvasWidth s) u ⊆ c.lowΩ s :=
  (disc_anti (by xpay s.weight_pos [])).trans (D.inside.span.thick u hu)

lemma Decks.tow_hol [ArcTheory] {V : VF} (h : UniformZ c.silent.w V) :
    Hol (carry c s V) (disc (canvasWidth s) u) := by
  have fee : s.fee ≤ canvasWidth s := by xpay s.weight_pos []
  have k := D.kit
  have jac : Hol (jac c s) (disc (canvasWidth s) u) :=
    (Hol.const _).mul ((k.tick_adapted.mono fee).hol u hu.1)
  have shift : Hol (fun x => V (c.pen s x)) (disc (canvasWidth s) u) := by
    have m := D.ticket.blank
    refine (h.hol _).comp ((k.pen_rate.toAdapted.mono fee).hol u hu.1)
      ((k.pen_rate.mapsTo_disc hu.1 m.w_pos.le).mono_left (disc_anti ?_))
    rw [m.w]
    xpay s.weight_pos [D.ticket.currency.advance, D.ticket.currency.future]
  refine hol_pi_iff.mpr fun i => ?_
  simp_rw [tow]
  exact jac.smul (Hol.sum fun k' _ =>
    (((k.lower_adapted.mono fee).entry i k').hol u hu.1).smul (shift.apply k'))

end

/-! ### Metric and current in the call -/

open Cal EE.Spot

abbrev billow (g h : MF) : VF := boundary (Raw.vol g) g h

section
omit [Request] [Design] [Forecast]

lemma billow_congr {g g' h h' : MF}
    (eg : g =ᶠ[hood u] g') (eh : h =ᶠ[hood u] h') :
    billow g h u = billow g' h' u := by
  have dos {f f' : MF} (e : f =ᶠ[hood u] f') :
      f u = f' u ∧ dm f u = dm f' u := by
    constructor
    · obtain ⟨_, hz⟩ := e
      exact hz mem_disc_self
    ext i j k : 2
    exact difZ_congr (e.mono fun x hx => congrArg (fun M : KM => M j k) hx) _
  rw [billow, billow, boundary, boundary, Raw.vol, Raw.vol,
    (dos eg).1, (dos eg).2, (dos eh).1, (dos eh).2]

lemma nice_mat {g : MF} (h : HolAt g u) : niceM g u :=
  fun i j => (h.apply i).apply j

lemma sign_patch {g : MF} {p} (h : Raw.Patch p g u) : (g u).det.re < 0 := by
  simpa using h.pos

lemma metric_patch {g : MF} {p} (h : Raw.Patch p g u) : IsMetricAt g u where
  nice := nice_mat (h.hol.atZ ⟨_, Set.Subset.rfl⟩)
  eventually_isSymm := ⟨p, h.symm⟩
  det_ne := by
    intro e
    have := sign_patch h
    simp [e] at this

variable [ArcTheory] [FilterTheory] [TransferTheory]
variable {V S : Type} [AddCommGroup V] [Module K V] [Prices V] [Arcs V] [Cart V]
  [Reps V S] [AddCommGroup S] [Module ℝ S] [RepsCart V S]

lemma front_dif {f : K × K4 → V} {w} (h : UniformZ w f) :
    UniformZ w (fun x => difZ (fun y => f (y, x)) 0 1) := by
  have eq (x : K4) : difZ (fun y => f (y, x)) 0 1 = difZ f (0, x) (1, 0) := by
    simpa using (difZ_line (f := f) (x := (0, x)) (v := (1, 0)))
  simp_rw [eq]
  exact (h.difZ_dir _).fix_fst _

end

section
variable [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory]

namespace Voyage

variable (v : Voyage R c T z j)
include v

lemma studio_patch (t x) : Raw.Patch c.silent.w (take R c T t).g0 x :=
  let k := v.dry t
  v.ready.mint.patch k.fine k.warm k.sym x

variable (hl : Rot s b l)
include hl

lemma dotG_wide [ArcTheory] [TransferTheory] [FilterTheory] :
    UniformZ c.silent.room (dotG R c T l) := by
  refine front_dif (f := fun y => (scene R c T l (Ward.shift phi (seat true) y.1)).g0 y.2) ?_
  refine joint (f := fun i => (scene R c T l i).g0) ?_
  simp only [Studio.Take.g0, Series.eval, Finset.sum_apply]
  exact UniformZ.sum' fun _ hd => (v.ready.law hl).valid.fine.g_uniform (MI.mem_cap.mp hd) true

lemma dotG_sym [ArcTheory] (x) : (dotG R c T l x).IsSymm := by
  let A := (Matrix.transposeLinearEquiv (Fin 4) (Fin 4) KC KC).toLinearMap
  change A (dotG R c T l x) = dotG R c T l x
  rw [dotG, gdot v hl]
  refine (Posting.map _ (A.restrictScalars K)).trans (Posting.congr fun _ hd m => ?_)
  rw [LinearMap.restrictScalars_apply, map_smul]
  exact congrArg _ (v.ready.harvest.sym (v.ready.seeds hd m)
    (fun e i => v.ready.bundle.sym _ _ _ _ hd) x)

variable [WardTool]

lemma wind_wide : UniformZ c.silent.w (wind R c T l) := by
  unfold wind Series.eval
  refine UniformZ.sum fun _ hd => ?_
  exact ((v.ward hl).wide (MI.mem_cap.mp hd) |>.B phi true).fix_fst _

lemma music_wide [ArcTheory] [TransferTheory] [FilterTheory] :
    UniformZ c.silent.w (music R c T l) :=
  front_dif (f := fun y => (Ward.act (scene R c T l (Ward.shift phi (seat true) y.1))).eval (cap c) y.2)
     (v.wave_wide hl)

lemma actual : Ward.Actual (scene R c T l) (Studio.slope c.z) :=
  (v.ward hl).actual (Studio.slope_pos _).le
    (v.ready.law hl).scene_sym (fun _ => v.ready.mint.paid (v.warm hl _))

end Voyage

end

lemma Voyage.weight (_v : Voyage R c T z j) : 0 < s.weight := s.weight_pos

/-- `spend v`, with voyage `v`, checks cross-era fee inequalities. -/
scoped macro "spend " v:term:max : tactic =>
  `(tactic|
    ((try simp only [Chamber.p, Year.p, Year.cheap, Fin.val_zero])
     xpay ($v).weight [($v).ready.currency.advance, ($v).ready.currency.future]))

abbrev burst (s : Stage) := s.fy (s.v 231.4)
abbrev score (s : Stage) := 2 * burst s

namespace Voyage

variable (v : Voyage R c T z j)
include v

lemma tail : 120 * c.p ≤ Ward.tail c.silent (Studio.slope c.z) := by
  rw [Ward.tail, v.ready.mint.cap]
  spend v

variable [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory]
variable [WardTool] (hl : Rot s b l)
include hl

lemma chorus {p} (hp : p ≤ 40.65 * c.p) (hf : Raw.PriceOn (c.lowTrail s) p (take R c T true).F)
    {x} (hx : x ∈ c.lowTrail s) :
    Price (p + score s) (music R c T l x
      - EE.pair ((take R c T true).F x) (dotG R c T l x) - Recovery.div (wind R c T l) x) := by
  have he (θ) : Price p ((scene R c T l (seat true)).E (θ, x)) := by
    rw [seated]
    exact ((v.run.grant.window (take R c T true) (v.dry _) p hf).2 (θ, x) hx).mono
      (le_min le_rfl (hp.trans (by spend v)))
  have w := (v.actual hl).ward v.ready.mint.premium phi (seat true) he
  rw [seated] at w
  refine w.mono (le_min ?_ ?_)
  · exact (add_le_add_left hp _).trans (le_trans (by spend v) v.tail)
  · rw [add_assoc]; gcongr; spend v

end Voyage

/-! ### Matching currents

The other meter calculation is still required:
playback of the **bare** raw Ward term must give
the boundary current of the played metric and tint.
`Sail` isolates the approximation and width needed
from that calculation. We include a width of the
full playback current too (here without wing multiplier).
-/

structure Sail (R : Drive s b) (c : Chamber) (T : Tree (Stamp c) b)
    (l : b.Wave → K) : Prop where
  wide (e : ℤˣ) : UniformZ (canvasWidth s) (sent R c (T.theta l e))
  bare (e : ℤˣ) : Price (110 * c.p) (sent R c (R.bare T.g l e)
    - billow (sent R c (T.g e)) (tint s (cap c) R.speed T l e))

section
variable (R c T l e)

abbrev current := sent R c (breeze s T l e)

lemma current_cut (u) : current R c T e l u = wing s e (u 2) • sent R c (T.theta l e) u := by
  unfold sent
  rw [← send_smul]
  exact send_congr fun _ _ _ _ _ _ => rfl

end

lemma Sail.current_wide [ElemTheory] [RawTheory] (k : Sail R c T l) (e) :
    UniformZ (canvasWidth s) (current R c T e l) := by
  rw [funext (current_cut R c T e l)]
  refine UniformZ.smul ?_ (k.wide _)
  apply UniformZ.mono _ (show 0 ≤ canvasWidth s by xpay s.weight_pos [])
  exact (uniform_wing ..).comp (.apply .id _) (fun _ _ hx => (mem_disc.mp hx).apply _)

namespace Voyage

variable [IntegrationTheory] [GenericTheory] [RawTheory] [GhostTheory]
variable [ArcTheory] [TransferTheory] [FilterTheory] [WardTool]
variable (v : Voyage R c T z j) (hl : Rot s b l)
include v hl

omit [ArcTheory] [TransferTheory] [FilterTheory] in
lemma rowing :
    Price (120 * c.p) (wind R c T l - billow (take R c T true).g0 (dotG R c T l)
      - (Ward.bonus (scene R c T l) phi (seat true)).eval (cap c)) := by
  have a := (v.actual hl).bare phi (seat true)
  rw [seated] at a
  rw [Ward.bonus, Series.eval_sub, wind, sub_sub_sub_cancel_left]
  exact a.mono v.tail

variable [ZoomTheory] [EE.Theory] [HullTheory]
variable (k : Sail R c T l)
include k

lemma match_final (hu : u ∈ c.lowΩ s) (hf : Far s e u) :
    Price (110 * c.p) (sent R c (T.theta l e) u - carry c s (wind R c T l) u) := by
  let Bg := billow (take R c T true).g0 (dotG R c T l)
  have eq : billow (sent R c (T.g e)) (tint s (cap c) R.speed T l e) u = carry c s Bg u := by
    have m := v.studio_patch true (c.pen s u)
    refine Eq.trans ?_ (carry_B v.decks.kit hu.1 (sign_patch m) (metric_patch m)
      (nice_mat ((v.dotG_wide hl).holAt _)) (.of_forall (v.dotG_sym hl)))
    apply billow_congr
    · filter_upwards [v.decks.hood_low hu, v.decks.lane_lt hf] with x hx hy
      exact (v.post_final hx hy).symm
    · filter_upwards [v.decks.hood_low hu, v.decks.lane_lt hf] with x hx hy
      exact (v.gdot_final hl hx hy).symm
  have th : sent R c (T.theta l e) u =
      sent R c (R.bare T.g l e) u + sent R c (rotor R c T l e) u := by
    rw [funext (v.theta l e)]
    exact send_add _ _ _ _ _ _
  rw [th, v.sent_rotor hl ⟨hu, half_of_far hf⟩]
  have a := (k.bare e).apply u
  rw [Pi.sub_apply, eq] at a
  have b := v.decks.tow_price hu ((v.rowing hl).apply _)
  rw [carry, Pi.sub_apply, Pi.sub_apply, map_sub, map_sub] at b
  have p := a.sub (b.mono (by spend v))
  rw [← carry, ← carry, ← carry] at p
  rw [sub_sub_eq_add_sub, ← add_sub_right_comm, sub_sub_sub_cancel_right] at p
  exact p

variable [PlaneTheory] [BookTheory] [ElemTheory]

lemma velocity (hu : u ∈ c.lowΩ s) (x) (hx : x ∈ disc (canvasWidth s) u) :
    Price (42 * c.p) (current R c T e l x - wing s e (u 2) • carry c s (wind R c T l) x) := by
  have hx' := v.decks.disc_low hu hx
  rw [current_cut]
  rw [← sub_add_sub_cancel _ (wing s e (x 2) • carry c s (wind R c T l) x)]
  refine Price.add ?_ ?_
  · rw [← smul_sub]
    by_cases h : wing s e (x 2) = 0
    · rw [h, zero_smul]; exact Price.zero
    exact ((price_wing ..).smul (v.match_final hl k hx' (wing_far v.run.stage h))).mono (by spend v)
  · by_cases h : Belt s x
    · have hd : u ∈ disc 0 x := by
        rw [mem_disc, ← neg_sub]
        exact (mem_disc.mp (disc_anti (by spend v) hx)).neg
      rw [wing_disc v.run.stage h hd, sub_self]
      exact Price.zero
    · rw [← sub_smul]
      exact (((price_wing ..).sub (price_wing ..)).smul
        (v.decks.tow_price hx' (v.lull hl hx' h))).mono (by spend v)

lemma pulse (hu : u ∈ c.lowΩ s) :
    Price (42 * c.p - canvasWidth s) (Recovery.div (current R c T e l) u -
      (wing s e (u 2) * jac c s u) • Recovery.div (wind R c T l) (c.pen s u)) := by
  have h := v.wind_wide hl
  have un := v.decks.tow_hol hu h
  have z := div_price ((k.current_wide e).hol u) un (v.velocity hl k hu)
  rw [div_carry v.decks.kit hu.1 (V := wind R c T l) (fun i => (h.holAt _).apply i)] at z
  rwa [mul_smul]

omit [TransferTheory] [FilterTheory] [WardTool] [ZoomTheory] [EE.Theory] [HullTheory] k
  [BookTheory] [ElemTheory] in
lemma split (hu : u ∈ c.lowΩ s) :
    balance s (cap c) R.speed T l e (c.carry s (take R c T true).F) u =
      (wing s e (u 2) * jac c s u) • EE.pair ((take R c T true).F (c.pen s u)) (dotG R c T l (c.pen s u))
        + Recovery.div (current R c T e l) u := by
  have hg : wing s e (u 2) • tint s (cap c) R.speed T l e u =
      wing s e (u 2) • c.pullG s (dotG R c T l) u := by
    by_cases h : wing s e (u 2) = 0
    · simp [h]
    · rw [dotG, v.gdot_final hl hu (wing_far v.run.stage h)]
  have smul (p q : KM) (k : K) : EE.pair p (k • q) = k • EE.pair p q := by
    simp [EE.pair, Finset.smul_sum]
  rw [balance, hg, smul, pair v.decks.kit hu.1, ← mul_smul]

variable {p : ℝ} (hp : p ≤ 40.65 * c.p) (hf : Raw.PriceOn (c.lowTrail s) p (take R c T true).F)
include hp hf

lemma earned (hu : u ∈ c.lowΩ s) :
    Price (p + burst s) ((wing s e (u 2) * jac c s u) • music R c T l (c.pen s u) -
      balance s (cap c) R.speed T l e (c.carry s (take R c T true).F) u) := by
  have ow : Price (p + burst s) ((wing s e (u 2) * jac c s u) •
      (music R c T l (c.pen s u) - EE.pair ((take R c T true).F (c.pen s u)) (dotG R c T l (c.pen s u))
        - Recovery.div (wind R c T l) (c.pen s u))) := by
    refine (((price_wing ..).mul (v.decks.jac_price hu)).smul
      (v.chorus (x := c.pen s u) hl hp hf hu.2)).mono ?_
    · rw [add_left_comm _ p]
      gcongr
      spend v
  have too : p + burst s ≤ 42 * c.p - canvasWidth s :=
    (add_le_add_left hp _).trans (by spend v)
  rw [smul_sub, smul_sub] at ow
  have both := ow.sub ((v.pulse (e := e) hl k hu).mono too)
  rw [sub_sub_sub_cancel_right, sub_sub] at both
  rw [v.split hl hu]
  exact both

/-- Ward gain for each rotational test.
The divergence term is for the full current
(including its wing factor). -/
theorem gain [Logic.Theory] (e) (u) (h : u ∈ strip s) (N) (hN : IntK N) (hN' : 0 < N) :
    Price (p + s.fy (s.v 231.4))
      (axial s N (balance s (cap c) R.speed T l e (c.carry s (take R c T true).F)) u) := by
  let f := balance s (cap c) R.speed T l e (c.carry s (take R c T true).F)
  let a := wing s e (u 2) * jac c s u
  let x := raise s N u
  let y := fun z => c.pen s (x z)
  have hu := v.decks.strip_low h
  have hx z : x z ∈ c.lowΩ s := v.decks.raise_low hu N z
  have rot z : wing s e (x z 2) * jac c s (x z) = a := by
    simp [x, a, jac, v.decks.tick_raise hu]
  have lx : Lifts x := lifts_raise ..
  have ly : Lifts y := v.decks.kit.pen_rate.lifts.comp lx (fun z _ => (hx z).1)
  have lf : Lifts fun z => f (x z) := by
    have eq z : f (x z) = a • EE.pair ((take R c T true).F (y z)) (dotG R c T l (y z)) +
        Recovery.div (current R c T e l) (x z) := by
      rw [← rot z]
      exact v.split hl (hx z)
    simp_rw [eq]
    have lF := ly.post (wide_F v.ready.well.works (v.dry true).fine).lifts
    have ld := ly.post (v.dotG_wide hl).lifts
    exact .add (.smul (.const _) (.sum fun i _ => .sum fun j _ =>
      (lF.entry i j).mul (ld.entry i j))) (lx.post (div_uniform (k.current_wide e)).lifts)
  have eq0 : ∫ᶻ z, a • music R c T l (y z) ∂unitZ = 0 := by
    rw [integralZ_smul, v.silent hl hu hN hN', smul_zero]
  change Price _ (∫ᶻ z, f (x z) ∂unitZ)
  rw [← sub_zero (∫ᶻ z, f (x z) ∂unitZ), ← eq0, ← integralZ_sub]
  rw [← zero_add (p + _)]
  refine price_integralZ_finite (by rw [unitZ_mass]; exact Price.one)
    ((lf.sub (.smul (.const _) (ly.post (v.music_wide hl).lifts))).mono (Set.subset_univ _))
    (fun z _ => ?_)
  rw [← rot z]
  rw [← neg_sub]
  exact (v.earned (e := e) hl k hp hf (hx z)).neg

end Voyage

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Pay
