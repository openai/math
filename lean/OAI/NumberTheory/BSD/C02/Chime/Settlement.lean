module

public import OAI.NumberTheory.BSD.C02.Chime.Glass
public import OAI.NumberTheory.BSD.C02.Chime.API
public import OAI.NumberTheory.RankCircuits.Aero.Notes
public import OAI.NumberTheory.RankCircuits.Aero.Hand
import OAI.NumberTheory.BSD.C02.Fiscal.Nonarch

/-!
# Assets of a configuration

Convert a cash-payload fiscal configuration to a fixed-temperature asset.
Records go to stamps. Sensors are exactly masks; size zero is asymptotically
a stamp via Newton decoding. Matrices have the two-sided bounds of Fiscal.

On good configurations we have in particular uniform two-sided bounds by zero
and (full record plus constant). Validity guarantees uniform cost bounds by zero
and a real constant: for nonnegativity, retain the record part, which sums over
labels to a nonzero tensor.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.RankCircuits (Band Sensor Record)
open OAI.NumberTheory.RankCircuits.Bose OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.ExtendedRiemannHypothesis Filter OAI.NumberTheory.RankCircuits.Chip NumberField
open scoped Classical

namespace OAI.NumberTheory.BSD.C02

open Chime

variable {K L α β : Type} [Field K] [Field L]

namespace Mill.Lens

variable (R : Counter L) (σ : K →+* L) (t : ℕ+) {z : Sensor K α}

abbrev low (t : ℕ+) (z : Sensor K α) := (down z).pair t
abbrev high (t : ℕ+) (z : Sensor K α) := (up z).pair t
abbrev image (σ : K →+* L) (z : Sensor K α) : α → L := fun i => σ (z.read i)

lemma below (h : 0 ≤ z.size) :
    (down z).depth < (up z).depth ∨ down z = up z := by
  rcases h.eq_or_lt with h | h
  · exact .inr (by simp [down,up,Sensor.plus,Sensor.minus,← h])
  · exact .inl ((neg_neg_of_pos (mul_pos h z.band.pos)).trans (mul_pos h z.band.pos'))

lemma low_le (h : 0 ≤ z.size) : Low (low t z) (high t z) :=
  Bell.Shot.low (below h) t

lemma image_le (z : Sensor K α) (i) : R.v (image σ z i) ≤ 1 :=
  ultraval R.P.ultra σ (z.read i).property

lemma ridge (h : 0 ≤ z.size) :
    rho (scene.core z.plus) (scene.core z.minus) = 2*z.size := by
  rw [rho,Site.dist_prod₂]
  change √(dist z.plus z.minus ^ 2 + dist (0 : scene.Y) 0 ^ 2) = _
  rw [dist_self, sq (0:ℝ), zero_mul, add_zero, Real.sqrt_sq dist_nonneg,Real.dist_eq,
    show z.plus - z.minus = 2 * z.size by unfold Sensor.plus Sensor.minus; ring]
  exact abs_of_nonneg (by positivity)

lemma pulse_eq (h : 0 ≤ z.size) :
    pulse R.P (low t z) (high t z) = normal t z := by
  simp only [pulse, R.metric,ridge h,hingeCost,normal,wire]
  rcases h.eq_or_lt with h | h
  · simp [← h]
  congr 5; field_simp; ring

lemma sensor (h : 0 ≤ z.size) :
    R.make (Settle.sensor σ z t).toDevice = R.glass (low t z) (high t z) (image σ z) := by
  rw [Counter.glass,pulse_eq R t h,scope, ← mint_bonus]
  refine mint_eq (.refl _) (fun _ _ _ h => h) ?_ ?_
  · rintro ⟨j,k⟩
    change _ = (scopeDev ..).val (j,k)
    rw [scope_val]
    ext
    simp [pascal,image]
  · intro i
    simp [Settle.sensor, plusScore, minusScore, scopeDev, neg_div]

end Mill.Lens

open Mill

namespace Chime.Counter

def Thermal (R : Counter L) (t : ℕ+) (l : L → ℝ) :=
  ∀ x, Real.log (R.v x) = l x / t

local notation "Tab" => Config (Objects.cash K) scene K

variable (R : Counter L) (σ : K →+* L) (t : ℕ+)

def basket : Tab α →+ Ledger R.mkt α where
  toFun x :=
    (x.records.map (fun r => R.make (Settle.record L r).toDevice)).sum +
    ((x.sensors.map (fun z => R.make (Settle.sensor σ z t).toDevice)).sum +
     (x.matrices.map (fun z => R.make (Settle.invoice σ z t).toDevice)).sum)
  map_zero' := by simp
  map_add' _ _ := by simp; ac_rfl

lemma make_settle (x : Tab α) :
    R.make (settle σ x t).toDevice = R.basket σ t x := by
  have h (l : List (Bell.Dev (α → L))) :
      R.make (l.foldr Bell.Dev.times (Bell.Dev.pure 1)).toDevice =
      (l.map (fun d => R.make d.toDevice)).sum := by
    induction l with
    | nil => rfl
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons,← ih]
      exact mint_prod ..
  rw [settle,h]
  simp only [List.map_append,List.map_map,List.sum_append,add_assoc]
  simp only [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  rfl

lemma basket_sensor (z : Sensor K α) :
    R.basket σ t (Config.sensor z) = R.make (Settle.sensor σ z t).toDevice := by simp [basket]

lemma basket_invoice (z : Invoice (.cash K) α) :
    R.basket σ t (Config.invoice z) = R.make (z.device t σ) := by simp [basket]

lemma basket_glass {z : Sensor K α} (h : 0 ≤ z.size) :
    R.basket σ t (Config.sensor z) = R.glass (Lens.low t z) (Lens.high t z) (Lens.image σ z) := by
  rw [basket_sensor,Lens.sensor R σ t h]

lemma basket_mask (b : Band) (f : α → 𝓞 K) (c : ℝ) :
    R.basket σ t (Config.mask b f c 0) =
      R.glass ⟨scene.core c,0⟩ ⟨scene.core c,0⟩ (fun i => σ (f i)) := by
  rw [Config.mask,basket_glass R σ t (by simp)]
  simp [Lens.low,Lens.high,Bell.Shot.pair,Sensor.plus,Sensor.minus]

def root (x : Tab α) : RankCircuits.Config scene K α :=
  ⟨x.records,0⟩

variable [Finite α]

lemma make_record (x) (f : α → β) :
    R.make (tokenDev L x f) = stamp R.mkt x f := R.make_token ..

lemma basket_record (x) (f : α → β) :
    R.basket σ t (Config.record x f) = stamp R.mkt x f := by
  cases isEmpty_or_nonempty α
  · exact R.items_eq ..
  simp [basket]
  exact (R.make_record ..).trans (stamp_congr _ (fun _ _ => Quotient.eq))

lemma basket_pull [Finite β] (f : β → α) (x) :
    R.basket σ t (Config.pull f x) = pre f (R.basket σ t x) := by
  cases isEmpty_or_nonempty β
  · exact R.items_eq ..
  have : Nonempty α := Nonempty.map f inferInstance
  induction x using Config.induction_on with
  | zero => simp
  | add x y h k => simp [h,k]
  | record => simp [basket_record]
  | mask =>
    rw [Config.pull_mask,Config.mask,Config.mask,basket_sensor,basket_sensor,
      make,make,pre_mint]
    exact mint_eq (.refl _) (fun _ _ _ h => h) (fun _ => rfl)
      (fun i => by simp [Lens.plusScore,Lens.minusScore,Lens.normal])
  | matrix =>
    rw [Config.pull_matrix,Config.matrix,Config.matrix,basket_invoice,basket_invoice,
      make,make,pre_mint]
    rfl

lemma basket_matrix (z : Invoice (.cash K) α) (h : z.size = 0) :
    R.basket σ t (Config.invoice z) = stamp R.mkt (scene.core z.center) z.read := by
  rw [basket_invoice, ← R.make_record]
  exact same (z.same_zero _ _ _ h)

lemma root_part (x : Tab α) :
    ∃ z, R.basket σ t x = notes R.mkt (root x) + z := by
  have h (r : Record scene α) :
      R.make (Settle.record L r).toDevice = stamp R.mkt r.site (Quotient.mk r.eqv) :=
    R.make_record ..
  simp only [basket, AddMonoidHom.coe_mk, ZeroHom.coe_mk,h]
  exact ⟨_,rfl⟩

lemma basket_held {x : Tab α} {p} {f : α → β} (h : x.Holds p f) :
    Hand (R.basket σ t x) (stamp R.mkt p f) := by
  cases isEmpty_or_nonempty α
  · exact R.items_eq ..
  obtain ⟨z,hz⟩ := R.root_part σ t x
  rw [hz]
  apply Hand.more
  exact (stock_notes _).free (stock_stamp ..) (held h)

variable [Nonempty α]

lemma sensor_bounds {z : Sensor K α} (h : 0 ≤ z.size) :
    0 ≤ R.basket σ t (Config.sensor z) ∧
      R.basket σ t (Config.sensor z) ≤ stamp R.mkt (scene.core z.plus) z.read := by
  rw [R.basket_glass σ t h]
  have a := Lens.low_le t h
  refine ⟨R.glass_nn a _, (R.glass_stamp a ?_ (Lens.image_le R σ z)).trans (stamp_mono _ ?_)⟩
  · exact div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg h z.band.pos.le)) (by positivity)
  · exact fun _ _ e => by unfold Lens.image; rw [e]

lemma full_stamp (p) (f : α → β) :
    stamp R.mkt p f ≤ stamp R.mkt 0 id +
      coin (rho 0 p * Real.log (Nat.card (Set.range f))) :=
  (R.move_stamp ..).trans (add_le_add (stamp_mono _ (fun _ _ => congrArg f)) le_rfl)

omit [Nonempty α] in
lemma bounds {x : Tab α} (hx : x.Good) :
    ∃ b : ℝ, ∀ᶠ t in divF, ∀ R : Counter L,
      0 ≤ R.basket σ t x ∧ R.basket σ t x ≤ stamp R.mkt 0 id + coin b := by
  cases isEmpty_or_nonempty α
  · exact ⟨0, .of_forall fun _ R => ⟨(R.items_eq ..).le, (R.items_eq ..).le⟩⟩
  induction x using Config.induction_on with
  | zero =>
    refine ⟨0, .of_forall fun _ _ => ?_⟩
    rw [map_zero,map_zero,add_zero]
    exact ⟨le_rfl, (stock_stamp ..).pos⟩

  | add x y h k =>
    obtain ⟨a,ha⟩ := h (Config.good_add.mp hx).1
    obtain ⟨b,hb⟩ := k (Config.good_add.mp hx).2
    refine ⟨a+b, ?_⟩
    filter_upwards [ha,hb] with t h k R
    rw [map_add,map_add]
    refine ⟨add_nonneg (h R).1 (k R).1, (add_le_add (h R).2 (k R).2).trans ?_⟩
    rw [add_add_add_comm]
    exact add_le_add (stock_stamp ..).clone le_rfl
  | record =>
    simp only [basket_record]
    exact ⟨_, .of_forall fun _ R => ⟨(stock_stamp ..).pos, R.full_stamp ..⟩⟩
  | mask =>
    exact ⟨_, .of_forall fun t R =>
      let h := R.sensor_bounds σ t (Config.good_sensor.mp hx)
      ⟨h.1, h.2.trans (R.full_stamp ..)⟩⟩
  | matrix v f c s =>
    let z : Invoice (.cash K) α := ⟨v,f,c,s⟩
    refine ⟨rho 0 z.row * Real.log (Nat.card (Set.range f)) +
      z.size*(2*Cash.a v + 2*Cash.b v), ?_⟩
    filter_upwards [Cash.eventually_regular v] with t h R
    rw [Config.matrix,basket_invoice]
    obtain ⟨h,k⟩ := z.cashBounds R.P σ t (Config.good_matrix.mp hx) (R.pair ..) h
    have l := R.make_le.mpr h
    have u := R.make_le.mpr k
    rw [R.make_record] at l
    refine ⟨(stock_stamp ..).pos.trans l, u.trans ?_⟩
    rw [make,mint_bonus, ← make, make_record,map_add, ← add_assoc]
    exact add_le_add (R.full_stamp ..) le_rfl

omit [Nonempty α] in
lemma eventually_nn {x : Tab α} (hx : x.Good) :
    ∀ᶠ t in divF, ∀ R : Counter L, 0 ≤ R.basket σ t x :=
  (bounds σ hx).choose_spec.mono fun _ h R => (h R).1

lemma cost_bounds {x : Tab α} (hx : x.Valid) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ t in divF, ∀ R : Counter L,
      0 ≤ cost (R.basket σ t x) ∧ cost (R.basket σ t x) ≤ b := by
  obtain ⟨b,h⟩ := bounds σ hx.good
  refine ⟨max 0 b, le_max_left .., ?_⟩
  filter_upwards [h] with t h R
  constructor
  · refine (cost_notes (x:=root x) hx.sep).trans (cost_mono (Hand.use ?_ (h R).1))
    obtain ⟨z,hz⟩ := R.root_part σ t x
    rw [hz]
    exact (stock_notes _).hand.more
  · refine (cost_mono (h R).2).trans ?_
    rw [cost_coin,R.cost_single,zero_add]
    exact EReal.coe_le_coe_iff.mpr (le_max_right ..)

lemma mask_le (b : Band) (f : α → 𝓞 K) (c) :
    R.basket σ t (Config.mask b f c 0) ≤ stamp R.mkt (scene.core c) f := by
  simpa [Sensor.plus] using (R.sensor_bounds σ t (z:=⟨b,f,c,0⟩) le_rfl).2

lemma mask_recover (b : Band) (f : α → 𝓞 K) (c) (l : L → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in divF, ∀ R : Counter L, R.Thermal t l →
      stamp R.mkt (scene.core c) f ≤ R.basket σ t (Config.mask b f c 0) + coin ε := by
  let g := Set.rangeFactorization f
  let := Fintype.ofFinite (Set.range f)
  let z (i : Set.range f) := σ i.val
  have h : ∀ᶠ t : ℕ+ in divF, ∀ i, l (delta z i) / t ≤ ε :=
    eventually_all.mpr fun i => ((tendsto_const_nhds (x:=l (delta z i))).div_atTop tendsto_real).eventually
      (ge_mem_nhds he)
  filter_upwards [h] with t ht R hr
  let p : Pair Site := ⟨scene.core c,0⟩
  have hz : Function.Injective z := fun _ _ e => Subtype.ext (Subtype.ext (σ.injective e))
  have hs : Low (soften p ε) p := .inl (neg_lt_zero.mpr he)
  have h' (i) : Real.log (R.v (delta z i)) - Nat.card (Set.range f) * p.score ≤ ε := by
    simpa [hr _,p] using ht i
  rw [basket_mask]
  refine (stamp_mono (g:=g) _ (fun _ _ => congrArg Subtype.val)).trans ?_
  simpa [pulse,p,soften,hingeCost] using! R.decode le_rfl g hz
    (fun i => ultraval R.P.ultra σ i.val.property) h' hs

end Chime.Counter
end OAI.NumberTheory.BSD.C02
