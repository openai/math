module

public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Close.Core
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.RunAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearAPI
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.DSS.Regularity
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
public meta import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price.Lex
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Est.CalcEstPower
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Gauge.Dom.CalcDomPow
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcEvRW
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSatBounds
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ev
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.Gear.SolveGearReg
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcSpillover

/-!
# Cost cones

Methods for working with the cost estimates of Core. In particular:

* `OnBudget p f r`: charged cost up to subpower. Here `p` (typically a cone)
  defines cost bounds internally. External and internal formulations interconvert
  with some slack (test with all positive powers as losses).
* `Early p f`: even power gain with respect to the correction budget.
  We can sum subpower-many terms even without assuming a specific power gain.
  This flexibility is useful for statistical residuals.
* The `H` and `F` APIs: linear combinations, interpolation, `est` rules.
  They use Gear and apply in particular to scalar or tensor fields.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First

set_option autoImplicit false

open scoped Accelerate FastAdditive FastGear

public section
noncomputable section

namespace Close
open scoped Est EvRW StableAttractors.Price

attribute [local instance] Run.curr

theorem m_big [Cut] : 1000000 ≤ m := by
  price only [Cut.hM, show 10^6 * Cut.M ≤ baseReg from Cut.hm]

/-- Shorthand to discharge arithmetic side conditions. Particularly
regularity parameters in the estimates. -/
scoped macro "priced" : term => `(by price only)

/-- Regularity levels have the requisite room: arithmetic from largeness of `m`. -/
scoped macro "roomy" : term => `(by price only [m_big])

theorem rad_eq : radExp = -1 - 1e-12 := rfl

theorem beta_info [Cut] : 0 < β ∧ β * (m+1) = 1e-18 ∧ β ≤ 1e-18 ∧ Uexp = 1+β := by
  unfold β Uexp
  price only [m_big]

theorem powN_pos [Trial] (x : ℝ) : 0 < powN x := Real.rpow_pos_of_pos freq_pos _

theorem powN_mono [Trial] {x y : ℝ} (h : x ≤ y) : powN x ≤ powN y :=
  Real.rpow_le_rpow_of_exponent_le one_lt_freq.le h

theorem powN_dom [Run] {a b : ℝ} (h : a ≤ b) : N.g.Dom (powN a) (powN b) :=
  (N.pow_mag a).bd.mono h |>.dom

theorem cost_mul [Run] {a : ℋ ℝ} (ha : N.Bd 0 a) (b : ℋ ℝ) : N.g.Dom (a*b) b := by
  refine (ha.dom.mul (Gauge.Dom.refl (a := b))).congr_right ?_
  evt []
  rw [Real.rpow_zero, one_mul]

theorem N_eq [Run] : Ev (N.val = freq) := Ev.all rfl

/-- Fix a small subpower loss by saturation. -/
theorem take_loss [Run] (P : ℋ (ℝ → Prop))
    (h : ∀ e : ℝ, 0 < e → Ev (P (powN e))) :
    ∃ r : ℋ ℝ, Ev (1 ≤ r) ∧ N.Bd 0 r ∧ Ev (P r) := by
  obtain ⟨e, ce, he, pe⟩ := Gear.exists_tiny (fun e => P (powN e)) fun a ha =>
    (h a ha).mono fun h => ⟨a, ha, le_rfl, h⟩
  refine ⟨powN e, he.mono (fun he => Real.one_le_rpow one_lt_freq.le he.le), ?_, pe⟩
  intro a ha
  have : Ev (e < a) := ce.eventually (gt_mem_nhds ha)
  evt [this]
  rw [Real.norm_of_nonneg (powN_pos _).le]
  exact powN_mono this.le

section
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y]

namespace Cone

variable {p : Y → ℝ → Prop} {f g : Y} {r s : ℝ}

theorem neg (hp : Cone p) (h : p f r) : p (-f) r := by
  simpa using hp.smul (-1) h

theorem sub (hp : Cone p) (h : p f r) (hg : p g s) : p (f-g) (r+s) := by
  rw [sub_eq_add_neg]
  exact hp.add h (hp.neg hg)

theorem sum (hp : Cone p) {ι : Type*} {v : ι → Y} {w : ι → ℝ} {t : Finset ι}
    (hv : ∀ i ∈ t, p (v i) (w i)) :
    p (∑ i ∈ t, v i) (∑ i ∈ t, w i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using hp.zero
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact hp.add (hv i (by simp)) (ih fun j hj => hv j (by simp [hj]))

end Cone

variable [Run]

derive_ev OnBudget, H, F, HX

namespace OnBudget

variable {p : ℋ (Y → ℝ → Prop)}
variable {f g : ℋ Y} {r s : ℋ ℝ}

omit [AddCommGroup Y] [Module ℝ Y] in
theorem mono (h : OnBudget p f r) (hrs : N.g.Dom r s) : OnBudget p f s := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb.trans hrs, h⟩

theorem test (h : OnBudget p f r) (hp : Ev (Cone p))
    (e : ℝ) (he : 0 < e) :
    Ev (p f (powN e * |r|)) := by
  obtain ⟨b, hb, h⟩ := h
  evt [hp, h, hb e he] with hp h h'
  exact hp.mono h ((le_abs_self _).trans h')

theorem reach {a b : ℝ} (h : OnBudget p f (powN a)) (hp : Ev (Cone p))
    (hab : a < b) : Ev (p f (powN b)) := by
  evt [h.test hp (b-a) (by price), hp] with h hp
  exact hp.mono h (by price +logs [one_lt_freq])

omit [AddCommGroup Y] [Module ℝ Y] in
theorem of_test (h : ∀ e : ℝ, 0 < e → Ev (p f (powN e * |r|))) :
    OnBudget p f r := by
  obtain ⟨d, -, hd, h'⟩ := take_loss (fun d => p f (d * |r|)) h
  refine ⟨_, ?_, h'⟩
  intro e he
  evt [hd e he] with h
  price

theorem add (hp : Ev (Cone p)) (h : OnBudget p f r) (hg : OnBudget p g r) :
    OnBudget p (f+g) r := by
  obtain ⟨b, hb, h⟩ := h
  obtain ⟨c, hc, g⟩ := hg
  refine ⟨b+c, hb.add hc, ?_⟩
  evt [hp, h, g]
  exact hp.add h g

theorem smul (hp : Ev (Cone p)) (h : OnBudget p f r) (a : ℋ ℝ) :
    OnBudget p (a • f) (a * r) := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨|a| * b, .mul (.of_le (.all (by intro; price))) hb, ?_⟩
  evt [hp, h]
  exact hp.smul _ h

theorem sum (hp : Ev (Cone p))
    {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {v : ℋ (ι → Y)} {w : ℋ (ι → ℝ)} {t : ℋ (Finset ι)}
    (hv : ∀ i : ℋ ι, Ev (i ∈ t) → OnBudget p (v i) (w i)) :
    OnBudget p (∑ i ∈ t, v i) (∑ i ∈ t, |w i|) := by
  refine of_test fun e he => ?_
  have h : Ev (∀ i ∈ t, p (v i) (powN e * |w i|)) :=
    Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => (hv i hi).test hp e he
  evt [hp, h]
  rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (w i)), Finset.mul_sum]
  exact hp.sum h

end OnBudget

/-- Strict cone estimate as in `Pass`. -/
@[expose] def Early {Z : Type} (p : ℋ (Z → ℝ → Prop)) (f : ℋ Z) : Prop :=
  ∃ e < radExp, Ev (p f (powN e))

derive_ev Early

namespace Early

variable {p : ℋ (Y → ℝ → Prop)}
variable {f g : ℋ Y}

theorem zero (hp : Ev (Cone p)) : Early p 0 := by
  refine ⟨radExp-1, by price, ?_⟩
  evt [hp]
  exact hp.mono hp.zero (powN_pos _).le

omit [AddCommGroup Y] [Module ℝ Y] in
theorem congr (h : Early p f) (hg : Ev (f = g)) : Early p g := by
  evrw [← hg]; exact h

theorem neg (hp : Ev (Cone p)) (h : Early p f) : Early p (-f) := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨e, he, ?_⟩
  evt [hp, h]
  exact hp.neg h

theorem of_onBudget (hp : Ev (Cone p)) {e : ℝ} (he : e < radExp)
    (h : OnBudget p f (powN e)) : Early p f := by
  obtain ⟨e', he', hlt⟩ := exists_between he
  exact ⟨e', hlt, h.reach hp he'⟩

theorem add (hp : Ev (Cone p)) (h : Early p f) (hg : Early p g) : Early p (f+g) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, hg⟩ := hg
  exact of_onBudget hp (max_lt ha hb) (OnBudget.add hp
    ⟨_, powN_dom (le_max_left ..), h⟩ ⟨_, powN_dom (le_max_right ..), hg⟩)

theorem sub (hp : Ev (Cone p)) (h : Early p f) (hg : Early p g) : Early p (f-g) :=
  (add hp h (neg hp hg)).congr (Ev.all (sub_eq_add_neg ..).symm)

theorem smul (hp : Ev (Cone p)) (h : Early p f) {a : ℋ ℝ} (ha : N.Bd 0 a) : Early p (a • f) := by
  obtain ⟨e, he, h⟩ := h
  exact of_onBudget hp he
    ((OnBudget.smul hp ⟨_, .refl, h⟩ a).mono (cost_mul ha _))

open Filter Topology in
theorem uniform (hp : Ev (Cone p))
    {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {v : ℋ (ι → Y)} (t : ℋ (ι → Prop))
    (hv : ∀ i : ℋ ι, Ev (t i) → Early p (v i)) :
    ∃ e < radExp, Ev (∀ i, t i → p (v i) (powN e)) := by
  have he : ∀ᶠ e in 𝓝[<] radExp, e < radExp := eventually_mem_nhdsWithin
  refine (he.and (Spillover.standard ?_)).exists
  intro e he
  refine Ev.forall_dep.mpr fun i => Ev.imp_iff.mpr fun hi => ?_
  obtain ⟨a, ha, h⟩ := hv i hi
  have hae : Ev (a < e) := he.eventually (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha))
  evt [hp, h, hae]
  exact hp.mono h (powN_mono hae.le)

theorem sum (hp : Ev (Cone p))
    {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {t : ℋ (Finset ι)} {v : ℋ (ι → Y)}
    (ht : N.Bd 0 (Nat.cast (R := ℝ) t.card))
    (hv : ∀ i : ℋ ι, Ev (i ∈ t) → Early p (v i)) :
    Early p (∑ i ∈ t, v i) := by
  obtain ⟨e, he, h⟩ := uniform hp (fun i => i ∈ t) hv
  refine of_onBudget hp he ⟨_, cost_mul ht _, ?_⟩
  evt [hp, h]
  simpa only [Finset.sum_const, nsmul_eq_mul] using hp.sum h

end Early

end

section
variable [Run] {Y : ℋ Type} [∀ [Cur], AddCommGroup Y] [∀ [Cur], Module ℝ Y]

/-- External estimate stable under finite linear combinations with
subpower coefficients. Here finite means standard finite. -/
structure Combine (P : (ℋ Y) → Prop) : Prop where
  zero : P 0
  add {v v' : ℋ Y} : P v → P v' → P (v+v')
  smul {v : ℋ Y} {c : ℋ ℝ} : P v → N.Bd 0 c → P (c • v)
  congr {v v' : ℋ Y} : P v → Ev (v = v') → P v'

/-- Interpolation step: the node estimates pass to a sum with coefficients
depending continuously on a compact parameter. -/
theorem Combine.merge {P : (ℋ Y) → Prop} {ι X : Type} [Fintype ι]
    [TopologicalSpace X] {K : Set X} {x : ℋ X} {f : ℋ (ι → Y)}
    (h : Combine P) (hc : IsCompact K) (hx : Ev (x ∈ K))
    (a : X → ι → ℝ) (ha : ∀ i, Continuous (fun x => a x i))
    (hf : ∀ i, P (f i)) : P (∑ i, a x i • f i) := by
  refine seq_sum_induction P h.add h.zero fun i _ => h.smul (hf i) ?_
  obtain ⟨c, h⟩ := hc.exists_bound_of_continuousOn (ha i).continuousOn
  exact (N.const_bd c).mono_left (hx.mono fun hx => (h x hx).trans (le_abs_self _))

end

/-! ## Sobolev costs -/

attribute [estimate f +s -r] H
attribute [estimate f +h -r] F

section
variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] [Gear Y] [Gear.Lawful Y]

theorem cone_gear {k : ℕ} {s : ℝ} : Cone (Gear.Bd (F := Y) k s) where
  zero := Gear.bd_zero
  mono := Gear.Bd.mono
  add := Gear.Bd.add
  smul c h := h.smul c

/-- Interpolate a frequency-weighted bound between endpoints. -/
theorem bd_middle {k : ℕ} {s t u p b : ℝ} {f : Y}
    (hs : Gear.Bd k s f b) (ht : Gear.Bd k t f (b*p^(t-s)))
    (hp : 0 < p) (h₀ : s ≤ u) (h₁ : u ≤ t) :
    Gear.Bd k u f (b*p^(u-s)) := by
  rcases h₀.eq_or_lt with rfl | h₀
  · simpa using hs
  have hst := h₀.trans_le h₁
  let θ := (u-s)/(t-s)
  have hc : θ*(t-s) = u-s := div_mul_cancel₀ _ (by price)
  have hz : (1-θ)*s + θ*t = u := by price
  have hθ : 0 ≤ θ := by price!
  have hθ' : θ ≤ 1 := by price!
  have hi := hs.interp ht hθ hθ'
  rwa [hz, Real.mul_rpow hs.nonneg (by positivity), ← mul_assoc,
    ← Real.rpow_mul hp.le, mul_comm (t-s), hc,
    ← Real.rpow_add_of_nonneg hs.nonneg (sub_nonneg.mpr hθ') hθ,
    sub_add_cancel, Real.rpow_one] at hi

section
variable [Trial] {j j' h t r : ℝ} {f : Y}

theorem cone_FBall : Cone (FBall (E := Y) j h) where
  zero := ⟨Gear.bd_zero, by rw [zero_mul]; exact Gear.bd_zero⟩
  mono h e := ⟨h.lo.mono e, h.hi.mono
    (mul_le_mul_of_nonneg_right e (powN_pos _).le)⟩
  add h g := ⟨h.lo.add g.lo, by rw [add_mul]; exact h.hi.add g.hi⟩
  smul a h := ⟨h.lo.smul a, by rw [mul_assoc]; exact h.hi.smul a⟩

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FBall.middle (hf : FBall j h f r)
    (ht : 0.505+h ≤ t) (ht' : t ≤ j+h) :
    Gear.Bd per t f (r * powN (t - (0.505+h))) := by
  apply bd_middle hf.lo _ freq_pos ht ht'
  rw [add_sub_add_right_eq_sub]
  exact hf.hi

theorem _root_.OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First.FBall.lower (hf : FBall j h f r)
    (h₀ : 0.505 ≤ j') (h₁ : j' ≤ j) :
    FBall j' h f r := by
  refine ⟨hf.lo, ?_⟩
  simpa only [add_sub_add_right_eq_sub] using hf.middle
    (add_le_add_left h₀ h) (add_le_add_left h₁ h)

end

namespace H

variable [Run] {s t : ℝ} {r a : ℋ ℝ} {f g : ℋ Y}

omit [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y] in
theorem budget (h : H s f r) : OnBudget (Gear.Bd per s) f r :=
  ⟨_, h.norm, h.has.mono (fun h => ⟨h, le_rfl⟩)⟩

theorem of_budget (h : OnBudget (Gear.Bd per s) f r) : H s f r := by
  obtain ⟨b, hb, h⟩ := h
  refine ⟨h.mono (fun h => h.has), Gauge.Dom.trans (.of_le ?_) hb⟩
  evt [h]
  rw [Real.norm_of_nonneg (Gear.norm_nonneg ..)]
  exact h.le.trans (le_abs_self _)

theorem of_bd (h : Ev (Gear.Bd per s f a)) (ha : N.g.Dom a r) : H s f r :=
  of_budget ⟨a, ha, h⟩

theorem test (h : H s f r) {e : ℝ} (he : 0 < e) :
    Ev (Gear.Bd per s f (powN e * |r|)) :=
  h.budget.test (Ev.all cone_gear) e he

theorem of_test (h : ∀ e : ℝ, 0 < e → Ev (Gear.Bd per s f (powN e * |r|))) :
    H s f r :=
  of_budget (.of_test h)

omit [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y] in
theorem mono (h : H s f r) (ha : N.g.Dom r a) : H s f a :=
  ⟨h.has, h.norm.trans ha⟩

theorem lower (h : H s f r) (ht : t ≤ s) : H t f r :=
  of_test fun _ he => (h.test he).mono fun h => h.lower ht

@[est_weaken] theorem weaken (h : H s f r) (ht : t ≤ s) (ha : N.g.Dom r a) :
    H t f a := (h.lower ht).mono ha

omit [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y] in
theorem congr (h : H s f r) (he : Ev (f = g)) : H s g r := by
  evrw [← he]
  exact h

theorem zero : H s (0 : ℋ Y) r := of_bd (Ev.all Gear.bd_zero) .zero

@[est] theorem est_zero : H s (0 : ℋ Y) 0 := zero

theorem add (h : H s f r) (hg : H s g r) : H s (f+g) r :=
  of_budget (.add (Ev.all cone_gear) h.budget hg.budget)

@[est] theorem neg (h : H s f r) : H s (-f) r :=
  of_test fun _ he => (h.test he).mono fun h => h.neg

theorem sub (h : H s f r) (hg : H s g r) : H s (f-g) r :=
  (h.add hg.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

@[est] theorem add_max (h : H s f r) (hg : H s g a) :
    H s (f+g) (max |r| |a|) :=
  add (h.mono (Gauge.Dom.refl.mono_sup_left _)) (hg.mono (Gauge.Dom.refl.mono_sup_right _))

@[est] theorem sub_max (h : H s f r) (hg : H s g a) :
    H s (f-g) (max |r| |a|) :=
  (h.add_max hg.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

@[est] theorem smul (h : H s f r) (b : ℋ ℝ) : H s (b • f) (b*r) :=
  of_budget (.smul (Ev.all cone_gear) h.budget b)

theorem sum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {t : ℋ (Finset ι)} {v : ℋ (ι → Y)} {w : ℋ (ι → ℝ)}
    (hv : ∀ i : ℋ ι, Ev (i ∈ t) → H s (v i) (w i)) :
    H s (∑ i ∈ t, v i) (∑ i ∈ t, |w i|) :=
  of_budget (.sum (Ev.all cone_gear) fun i h => (hv i h).budget)

theorem sum_fixed {ι : Type} {v : ℋ (ι → Y)} (t : Finset ι)
    (hv : ∀ i ∈ t, H s (v i) r) : H s (∑ i ∈ t, v i) r :=
  seq_sum_induction (fun x => H s x r) add zero hv

/-- Interpolate on an interval with frequency weights. -/
theorem between {u : ℝ} {p : ℋ ℝ} (hs : H s f (r * p^s)) (ht : H t f (r * p^t))
    (hp : Ev (0 < p)) (h₀ : s ≤ u) (h₁ : u ≤ t) : H u f (r * p^u) := by
  refine of_test fun e he => ?_
  evt [hs.test he, ht.test he, hp] with hs ht hp
  have weight (a) :
      powN e * |r * p^s| * p^(a-s) = powN e * |r * p^a| := by
    simp only [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hp _), mul_assoc,
      ← Real.rpow_add hp, add_sub_cancel]
  rw [← weight] at ht ⊢
  exact bd_middle hs ht hp h₀ h₁

end H

namespace F

variable [Run] {j h : ℝ} {r a : ℋ ℝ} {f g : ℋ Y}

theorem test (hf : F j h f r) {e : ℝ} (he : 0 < e) :
    Ev (FBall j h f (powN e * |r|)) := by
  evt [hf.lo.test he, hf.hi.test he] with hl hh
  rw [abs_mul, abs_of_pos (powN_pos _), ← mul_assoc] at hh
  exact ⟨hl, hh⟩

theorem budget (hf : F j h f r) : OnBudget (FBall j h) f r :=
  .of_test fun _ => hf.test

theorem of_budget (hf : OnBudget (FBall j h) f r) : F j h f r := by
  obtain ⟨b, hb, hf⟩ := hf
  exact ⟨.of_bd (hf.mono fun h => h.lo) hb,
    .of_bd (hf.mono fun h => h.hi) (hb.mul .refl)⟩

theorem of_bd (hf : Ev (FBall j h f a)) (ha : N.g.Dom a r) : F j h f r :=
  of_budget ⟨a, ha, hf⟩

omit [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y] in
theorem mono (hf : F j h f r) (ha : N.g.Dom r a) : F j h f a :=
  ⟨hf.lo.mono ha, hf.hi.mono (ha.mul .refl)⟩

theorem lower (hf : F j h f r) {j' : ℝ} (h₀ : 0.505 ≤ j') (h₁ : j' ≤ j) :
    F j' h f r := by
  obtain ⟨b, hb, hf⟩ := hf.budget
  exact of_bd (hf.mono fun h => h.lower h₀ h₁) hb

@[est_weaken] theorem weaken (hf : F j h f r) {h' : ℝ} (hh : h' ≤ h) (ha : N.g.Dom r a) :
    F j h' f a :=
  mono ⟨hf.lo.lower (by price), hf.hi.lower (by price)⟩ ha

theorem middle (hf : F j h f r) {u : ℝ} (h₀ : 0.505+h ≤ u) (h₁ : u ≤ j+h) :
    H u f (r * powN (u - (0.505 + h))) := by
  obtain ⟨b, hb, hf⟩ := hf.budget
  exact .of_bd (hf.mono fun h => h.middle h₀ h₁) (hb.mul .refl)

omit [AddCommGroup Y] [Module ℝ Y] [Gear.Lawful Y] in
theorem congr (hf : F j h f r) (he : Ev (f = g)) : F j h g r := by
  evrw [← he]
  exact hf

theorem zero : F j h (0 : ℋ Y) r := of_bd (Ev.all cone_FBall.zero) .zero

@[est] theorem est_zero : F j h (0 : ℋ Y) 0 := zero

theorem add (hf : F j h f r) (hg : F j h g r) : F j h (f+g) r :=
  of_budget (.add (Ev.all cone_FBall) hf.budget hg.budget)

@[est] theorem neg (hf : F j h f r) : F j h (-f) r :=
  ⟨hf.lo.neg, hf.hi.neg⟩

theorem sub (hf : F j h f r) (hg : F j h g r) : F j h (f-g) r :=
  (hf.add hg.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

@[est] theorem add_max (hf : F j h f r) (hg : F j h g a) :
    F j h (f+g) (max |r| |a|) :=
  add (hf.mono (Gauge.Dom.refl.mono_sup_left _)) (hg.mono (Gauge.Dom.refl.mono_sup_right _))

@[est] theorem sub_max (hf : F j h f r) (hg : F j h g a) :
    F j h (f-g) (max |r| |a|) :=
  (hf.add_max hg.neg).congr (Ev.all (sub_eq_add_neg ..).symm)

@[est] theorem smul (hf : F j h f r) (b : ℋ ℝ) : F j h (b • f) (b*r) :=
  of_budget (.smul (Ev.all cone_FBall) hf.budget b)

theorem sum {ι : ℋ Type} [∀ [Cur], Nonempty ι]
    {t : ℋ (Finset ι)} {v : ℋ (ι → Y)} {w : ℋ (ι → ℝ)}
    (hv : ∀ i : ℋ ι, Ev (i ∈ t) → F j h (v i) (w i)) :
    F j h (∑ i ∈ t, v i) (∑ i ∈ t, |w i|) :=
  of_budget (.sum (Ev.all cone_FBall) fun i hf => (hv i hf).budget)

theorem sum_fixed {ι : Type} {v : ℋ (ι → Y)} (t : Finset ι)
    (hv : ∀ i ∈ t, F j h (v i) r) : F j h (∑ i ∈ t, v i) r :=
  ⟨H.sum_fixed t (fun i hi => (hv i hi).lo), H.sum_fixed t (fun i hi => (hv i hi).hi)⟩

end F

end

end Close

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.First
