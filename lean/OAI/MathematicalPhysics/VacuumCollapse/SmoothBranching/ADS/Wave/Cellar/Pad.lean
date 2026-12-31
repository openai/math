module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar.Variation
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.WavePackKCoreAnalysis
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price

/-!
# Carrier forces

Reflecting proof, ADS hcell.

* Working at a single carrier frequency.
* Species energy bookkeeping. Estimate for energy off the carriers.
* Algebra of the four-moment pinning forces. These are built from
  'pads': constant-field plus angular-momentum operators.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar

set_option autoImplicit false

@[expose] public section
noncomputable section

section
open ZoomCalc SingleTheory Mem
open Mem.Stem (car)
open scoped Matrix

variable [Request] [Design] [Block] [Loom] [FitTheory] [SingleTheory]
variable [Through] [ThroughTheory] [KmanTheory]
variable [Degree.PairTheory] [ArcTheory] [ElemTheory] [IntegrationTheory]

-- Internal development at a fixed base of theory assumptions.

set_option linter.unusedSectionVars false

variable {A R : Type} [Reps A R] {U : Set A}
variable {C : Canopy} {e : Bool} {p q r : ℝ}
variable {i j : Clr} {X Y : Sheaf}

/-! ## Slots -/

theorem int_car (i) : IntWord (car i) := by
  intro j
  rw [car, Pi.single_apply]; split
  · exact .one
  exact .zero

theorem inject_car : Function.Injective car := by
  intro i j h
  by_contra n
  have h' := congrFun h i
  rw [car, car, Pi.single_eq_same, Pi.single_eq_of_ne n] at h'
  exact one_ne_zero h'

theorem sat_car (i) : satDeg (car i) = if i = 0 then 1 else 0 := by
  split
  · subst i
    rw [satDeg_eq_one, car, Pi.single_eq_same]
    intro h
    have g := IntK.zero.add_one_le h (by norm_num)
    norm_num at g
  · rename_i h
    rw [satDeg_eq_zero, car, Pi.single_eq_of_ne (Ne.symm h)]

open Classical

theorem detect_int {f g : A → K} (lf : LiftsOn f U) (lg : LiftsOn g U)
    (hf : ∀ a ∈ U, IntK (f a)) (hg : ∀ a ∈ U, IntK (g a)) :
    DetectOn U (fun a => f a = g a) := by
  refine (DetectOn.lt (lf.sub lg).abs (.const 1)).congr (fun a ha => ?_)
  rcases lt_trichotomy (f a) (g a) with h|h|h
  · exact iff_of_false (fun h' => (not_lt_of_ge ((hf _ ha).add_one_le (hg _ ha) h))
      (by linarith only [(abs_lt.mp h').1])) h.ne
  · simp only [h, sub_self, abs_zero, zero_lt_one]
  · exact iff_of_false (fun h' => (not_lt_of_ge ((hg _ ha).add_one_le (hf _ ha) h))
      (by linarith only [(abs_lt.mp h').2])) h.ne'

def mask (i : Clr) (w : Word) : K := if w = car i then 1 else 0

def slot (i : Clr) (X : Sheaf) : Sheaf := fun w => mask i w • X w

theorem mask_lift (i) : LiftsOn (mask i) {w | IntWord w} := by
  have d : DetectOn {w | IntWord w} (fun w => w = car i) :=
    (DetectOn.forall_finite (U := {w | IntWord w}) fun j => detect_int ((LiftsOn.id).apply j)
      (.const (car i j)) (fun _ h => h j) (fun _ _ => int_car _ _)).congr
        (fun _ _ => funext_iff.symm)
  exact LiftsOn.glue₂ d (.ne .id (.const _)) (fun _ _ => Classical.em _)
    ((LiftsOn.const 1).congr fun _ h => (ite_eq_left h.2).symm)
    ((LiftsOn.const 0).congr fun _ h => (ite_eq_right h.2).symm)

theorem slot_car (i) (X : Sheaf) : slot i X (car i) = X (car i) := by
  rw [slot, mask, ite_eq_left rfl, one_smul]

theorem slot_off (X : Sheaf) {w} (h : w ≠ car i) : slot i X w = 0 := by
  rw [slot, mask, ite_eq_right h, zero_smul]

theorem at_slot {i} (h : X (car i) = Y (car i))
    (g : ∀ w, w ≠ car i → X w = Y w) : X = Y := funext fun w => by
  by_cases e : w = car i
  · subst w; exact h
  exact g w e

def slotEye (i : Clr) : Eye Sheaf Sheaf where
  view := slot i
  add X Y := funext fun w => smul_add _ (X w) (Y w)
  smul t X := funext fun w => smul_comm _ t (X w)
  price h w := by
    by_cases g : w = car i
    · subst w; rw [slot_car]; exact h _
    rw [slot_off _ g]
    exact .zero
  arc h w := Arc.gsmul (.const _) (h w)

theorem slot_add (i) (X Y : Sheaf) : slot i (X+Y) = slot i X + slot i Y :=
  (slotEye i).add ..

theorem slot_smul (i) (t : K) (X : Sheaf) : slot i (t • X) = t • slot i X :=
  (slotEye i).smul ..

theorem slot_plain (i) (hx : X.Plain) : (slot i X).Plain :=
  Sheaf.plainAlgebra.scale hx (mask_lift i)

theorem slot_fit (i) (hx : Sheaf.Fits C e p X) : Sheaf.Fits C e p (slot i X) :=
  Sheaf.fitsAlgebra.scale hx (mask_lift i)

theorem slot_joint (i) {X : A → Sheaf} (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => slot i (X t)) U :=
  ((mask_lift i).comp (.fst (.snd .id)) (fun _ h => h.2)).smul lx

theorem slot_act (i) (X : Sheaf) (r α) : slot i (X.act r α) = (slot i X).act r α :=
  funext fun w => congrFun (Sheaf.act_smul r α X (mask i w)).symm w

def Lone (i : Clr) (X : Sheaf) := ∀ ⦃w⦄, w ≠ car i → X w = 0

theorem lone_slot (i) (X) : Lone i (slot i X) := fun _ h => slot_off X h

namespace Lone

theorem zero : Lone i 0 := fun _ _ => rfl

theorem smul (h : Lone i X) (t : K) : Lone i (t • X) :=
  fun _ hw => by rw [Pi.smul_apply, h hw, smul_zero]

theorem csmul (h : Lone i X) (t : KC) : Lone i (t • X) :=
  fun _ hw => by rw [Pi.smul_apply, h hw, smul_zero]

theorem ext (hx : Lone i X) (hy : Lone i Y) (h : X (car i) = Y (car i)) : X = Y :=
  at_slot h (fun _ hw => (hx hw).trans (hy hw).symm)

theorem one (h : Lone i X) :
    X = Pi.single (car i) (X (car i)) :=
  at_slot (i := i) (by rw [Pi.single_eq_same]) (fun _ hw => by rw [Pi.single_eq_of_ne hw, h hw])

theorem pair (h : Lone i X) (lam) (Y) :
    budPair lam X Y = (if i = 0 then lam else 1) *
      (2 * (Pack.kip2 (X (car i)) (Y (car i))).re) := by
  rw [budPair_single _ (int_car i) (fun _ _ hw => .inl (h hw)), sat_car]
  split
  · rw [pow_one]
  rw [pow_zero]

theorem pair_one (h : Lone i X) (Y) :
    budPair 1 X Y = 2 * (Pack.kip2 (X (car i)) (Y (car i))).re := by
  rw [h.pair, ite_self, one_mul]

theorem pair_congr (h : Lone i X) {Z : Sheaf}
    (e : Y (car i) = Z (car i)) (lam) :
    budPair lam X Y = budPair lam X Z := by
  rw [h.pair, h.pair, e]

theorem pair_unsat (h : Lone i X) (hi : i ≠ 0) (lam Y) :
    budPair lam X Y = budPair 1 X Y := by
  rw [h.pair, ite_eq_right hi, one_mul, h.pair_one]

theorem phase (h : Lone i X) (lam Y j) :
    phaseTap lam X Y j =
      if i = j then 2 * -(Pack.kip2 (X (car i)) (Y (car i))).im else 0 := by
  rw [phaseTap_single _ (int_car i) _ (fun _ _ hw => .inl (h hw)), sat_car]
  by_cases hj : i = j
  · subst j
    rw [ite_eq_left rfl, Nat.sub_self, pow_zero, one_mul, car, Pi.single_eq_same, mul_one]
  rw [ite_eq_right hj, car, Pi.single_eq_of_ne (Ne.symm hj), mul_zero, zero_mul, mul_zero]

end Lone

theorem empty_car (hx : Sheaf.Fits C e p X) (hi : C.flag i = 0) : X (car i) = 0 := by
  by_contra n
  obtain ⟨j,ne,a,_⟩ := (hx.shot n).1.2
  by_cases h : j = i
  · subst j; exact a hi
  exact ne (Pi.single_eq_of_ne h _)

/-! ## Energies -/

theorem waveMass_zero : waveMass 0 = 0 := by
  rw [waveMass, Pack.kip2_zero_left, KC.zero_re]

def energy (i : Clr) (x : Bud) := waveMass (x.X (car i))

def tally (i : Clr) (x : Bud) := 2 * (Pack.kip2 (x.X (car i)) (x.X (car i))).re

theorem energy_eq (i) (x : Bud) : energy i x = budMass 1 (slot i x.X) := by
  rw [energy, budMass, gridZ_eq_single (gridZ_word.mpr (int_car i))]
  · rw [slot_car, one_pow, one_mul]
  intro w _ h
  rw [slot_off _ h, waveMass_zero, mul_zero]

theorem tally_eq (i) (x : Bud) : tally i x = budPair 1 (slot i x.X) (slot i x.X) := by
  rw [tally, (lone_slot i _).pair_one, slot_car]

variable {x y : Bud}

theorem energy_empty (hx : x.Fits C e p) (hi : C.flag i = 0) : energy i x = 0 := by
  rw [energy, empty_car hx.X hi, waveMass_zero]

theorem tally_empty (hx : x.Fits C e p) (hi : C.flag i = 0) : tally i x = 0 := by
  rw [tally, empty_car hx.X hi, Pack.kip2_zero_left, KC.zero_re, mul_zero]

def weight (i : Clr) (x : Bud) : K := if i = 0 then x.lam else 1

/-- Energy allocation. All energy on the non-carrier frequencies is
temporarily charged to color 1. -/
def share (x : Bud) : Word :=
  fun i => if i = 1 then
    x.σ - ∑ j ∈ Finset.univ.erase (1 : Clr), weight j x * energy j x
  else energy i x

theorem ears_eq (s : Stem) : s.ears = share s.toBud := rfl

theorem dEars_eq (s : Stem) (y : Bud) : s.dEars y = difZ share s.toBud y := rfl

theorem weight_price (hq : q ≤ 0) (px : Price q x) (i) : Price q (weight i x) := by
  unfold weight; split
  · exact px.1
  exact Price.one.mono hq

namespace Clear

variable (hx : Clear x)
include hx

theorem energy_act (i r α) : energy i (x.act r α) = energy i x := by
  rw [energy_eq, energy_eq, Bud.act]
  dsimp only
  rw [slot_act, moments.mass_act _ _ _ (slot_plain i hx.plain)]

theorem tally_act (i r α) : tally i (x.act r α) = tally i x := by
  rw [tally_eq, tally_eq, Bud.act]
  dsimp only
  have h := slot_plain i hx.plain
  rw [slot_act, budPair_act h h]

theorem share_act (r α) : share (x.act r α) = share x := by
  funext i
  simp only [share, hx.act_σ, hx.energy_act]
  rfl

theorem energy_price (i) (px : Price q x) : Price (2*q-Single.fee) (energy i x) := by
  rw [energy_eq]
  exact (moments.mass_price (slot_plain i hx.plain) le_rfl .one
    ((slotEye i).price px.2.2.2.2.2)).mono (by price [])

theorem tally_price (i) (px : Price q x) : Price (q+q-40) (tally i x) := by
  have h := slot_plain i hx.plain
  have b := (slotEye i).price px.2.2.2.2.2
  rw [tally_eq]
  exact price_budPair h h b b .one

theorem share_price (hq : q ≤ 0) (px : Price q x) : Price (10*q-c 25) (share x) := by
  intro i
  unfold share
  split
  · exact (cost hx hq px).mass.sub (Price.sum fun j _ =>
      ((weight_price hq px j).mul (hx.energy_price j px)).mono (by price [hq]))
  exact (hx.energy_price i px).mono (by price [hq])

end Clear

section
variable {x : A → Bud} (hx : ∀ a ∈ U, Clear (x a)) (lx : Bud.Joint x U)
include hx lx

theorem energy_lift (i) : LiftsOn (fun a => energy i (x a)) U := by
  simp only [energy_eq]
  exact moments.mass_joint (fun a h => slot_plain i (hx a h).plain) (.const _) (slot_joint i lx.X)

theorem tally_lift (i) : LiftsOn (fun a => tally i (x a)) U := by
  simp only [tally_eq]
  have g := fun a h => slot_plain i (hx a h).plain
  have b := slot_joint i lx.X
  exact liftsOn_budPair g g b b (.const _)

theorem share_lift : LiftsOn (fun a => share (x a)) U := by
  have lw (i) : LiftsOn (fun a => weight i (x a)) U := by
    unfold weight; split
    · exact lx.lam
    exact .const _
  refine .pi fun i => ?_
  unfold share; split
  · exact (joint hx lx).mass.sub (.sum fun j _ => (lw j).mul (energy_lift hx lx j))
  exact energy_lift hx lx i
end

section
variable {x : K → Bud} (hx : ∀ t ∈ delta, Clear (x t)) (ax : Arc x)
include hx ax

theorem energy_arc (i) : Arc (fun t => energy i (x t)) := by
  simp only [energy_eq]
  exact moments.mass_arc (fun t h => slot_plain i (hx t h).plain) (.const _)
    ((slotEye i).arc (Bud.arc_iff.mp ax).2.2.2.2.2)

theorem tally_arc (i) : Arc (fun t => tally i (x t)) := by
  simp only [tally_eq]
  have g := fun t h => slot_plain i (hx t h).plain
  have b := (slotEye i).arc (Bud.arc_iff.mp ax).2.2.2.2.2
  exact arc_budPair g g b b (.const _)

theorem share_arc : Arc (fun t => share (x t)) := by
  obtain ⟨a,_,_,_,_,b⟩ := Bud.arc_iff.mp ax
  have m : Arc (fun t => (x t).σ) := moments.mass_arc (fun t h => (hx t h).plain) a b
  have w (i) : Arc (fun t => weight i (x t)) := by
    unfold weight; split
    · exact a
    exact .const _
  intro i; simp only [share]; split
  · exact m.sub (.sum fun j _ => (w j).mul (energy_arc hx ax j))
  exact energy_arc hx ax i
end

namespace House

variable (h : House C e p)

theorem mEnergy (i) : Method h (Wallet.cash _) (energy i) :=
  method_of (fun hq hx px => ((h.clear hx).energy_price i px).mono (by price [hq]))
    (fun hx ax _ => energy_arc (fun t g => h.clear (hx t g)) ax i)

theorem mTally (i) : Method h (Wallet.cash _) (tally i) :=
  method_of (fun hq hx px => ((h.clear hx).tally_price i px).mono (by price [hq]))
    (fun hx ax _ => tally_arc (fun t g => h.clear (hx t g)) ax i)

theorem mShare : Method h (Wallet.cash _) share :=
  method_of (fun hq hx => (h.clear hx).share_price hq)
    (fun hx ax _ => share_arc (fun t g => h.clear (hx t g)) ax)

end House

theorem Lifting.share {x y : A → Bud} (l : Lifting x y U) :
    LiftsOn (fun a => difZ Cellar.share (x a) (y a)) U :=
  have ⟨q,hc⟩ := l.pair
  have e := share_lift (fun a h => (hc a h).clear) l.lx
  LiftsOn.limit fun r =>
    let t := step q r
    ⟨_, (LiftsOn.const t⁻¹).smul
        ((share_lift (fun a h => (hc a h).line t) (l.lx.add (l.ly.smul (.const _)))).sub e),
      fun a h => (hc a h).error (fun g => ⟨_,g.mShare⟩) r⟩

/-! ## Total mass -/

theorem total (x : Bud) : x.σ = ∑ i, weight i x * share x i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Clr)), weight, share, ite_eq_left rfl]
  have n : (1:Clr) ≠ 0 := fun h => by
    have v : 1 % Loom.nclr = 0 := congrArg Fin.val h
    exact Nat.noConfusion ((Nat.mod_eq_of_lt ((by decide : 1 < 8).trans_le Loom.nclr_ge)).symm.trans v)
  rw [ite_eq_right n, one_mul, sub_add]
  symm; rw [sub_eq_self, sub_eq_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [share, ite_eq_right (Finset.mem_erase.mp hj).1]

variable {pr : Bool} {s : Stem}

theorem Bench.total (b : Bench s pr e p) (hx : x.Fits s.can e p) :
    x.σ = (∑ i ∈ Finset.univ.erase (0 : Clr), if s.Active i then share x i else 0) +
      x.lam * share x 0 := by
  rw [Cellar.total, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Clr)), weight, ite_eq_left rfl]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [weight, ite_eq_right (Finset.mem_erase.mp hi).1, one_mul]
  split
  · rfl
  · rename_i inactive
    have n : i ≠ 1 := by rintro rfl; exact inactive b.pin_one.1
    rw [share, ite_eq_right n, energy_empty hx (not_not.mp inactive)]

theorem Bench.d_total (b : Bench s pr e p) (hy : y.Fits s.can e p) :
    difZ Bud.σ s.toBud y =
      (∑ i ∈ Finset.univ.erase (0 : Clr), if s.Active i then s.dEars y i else 0) +
      y.lam * s.ears 0 := by
  have d := b.house.mShare.has b.fit hy
  have dl : HasDifZ Bud.lam s.toBud y y.lam := Bud.eye_lam.hasDifZ .id
  have g := dl.mul (d.apply 0)
  rw [b.lam, zero_mul, add_zero] at g
  let f (x) := ∑ i ∈ Finset.univ.erase (0 : Clr), if s.Active i then share x i else 0
  have df : HasDifZ f s.toBud y
      (∑ i ∈ Finset.univ.erase (0 : Clr), if s.Active i then s.dEars y i else 0) := by
    refine .sum (fun i _ => ?_)
    by_cases a : s.Active i
    · simp only [ite_eq_left a]
      exact d.apply i
    simp only [ite_eq_right a]
    exact .const _
  exact ((df.add g).congr_line (.of_forall fun t => (b.total (b.fit.add (hy.smul t))).symm)).difZ

/-! ### Energy off the carriers -/

theorem joint_const (hx : X.Plain) : Sheaf.Joint (fun _ => X) U :=
  hx.lifts.comp (.snd .id) fun _ h => h.2

theorem density_bend (X : Sheaf) (w) :
    (flat 1 0).bend X w = Pack.mADens 1 (X w) := by
  change (Trio.scalar 1).bend X w = _
  rw [bends.scalar]
  have g : (fun n : KS2 => ((1 : K) : KC)) = 1 := funext fun _ => KC.ofK_one
  exact congrArg (Pack.mADens · (X w)) g

theorem mass_lift (hx : Clear x) : LiftsOn (fun w => waveMass (x.X w)) gridZ.set := by
  have hy : ((flat 1 0).bend x.X).Plain :=
    have ⟨_,_,_,h,b⟩ := hx
    ((bends.fits h (flat_good ..) b.X).cased h).plain
  have l := liftsOn_word_kip2 (U := Set.univ (α := K))
    (fun _ _ => hx.plain) (fun _ _ => hy) (joint_const hx.plain) (joint_const hy)
  simp only [density_bend] at l
  exact l.re.comp (.pair (.const 0) .id) fun _ hw => ⟨trivial,gridZ_word.mp hw⟩

theorem tail_mass (hx : Clear x) (hl : Price 0 x.lam)
    (ht : ∀ w, (∀ i, car i ≠ w) → Price q (waveMass (x.X w))) :
    Price q (x.σ - ∑ i, weight i x * energy i x) := by
  let f w := x.lam ^ satDeg w * waveMass (x.X w)
  let g w := f w - ∑ i, mask i w * f w
  have e (i) : (∫ᶻ w, mask i w * f w ∂gridZ) = weight i x * energy i x := by
    rw [gridZ_eq_single (gridZ_word.mpr (int_car i))]
    · rw [mask, ite_eq_left rfl, one_mul, weight]
      dsimp only [f]
      rw [sat_car]; split
      · rw [pow_one]; rfl
      rw [pow_zero]; rfl
    intro w _ h
    rw [mask, ite_eq_right h, zero_mul]
  have a : x.σ - ∑ i, weight i x * energy i x = integralZ gridZ g := by
    simp only [g, integralZ_sub, integralZ_sum, e]
    rfl
  have lf : LiftsOn f gridZ.set :=
    (liftsOn_pow_satDeg.comp (.pair (.const _) .id) fun _ h => gridZ_word.mp h).mul (mass_lift hx)
  have lg : LiftsOn g gridZ.set :=
    lf.sub (.sum fun i _ => ((mask_lift i).mono (fun _ => gridZ_word.mp)).mul lf)
  rw [a]
  refine (price_gridZ (b := q) (p := 0) lg ?_ ?_).mono (by rw [min_self,mul_zero,add_zero])
  · intro w _
    by_cases h : ∃ i, w = car i
    · obtain ⟨i,rfl⟩ := h
      dsimp only [g]
      rw [Finset.sum_eq_single i, mask, ite_eq_left rfl, one_mul, sub_self]
      · exact .zero
      · intro j _ hj
        rw [mask, ite_eq_right (fun e => hj (inject_car e.symm)), zero_mul]
      exact fun hn => (hn (Finset.mem_univ _)).elim
    have z i : w ≠ car i := fun a => h ⟨i,a⟩
    simp only [g, mask, ite_eq_right (z _), zero_mul, Finset.sum_const_zero, sub_zero]
    exact ((hl.pow _).mul (ht w fun i => Ne.symm (z i))).mono (by rw [mul_zero,zero_add])
  · intro w _ hw
    exact (hx.plain.short (fun z => hw (by
      simp only [g, f, z, waveMass_zero, mul_zero, Finset.sum_const_zero, sub_zero]))).price

/-! ## Elementary forces

A pad consists of constant energy and time fields, and
an angular-generator vector. On a carrier packet the resulting
force is the corresponding combination of energy, time and
angular momentum operators.
-/

local notation "Vec" => Fin 3 → K

abbrev Pad := K × K × (Vec)

def force (a : Pad) (X : Sheaf) : Sheaf :=
  (flat a.1 a.2.1).bend X + X.detune a.2.2 0

private theorem bend_flat_zero (hx : X.Plain) : (flat 0 0).bend X = 0 := by
  change Trio.bend 0 X = _
  simpa only [zero_smul] using bends.smul_left (0 : K) (flat_good 1.1 0 0) hx

private theorem detune_zero (hx : X.Plain) : X.detune 0 0 = 0 := by
  simpa only [zero_smul] using tunes.smul 0 0 0 hx

theorem zero_force (hx : X.Plain) : force 0 X = 0 :=
  (congrArg₂ (· + ·) (bend_flat_zero hx) (detune_zero hx)).trans (zero_add _)

/-- Bilinearity in pad and packet. -/
theorem force_add (hx : X.Plain) (hy : Y.Plain) (a) :
    force a (X+Y) = force a X + force a Y := by
  rw [force, bends.add_right (flat_good 1 _ _) hx hy, (tunes.maneuver _ _).add hx hy,
    add_add_add_comm]
  rfl

theorem force_smul (hx : X.Plain) (a) (t : K) :
    force a (t • X) = t • force a X := by
  rw [force, bends.smul_right t (flat_good 1 _ _) hx, (tunes.maneuver _ _).smul t hx,
    ← smul_add]
  rfl

theorem add_force (hx : X.Plain) (a b) :
    force (a+b) X = force a X + force b X := by
  have d := tunes.add a.2.2 b.2.2 0 0 hx
  rw [zero_add] at d
  have e : flat (a+b).1 (a+b).2.1 = flat a.1 a.2.1 + flat b.1 b.2.1 :=
    Trio.ext rfl rfl (zero_add _).symm
  rw [force, e, bends.add_left (flat_good 1 _ _) (flat_good ..) hx,
    Prod.snd_add, Prod.snd_add, d, add_add_add_comm]
  rfl

theorem smul_force (hx : X.Plain) (t : K) (a) :
    force (t • a) X = t • force a X := by
  have d := tunes.smul t a.2.2 0 hx
  rw [smul_zero] at d
  have e : flat (t • a).1 (t • a).2.1 = t • flat a.1 a.2.1 :=
    Trio.ext rfl rfl (smul_zero t).symm
  rw [force, e, bends.smul_left _ (flat_good 1 _ _) hx, Prod.smul_snd, Prod.smul_snd, d, ← smul_add]
  rfl

theorem force_zero (a) : force a 0 = 0 := by
  simpa only [zero_smul] using force_smul (X := 0) .zero a 0

theorem force_loc {w} (hv : X w = Y w) (a) : force a X w = force a Y w := by
  rw [force, force, Pi.add_apply, Pi.add_apply, bend_loc hv, tune_loc hv]

theorem Lone.force (hx : Lone i X) (a) : Lone i (force a X) := by
  intro _ hw
  rw [force_loc (Y := 0) (hx hw), force_zero]
  rfl

theorem force_pair (hx : X.Plain) (hy : Y.Plain) (a lam) :
    budPair lam (force a X) Y = budPair lam X (force a Y) := by
  rw [force, force, budPair_bilinear.add_left, budPair_bilinear.add_right,
    bends.pair _ (flat_good 1 _ _) hx hy, tunes.pair _ _ _ hx hy]

def rotPad (r : KS3) (a : Pad) : Pad :=
  (a.1, a.2.1, r.rotate *ᵥ a.2.2)

theorem force_act (hx : X.Plain) (a r α) :
    force (rotPad r a) (X.act r α) = (force a X).act r α := by
  rw [force, force, Sheaf.act_add, ← tunes.act _ _ _ _ hx,
    ← bends.act _ _ (flat_good 1 _ _) hx, flat_act]
  rfl

def unitE : Pad := (1,0,0)
def unitT : Pad := (0,1,0)
def spinPad (a : Vec) : Pad := (0,0,a)

theorem force_E (hx : X.Plain) : force unitE X = (flat 1 0).bend X := by
  simp only [force, unitE, detune_zero hx, add_zero]

theorem force_E_at (hx : X.Plain) (w) :
    force unitE X w = Pack.mADens 1 (X w) := by rw [force_E hx, density_bend]

open Pack in
theorem force_T_at (hx : X.Plain) (w) :
    force unitT X w = mATime 1 (X w) := by
  simp only [force, unitT, detune_zero hx, add_zero]
  have e : mADens (fun _ => (↑(0:K) : KC)) (X w) = 0 := by
    funext z; rw [mADens, KC.ofK_zero, zero_smul, smul_zero]; rfl
  have j : mAImpact (fun _ _ => (↑(0:K) : KC)) (X w) = 0 := by
    refine Finset.sum_eq_zero (fun i _ => ?_)
    funext z
    simp only [momAct, KC.ofK_zero, smul_zero, zero_smul, zero_add,
      (HasDifZ.const _).difZ, Finset.sum_const_zero, Pi.zero_apply]
  change mADens (fun _ => ↑(0:K)) _ + mATime (fun _ => ↑(1:K)) _ + mAImpact (fun _ _ => ↑(0:K)) _ = _
  rw [e, j, zero_add, add_zero, KC.ofK_one]
  rfl

theorem force_spin (hx : X.Plain) (a) :
    force (spinPad a) X = X.detune a 0 := by
  simp only [force, spinPad, bend_flat_zero hx, zero_add]

theorem force_spin_at (hx : X.Plain) (a w) :
    force (spinPad a) X w = Pack.rang a (X w) := by
  rw [force_spin hx, Sheaf.detune, dotProduct_zero, zero_smul, add_zero]

/-! ### Tests against infinitesimal motions -/

section
variable (hx : X.Cased) (a : Pad) (lam : K)
include hx

theorem force_phase (j) : phaseTap lam (force a X) X j = 0 := by
  rw [force, phaseTap_bilinear.add_left, wards.bend_tap _ (flat_good ..) hx,
    wards.tune_tap _ _ _ hx, add_zero]

theorem force_time : budPair lam (force a X) (X.rTime 0) = a.2.1 * budMass lam X := by
  rw [force, budPair_bilinear.add_left, wards.bend_time _ (flat_good ..) hx, wards.tune_time _ _ _ hx,
    add_zero, moments.mass_eq _ hx.plain, ← integralZ_const_mul]
  rfl

theorem force_dil : budPair lam (force a X) X.rDil = -(a.1 * budMass lam X) := by
  rw [force, budPair_bilinear.add_left, wards.bend_dil _ (flat_good ..) hx, wards.tune_dil _ _ _ hx,
    add_zero, moments.mass_eq _ hx.plain, ← integralZ_const_mul]
  rfl

theorem force_turn (v) : budPair lam (force a X) (X.rTurn v) =
    -budPair lam (force (spinPad (cross3 v a.2.2)) X) X / 2 := by
  have g : (budTrio lam X).Good 1.1 :=
    have ⟨_,_,k,f⟩ := hx
    moments.tight k _ f
  rw [force, force_spin hx.plain, budPair_bilinear.add_left, wards.bend_turn _ (flat_good ..) hx,
    wards.tune_turn _ _ _ hx, torque_flat top_pos g, zero_add]

theorem force_energy : budPair lam (force unitE X) X = 2 * budMass lam X := by
  rw [force_E hx.plain, bends.pair_self _ (flat_good 1 _ _) hx.plain]
  rw [moments.mass_eq _ hx.plain]
  exact congrArg _ (total_pair (budTrio lam X))

end

/-! ### Regularity -/

theorem force_fit (h : House C e p) (hx : Sheaf.Fits C e p X) (a) :
    Sheaf.Fits C e p (force a X) :=
  (bends.fits h (flat_good ..) hx).add ((tunes.maneuver _ _).fits h hx)

theorem force_joint {X : A → Sheaf} {a : A → Pad}
    (hx : ∀ t ∈ U, (X t).Plain) (la : LiftsOn a U) (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => force (a t) (X t)) U :=
  have l := la.comp (U := {z : A × KS2 | z.1 ∈ U}) (.fst .id) fun _ h => h
  (bends.joint (fun _ _ => flat_good 1 _ _) hx
    (l.fst.pair (l.snd.fst.pair (.const _))) lx).addJ (tunes.joint hx la.snd.snd (.const _) lx)

theorem force_arc {X : K → Sheaf} {a : K → Pad}
    (hx : ∀ t ∈ delta, (X t).Plain) (ha : Arc a) (h : Arc X) :
    Arc (fun t => force (a t) (X t)) :=
  (bends.arc (fun _ _ => flat_good 1 _ _) hx
    (fun _ => ⟨ha.1,ha.2.1,.const _⟩) h).gadd (tunes.arc hx ha.2.2 (.const _) h)

open Single (fee)

theorem force_price (hx : X.Plain) {a} (ha : Price p a) (px : Price q X) :
    Price (p+q-fee) (force a X) := by
  refine Price.add ?_ (tunes.price hx ha.2.2 .zero px)
  exact (bends.price (flat_good 1 _ _) hx (fun _ => ⟨ha.1,ha.2.1,.zero⟩) px).mono
    (by rw [max_eq_left (by norm_num : (1:ℝ)/10 ≤ 1), one_mul])

theorem force_subtract (hx : X.Plain) (hy : Y.Plain) (a b) :
    force a X - force b Y = force (a-b) X + force b (X-Y) := by
  rw [sub_eq_iff_eq_add, add_assoc, ← force_add (hx.sub hy) hy, sub_add_cancel,
    ← add_force hx, sub_add_cancel]

/-! ## Phase column -/

variable {t : Stem}

/-- Here even a non-active carrier can be included: both tally and slot vanish
when empty. The phase carrier itself is an infinitesimal phase generator on
this single slot. -/
def clockHand (i : Clr) (X : Sheaf) : Sheaf :=
  KC.I • slot i X

def clockEye (i : Clr) : Eye Sheaf Sheaf where
  view := clockHand i
  add _ _ := by rw [clockHand, slot_add, smul_add]; rfl
  smul _ _ := by rw [clockHand, slot_smul, smul_comm]; rfl
  price hx := by simpa only [zero_add] using! Price.I.smul ((slotEye i).price hx)
  arc hx w z k := Arc.mul (.const KC.I) ((slotEye i).arc hx w z k)

theorem clock_joint (i) {X : A → Sheaf} (lx : Sheaf.Joint X U) :
    Sheaf.Joint (fun t => clockHand i (X t)) U :=
  (LiftsOn.const KC.I).smul (slot_joint i lx)

theorem clock_lone (i) (X) : Lone i (clockHand i X) :=
  (lone_slot i X).csmul _

theorem clock_fit (i) (hx : Sheaf.Fits C e p X) : Sheaf.Fits C e p (clockHand i X) :=
  (slot_fit i hx).smulC _

theorem clock_act (i) (X : Sheaf) (r α) :
    clockHand i (X.act r α) = (clockHand i X).act r α := by
  rw [clockHand, clockHand, slot_act, Sheaf.act_smulC]

theorem clock_car (i) (X) : clockHand i X (car i) = KC.I • X (car i) := by
  rw [clockHand, Pi.smul_apply, slot_car]

theorem clock_phase (i) (x : Bud) (lam j) :
    phaseTap lam (clockHand i x.X) x.X j = if i = j then tally i x else 0 := by
  rw [(clock_lone i _).phase, clock_car, Pack.kip2_smul_left, KC.conj_I]
  simp only [neg_mul, KC.neg_im, neg_neg, KC.mul_im, KC.I_re, KC.I_im, zero_mul,
    one_mul, zero_add, tally]

theorem ph_eq (hs : s.toBud.Fits s.can e p) (i) :
    s.phCol i = (tally i s.toBud)⁻¹ • clockHand i s.X := by
  unfold Stem.phCol
  split
  · rw [((clock_lone i s.X).smul _).one, Pi.smul_apply, clock_car]; rfl
  · rename_i h
    rw [tally_empty hs (not_not.mp h), inv_zero, zero_smul]

theorem ph_lone (s : Stem) (i) : Lone i (s.phCol i) := by
  intro w hw
  unfold Stem.phCol
  split
  · rw [Pi.single_eq_of_ne hw]
  rfl

theorem ph_fit (hs : s.toBud.Fits s.can e p) (i) :
    Sheaf.Fits s.can e p (s.phCol i) := by
  rw [ph_eq hs]
  exact (clock_fit i hs.X).smul _

theorem ph_test (s : Stem) (Y i) :
    s.phaseTest Y i = budPair 1 (s.phCol i) Y :=
  ((ph_lone s i).pair_one Y).symm

namespace Bench
variable (b : Bench s pr e p)
include b

theorem ph_act (r α i) :
    (s.act r α).phCol i = (s.phCol i).act r α := by
  have g : (s.act r α).toBud.Fits (s.act r α).can e p := b.house.act b.fit r α
  rw [ph_eq g, ph_eq b.fit, Stem.act]
  dsimp only
  rw [b.clear.tally_act, Sheaf.act_smul, ← clock_act]
  rfl

theorem tally_ne (hi : s.Active i) : tally i s.toBud ≠ 0 := (b.number_pos hi).ne'

theorem tally_inv (i) : Price (-10) (tally i s.toBud)⁻¹ := by
  by_cases h : s.Active i
  · exact b.number_inv h
  rw [tally_empty b.fit (not_not.mp h), inv_zero]
  exact .zero

theorem ph_tap (hi : s.Active i) (lam j) :
    phaseTap lam (s.phCol i) s.X j = if i = j then 1 else 0 := by
  rw [ph_eq b.fit, phaseTap_bilinear.smul_left, clock_phase]
  split
  · rw [inv_mul_cancel₀ (b.tally_ne hi)]
  rw [mul_zero]

theorem ph_phase (α i) :
    s.phaseTest (s.X.rPhase α) i = if s.Active i then α i else 0 := by
  rw [ph_test]
  split
  · rename_i hi
    rw [budPair_rPhase]
    simp only [b.ph_tap hi, ite_self, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rename_i hi
    rw [Stem.phCol, ite_eq_right hi, budPair_bilinear.zero_left]

end Bench

/-! ## Geometric columns -/

/-- Pad coefficients depend only on canopy. The last argument is a
table of three vectors: axes divided by impact. -/
def table (τ : K) (v : Fin 3 → Vec) : Fin 4 → Pad :=
  arr4 (-τ,1,0) (-1,0,v 2) (0,0,-v 1) (0,0,v 0)

def rows (s : Stem) (i) (k) := (s.can.impact i)⁻¹ • s.body k

def peg (s : Stem) (i) (k) :=
  if s.Pin i then table (s.can.τ i) (rows s i) k else 0

theorem peg_put (s : Stem) (x : Bud) : peg (s.put x) = peg s := rfl

/-- Expansions in elementary pads. -/
theorem peg_expansion (hi : s.Pin i) :
    peg s i = arr4
      (unitT + (-s.can.τ i) • unitE)
      ((s.can.impact i)⁻¹ • spinPad (s.body 2) + (-1:K) • unitE)
      ((-(s.can.impact i)⁻¹) • spinPad (s.body 1))
      ((s.can.impact i)⁻¹ • spinPad (s.body 0)) := by
  funext k
  rw [peg, ite_eq_left hi, table]
  simp only [unitT, unitE, spinPad, Prod.smul_mk, smul_zero, Prod.mk_add_mk, smul_eq_mul,
    mul_one, mul_zero, zero_add, add_zero]
  rw [neg_smul]; rfl

theorem map_four {M N : Type} (f : M → N) (a b c d) (k) :
    f (arr4 a b c d k) = arr4 (f a) (f b) (f c) (f d) k := by
  fin_cases k <;> rfl

theorem pin_op (hi : s.Pin i) (hx : X.Plain) (w k) :
    s.pinOp i (X w) k = force (peg s i k) X w := by
  rw [peg_expansion hi, map_four (force · X w)]
  simp only [Stem.pinOp, add_force hx, smul_force hx, Pi.add_apply, Pi.smul_apply,
    force_E_at hx, force_T_at hx, force_spin_at hx]
  simp only [neg_smul, one_smul, sub_eq_add_neg]

theorem geo_eq (hs : Clear s.toBud) (i k) :
    s.geoCol i k = (energy i s.toBud)⁻¹ • force (peg s i k) (slot i s.X) := by
  have l := (lone_slot i s.X).force (peg s i k)
  unfold Stem.geoCol
  split
  · rename_i hi
    rw [(l.smul _).one, Pi.smul_apply, force_loc (slot_car i s.X), ← pin_op hi hs.plain]
    rfl
  · rename_i n
    rw [peg, ite_eq_right n, zero_force (slot_plain i hs.plain), smul_zero]

theorem geo_lone (s : Stem) (i k) : Lone i (s.geoCol i k) := by
  intro w hw
  unfold Stem.geoCol
  split
  · rw [Pi.single_eq_of_ne hw]
  rfl

theorem House.geo_fit (h : House s.can e p) (hs : s.toBud.Fits s.can e p) (i k) :
    Sheaf.Fits s.can e p (s.geoCol i k) := by
  rw [geo_eq (h.clear hs)]
  exact (force_fit h (slot_fit i hs.X) _).smul _

theorem pin_ne (hi : s.Pin i) : i ≠ 0 := by
  rintro rfl
  apply hi.1
  rw [← abs_eq_zero, hi.2, Fin.val_zero, Nat.cast_zero]

theorem geo_pair (s : Stem) (i k) (lam) (Y) :
    budPair lam (s.geoCol i k) Y = budPair 1 (s.geoCol i k) Y := by
  by_cases h : s.Pin i
  · exact (geo_lone s i k).pair_unsat (pin_ne h) ..
  rw [Stem.geoCol, ite_eq_right h, budPair_bilinear.zero_left, budPair_bilinear.zero_left]

theorem geo_slot (hs : Clear s.toBud) (i k lam Y Z) (h : Y (car i) = Z (car i)) :
    budPair lam (s.geoCol i k) Y =
      (energy i s.toBud)⁻¹ * budPair 1 (force (peg s i k) (slot i s.X)) Z := by
  rw [geo_pair, (geo_lone s i k).pair_congr h, geo_eq hs, budPair_bilinear.smul_left]

theorem pins_eq (s : Stem) (i k) :
    budPair 1 (s.geoCol i k) s.X = 2 * s.pins i k := by
  rw [(geo_lone s i k).pair_one, ← Pack.kip2_conj_symm, KC.conj_re, Stem.geoCol, Stem.pins]
  split
  · rw [Pi.single_eq_same, Pack.kip2_real_right, KC.smul_re, div_eq_inv_mul]; rfl
  · rw [Pi.zero_apply, Pack.kip2_zero_right, KC.zero_re]

namespace Bench

variable (b : Bench s pr e p)
include b

theorem energy_ne (hi : s.Active i) : energy i s.toBud ≠ 0 :=
  (b.mass hi).ne_zero

theorem packet (i) : (slot i s.X).Cased :=
  (slot_fit i b.fit.X).cased b.house

theorem peg_center (hi : s.Pin i) (k) :
    budPair 1 (force (peg s i k) (slot i s.X)) (slot i s.X) = 0 := by
  have h := pins_eq s i k
  rw [geo_slot b.clear _ _ _ _ _ (slot_car i s.X).symm, b.pins, Pi.zero_apply,
    Pi.zero_apply, mul_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (b.energy_ne hi.1))

theorem geo_phase (i k j) : phaseTap s.lam (s.geoCol i k) s.X j = 0 := by
  have h : phaseTap s.lam (s.geoCol i k) (slot i s.X) j = 0 := by
    rw [geo_eq b.clear, phaseTap_bilinear.smul_left, force_phase (b.packet i), mul_zero]
  rw [(geo_lone s i k).phase, slot_car] at h
  rwa [(geo_lone s i k).phase]

theorem geo_time (hi : s.Pin i) (k) :
    budPair s.lam (s.geoCol i k) (s.X.rTime 0) = arr4 1 0 0 0 k := by
  rw [geo_slot b.clear _ _ _ _ ((slot i s.X).rTime 0), force_time (b.packet i),
    ← energy_eq, mul_left_comm, inv_mul_cancel₀ (b.energy_ne hi.1), mul_one,
    peg, ite_eq_left hi, table, map_four (fun a : Pad => a.2.1)]
  rw [Sheaf.rTime, Sheaf.rTime, slot_car]

theorem geo_dil (hi : s.Pin i) (k) :
    budPair s.lam (s.geoCol i k) s.X.rDil = arr4 (s.can.τ i) 1 0 0 k := by
  rw [geo_slot b.clear _ _ _ _ (slot i s.X).rDil, force_dil (b.packet i),
    ← energy_eq, mul_neg, mul_left_comm, inv_mul_cancel₀ (b.energy_ne hi.1), mul_one,
    peg, ite_eq_left hi, table, map_four (fun a : Pad => -a.1)]
  · simp only [neg_neg, neg_zero]
  · rw [Sheaf.rDil, Sheaf.rDil, slot_car]

end Bench

def bodyMap (s : Stem) (i) (u : Vec) := (s.can.impact i)⁻¹ • (s.can.frm.rotate *ᵥ u)

theorem spin_resolve (hi : s.Pin i) (u) :
    spinPad (bodyMap s i u) = u 0 • peg s i 3 + (-u 1) • peg s i 2 +
      u 2 • (peg s i 1 + unitE) := by
  simp only [spinPad, peg, ite_eq_left hi, table, arr4_1, arr4_2, arr4_3, unitE,
    Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, neg_add_cancel,
    neg_smul_neg]
  refine Prod.ext rfl (Prod.ext rfl (funext fun j => ?_))
  simp only [bodyMap, Pi.smul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Pi.add_apply, rows, Stem.body, smul_eq_mul]
  ring

def pin_axis (k) := arr4 0 (axis 2) (-axis 1) (axis 0) k

theorem axis_rot (r : KS3) (j) : r.rotate *ᵥ axis j = r.rotate.col j := by
  funext n
  rw [axis, Matrix.mulVec, dotProduct_single, mul_one]
  rfl

theorem body_axis (s : Stem) (i j) : bodyMap s i (axis j) = rows s i j := by
  rw [bodyMap, axis_rot]
  rfl

theorem peg_spin (hi : s.Pin i) (k) : (peg s i k).2.2 = bodyMap s i (pin_axis k) := by
  rw [peg, ite_eq_left hi, table, map_four (fun a : Pad => a.2.2), pin_axis, map_four (bodyMap s i),
    body_axis, body_axis, bodyMap, Matrix.mulVec_zero, smul_zero, bodyMap, Matrix.mulVec_neg,
    axis_rot, smul_neg]
  rfl

theorem body_cross (s : Stem) (i) (v u : Vec) :
    cross3 v (bodyMap s i u) = bodyMap s i (cross3 (s.can.frm.rotateᵀ *ᵥ v) u) := by
  rw [bodyMap, GradCalc.cross_smul, bodyMap, GradCalc.rot_cross, GradCalc.rot_unrot]

theorem pin_angle (s : Stem) (v : Vec) (k) :
    -(cross3 (s.can.frm.rotateᵀ *ᵥ v) (pin_axis k) 2) =
      arr4 0 0 (v ⬝ᵥ s.body 0) (v ⬝ᵥ s.body 1) k := by
  rw [dotProduct_comm v, dotProduct_comm v (s.body 1)]
  let u := s.can.frm.rotateᵀ *ᵥ v
  change -((cross3 u (pin_axis k)) 2) = arr4 0 0 (u 0) (u 1) k
  rw [pin_axis, map_four (fun w => -(cross3 u w 2))]
  simp [cross3, arr3_2, axis]

namespace Bench

variable (b : Bench s pr e p)
include b

/-- Angular momentum of a pinned carrier, tested on body axes
already scaled by inverse impact. -/
theorem body_momentum (hi : s.Pin i) (u) :
    budPair 1 (force (spinPad (bodyMap s i u)) (slot i s.X)) (slot i s.X) =
      u 2 * (2 * energy i s.toBud) := by
  have h := (b.packet i).plain
  rw [spin_resolve hi]
  simp only [add_force h, smul_force h, budPair_bilinear.add_left,
    budPair_bilinear.smul_left, b.peg_center hi, force_energy (b.packet i),
    mul_zero, zero_add, energy_eq]

theorem geo_turn (hi : s.Pin i) (k v) :
    budPair s.lam (s.geoCol i k) (s.X.rTurn v) =
      arr4 0 0 (v ⬝ᵥ s.body 0) (v ⬝ᵥ s.body 1) k := by
  rw [geo_slot b.clear _ _ _ _ ((slot i s.X).rTurn v), force_turn (b.packet i),
    peg_spin hi, body_cross, b.body_momentum hi, ← pin_angle]
  · rw [mul_comm (2:K), ← mul_assoc, neg_div, mul_div_cancel_right₀ _ (by norm_num : (2:K) ≠ 0),
      mul_neg, mul_left_comm, inv_mul_cancel₀ (b.energy_ne hi.1), mul_one]
  · rw [Sheaf.rTurn, Sheaf.rTurn, slot_car]

end Bench

/-! ## Differentials of the pins -/

private theorem delta_congr {f g : K → K} {x}
    (hf : HasDifZ f 0 1 x) (e : ∀ t ∈ delta, f t = g t) : HasDifZ g 0 1 x :=
  hf.congr ((mem_nhdsZ.mpr (WideZ.delta.near zero_mem_delta)).mono e)

/-- Linearize a symmetric quadratic form. -/
private theorem force_derivative (h : House C e p) (a) {X : K → Sheaf}
    (hx : ∀ t ∈ delta, Sheaf.Fits C e p (X t)) (ax : Arc X) :
    HasDifZ (fun t => budPair 1 (force a (X t)) (X t)) 0 1
      (2 * budPair 1 (force a (X 0)) (difZ X 0 1)) := by
  let Y t := force a (X t)
  have px t g := ((hx t g).cased h).plain
  have py (t) (g : t ∈ delta) : (Y t).Plain :=
    ((force_fit h (hx t g) _).cased h).plain
  have p := px _ zero_mem_delta
  have ay : Arc Y := force_arc px (.const _) ax
  have flip : budPair 1 (difZ Y 0 1) (X 0) = budPair 1 (Y 0) (difZ X 0 1) := by
    have d := hasDifZ_budPair py (fun _ _ => p) ay (.const _) 1 zero_mem_delta
    have f := hasDifZ_budPair (fun _ _ => py _ zero_mem_delta) px (.const _) ax 1 zero_mem_delta
    rw [(HasDifZ.const _).difZ, budPair_bilinear.zero_right, add_zero] at d
    rw [(HasDifZ.const _).difZ, budPair_bilinear.zero_left, zero_add] at f
    refine (delta_congr d ?_).uniq f
    exact fun t g => (force_pair (px t g) p _ _).trans (budPair_comm ..)
  have d := hasDifZ_budPair py px ay ax 1 zero_mem_delta
  rwa [flip, ← two_mul] at d

theorem pins_formula (hs : Clear s.toBud) (i k) :
    s.pins i k =
      (energy i s.toBud)⁻¹ *
        budPair 1 (force (peg s i k) (slot i s.X)) (slot i s.X) * (2:K)⁻¹ := by
  rw [← geo_slot hs _ _ 1 s.X _ (slot_car i s.X).symm, pins_eq, mul_comm,
    inv_mul_cancel_left₀ (by norm_num : (2:K) ≠ 0)]

theorem Bench.pin_path (b : Bench s pr e p) {x}
    (hx : Trail s.can e p x) (h₀ : x 0 = s.toBud) (dx : HasDifZ x 0 1 y) :
    HasDifZ (fun t => (s.put (x t)).pins) 0 1
      (fun i k => budPair 1 (s.geoCol i k) y.X) := by
  refine hasDifZ_pi_iff.mpr fun i => hasDifZ_pi_iff.mpr fun k => ?_
  by_cases hi : s.Pin i
  · have a := b.house.mEnergy i
    have de := (a.path hx).inv (by rw [h₀]; exact b.energy_ne hi.1)
    let X t := slot i (x t).X
    have dX : HasDifZ X 0 1 (slot i y.X) := (slotEye i).hasDifZ (Bud.eye_X.hasDifZ dx)
    have ax : Arc X := (slotEye i).arc (Bud.eye_X.arc hx.arc)
    have X₀ : X 0 = slot i s.X := congrArg (fun z : Bud => slot i z.X) h₀
    have df := force_derivative b.house (peg s i k) (X := X) (fun t g => slot_fit i (hx.fits t g).X) ax
    have d := (de.mul df).mul (HasDifZ.const (2:K)⁻¹)
    rw [dX.difZ, mul_zero, add_zero, X₀, h₀, b.peg_center hi, mul_zero, zero_add,
      mul_assoc, mul_comm (2:K), mul_inv_cancel_right₀ (by norm_num : (2:K) ≠ 0)] at d
    rw [geo_slot b.clear _ _ _ _ _ (slot_car i y.X).symm]
    refine delta_congr d fun t g => ?_
    exact (pins_formula (s := s.put _) (b.house.clear (hx.fits t g)) i k).symm
  rw [Stem.geoCol, ite_eq_right hi, budPair_bilinear.zero_left]
  exact delta_congr (.const 0) (fun _ _ => (ite_eq_right hi).symm)

theorem Bench.has_pins (b : Bench s pr e p) (hy : y.Fits s.can e p) :
    HasDifZ (fun z => (s.put z).pins) s.toBud y
      (fun i k => budPair 1 (s.geoCol i k) y.X) :=
  hasDifZ_line_iff.mp (b.pin_path (b.house.trail b.fit hy)
    (by rw [zero_smul, add_zero])
    ((hasDifZ_line_iff (f := fun z => z) (x := s.toBud) (v := y)).mpr HasDifZ.id))

theorem Bench.dPins (b : Bench s pr e p) (hy : y.Fits s.can e p) :
    s.dPins y = fun i k => budPair 1 (s.geoCol i k) y.X :=
  (b.has_pins hy).difZ

theorem Bench.tests (b : Bench s pr e p) : s.ColumnTests e p where
  dPins hy i k := by rw [b.dPins hy, geo_pair]
  time hi := b.geo_time hi
  dil hi := b.geo_dil hi
  turn hi := b.geo_turn hi
  geoCol_phase := b.geo_phase
  phCol_phase hi := b.ph_tap hi _
  phaseTest := b.ph_phase

theorem makeWard : WardLaw where
  ward hx := (clear_of_air hx).ward
  tests hs he := Bench.tests ⟨hs,he⟩
  echoes hs he := Bench.echoes ⟨hs,he⟩

theorem makeHigh : HighCellarTheory where
  variations hs he := Bench.nodal ⟨hs,he⟩
  joint h ls ly py :=
    have l := lifting_of h ls ly py
    ⟨l.dG,l.dρ,l.dσ⟩
  travel he hs ax i hy ay py :=
    have g : Tram _ _ _ _ := ⟨fun t ht => ⟨hs t ht,he⟩,ax,i⟩
    have l := g.trail hy ay py
    ⟨g.root.house.mG.arc_diff g.self l, g.root.house.mρ.arc_diff g.self l,
      g.root.house.mσ.arc_diff g.self l⟩
  chain {C k p e} hd he {z _ _} f a b d := by
    have h : House C e p := hd.housed he
    have t : Trail C e p z := ⟨f,a,_,b⟩
    rw [← d.difZ]
    exact ⟨h.mG.path t, h.mρ.path t, h.mσ.path t, h.mStress.path t,
      h.mImpact.path t, h.mTime.path t, h.mVirial.path t, h.mGust.path t,
      h.mPot.path t, fun _ => h.mShare.path t⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Cellar.makeWard
scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Cellar.makeHigh

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Cellar
