module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Angular.Harvest
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticePlayed
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.LatticeSong
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Price
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseZPrice
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.KArith

/-!
# Assembly of the angular solve

Reflecting proof, angular synthesis at fixed increments (ADS `iprice`).

First construct and justify the slot charges called for by the angular inverse.

We then construct the full ticket (a variation at fixed increments). Inputs:

* Targets have been translated into total torque and, in each motif
  copy, required change in the average radiation.
* Donating directions at active sites have been prepared; they act
  correctly on isolated-cell controls and outputs.
* The channel solve, fee and routing mechanisms predict that suitable
  currents of these donors will give the required output in total.
  The fee takes account of scalar level and torque remedies, and
  donors respect the slots and signs needed for activation.

Check that the actual outputs agree with the prediction, to positive
gain. For instance, local packet responses are tiny when inserting
the predicted level variation, and also with the actual level variation
since the mass mismatch is tiny and we closely predicted the level
response to the predicted mass.

* `makeMomentSolve` provides the solve needed for the torque
  and trigonometric row, not the cotangent row.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Angular

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Use common hypotheses in internal lemmas.

set_option linter.unusedSectionVars false

/-!
# The fee for remedying level changes

The angular solve sees a fee operator in channel normalization, on the spin
and latitude nodes at one channel. Construct the operator, and show how
to realize simultaneously prescribed coefficients across channels and
copies, as coefficients at packet sites (currents). The fee currents must
charge the potential due to the full main mass variation.

For locality, we define the fee of a coefficient family by **actually**
computing the response at the sites, to that family occupying just its
(channel, copy); we then group these values at spin nodes. After assembly
of families, within each slot the full mass variation matches that used to
compute the fee throughout the radius of influence (where we are active),
so the potential still matches to high accuracy. This avoids any need to
commute the potential operator with summations.

* `Carries`: an individual current realizing coefficients. Its moment
  contributions are *exactly* as expected on rotation prototypes.
* `Routes`: pair of main and fee currents.
* `routes`: build the fee with needed properties.
-/

noncomputable section

open ZoomCalc Angle Motif

variable [Request] [Design] [Block] [Loom]

open Script (chan node run)

variable [Script]

/-- Current contribution to the indicated scalar output. -/
def power (v : Site → K) (D : Item) (i : Site) : K :=
  v i * D (chan i) (node i) (az i)

structure Carries (R : Room) (e : ℝ) (y : Chart) (v : Site → K) : Prop where
  lifts : Lifts v
  off {i} : i ∉ active R e → v i = 0
  price : Price (-(c 62.5 : ℝ)) v
  lifts_power {D} : NodeJoint D chans → Lifts (power v D)
  mean {D r} : NodeJoint D chans → r ∈ copyZ.set →
    copyMean r (power v D) =
      (∫ᶻ m, readout (y r m) (D m) ∂chanZ e) / unitScale

variable [Loft] [Vapor]

structure Routes (R : Room) (e : ℝ) (fee : Fee) (y : Chart) (v w : Site → K) : Prop where
  main : Carries R e y v
  charge : Carries R e (fun r m => fee r m (y r m)) w
  nonneg {i} : i ∈ active R e →
    0 ≤ y (copy i) (chan i) (node i) (az i) → 0 ≤ v i
  level : Price (0.01 * Jj) (level (power v massItem) - power w massItem)

end

noncomputable section

section
open scoped KArith
open ZoomCalc Angle Motif
open Script (chan node run)

variable [Request] [Design] [Block] [Loom]
variable {p q : ℝ} {i j : Site} {x y : Site → K}
variable {X S : Type} [Reps X S] {U : Set X}

/-! ## Level variation -/

variable [GenericTheory]

section
open Vapor
variable [Loft] [Vapor] [LoftLaws] [VaporAD]

theorem level_joint {x : X → Site → K}
    (hx : Joint U x) (px : ∀ t ∈ U, Tangent p (x t)) :
    Joint U (fun t => level (x t)) :=
  ((LiftsOn.const 0).sub (VaporAD.lifts (fun _ _ => LoftLaws.margins) px
    (LiftsOn.id.snd.post LoftLaws.margins.lifts) hx)).sub
    (LiftsOn.mul hx (LiftsOn.id.snd.post LoftLaws.H_lifts))

theorem price_level (hx : Lifts x) (px : Price p x) : Price p (level x) := fun i =>
  (Price.zero.sub ((VaporAD.variation LoftLaws.margins ⟨hx, px⟩).pot_bound.price i)).sub
    (by simpa using (px i).mul (LoftLaws.H_price i))

theorem locality (hx : Lifts x) (px : Price p x) (hi : ∀ j, i.steps j ≤ radius → x j = 0) :
    Price (p+saving) (level x i) := by
  have hi' : i.steps i ≤ radius :=
    le_trans (min_le_left ..) (by simpa using (mon_pos _).le)
  rw [level, hi i hi', zero_mul, sub_zero]
  exact Price.zero.sub ((VaporAD.variation LoftLaws.margins ⟨hx, px⟩).locality hi).1

theorem tangent (hx : Lifts x) : ∃ p, Tangent p x :=
  let ⟨_, hp⟩ := (Site.compact.image hx).exists_price
  ⟨_, hx, fun i => hp _ ⟨i, trivial, rfl⟩⟩

theorem level_eq (x : Site → K) :
    level x = 0 - dpot Loft.o.σ x - x * Sh.H := rfl

theorem level_add (hx : Lifts x) (hy : Lifts y) : level (x+y) = level x + level y := by
  obtain ⟨_, px⟩ := tangent hx
  obtain ⟨_, py⟩ := tangent hy
  rw [level_eq, level_eq, level_eq, (VaporAD.variation LoftLaws.margins px).pot_add py, add_mul]
  abel

theorem level_smul (hx : Lifts x) (a : K) : level (a • x) = a • level x := by
  obtain ⟨_, px⟩ := tangent hx
  rw [level_eq, level_eq, (VaporAD.variation LoftLaws.margins px).pot_smul,
    smul_sub, smul_sub, smul_zero, smul_mul_assoc]

theorem level_zero : level 0 = 0 := by simpa using level_smul (.const 0) 0

theorem level_sub (hx : Lifts x) (hy : Lifts y) : level (x-y) = level x - level y :=
  eq_sub_of_add_eq ((level_add (hx.sub hy) hy).symm.trans (congrArg _ (sub_add_cancel ..)))

set_option linter.unusedSectionVars true in
theorem level_lip (hx : Lifts x) (hy : Lifts y) (hp : Price p (x - y)) :
    Price p (level x - level y) :=
  level_sub hx hy ▸ price_level (hx.sub hy) hp

end

/-! ## Slots -/

abbrev heart (u : K) : Prop := 4 * leg ≤ u ∧ u < 5 * leg

theorem wide {u} (h : heart u) : middle u :=
  ⟨by karith[h.1, leg_pos], by karith[h.2, leg_pos]⟩

variable [GridLaw] [Script] [ScriptOK]

omit [GenericTheory] [GridLaw] in
theorem patch_range (a b : K) :
    Patch Set.univ (fun i => a ≤ run i ∧ run i < b) :=
  let h z := Patch.const_le z lifts_run (fun i _ => run_intK i)
  (h a).and ((h b).not.congr fun _ _ => not_le)

omit [GenericTheory] [GridLaw] in
set_option linter.unusedSectionVars true in
theorem patch_active (R e) : Patch Set.univ (· ∈ active R e) :=
  (patch_selected e R).and (patch_range _ _)

variable {R : Room} {e : ℝ}

theorem spread (hj : Selected e R j) (hc : heart (run j))
    (hd : i.steps j ≤ Vapor.radius) :
    i ∈ active R e ∧ copy i = copy j ∧ chan i = chan j := by
  have ht := GridLaw.plateau hj (by karith[leg_pos, hc.1]) (by karith[leg_pos, hc.2])
  obtain ⟨l, r⟩ := GridLaw.active_far (ht.symm ▸ one_ne_zero)
  have ha : |(i : K) - j| ≤ leg := by
    have hv : Vapor.radius ≤ mon (-Jj + c 69) := by unfold Vapor.radius; zprice +sign []
    have hb : |(i : K) - j| ≤ Loom.N - Vapor.radius :=
      abs_le.mpr ⟨by karith[i.nonneg, hv, r], by karith[i.le_N, hv, l]⟩
    rcases min_le_iff.mp hd with h | h
    · exact h.trans (hv.trans (by zprice +sign [leg_exact, leg_pos]))
    · exact absurd h (by push Not; karith[hb])
  obtain ⟨hr, hm, hk, hu, hs⟩ := ScriptOK.of_room j R hj.1
  let v := run j + ((i : K) - j)
  have w : middle v := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp ha
    unfold v
    exact ⟨by karith[h₁, hc.1], by karith[h₂, hc.2]⟩
  have hv : v ∈ runZ.set :=
    mem_runZ.mpr ⟨(run_intK j).add (i.int.sub j.int), by karith[leg_pos, w.1],
      by karith[w.2, (by zprice +sign [leg_exact, leg_pos] : 1 ≤ leg)]⟩
  have hv' : slotSite R (copy j) (chan j) (node j) v = i := by
    apply Site.ext
    have he := slot_site_val R hr hm hk hu
    rw [hs] at he
    rw [slot_site_val R hr hm hk hv]
    unfold v; karith[he]
  have hs := ScriptOK.slot R _ _ _ _ hr hm hk hv
  rw [hv'] at hs
  obtain ⟨e₁, -, -, -, e₂, e₃, -, e₄⟩ := hs
  exact ⟨⟨⟨e₂, e₃.trans_le hj.2⟩, e₁.symm ▸ w⟩, e₄, e₃⟩

theorem lifts_index : Lifts (fun i : Site => (node i, az i)) :=
  ScriptOK.lifts_node.pair
    (GridLaw.lifts_az.comp Site.lifts_val fun i _ => i.int)

theorem index (hi : Selected e R i) : (node i, az i) ∈ nodes :=
  ⟨hi.node_mem, GridLaw.az_mem i.int⟩

theorem lifts_rows : Lifts (fun i => (copy i, chan i)) :=
  GridLaw.lifts_copy.pair ScriptOK.lifts_chan

/-! ## Current assembly -/

def factor : K := (2 * half) / (pitchCount * leg * unitScale)

theorem unit_pos : 0 < unitScale := mon_pos _

theorem factor_pos : 0 < factor :=
  div_pos intra_pos (mul_pos (mul_pos pitchCount_pos leg_pos) unit_pos)

theorem scale_price {z : K} (h : Price (-(c 61 : ℝ)) z) :
    Price (-(c 62.5 : ℝ)) (factor * z) := by
  unfold factor unitScale
  zprice [half_exact, pitchCount_exact, leg_exact, h]

abbrev Wire := K → K → Site → K

open scoped Classical

def feed (R : Room) (e : ℝ) (f : Wire) (i : Site) : K :=
  if Selected e R i then factor * f (copy i) (chan i) i else 0

structure Signal (R : Room) (e : ℝ) (y : Chart) (f : Wire) : Prop where
  lifts : LiftsOn (fun i => f (copy i) (chan i) i) {i | Selected e R i}
  price {i : Site} : Selected e R i → Price (-(c 61 : ℝ)) (f (copy i) (chan i) i)
  off {i : Site} : ¬ middle (run i) → f (copy i) (chan i) i = 0
  slot {r m k} : r ∈ copyZ.set → m ∈ (chanZ e).set → k ∈ pitchZ.set →
    ∀ D : K → K, LiftsOn D spinZ.set →
      (∫ᶻ u, (let i := slotSite R r m k u; f r m i * D (az i)) ∂runZ) =
      leg * ∫ᶻ a, y r m k a * D a ∂spinZ

namespace Signal
variable {y : Chart} {f : Wire} (h : Signal R e y f)
include h

theorem lifts_power {D} (hd : NodeJoint D chans) :
    Lifts (power (feed R e f) D) := by
  let s := {i | Selected e R i}
  have hx : LiftsOn (fun i => D (chan i) (node i) (az i)) s :=
    LiftsOn.comp hd ((ScriptOK.lifts_chan.pair lifts_index).restrict _) fun i hi =>
      ⟨(selected_of_room hi.1).channel, index hi⟩
  refine ((patch_selected e R).ite ((((LiftsOn.const factor).mul h.lifts).mul hx).mono
    (fun _ hi => hi.2)) (.const 0)).congr fun i _ => ?_
  simp [power, feed, ite_mul]

theorem slot_power (he : e ≤ a₁) {r m k D} (hd : NodeJoint D chans)
    (hr : r ∈ copyZ.set) (hm : m ∈ (chanZ e).set) (hk : k ∈ pitchZ.set) :
    (∫ᶻ u, power (feed R e f) D (slotSite R r m k u) ∂runZ) =
    (factor * leg) * ∫ᶻ a, y r m k a * D m k a ∂spinZ := by
  have hm' := chanZ_mono he hm
  have hx : LiftsOn (D m k) spinZ.set :=
    LiftsOn.comp₂ (hd.slice hm') (.const _) .id fun _ ha => ⟨hk, ha⟩
  rw [mul_assoc, ← h.slot hr hm hk _ hx, ← integralZ_const_mul]
  refine integralZ_congr fun u hu => ?_
  obtain ⟨-, -, -, -, -, e₁, e₂, e₃⟩ := ScriptOK.slot R _ _ _ _ hr hm' hk hu
  rw [power, feed, ite_eq_left (slot_selected he R hr hm hk hu), e₁, e₂, e₃, mul_assoc]

theorem carries (he : e ≤ a₁) : Carries R e y (feed R e f) where
  lifts :=
    (patch_selected e R).ite ((LiftsOn.const _).mul (h.lifts.mono fun _ hi => hi.2)) (.const _)
  off {i} hi := by
    rw [feed]
    split
    · rw [h.off (fun hc => hi ⟨‹_›, hc⟩), mul_zero]
    · rfl
  price i := by
    rw [feed]; split
    · exact scale_price (h.price ‹_›)
    · exact .zero
  lifts_power := h.lifts_power
  mean {D r} hd hr := by
    unfold copyMean
    rw [GridLaw.slot_sum R he hr]
    · have key (z : K) :
          z / unitScale = pitchCount * ((factor * leg) * z) / (2 * half) := by
        unfold factor
        field_simp [pitchCount_pos.ne', leg_pos.ne', unit_pos.ne', half_pos.ne']
      rw [key]
      refine congrArg (fun z => pitchCount * z / (2 * half)) ?_
      rw [← integralZ_const_mul]
      refine integralZ_congr fun m hm => ?_
      rw [readout, nodeAvg, ← integralZ_const_mul]
      exact integralZ_congr fun k hk => h.slot_power he hd hr hm hk
    · exact (GridLaw.lifts_cell.comp₂ (.const r) .id (fun _ hj => ⟨hr, hj⟩)).post (h.lifts_power hd)
    · intro _ _ hv; rw [power, feed, ite_eq_right hv, zero_mul]

end Signal

/-! ## The main wire -/

def pulse (z : Coeff) (i : Site) : K :=
  if heart (run i) then z (node i) (az i) else 0

def main (y : Chart) : Wire := fun r m => pulse (y r m)

theorem pulse_joint {T W : Type} [Reps T W] {V : Set T} {z : T → Coeff}
    (hz : NodeJoint z V) {t : X → T} (lt : LiftsOn t U) (ht : Set.MapsTo t U V)
    {s : X → Site} (ls : LiftsOn s U) (hs : ∀ x ∈ U, Selected e R (s x)) :
    LiftsOn (fun x => pulse (z (t x)) (s x)) U :=
  ((patch_range _ _).comp ls (Set.mapsTo_univ _ _)).ite
    ((LiftsOn.comp hz (lt.pair (ls.post lifts_index)) (fun x h => ⟨ht h, index (hs x h)⟩)).mono
      fun _ h => h.1)
    (.const _)

theorem price_pulse {z} (hz : NodePrice p z) (hi : Selected e R i) :
    Price p (pulse z i) := by
  rw [pulse]; split
  · exact hz _ (index hi).1 _ (index hi).2
  · exact .zero

theorem main_signal (he : e ≤ a₁) {y} (hy : ChartOK e y) (R : Room) :
    Signal R e y (main y) where
  lifts :=
    pulse_joint hy.joint (lifts_rows.restrict _) (fun _ hi => ⟨hi.copy_mem, hi.channel⟩)
      .id (fun _ hi => hi)
  price hi := price_pulse (hy.price hi.copy_mem hi.channel) hi
  off h := ite_eq_right (fun hc => h (wide hc))
  slot {r m k} hr hm hk D hd := by
    have hk' : LiftsOn (y r m k) spinZ.set :=
      LiftsOn.comp₂ (hy.joint.slice (x := (r, m)) ⟨hr, hm⟩) (.const k) .id
        fun _ ha => ⟨hk, ha⟩
    have hm' := chanZ_mono he hm
    have hs := GridLaw.spin_sum R hr hm' hk (a := 4) (b := 5)
      (intK_num _) (intK_num _) (by norm_num) (by norm_num) (by norm_num) (hk'.mul hd)
    rw [show (5:K)-4 = 1 by norm_num, one_mul] at hs
    rw [← hs]
    refine integralZ_congr fun u hu => ?_
    obtain ⟨e₁, -, -, -, -, -, e₂, -⟩ := ScriptOK.slot R _ _ _ _ hr hm' hk hu
    simp only [main, pulse, e₁, e₂, ite_mul, zero_mul]

/-! ## Potential on a lone channel -/

def solo (R : Room) (r m : K) (z : Coeff) (i : Site) : K :=
  if Selected a₁ R i ∧ copy i = r ∧ chan i = m then pulse z i * old m else 0

theorem price_old (m) : Price 0 (old m) := by
  rw [old]; split <;> zprice []

theorem solo_price {z} (hz : NodePrice p z) (R r m) : Price p (solo R r m z) := by
  intro i; rw [solo]; split
  next h => zprice [price_pulse hz h.1, price_old m]
  exact .zero

variable {r m : K}

structure Registry (r m : X → K) (U : Set X) : Prop where
  lr : LiftsOn r U
  lm : LiftsOn m U
  mem : ∀ x ∈ U, (r x, m x) ∈ table a₁

namespace Registry

theorem const (hr : r ∈ copyZ.set) (hm : m ∈ chans) :
    Registry (fun _ => r) (fun _ => m) U :=
  ⟨.const _, .const _, fun _ _ => ⟨hr, hm⟩⟩

variable {r m : X → K} (g : Registry r m U)
include g

theorem solo_joint {z} (hz : NodeJoint z U) (R) :
    Vapor.Joint U (fun x => solo R (r x) (m x) (z x)) := by
  let V := {q : X × Site | q.1 ∈ U}
  let W := {q ∈ V | Selected a₁ R q.2}
  have h₁ : Patch W (fun q => copy q.2 = r q.1) :=
    .eq (LiftsOn.id.snd.post GridLaw.lifts_copy)
      (g.lr.comp (.fst .id) fun _ h => h.1)
      (fun _ h => (mem_copyZ.mp h.2.copy_mem).1)
      (fun _ h => (mem_copyZ.mp (g.mem _ h.1).1).1)
  have h₂ : Patch W (fun q => chan q.2 = m q.1) :=
    .eq (LiftsOn.id.snd.post ScriptOK.lifts_chan)
      (g.lm.comp (.fst .id) fun _ h => h.1)
      (fun _ h => (mem_chanZ.mp h.2.channel).1)
      (fun _ h => (mem_chanZ.mp (g.mem _ h.1).2).1)
  have hp : Patch V (fun q => Selected a₁ R q.2) :=
    (patch_selected a₁ R).comp (.snd .id) (Set.mapsTo_univ ..)
  have hl := lifts_old.comp g.lm (fun _ h => (g.mem _ h).2)
  exact (hp.and_then (h₁.and h₂)).ite
    ((pulse_joint hz (.fst .id) (fun _ h => h.1) (.snd .id) (fun _ h => h.2.1)).mul
      (hl.comp (.fst .id) fun _ h => h.1))
    (.const _)

end Registry

theorem solo_lifts (hr : r ∈ copyZ.set) (hm : m ∈ chans)
    {z} (hz : NodeLifts z) (R) : Lifts (solo R r m z) :=
  LiftsOn.comp₂ (f := fun _ => solo R r m z)
    ((Registry.const (U := Set.univ) hr hm).solo_joint hz.joint R)
    .id .id fun _ _ => trivial

variable [Loft] [Vapor] [LoftLaws] [VaporAD]

/-- The level donor current on the slot. -/
def tax (R : Room) (r m : K) (z : Coeff) (i : Site) : K :=
  if middle (run i) then level (solo R r m z) i else 0

section
variable (R) (hr : r ∈ copyZ.set) (hm : m ∈ chans)
include hr hm

theorem price_tax {z} (hz : NodeLifts z) (pz : NodePrice p z) : Price p (tax R r m z) := by
  intro i
  rw [tax]; split
  · exact price_level (solo_lifts hr hm hz R) (solo_price pz R r m) i
  · exact .zero

theorem tax_mix {z z'} (hz : NodeLifts z) (hz' : NodeLifts z') (t : K) :
    tax R r m (t • z + z') = t • tax R r m z + tax R r m z' := by
  have h := solo_lifts hr hm hz R
  have lin : solo R r m (t • z + z') = t • solo R r m z + solo R r m z' := by
    funext; simp only [Pi.add_apply, Pi.smul_apply, solo, pulse, smul_eq_mul]
    split_ifs <;> ring
  have hh : Lifts (t • solo R r m z) := (LiftsOn.const t).smul h
  funext; simp only [Pi.add_apply, Pi.smul_apply, tax, lin,
    level_add hh (solo_lifts hr hm hz' R), level_smul h]
  split <;> simp
end

theorem level_sat (R r) (hs : satellite m = true) (z) : level (solo R r m z) = 0 := by
  have h : solo R r m z = 0 := by funext; simp [solo, old, hs]
  rw [h, level_zero]

theorem Registry.tax_joint {r m : X → K} (g : Registry r m U) {z} (hz : NodeJoint z U)
    (pz : ∀ x ∈ U, NodePrice p (z x)) (R) :
    Vapor.Joint U (fun x => tax R (r x) (m x) (z x)) :=
  let h := level_joint (g.solo_joint hz R) (p := p) (fun _ hx =>
    ⟨solo_lifts (g.mem _ hx).1 (g.mem _ hx).2 (hz.slice hx) R,
      solo_price (pz _ hx) _ _ _⟩)
  ((patch_range _ _).comp (.snd .id) (Set.mapsTo_univ ..)).ite
    (LiftsOn.mono h fun _ hx => hx.1) (.const _)

/-! ## Grouping at azimuths

We group our charges by azimuth within each slot. It's important to
count with the correct weight: even at the level of prices we can't
afford to lose the spin period.
-/

variable [IntegrationTheory]

def weight (a b : K) : K := if a = b then turnPeriod / leg else 0

theorem positive (a b) : 0 ≤ weight a b :=
  by rw [weight]; split; exact (div_pos turnPeriod_pos leg_pos).le; exact le_rfl

theorem lifts_weight {a b : X → K} (ha : LiftsOn a U) (hb : LiftsOn b U)
    (h : ∀ x ∈ U, a x ∈ spinZ.set ∧ b x ∈ spinZ.set) :
    LiftsOn (fun x => weight (a x) (b x)) U :=
  (Patch.eq ha hb (fun _ hx => (mem_spinZ.mp (h _ hx).1).1)
    (fun _ hx => (mem_spinZ.mp (h _ hx).2).1)).ite (.const _) (.const _)

theorem row {a} (ha : a ∈ spinZ.set) :
    (∫ᶻ b, weight a b ∂spinZ) = 1 / leg := by
  rw [spinZ, integral_scaleZ_k, gridBoxZ_eq_single ha]
  · rw [weight, ite_eq_left rfl]
    field_simp [turnPeriod_pos.ne']
  · exact fun _ _ h => ite_eq_right (Ne.symm h)

theorem column {b} (hb : b ∈ spinZ.set) (t : K) (D : K → K) :
    leg * (∫ᶻ a, weight a b * t * D a ∂spinZ) = t * D b := by
  rw [spinZ, integral_scaleZ_k, gridBoxZ_eq_single hb]
  · rw [weight, ite_eq_left rfl]
    field_simp [turnPeriod_pos.ne', leg_pos.ne']
  · intro _ _ h
    simp [weight, h]

variable {k : K}
section
variable (R) (hr : r ∈ copyZ.set) (hm : m ∈ chans) (hk : k ∈ pitchZ.set)
include hr hm hk

theorem budget {a} (ha : a ∈ spinZ.set) :
    (∫ᶻ u, weight a (az (slotSite R r m k u)) ∂runZ) = 10 := by
  have hw : LiftsOn (weight a) spinZ.set :=
    lifts_weight (.const _) .id (fun _ h => ⟨ha, h⟩)
  have h := GridLaw.spin_sum R hr hm hk (a := 0) (b := 10) .zero (intK_num _)
    le_rfl (by norm_num) le_rfl hw
  rw [row ha, sub_zero, ← mul_div_assoc, mul_one, mul_div_cancel_right₀ _ leg_pos.ne'] at h
  refine Eq.trans (integralZ_congr fun u hu => ?_) h
  obtain ⟨-, hl, hh⟩ := mem_runZ.mp hu
  exact (ite_eq_left ⟨by rwa [zero_mul], by karith[hh]⟩).symm

theorem lifts_slot : LiftsOn (slotSite R r m k) runZ.set := by
  have h := (GridLaw.lifts_slot R).comp
    ((LiftsOn.const r).pair ((LiftsOn.const m).pair ((LiftsOn.const k).pair .id)))
    (show Set.MapsTo _ runZ.set _ from fun _ hu => ⟨hr, hm, hk, hu⟩)
  exact h
end

def fee (R : Room) : Fee :=
  fun r m z k a => ∫ᶻ u, (let i := slotSite R r m k u; weight a (az i) * tax R r m z i) ∂runZ

theorem weighted {w f : K → K} (lw : LiftsOn w runZ.set) (pw : ∀ x, 0 ≤ w x)
    (b : integralZ runZ w = 10)
    (lf : LiftsOn f runZ.set) (pf : ∀ x, Price p (f x)) :
    Price p (∫ᶻ u, w u * f u ∂runZ) := by
  obtain ⟨x, -, hx⟩ := runZ.compact_set.exists_isMaxOn ⟨_, zero_runZ⟩ lf.abs
  have q (g : K → K) (hg : LiftsOn g runZ.set)
      (h : ∀ u ∈ runZ.set, g u ≤ |f x|) :
      (∫ᶻ u, w u * g u ∂runZ) ≤ 10 * |f x| := by
    rw [← b, ← integralZ_mul_const]
    exact integralZ_mono_finite (runZ_mass.symm ▸ runLength_pos.le)
      (lw.mul hg) (lw.mul (.const _)) fun u hu =>
        mul_le_mul_of_nonneg_left (h u hu) (pw u)
  have h₁ := q _ lf (fun u hu => (le_abs_self _).trans (hx hu))
  have h₂ := q (fun u => -f u) lf.neg (fun u hu => (neg_le_abs _).trans (hx hu))
  simp only [mul_neg, integralZ_neg] at h₂
  exact (show Price p (10 * |f x|) by zprice [pf x]).of_abs_le
    ((abs_le.mpr ⟨neg_le.mp h₂, h₁⟩).trans (le_abs_self _))

section
variable (R) (hr : r ∈ copyZ.set) (hm : m ∈ chans)
variable {z} (hz : NodeLifts z) (pz : NodePrice p z)
include hr hm hz pz

theorem tax_lifts : Lifts (tax R r m z) :=
  LiftsOn.comp₂ (f := fun _ => tax R r m z)
    ((Registry.const (U := Set.univ) hr hm).tax_joint hz.joint (fun _ _ => pz) R)
    .id .id fun _ _ => trivial

theorem price_fee : NodePrice p (fee R r m z) := by
  intro k hk a ha
  have ls := lifts_slot R hr hm hk
  exact weighted (lifts_weight (.const a) (ls.post lifts_index.snd)
      (fun _ _ => ⟨ha, GridLaw.az_mem (Site.int _)⟩))
    (fun _ => positive ..) (budget R hr hm hk ha)
    (ls.post (tax_lifts R hr hm hz pz))
    (fun _ => price_tax R hr hm hz pz _)

theorem slot_fee (hk : k ∈ pitchZ.set) {D : K → K} (hd : LiftsOn D spinZ.set) :
    (∫ᶻ u, (let i := slotSite R r m k u; tax R r m z i * D (az i)) ∂runZ) =
    leg * ∫ᶻ a, fee R r m z k a * D a ∂spinZ := by
  let s := slotSite R r m k
  have ls : LiftsOn (fun q => s q.2) (spinZ.set ×ˢ runZ.set) :=
    (lifts_slot R hr hm hk).comp (.snd .id) fun _ h => h.2
  let f := fun a u => weight a (az (s u)) * tax R r m z (s u) * D a
  have hl : LiftsOn (Function.uncurry f) (spinZ.set ×ˢ runZ.set) :=
    ((lifts_weight (.fst .id) (ls.post lifts_index.snd)
      (fun _ h => ⟨h.1, GridLaw.az_mem (Site.int _)⟩)).mul
       (ls.post (tax_lifts R hr hm hz pz))).mul (hd.comp (.fst .id) fun _ h => h.1)
  calc
    _ = leg * ∫ᶻ a, (∫ᶻ u, f a u ∂runZ) ∂spinZ := by
      rw [integralZ_swap_finite hl, ← integralZ_const_mul]
      exact integralZ_congr fun u _ =>
        (column (GridLaw.az_mem (s u).int) (tax R r m z (s u)) D).symm
    _ = _ := by simp only [fee, f, s, integralZ_mul_const]

end

theorem Registry.fee_joint {r m : X → K} (g : Registry r m U)
    {z} (hz : NodeJoint z U) (pz : ∀ x ∈ U, NodePrice p (z x)) (R) :
    NodeJoint (fun x => fee R (r x) (m x) (z x)) U := by
  let V := (U ×ˢ nodes) ×ˢ runZ.set
  have ls : LiftsOn (fun q => slotSite R (r q.1.1) (m q.1.1) q.1.2.1 q.2) V := by
    have l : LiftsOn (fun q => q.1.1) V := .fst (.fst .id)
    have h := (GridLaw.lifts_slot R).comp
      ((g.lr.comp l (fun _ h => h.1.1)).pair
        ((g.lm.comp l (fun _ h => h.1.1)).pair
          (LiftsOn.id.fst.snd.fst.pair (.snd .id))))
      (fun _ h => ⟨(g.mem _ h.1.1).1, (g.mem _ h.1.1).2, h.1.2.1, h.2⟩)
    exact h
  have lw := lifts_weight LiftsOn.id.fst.snd.snd (ls.post lifts_index.snd)
    (fun _ h => ⟨h.1.2.2, GridLaw.az_mem (Site.int _)⟩)
  have lt := LiftsOn.comp (g.tax_joint hz pz R) (LiftsOn.id.fst.fst.pair ls)
    (fun _ h => h.1.1)
  unfold NodeJoint fee
  exact LiftsOn.integralZ_finite (lw.mul lt)

theorem fee_ok (R) : FeeOK (fee R) where
  linear t hr hm hy hz := by
    funext k a
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fee, tax_mix R hr hm hy hz,
      ← integralZ_const_mul, ← integralZ_add]
    exact integralZ_congr fun _ _ => by ring
  zero _ _ _ hs := by
    funext
    simp [fee, tax, level_sat _ _ hs]
  price hr hm := price_fee R hr hm
  joint lr lm h hz pz := Registry.fee_joint ⟨lr, lm, h⟩ hz pz R

/-! ## Assembly and fee accuracy -/

def charge (R : Room) (y : Chart) : Wire :=
  fun r m => tax R r m (y r m)

namespace ChartOK
variable {y : Chart} (hy : ChartOK e y)
include hy

theorem slice (hr : r ∈ copyZ.set) (hm : m ∈ (chanZ e).set) :
    NodeLifts (y r m) :=
  hy.joint.slice (x := (r, m)) ⟨hr, hm⟩

variable (he : e ≤ a₁)
include he

theorem signal (R) :
    Signal R e (fun r m => fee R r m (y r m)) (charge R y) where
  lifts := by
    have g : Registry Prod.fst Prod.snd (table e) :=
      ⟨.fst .id, .snd .id, fun _ h => ⟨h.1, chanZ_mono he h.2⟩⟩
    have h := LiftsOn.comp (g.tax_joint hy.joint (fun _ h => hy.price h.1 h.2) R)
      ((lifts_rows.restrict {i | Selected e R i}).pair .id)
      (fun _ h => ⟨h.copy_mem, h.channel⟩)
    exact h
  price hi :=
    price_tax R hi.copy_mem (chanZ_mono he hi.channel)
      (hy.slice hi.copy_mem hi.channel) (hy.price hi.copy_mem hi.channel) _
  off h := ite_eq_right h
  slot hr hm hk _ hd :=
    slot_fee R hr (chanZ_mono he hm) (hy.slice hr hm) (hy.price hr hm) hk hd

end ChartOK

def sourceMass (R : Room) (e : ℝ) (y : Chart) :=
  power (feed R e (main y)) massItem

variable {y : Chart}

theorem mass_ne {i} (h : sourceMass R e y i ≠ 0) :
    Selected e R i ∧ heart (run i) := by
  by_contra! bad
  apply h
  rw [sourceMass, power, feed]
  split
  next hi => simp [main, pulse, bad hi]
  exact zero_mul _

theorem restrict_solo (hm : m ∈ (chanZ e).set) (j : Site) :
    factor * solo R r m (y r m) j =
    if copy j = r ∧ chan j = m then sourceMass R e y j else 0 := by
  by_cases h : copy j = r ∧ chan j = m
  · rw [ite_eq_left h]
    rcases h with ⟨rfl, rfl⟩
    have hs : Selected a₁ R j ↔ Selected e R j :=
      ⟨fun h => ⟨h.1, (mem_chanZ.mp hm).2.2⟩, fun h => selected_of_room h.1⟩
    rw [sourceMass, power, feed, solo]
    simp only [and_true, hs]
    split
    · rw [mul_assoc]; rfl
    · rw [mul_zero, zero_mul]
  · simp [solo, h]

namespace ChartOK
variable (hy : ChartOK e y) (he : e ≤ a₁)
include hy he

theorem carries (R) : Carries R e y (feed R e (main y)) :=
  (main_signal he hy R).carries he

theorem lifts (R) : Lifts (sourceMass R e y) :=
  (hy.carries he R).lifts_power joint_mass

theorem price_mass (R) : Price (-(c 62.5 : ℝ)) (sourceMass R e y) := by
  intro i
  simpa only [sourceMass, power, massItem, add_zero] using
    ((hy.carries he R).price i).mul (price_old (chan i))

theorem at_active (hi : i ∈ active R e) :
    Price (0.01 * Jj)
      (level (sourceMass R e y) i - power (feed R e (charge R y)) massItem i) := by
  have hr := hi.1.copy_mem
  have hm := hi.1.channel
  let x := solo R (copy i) (chan i) (y (copy i) (chan i))
  have hx : Lifts x :=
    solo_lifts hr (chanZ_mono he hm) (hy.slice hr hm) R
  have lp : Lifts (factor • x) := (LiftsOn.const factor).smul hx
  have pp : Price (-(c 62.5 : ℝ)) (factor • x) :=
    fun j => scale_price (solo_price (hy.price hr hm) _ _ _ j)
  have charge_eq : power (feed R e (charge R y)) massItem i = level (factor • x) i := by
    rw [power, feed, ite_eq_left hi.1, charge, tax, ite_eq_left hi.2, level_smul hx]
    change factor * level x i * old (chan i) = factor * level x i
    rw [old]
    split
    next h =>
      have hz : level x = 0 := level_sat _ _ h _
      simp [hz]
    exact mul_one _
  rw [charge_eq, ← Pi.sub_apply, ← level_sub (hy.lifts he R) lp]
  refine (locality ((hy.lifts he R).sub lp) ((hy.price_mass he R).sub pp) ?_).mono
    (by unfold Vapor.saving; price [])
  intro j hj
  change sourceMass R e y j - factor * solo R _ _ (y _ _) j = 0
  rw [restrict_solo hm, sub_eq_zero]
  split
  · rfl
  next h =>
    by_contra hn
    obtain ⟨_, e₁, e₂⟩ := spread (mass_ne hn).1 (mass_ne hn).2 hj
    exact h ⟨e₁.symm, e₂.symm⟩

theorem routes (R) :
    Routes R e (fee R) y (feed R e (main y)) (feed R e (charge R y)) where
  main := hy.carries he R
  charge := (hy.signal he R).carries he
  nonneg hi h := by
    rw [feed, ite_eq_left hi.1, main, pulse]
    apply mul_nonneg factor_pos.le
    split
    · exact h
    · exact le_rfl
  level i := by
    by_cases hi : i ∈ active R e
    · exact hy.at_active he hi
    rw [Pi.sub_apply, power, ((hy.signal he R).carries he).off hi,
      zero_mul, sub_zero]
    refine (locality (hy.lifts he R) (hy.price_mass he R) ?_).mono
      (by unfold Vapor.saving; price [])
    intro j hj
    by_contra hn
    exact hi (spread (mass_ne hn).1 (mass_ne hn).2 hj).1

end ChartOK

set_option linter.unusedSectionVars true in
theorem routes (R) (he : e ≤ a₁) :
    ∃ f, FeeOK f ∧ ∀ y, ChartOK e y → ∃ v w, Routes R e f y v w :=
  ⟨fee R, fee_ok R, fun _ hy => ⟨_, _, hy.routes he R⟩⟩

end

/-! # The solve -/

section
open ZoomCalc Angle Motif

variable [Request] [Design] [Block] [Loom]

open Mem WGeo
open Script (chan node)

/-! ## Means -/

variable {R : Room} {e : ℝ} {r : K} {i : Site}

theorem mean_add (r) (x y : Site → K) :
    copyMean r (x + y) = copyMean r x + copyMean r y := by
  unfold copyMean
  rw [← add_div, ← integralZ_add]; rfl

variable [GridLaw] [GenericTheory] [IntegrationTheory]

theorem total {x : Site → K} {a : K} (hx : Lifts x) (h₀ : x 0 = 0)
    (h : ∀ r ∈ copyZ.set, copyMean r x = a) :
    integralZ siteZ x = Loom.N * a := by
  rw [GridLaw.site_sum hx, h₀, zero_add]
  calc
    _ = ∫ᶻ _r, a * (2 * half) ∂copyZ :=
      integralZ_congr fun _ hr => (div_eq_iff intra_pos.ne').mp (h _ hr)
    _ = _ := by
      rw [integralZ_const, copyZ_mass, smul_eq_mul, ← half_mul]
      ring

/-! ## Deploying a leaf -/

variable [Script] [ScriptOK] [Loft] [Vapor] [Tide] [Through] [Keys]
variable [Book] [Prime] [Palette] [Lock.Foundry] [LoftLinks] [Keys.OK]
variable [FitTheory] [CellarTheory] [HighCellarTheory] [FloodLaw]

abbrev margin : ℝ := 0.005 * Jj

def deploy (f : Leaf) (w : Site → K) (i : Site) : Shift :=
  w i • f.v i

namespace Leaf.Planted
variable {f : Leaf} {mass lam b : K → K} (hf : f.Planted R e mass lam b)
variable {y w} (hw : Carries R e y w)
include hf hw

theorem off (hi : i ∉ active R e) : deploy f w i = 0 := by
  rw [deploy, hw.off hi, zero_smul]

theorem deploy_joint : Shift.Joint (deploy f w) Set.univ :=
  .glue₂ (patch_active R e).1 (patch_active R e).2 (fun _ _ => em _)
    ((hf.joint.smul (hw.lifts.restrict _)).mono fun _ h => h.2)
    (Shift.Joint.zero.congr fun _ h => (hf.off hw h.2).symm)

theorem deploy_price (i) : Price (-(c 63 : ℝ)) (deploy f w i) := by
  by_cases hi : i ∈ active R e
  · exact ((hw.price i).smul (hf.price hi)).mono (by price [])
  · rw [hf.off hw hi]
    exact .zero

theorem deploy_fits (i) : (deploy f w i).Fits (Loft.tray i) false (1+e) := by
  by_cases hi : i ∈ active R e
  · exact (hf.fits hi).smul _
  · rw [hf.off hw hi]
    exact .zero

theorem lam_eq (i) : (deploy f w i).lam = w i * lam (chan i) := by
  by_cases hi : i ∈ active R e
  · rw [← hf.activation hi]; rfl
  · rw [hf.off hw hi, hw.off hi, zero_mul]; rfl

theorem ship_one (he : 1+e ∈ acres) (i) :
    Price margin ((console i).face.ship (deploy f w i) (w i * b (chan i)) -
      (0, fun n => power w (f.ray n) i, w i * mass (chan i), fun j => power w (f.ax j) i)) := by
  have h := console_ok he i
  let v := ((0 : Sheaf), f.beam (chan i) (node i) (az i), mass (chan i),
    f.turn (chan i) (node i) (az i))
  have e₁ : _ = w i • v :=
    show ((0 : Sheaf), fun n => power w (f.ray n) i, w i * mass (chan i),
        fun j => power w (f.ax j) i) = _ from Prod.ext (smul_zero _).symm rfl
  rw [e₁]
  by_cases hi : i ∈ active R e
  · rw [deploy, ← smul_eq_mul, h.smul (hf.fits hi), ← smul_sub, console_face]
    exact ((hw.price i).smul (hf.drift hi)).mono (by unfold margin; price [])
  · rw [hf.off hw hi, hw.off hi, zero_mul, zero_smul, h.zero, sub_zero]
    exact .zero

end Leaf.Planted

/-! ## Deployment -/

/-- Donors, currents and their order. -/
structure Plan (R : Room) (e : ℝ) (Y : K → KS2 → K) (a : Axis) where
  s : Source
  d : Site → K
  l : Site → K
  t : Site → K
  f : Fee
  y : Chart
  w : Chart
  tier : 1+e ∈ acres
  good : s.Good
  plant : s.Planted R e
  order : Order s e f Y a y w
  routes : Routes R e f y d l
  kick : Carries R e w t

namespace Plan
variable {Y : K → KS2 → K} {a : Axis} (h : Plan R e Y a)

def ticket : Ticket :=
  Ticket.stack fun i =>
    deploy h.s.D h.d i + deploy h.s.A h.l i + deploy h.s.B h.t i

theorem shift (i) :
    h.ticket.shift i = deploy h.s.D h.d i + deploy h.s.A h.l i + deploy h.s.B h.t i := rfl

theorem fits (i) : (h.ticket.shift i).Fits (Loft.tray i) false (1+e) :=
  ((h.plant.D.deploy_fits h.routes.main i).add
    (h.plant.A.deploy_fits h.routes.charge i)).add (h.plant.B.deploy_fits h.kick i)

theorem joint : Shift.Joint h.ticket.shift Set.univ :=
  ((h.plant.D.deploy_joint h.routes.main).add
    (h.plant.A.deploy_joint h.routes.charge)).add (h.plant.B.deploy_joint h.kick)

theorem fit : h.ticket.Fits false (1+e) := (Ticket.fits_iff ..).mpr ⟨h.fits, h.joint⟩

theorem price_ticket : Price (-(c 63 : ℝ)) h.ticket :=
  Ticket.price_shift.mpr fun i =>
    ((h.plant.D.deploy_price h.routes.main i).add
      (h.plant.A.deploy_price h.routes.charge i)).add (h.plant.B.deploy_price h.kick i)

theorem cone : h.ticket ∈ Ticket.Cone R := by
  intro i
  have hi : h.ticket.lam i = h.d i * (1 - old (chan i)) := by
    change (h.ticket.shift i).lam = _
    rw [h.shift, Shift.add_lam, Shift.add_lam, h.plant.D.lam_eq h.routes.main,
      h.plant.A.lam_eq h.routes.charge, h.plant.B.lam_eq h.kick, Pi.zero_apply,
      mul_zero, mul_zero, add_zero, add_zero]
    rfl
  rw [hi]
  by_cases hi : i ∈ active R e
  · refine ⟨?_, fun hn => (hn (LoftLinks.room.symm ▸ hi.1.1)).elim⟩
    rw [old]; split
    next hs =>
      rw [sub_zero, mul_one]
      exact h.routes.nonneg hi (h.order.satellite_nonneg hi.1.copy_mem hi.1.channel hs
        hi.1.node_mem (GridLaw.az_mem i.int))
    simp
  simp [h.routes.main.off hi]

/-! ## Ideal outputs -/

def yield (D A B : Item) : Site → K :=
  power h.d D + power h.l A + power h.t B

def ray (n) := h.yield (h.s.D.ray n) (h.s.A.ray n) (h.s.B.ray n)

def axle (j) := h.yield (h.s.D.ax j) (h.s.A.ax j) (h.s.B.ax j)

def mass := power h.d massItem

def bill := power h.l massItem

theorem mass_eq : h.mass = h.yield massItem 0 0 := by
  funext; simp [yield, power, mass]

section
variable {D A B : Item} (ld : NodeJoint D chans) (la : NodeJoint A chans)
variable (lb : NodeJoint B chans)

theorem off : h.yield D A B 0 = 0 := by
  have hn : (0 : Site) ∉ active R e := fun hi => hi.1.ne_zero rfl
  simp [yield, power, h.routes.main.off hn, h.routes.charge.off hn, h.kick.off hn]

include ld la lb

theorem lifts : Lifts (h.yield D A B) :=
  ((h.routes.main.lifts_power ld).add (h.routes.charge.lifts_power la)).add
    (h.kick.lifts_power lb)

theorem mean (hr : r ∈ copyZ.set) :
    copyMean r (h.yield D A B) = net e h.f h.y h.w r D A B / unitScale := by
  rw [yield, mean_add, mean_add, h.routes.main.mean ld hr, h.routes.charge.mean la hr,
    h.kick.mean lb hr, net, integralZ_add, integralZ_add, add_div, add_div]

end

theorem lifts_mass : Lifts h.mass := h.routes.main.lifts_power joint_mass

theorem lifts_axle (j) : Lifts (h.axle j) :=
  h.lifts (h.good.D.joint_ax j) (h.good.A.joint_ax j) (h.good.B.joint_ax j)

theorem total_mass : integralZ siteZ h.mass = 0 := by
  rw [← mul_zero Loom.N]
  apply total h.lifts_mass (by rw [h.mass_eq, h.off])
  intro r hr
  have l : NodeJoint 0 chans := LiftsOn.const 0
  rw [h.mass_eq, h.mean joint_mass l l hr, h.order.mass hr, zero_div]

theorem total_axle (j) : integralZ siteZ (h.axle j) = Loom.N * a j := by
  apply total (h.lifts_axle j) h.off
  intro r hr
  rw [axle, h.mean (h.good.D.joint_ax j) (h.good.A.joint_ax j) (h.good.B.joint_ax j) hr,
    h.order.axis hr j, unitScale, mul_div_cancel_left₀ _ (mon_pos _).ne']

section
variable [KGeom]

theorem lifts_ray (n) : Lifts (h.ray n) :=
  h.lifts (h.good.D.joint_ray n) (h.good.A.joint_ray n) (h.good.B.joint_ray n)

theorem mean_ray (hr : r ∈ copyZ.set) :
    ∃ t, ∀ n, Price (c 61) (copyMean r (h.ray n) - Y r n - t) := by
  obtain ⟨t, ht⟩ := h.order.radiation hr
  refine ⟨t / unitScale, fun n => ?_⟩
  have eu : ExactPrice (c 59) unitScale := by unfold unitScale; zprice []
  rw [ray, h.mean (h.good.D.joint_ray n) (h.good.A.joint_ray n) (h.good.B.joint_ray n) hr,
    ← mul_div_cancel_left₀ (Y r n) eu.ne_zero, ← sub_div, ← sub_div]
  zprice [ht n, eu]
end

/-! ## Actual outputs -/

theorem ship (i) :
    Price margin
      ((panel i).ship (h.ticket.shift i) (h.bill i) -
        (0, fun n => h.ray n i, h.mass i, fun j => h.axle j i)) := by
  have ho := console_ok h.tier i
  have hp :=
    ((h.plant.D.ship_one h.routes.main h.tier i).add
      (h.plant.A.ship_one h.routes.charge h.tier i)).add
      (h.plant.B.ship_one h.kick h.tier i)
  have fd := h.plant.D.deploy_fits h.routes.main i
  have fa := h.plant.A.deploy_fits h.routes.charge i
  have fb := h.plant.B.deploy_fits h.kick i
  rw [← add_sub_add_comm, ← add_sub_add_comm] at hp
  rw [← ho.add fd fa, ← ho.add (fd.add fa) fb, console_face] at hp
  simp only [Pi.zero_apply, mul_zero, add_zero, zero_add, Prod.mk_add_mk] at hp
  exact hp

theorem drift_mass : Price margin (h.ticket.ds - h.mass) :=
  fun i => (h.ship i).2.2.1

theorem lifts_axis (j) :
    Lifts (fun i => (panel i).axis (h.ticket.shift i) j) := by
  have l := console_joint.axis (fun i _ => console_ok h.tier i) h.joint
  simp only [console_face] at l
  exact l.apply j

variable [SiteTheory]

theorem torque : Price (c 60) (axis h.ticket - a) := by
  intro j
  have hp := price_siteZ ((h.lifts_axis j).sub (h.lifts_axle j)) (p := margin)
    (fun i => (h.ship i).2.2.2 j)
  rw [integralZ_sub, h.total_axle] at hp
  rw [axis_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, integralZ_apply,
    ← inv_mul_cancel_left₀ Loom.N_pos.ne' (a j), ← mul_sub]
  exact ((Loom.N_price.inv.price).mul hp).mono (by unfold margin; price [])

variable [HullLaw] [RawAD]

def v : Sh := h.ticket.put 0

theorem v_fits : h.v.Fits false (1+e) :=
  { Sh.Fits.zero (ext := false) h.tier with
    X := h.fit.X, mobile := h.fit.mobile, lam := h.fit.lam, ph := h.fit.ph }

theorem v_price : Price (-(c 63 : ℝ)) h.v := Ticket.price_put h.price_ticket .zero

theorem ticketed : h.v.Ticketed (1+e) (-(c 63 : ℝ)) :=
  RawAD.ticket h.tier h.v_fits h.v_price

theorem lifts_ds : Lifts h.ticket.ds := h.ticketed.tangent.lifts

theorem scalar : Price (c 60) (Vapor.mass h.ticket.ds / (Loom.N + 1)) := by
  have hp := price_siteZ (h.lifts_ds.sub h.lifts_mass) (p := margin) h.drift_mass
  rw [integralZ_sub, h.total_mass, sub_zero] at hp
  unfold margin at hp
  unfold Vapor.mass
  zprice [Loom.N_price, hp]

variable [LoftLaws] [VaporAD]

theorem drift_level : Price margin (level h.ticket.ds - h.bill) := by
  rw [← sub_add_sub_cancel _ (level h.mass)]
  exact (level_lip h.lifts_ds h.lifts_mass h.drift_mass).add
    (h.routes.level.mono (by unfold margin; price []))

theorem packet (i) :
    Price (c 60) ((panel i).cell (h.ticket.shift i) (level h.ticket.ds i)) := by
  have ho := console_ok h.tier i
  have he := ho.add (h.fits i) .zero (h.bill i) (level h.ticket.ds i - h.bill i)
  have hp := ho.price .zero .zero (h.drift_level i)
  rw [console_face] at he hp
  rw [add_zero, add_sub_cancel] at he
  have hm : Price margin ((panel i).ship (h.ticket.shift i) (h.bill i)).1 := by
    rw [← sub_zero (((panel i).ship _ _).1)]
    exact (h.ship i).1
  change Price _ (((panel i).ship _ _).1)
  rw [he]
  exact (hm.mono (by unfold margin; price [])).add (hp.1.mono (by unfold margin; price []))

variable [KGeom] {w : ℝ} {M : MomentVec}

theorem radiation (hy : Gather w M Y) (hr : r ∈ copyZ.set) :
    Price (c 61) (intraAvgNC h.v.dotρ r - Y r) := by
  have hy0 : nc (Y r) = Y r := by
    funext; rw [nc, (hy.evenZ hr).mean_zero, sub_zero]
  have lv := h.ticketed.lifts
  have lx : Lifts (intraAvg h.v.dotρ r) :=
    (GridLaw.lifts_intra lv).comp₂ (.const r) .id (fun _ _ => ⟨hr, trivial⟩)
  rw [← GridLaw.nc_intra lv hr, ← hy0]
  apply GridLaw.price_nc lx (hy.evenZ hr).reg.liftsOn
  obtain ⟨t, ht⟩ := h.mean_ray hr
  refine ⟨t, fun n => ?_⟩
  have hp : Price margin (intraAvg h.v.dotρ r n - copyMean r (h.ray n)) :=
    price_copyMean_sub hr (lv.comp₂ .id (.const n) (Set.mapsTo_univ ..))
      (h.lifts_ray n) (fun i => (h.ship i).2.1 n)
  rw [← sub_add_sub_cancel _ (copyMean r (h.ray n)) (Y r n), add_sub_assoc]
  exact (hp.mono (by unfold margin; price [])).add (ht n)

theorem residual (hy : Gather w M Y) (hc : M.NoCot) :
    Price (c 60) (L h.ticket - ⟨0, 0, M, a⟩) := by
  have hp := (hy.hit h.tier h.v_fits h.v_price (fun _ => h.radiation hy)).1
  rw [MomentVec.trig_sub, hc.trig] at hp
  rw [Loss.price_iff]
  simp only [Loss.sub_pack, Loss.sub_scalar, sub_zero]
  exact ⟨h.packet, h.scalar, hp.mono (by price []), h.torque⟩

end Plan

/-! ## Solving -/

variable [SiteTheory] [HullLaw] [RawAD] [LoftLaws] [VaporAD] [KGeom] [Synthesis] [GatherLaw]
variable [Lock.Ice] [Lock.IceLaw] [PaletteOK] [KmanTheory] [FrostLaw] [ArcTheory]
variable [Lock.FoundryLaw] [PaletteAngle] [DoseComparison] [DonorLaw]

set_option linter.unusedSectionVars true in
public theorem makeMomentSolve : MomentSolve where
  solve {room} _ {w u} hl hw hh {M a} hm hc pm pa := by
    obtain ⟨e, rfl⟩ : ∃ e, u = 1+e := ⟨_, (add_sub_cancel _ u).symm⟩
    have hw' := room.aisle ⟨hl, hw.le.trans hh⟩
    have he' := room.aisle ⟨hl.trans hw.le, hh⟩
    have he := le_of_add_le_add_left he'.2
    obtain ⟨Y, hy⟩ := GatherLaw.gather hw' hm pm
    obtain ⟨s, hs, hp⟩ := exists_source room he
    obtain ⟨f, hf, ready⟩ := routes room he
    obtain ⟨y, z, ho⟩ := place hs hf hw'.1 hw he (Y := Y)
      (hy.lifts.mono fun _ h => h.1)
      (fun _ h => (hy.evenZ h).toEvenZ) (fun _ h => hy.price h) pa
    obtain ⟨d, l, hr⟩ := ready y ho.main
    obtain ⟨t, _, ht⟩ := ready z ho.torque
    let h : Plan room e Y a := ⟨s, d, l, t, f, y, z, he', hs, hp, ho, hr, ht.main⟩
    exact ⟨_, h.fit, h.price_ticket.mono (by price []), h.cone, h.residual hy hc⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Wave.Pr.Angular.makeMomentSolve

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Wave.Pr.Angular
