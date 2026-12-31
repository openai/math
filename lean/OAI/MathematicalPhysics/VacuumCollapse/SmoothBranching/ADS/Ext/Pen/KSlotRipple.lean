module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen.SpotProof
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.ZoomCalc.ExteriorBaseArcMean

import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.BStaveRender

/-!
# Variation of spot data

For `SpotTheory` (ADS bchirp). Joint variation including spectator.

* On the slot scale around lit points the readings (not the
  hard oscillations themselves) have analytic width. We first
  chase the variations in the badge from the initial lane position
  all the way to the sample; these estimates let us show width by
  composition. In particular, even near rims the *reported* values
  have good width.
* A slot freezes: even the sample slope and launch stay exactly
  constant. This uses the integer alignments.
* In the aperture footprint estimates we can adjust spots as
  physical points and clocks vary.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

-- Work in a single context throughout.

set_option linter.unusedSectionVars false

@[expose] public section
noncomputable section

section
namespace SpotProof
open scoped ZoomCalc.KRing
open ZoomCalc DSL Stave SlotAperture
open scoped ZoomCalc.Fast.Table ZoomCalc.Fast
open Desk
variable [Zoom] [Desk]

/-! ## Slot scale -/

abbrev slot := key.w 100000

theorem gear_slot : gear.b ≤ slot := by penfee [badged.b]
theorem slot_nonneg : 0 ≤ slot := (key.pos _).le

theorem off_price (j) : Price (-key.w 80000) (mill.off j) :=
  (badged.off j).price.mono (neg_le_neg (key.mono (Nat.sub_le ..)))

abbrev Point := V × Spot

section
variable (v : V) (e : Bool) (i : Lane) (q : Spot)
local notation "W" => wing v e
local notation "S" => snap v
local notation "B" => Snap.badge (snap v) e i q

variable (v' : V) (q' : Spot)
local notation "W'" => wing v' e
local notation "S'" => snap v'
local notation "B'" => Snap.badge (snap v') e i q'

/-- Two joint points in a slot-sized disc, rooted at a lit spot. -/
structure Drift : Prop where
  root : Here v e q
  close : High slot ((v', q') - (v, q))

namespace Drift

variable {v e q v' q'} (d : Drift v e q v' q')
include d

theorem spec : High slot (v'-v) := d.close.fst

theorem offset : High slot (q'.z - q.z) := d.close.snd.fst

theorem time : High slot (q'.t - q.t) := d.close.snd.snd.snd

theorem coord : High slot (q'.a - q.a) := d.close.snd.snd.fst

theorem launch : High slot (q'.l - q.l) := d.coord.fst

theorem motion : Wing.Motion gear W q.a W' q'.a slot :=
  (varies e).motion d.root.lit ((d.spec.pair d.coord).mono gear_slot) (d.spec.pair d.coord).price

theorem here : Here v' e q' := d.motion.lit

theorem symm : Drift v' e q' v q := ⟨d.here, d.close.sub_symm⟩

omit d in
theorem trim_sub {p : ℝ} (hp : 0 ≤ p) {x y} (h : High p (y - x)) : High p (trim y - trim x) :=
  ((uniform_trim.hol x).high_sub_disc (fun y _ => price_trim y) (h.mono hp) mem_disc_self h).mono
    (by simp)

theorem lane : High slot (lanePos i q' - lanePos i q) := by
  simpa only [lanePos, sub_sub_sub_cancel_right] using d.time

theorem vel : High slot ((B').v - (B).v) := by
  rw [v_eq, v_eq, ← sub_div]
  exact ((trim_sub slot_nonneg (d.lane i)).div (step_low _)).mono (by simp)

theorem tick_sub : High 0 (tick v' e i q' - tick v e i q) := by
  unfold tick
  rw [← mul_sub]
  exact (badged.slot.price.mul_high (d.vel i)).mono (by penfee [])

theorem v0 : High slot ((B').v0 - (B).v0) := by
  rw [v0_eq, v0_eq, sub_sub_sub_comm, ← sub_div]
  exact (d.vel i).sub
    (((trim_sub le_rfl (d.tick_sub i)).div badged.slot.low).mono (by penfee []))

theorem knit : High 0 ((W').knit q'.l - (W).knit q.l) :=
  d.motion.knit.high (by penfee [badged.stitch, badged.b])

theorem tooth_sub (j) : High 0 (tooth v' e i q' j - tooth v e i q j) := by
  unfold tooth
  rw [add_sub_add_comm, ← mul_sub]
  exact (d.knit.apply j).add (((off_price j).mul_high (d.v0 i)).mono (by penfee []))

theorem r : High 0 ((B').r - (B).r) := by
  refine high_pi_iff.mpr fun j => ?_
  rw [Pi.sub_apply]
  cases j using Fin.cases with
  | zero => rw [r0_eq, r0_eq]; exact trim_sub le_rfl (d.tick_sub i)
  | succ j => rw [rs_eq, rs_eq]; exact trim_sub le_rfl (d.tooth_sub i j)

theorem mark_price : Price (gear.stitch - gear.b) (mark0 v' e i q' - mark0 v e i q) :=
  (d.here.span i).sub_trans <|
    ((d.launch.pair (d.vel i)).price.mono
      (by penfee [badged.stitch, b_nonneg])).sub_trans (d.root.span i).sub_symm

theorem sampled : High (key.w 44999) (mark0 v' e i q' - mark0 v e i q) :=
  (d.mark_price i).high (by penfee [badged.stitch, badged.b])

theorem l0 : High (key.w 44999) ((B').l0 - (B).l0) := (d.sampled i).fst

theorem z0 : High (key.w 44999) ((B').z0 - (B).z0) :=
  have lt : key.w 44999 < gear.stitch - gear.b - gear.pitch - gear.b :=
    by penfee [badged.stitch, badged.pitch, badged.b]
  ((d.here.z0_sub i).high lt).sub_trans <|
    (d.offset.mono (by penfee [])).sub_trans ((d.root.z0_sub i).high lt).sub_symm

theorem sample : High (key.w 44999) ((S').sample e i q' - (S).sample e i q) := by
  rw [sample_eq, sample_eq]
  split
  · exact (d.offset.pair d.coord).mono (by penfee [])
  · have hp : Price (gear.stitch - gear.b) ((v', mark0 v' e i q') - (v, mark0 v e i q)) :=
      (d.spec.price.mono (by penfee [badged.stitch, b_nonneg])).pair (d.mark_price i)
    have w := (regular e).warp
    have ha := (w.aff.hol _).price_sub_of_difZ (fun _ _ _ => w.dif_aff _)
      (hp.high (by penfee [badged.stitch, badged.b])) mem_disc_self hp
    exact (d.z0 i).pair ((d.l0 i).pair (ha.high (by penfee [badged.stitch, badged.b])))

end Drift
end

/-! ## Width of readings -/

/-- Property on a joint reading, asserting width on slot discs and
liftability everywhere. -/
structure Pulsed {A R : Type} [Arcs A] [Reps A R] (e : Bool) (f : Point → A) : Prop where
  lifts : Lifts f
  hol {x} : Here x.1 e x.2 → Hol f (disc slot x)

namespace Pulsed

variable {e : Bool} {A C R U ι : Type} [Arcs A] [Arcs C] [Reps A R] [Reps C U]

theorem pair {f : Point → A} {g : Point → C}
    (h : Pulsed e f) (k : Pulsed e g) : Pulsed e (fun x => (f x, g x)) :=
  ⟨h.lifts.pair k.lifts, fun hx => (h.hol hx).pair (k.hol hx)⟩

theorem fst {f : Point → A × C} (h : Pulsed e f) : Pulsed e (fun x => (f x).1) :=
  ⟨h.lifts.fst, fun hx => (h.hol hx).fst⟩

theorem snd {f : Point → A × C} (h : Pulsed e f) : Pulsed e (fun x => (f x).2) :=
  ⟨h.lifts.snd, fun hx => (h.hol hx).snd⟩

theorem apply {f : Point → ι → A} (h : Pulsed e f) (j) : Pulsed e (fun x => f x j) :=
  ⟨h.lifts.apply _, fun hx => (h.hol hx).apply _⟩

theorem pi {f : Point → ι → A} (h : ∀ j, Pulsed e (fun x => f x j)) : Pulsed e f :=
  ⟨LiftsOn.pi (fun j => (h j).lifts), fun hx => hol_pi_iff.mpr fun j => (h j).hol hx⟩

theorem unif [Sub A] [Prices A] {w} {f : Point → A} {g : A → C}
    (h : Pulsed e f) (k : UniformZ w g)
    (near : ∀ {x y : Point}, Drift x.1 e x.2 y.1 y.2 → High w (f y - f x)) :
    Pulsed e (fun x => g (f x)) :=
  ⟨h.lifts.post k.lifts,
    fun hx => (k.hol _).comp (h.hol hx) (fun _ hy => near ⟨hx, hy⟩)⟩

theorem strip [Sub A] [Prices A] {z : Point → K} {f : Point → A} {g : K × A → C}
    (hz : Pulsed e z) (h : Pulsed e f) (k : Wing.Strip gear g)
    (dz : ∀ {x y : Point}, Drift x.1 e x.2 y.1 y.2 → High gear.b (z y - z x))
    (df : ∀ {x y : Point}, Drift x.1 e x.2 y.1 y.2 → High gear.b (f y - f x)) :
    Pulsed e (fun x => g (z x, f x)) :=
  ⟨(hz.lifts.pair h.lifts).post k.lifts,
    fun hx => (k.hol ..).comp ((hz.pair h).hol hx) (fun _ hy =>
      ⟨(dz ⟨hx, hy⟩).mono valid.offset_le, df ⟨hx, hy⟩⟩)⟩

section
variable [AddCommGroup A] [Module K A] [Prices A] [Cart A]

theorem const (a : A) : Pulsed e (fun _ => a) :=
  ⟨.const _, fun _ => Hol.const _⟩

theorem smul [SMul ℝ R] [RepsSMul K ℝ A R]
    {f : Point → K} {g : Point → A} (h : Pulsed e f) (k : Pulsed e g) :
    Pulsed e (fun x => f x • g x) :=
  ⟨h.lifts.smul k.lifts, fun hx => (h.hol hx).smul (k.hol hx)⟩

variable [AddCommGroup R] [RepsGroup A R] {f g : Point → A}

theorem add (h : Pulsed e f) (k : Pulsed e g) : Pulsed e (fun x => f x + g x) :=
  ⟨h.lifts.add k.lifts, fun hx => (h.hol hx).add (k.hol hx)⟩

theorem sub (h : Pulsed e f) (k : Pulsed e g) : Pulsed e (fun x => f x - g x) :=
  ⟨h.lifts.sub k.lifts, fun hx => (h.hol hx).sub (k.hol hx)⟩

theorem sum [Fintype ι] {p : Point → ι → A} (h : ∀ j, Pulsed e (fun x => p x j)) :
    Pulsed e (fun x => ∑ j, p x j) :=
  ⟨LiftsOn.sum (fun j _ => (h j).lifts), fun hx => Hol.sum fun j _ => (h j).hol hx⟩

end

theorem mul {f g : Point → K} (h : Pulsed e f) (k : Pulsed e g) :
    Pulsed e (fun x => f x * g x) :=
  h.smul k

theorem div_const {f : Point → K} (h : Pulsed e f) (a) :
    Pulsed e (fun x => f x / a) := by
  simp only [div_eq_mul_inv]; exact h.mul (const _)

theorem prod [Fintype ι] {p : Point → ι → K} (h : ∀ j, Pulsed e (fun x => p x j)) :
    Pulsed e (fun x => ∏ j, p x j) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (const (e := e) (1 : K))
  | @insert j _ hj ih =>
    simp only [Finset.prod_insert hj]
    exact (h j).mul ih

theorem mulVec {f : Point → Matrix ι ι K} {g : Point → ι → K} [Fintype ι]
    (h : Pulsed e f) (k : Pulsed e g) : Pulsed e (fun x => (f x).mulVec (g x)) :=
  ⟨h.lifts.mulVec k.lifts, fun hx => (h.hol hx).mulVecZ (k.hol hx)⟩

theorem entry {f : Point → Mat K} (h : Pulsed e f) (j l) : Pulsed e (fun x => f x j l) :=
  ⟨h.lifts.entry _ _, fun hx => (h.hol hx).entryZ ..⟩

end Pulsed

namespace Width

variable (e : Bool) (i : Lane)

theorem joint : Pulsed e (fun x => x) := ⟨.id, fun _ => Hol.id⟩
theorem spec : Pulsed e (fun x => x.1) := (joint e).fst
theorem offset : Pulsed e (fun x => x.2.z) := (joint e).snd.fst
theorem coord : Pulsed e (fun x => x.2.a) := (joint e).snd.snd.fst
theorem time : Pulsed e (fun x => x.2.t) := (joint e).snd.snd.snd
theorem launch : Pulsed e (fun x => x.2.l) := (coord e).fst

theorem hit : Pulsed e (fun x => (snap x.1).hit e x.2) :=
  (offset e).strip ((spec e).pair (coord e)) (varies e).hit
    (fun d => d.offset.mono gear_slot) (fun d => (d.spec.pair d.coord).mono gear_slot)

theorem center : Pulsed e (fun x => (snap x.1).center e x.2) :=
  ((spec e).pair (coord e)).unif (regular e).chart.pos
    (fun d => (d.spec.pair d.coord).mono gear_slot)

theorem theta : Pulsed e (fun x => (wing x.1 e).theta x.2.l) :=
  ((spec e).pair (launch e)).unif (regular e).theta
    (fun d => (d.spec.pair d.launch).mono gear_slot)

theorem clkT : Pulsed e (fun x => (snap x.1).clkT e x.2) :=
  (Pulsed.const _).mul ((offset e).sub (theta e))

theorem optical : Pulsed e (fun x => (wing x.1 e).u x.2.z x.2.l) :=
  (offset e).strip ((spec e).pair (launch e)) (regular e).u
    (fun d => d.offset.mono gear_slot) (fun d => (d.spec.pair d.launch).mono gear_slot)

theorem clkM : Pulsed e (fun x => (snap x.1).clkM e x.2) :=
  have hf := ((spec e).pair (launch e)).unif (regular e).fine
    (fun d => (d.spec.pair d.launch).mono gear_slot)
  (time e).sub (((Pulsed.const mill.ratio).mul (optical e)).add hf)

/-! ### Badge -/

theorem lane : Pulsed e (fun x => lanePos i x.2) :=
  (time e).sub (.const _)

theorem vel : Pulsed e (fun x => ((snap x.1).badge e i x.2).v) :=
  ((lane e i).unif uniform_trim (fun d => (d.lane i).mono slot_nonneg)).div_const _

theorem finePos : Pulsed e (fun x => tick x.1 e i x.2) :=
  (Pulsed.const _).mul (vel e i)

theorem fineTrim : Pulsed e (fun x => trim (tick x.1 e i x.2)) :=
  (finePos e i).unif uniform_trim (fun d => d.tick_sub i)

theorem v0 : Pulsed e (fun x => ((snap x.1).badge e i x.2).v0) :=
  (vel e i).sub ((fineTrim e i).div_const mill.slot)

theorem meshPos (j) : Pulsed e (fun x => tooth x.1 e i x.2 j) :=
  have hk := ((spec e).pair (launch e)).unif (regular e).knit
    (fun d => (d.spec.pair d.launch).mono gear_slot)
  (hk.apply j).add ((Pulsed.const _).mul (v0 e i))

theorem meshTrim : Pulsed e (fun x => teeth x.1 e i x.2) :=
  .pi fun j => (meshPos e i j).unif uniform_trim (fun d => d.tooth_sub i j)

theorem r : Pulsed e (fun x => ((snap x.1).badge e i x.2).r) := by
  refine .pi fun j => ?_
  cases j using Fin.cases with
  | zero => exact fineTrim e i
  | succ j =>
    simp only [rs_eq]
    exact (meshTrim e i).apply j

theorem trusted : Pulsed e (fun x => ((snap x.1).badge e i x.2).trust) := by
  simp only [trust_eq]
  have p := (lane e i).unif uniform_trust (fun d => (d.lane i).mono slot_nonneg)
  have s := (finePos e i).unif uniform_trust (fun d => d.tick_sub i)
  exact (p.mul s).mul (.prod fun j => (meshPos e i j).unif uniform_trust
    (fun d => d.tooth_sub i j))

theorem aperture {a b c d : K} (hu : Bright (b - a)) (hv : Bright (d - c)) :
    Pulsed e (fun x =>
      let badge := (snap x.1).badge e i x.2
      badge.trust * cap a b badge.v * ∏ j, cap c d (badge.r j)) :=
  have u := (vel e i).unif (uniform_cap hu.low) (fun dr => (dr.vel i).mono slot_nonneg)
  ((trusted e i).mul u).mul (.prod fun j =>
    ((r e i).apply j).unif (uniform_cap hv.low) (fun dr => (dr.r i).apply j))

theorem taper : Pulsed e (fun x => ((snap x.1).badge e i x.2).taper) := by
  unfold Badge.taper
  apply aperture <;> exact .milli (by norm_num)

theorem glow : Pulsed e (fun x => ((snap x.1).badge e i x.2).glow) := by
  unfold Badge.glow
  apply aperture <;> exact .milli (by norm_num)

theorem mesh_fair {x : Point} (hx : Here x.1 e x.2) :
    FairZ (key.w 45001) x (fun y => (wing y.1 e).mesh y.2.l) := by
  have hw : gear.b ≤ key.w 45001 := by penfee [badged.b]
  constructor
  · exact (key.pos _).le
  · refine ((varies e).mesh.hol (x.1, x.2.l)).comp
      (f := fun y : Point => (y.1, y.2.l)) (Hol.id.fst.pair Hol.id.snd.snd.fst.fst) ?_
    intro y hy
    have h := (mem_disc.mp hy).mono hw
    exact h.fst.pair h.snd.snd.fst.fst
  · intro y hy
    have h := (mem_disc.mp hy).mono hw
    have ha : High gear.b ((y.1, y.2.a) - (x.1, x.2.a)) := h.fst.pair h.snd.snd.fst
    have hm := (varies e).motion hx.lit ha ha.price
    exact ((pen y.1 e).mesh hm.lit).mesh.mono (by penfee [badged.stitch, badged.b])

theorem rule : Pulsed e (fun x => ruler x.1 e x.2) where
  lifts := by
    obtain ⟨p, hp⟩ := ((spec e).lifts.pair (launch e).lifts).post (varies e).mesh.lifts
    obtain ⟨c, hc⟩ := exists_reads mill.clip
    exact ⟨fun t => clipMat c (p t), fun _ ha _ h =>
      reads_clipMat hc badged.clip.low.ne_zero (hp ha h)⟩
  hol {x} hx := by
    have inv := (mesh_fair e hx).matrix_inv hx.mesh.det_low
    apply (inv.hol.mono (disc_anti ?_)).congr
    · intro y hy
      have d : Drift x.1 e x.2 y.1 y.2 := ⟨hx, hy⟩
      exact d.here.ruler_eq.symm
    · rw [Fintype.card_fin]
      penfee [badged.b, badged.stitch]

theorem l0 : Pulsed e (fun x => ((snap x.1).badge e i x.2).l0) :=
  (launch e).sub ((rule e).mulVec (meshTrim e i))

theorem z0 : Pulsed e (fun x => ((snap x.1).badge e i x.2).z0) :=
  have g := ((spec e).pair (l0 e i)).unif (regular e).theta
    (fun d => (d.spec.mono gear_slot).pair ((d.l0 i).mono (by penfee [badged.b])))
  (offset e).add (g.sub (theta e))

theorem psi : Pulsed e (fun x => ((snap x.1).badge e i x.2).psi) :=
  (Pulsed.const mill.ψ).mul (v0 e i)

/-! ### Other readings -/

theorem gap : gear.b ≤ key.w 44999 := by penfee [badged.b]

theorem aim : Pulsed e (fun x => mark0 x.1 e i x.2) := (l0 e i).pair (v0 e i)

theorem mix : Pulsed e (fun x => (snap x.1).mix e i x.2) := by
  have pre := (spec e).pair (l0 e i)
  have close {x y : Point} (d : Drift x.1 e x.2 y.1 y.2) :=
    (d.spec.mono gear_slot).pair ((d.l0 i).mono gap)
  have p := pre.unif (regular e).p close
  have q := pre.unif (regular e).q close
  simp only [mix_eq, dye, mark0]
  exact ((Pulsed.const _).smul (p.sub ((v0 e i).smul q))).add (.const _)

theorem weights : Pulsed e (fun x => (snap x.1).weights e i x.2) := by
  have h : Pulsed e (fun x => repair (mill.paint i).solve ((snap x.1).mix e i x.2)) :=
    .pi fun _ => .sum fun j => .sum fun l => (Pulsed.const _).mul ((mix e i).entry j l)
  simp only [weights_eq]
  exact (Pulsed.const _).add ((Pulsed.const _).smul h)

theorem length : Pulsed e (fun x => path x.1 e i x.2) :=
  (optical e).sub ((z0 e i).strip ((spec e).pair (l0 e i)) (regular e).u
    (fun d => (d.z0 i).mono gap) (fun d => (d.spec.mono gear_slot).pair ((d.l0 i).mono gap)))

theorem travel (y) : Pulsed e (fun x => (snap x.1).travel e i y x.2) := by
  have w := (offset e).strip ((spec e).pair (coord e)) (regular e).w
    (fun d => d.offset.mono gear_slot) (fun d => (d.spec.pair d.coord).mono gear_slot)
  have across_p : Pulsed e (fun x => across x.1 e i x.2) :=
    .pi fun j => ((launch e).apply j.succ).sub ((l0 e i).apply j.succ)
  have dot : Pulsed e (fun x => dotProduct y (across x.1 e i x.2)) :=
    .sum fun j => (Pulsed.const _).mul (across_p.apply j)
  simp only [travel_eq]
  exact (((length e i).div_const _).add (dot.div_const _)).add
    (.sum fun j => .sum fun l => (w.entry j l).mul (.const _))

theorem phases : Pulsed e (fun x => (snap x.1).phases e i x.2) := by
  refine .pi fun j => ?_
  simp only [phases_eq]
  exact ((Pulsed.const _).mul ((weights e i).apply j)).mul (travel e i _)

theorem phase (c) : Pulsed e (fun x => (snap x.1).phase e i c x.2) :=
  .sum fun j => (Pulsed.const _).mul ((phases e i).apply j)

theorem sample : Pulsed e (fun x => (snap x.1).sample e i x.2) := by
  by_cases h : staff.solo i = true
  · simp only [sample_eq, ite_eq_left h]
    exact (offset e).pair (coord e)
  · have a := ((spec e).pair (aim e i)).unif (regular e).warp.aff
      (fun d => (d.spec.mono gear_slot).pair ((d.sampled i).mono gap))
    simp only [sample_eq, ite_eq_right h]
    exact (z0 e i).pair ((l0 e i).pair a)

theorem take : Pulsed e (fun x => ((snap x.1).record e i x.2).take) :=
  have p := ((spec e).pair (sample e i).snd).unif (regular e).chart.pos
    (fun d => (d.spec.mono gear_slot).pair ((d.sample i).mono gap).snd)
  (sample e i).fst.pair p

theorem leg : Pulsed e (fun x => ((snap x.1).record e i x.2).leg) :=
  have l := ((spec e).pair (aim e i)).unif (regular e).leg
    (fun d => (d.spec.mono gear_slot).pair ((d.sampled i).mono gap))
  (Pulsed.const mill.B).mul l

theorem flash_of_pulsed {f : Point → K} (h : Pulsed e f) (p : ∀ x, Price 0 (f x)) :
    Pulsed e (fun x => flash (f x)) := by
  have g := ((Pulsed.const ((2:K)^2)).mul h).sub (.const 1)
  constructor
  · exact g.lifts.smoothTransition
  · intro x hx
    have k := g.hol hx
    refine (hol_smoothTransition _).comp k (k.mapsTo_disc fun y _ => ?_)
    penprice [p y]

theorem light : Pulsed e (fun x => ((snap x.1).record e i x.2).flare) := by
  have l := ((spec e).pair (sample e i).snd).unif (regular e).chart.light
    (fun d => (d.spec.mono gear_slot).pair ((d.sample i).mono gap).snd)
  simp only [record_flare]
  exact flash_of_pulsed e l (fun x => price_of_mem ((pen x.1 e).chart.light _))

end Width

/-- Specialize width results at arbitrary Lift/analytic maps into the slot region. -/
theorem lifts {A R : Type} [Reps A R] {f : A → Point} (h : Lifts f) :
    Snap.SpotLifts (fun y => snap (f y).1) (fun y => (f y).2) where
  hit e := h.post (Width.hit e).lifts
  center e := h.post (Width.center e).lifts
  clkT e := h.post (Width.clkT e).lifts
  clkM e := h.post (Width.clkM e).lifts
  trust e i := h.post (Width.trusted e i).lifts
  v e i := h.post (Width.vel e i).lifts
  r e i := h.post (Width.r e i).lifts
  v0 e i := h.post (Width.v0 e i).lifts
  l0 e i := h.post (Width.l0 e i).lifts
  z0 e i := h.post (Width.z0 e i).lifts
  psi e i := h.post (Width.psi e i).lifts
  taper e i := h.post (Width.taper e i).lifts
  glow e i := h.post (Width.glow e i).lifts
  mix e i := h.post (Width.mix e i).lifts
  weights e i := h.post (Width.weights e i).lifts
  travel e i y := h.post (Width.travel e i y).lifts
  phases e i := h.post (Width.phases e i).lifts
  phase e i c := h.post (Width.phase e i c).lifts
  sample e i := h.post (Width.sample e i).lifts
  take e i := h.post (Width.take e i).lifts
  leg e i := h.post (Width.leg e i).lifts
  flare e i := h.post (Width.light e i).lifts
  record_psi e i := h.post (Width.psi e i).lifts
  copy e i c := h.post (Width.phase e i c).lifts.phase
  rep e i l := h.post (Width.phase e i l.canon).lifts.phase

theorem hol {A : Type} [Arcs A] {f : A → Point} {D : Set A}
    {e} {x : Point} (hx : Here x.1 e x.2) (h : Hol f D) (k : Set.MapsTo f D (disc slot x)) :
    Snap.SpotHol (fun y => snap (f y).1) e (fun y => (f y).2) D where
  hit := ((Width.hit e).hol hx).comp h k
  center := ((Width.center e).hol hx).comp h k
  clkT := ((Width.clkT e).hol hx).comp h k
  clkM := ((Width.clkM e).hol hx).comp h k
  trust i := ((Width.trusted e i).hol hx).comp h k
  v i := ((Width.vel e i).hol hx).comp h k
  r i := ((Width.r e i).hol hx).comp h k
  v0 i := ((Width.v0 e i).hol hx).comp h k
  l0 i := ((Width.l0 e i).hol hx).comp h k
  z0 i := ((Width.z0 e i).hol hx).comp h k
  psi i := ((Width.psi e i).hol hx).comp h k
  taper i := ((Width.taper e i).hol hx).comp h k
  glow i := ((Width.glow e i).hol hx).comp h k
  mix i := ((Width.mix e i).hol hx).comp h k
  weights i := ((Width.weights e i).hol hx).comp h k
  travel i y := ((Width.travel e i y).hol hx).comp h k
  phases i := ((Width.phases e i).hol hx).comp h k
  phase i c := ((Width.phase e i c).hol hx).comp h k
  sample i := ((Width.sample e i).hol hx).comp h k
  take i := ((Width.take e i).hol hx).comp h k
  leg i := ((Width.leg e i).hol hx).comp h k
  flare i := ((Width.light e i).hol hx).comp h k
  record_psi i := ((Width.psi e i).hol hx).comp h k

/-! ## Hard oscillation -/

theorem band_shift {z z'} (hz : z ∈ gear.window) (d : High slot (z' - z)) :
    z' ∈ gear.band (-1) 1 := by
  unfold Gear.window Gear.band at hz
  unfold Gear.band
  by_cases ht : gear.tiled = true
  · rw [ite_eq_left ht] at hz ⊢
    have hu : High 0 ((z' - z) / gear.port) :=
      (d.div valid.port_low).mono (sub_nonneg.mpr (valid.offset_le.trans gear_slot))
    have hh : |z' - z| < 1/20 * gear.port := by
      rw [← div_lt_iff₀ valid.port_pos, ← abs_of_pos valid.port_pos, ← abs_div]
      exact (Bright.milli (by norm_num)).gt_high hu.abs
    obtain ⟨j, hj, hl, hr⟩ := hz
    exact ⟨j, hj, by linarith only [(abs_lt.mp hh).1, hl], by linarith only [(abs_lt.mp hh).2, hr]⟩
  · rw [ite_eq_right ht]
    trivial

theorem copy_hol {e} {x : Point} (hx : Here x.1 e x.2) (hz : x.2.z ∈ gear.window)
    (i c) :
    Hol (fun y : Point => (snap y.1).copy e i c y.2) (disc (key.w 400002) x) := by
  have h := (Width.phase e i c).hol hx
  have p (y) (hy : y ∈ disc slot x) : Price (-key.w 400001) ((snap y.1).phase e i c y.2) :=
    have d : Drift x.1 e x.2 y.1 y.2 := ⟨hx, hy⟩
    d.here.phase i (band_shift hz d.offset) c
  have sub : disc (key.w 400002) x ⊆ disc slot x := disc_anti (by penfee [])
  exact (hol_phase _).comp (h.mono sub) fun _ hy =>
    (h.high_sub_disc p (sub hy) mem_disc_self (mem_disc.mp hy)).mono (by penfee [])

/-! ## Persistent slots -/

variable (v : V) (e : Bool) (i : Lane) (q : Spot)
local notation "W" => wing v e
local notation "S" => snap v
local notation "B" => Snap.badge (snap v) e i q

variable {v e q}

namespace Drift

variable {v' : V} {q' : Spot} (d : Drift v e q v' q')
local notation "B'" => Snap.badge (snap v') e i q'
include d

theorem trust : High 0 ((B').trust - (B).trust) :=
  have k := ((Width.trusted e i).hol (x := (v, q)) d.root).mapsTo_disc
    (fun _ _ => price_of_mem (trust_in ..))
  k (x := (v', q')) d.close

theorem ok_imp (h : (B).OK) : (B').OK :=
  ⟨h.trust.of_high_right (d.trust i),
   h.v.of_high_abs ((d.vel i).mono slot_nonneg),
   fun j => (h.r j).of_high_abs ((d.r i).apply j)⟩

theorem move : (S).SpotMove key (snap v') e i q q' where
  ok := ⟨d.ok_imp i, d.symm.ok_imp i⟩
  trust := d.trust i
  v := d.vel i
  r := d.r i
  v0 := d.v0 i
  l0 := d.l0 i
  z0 := d.z0 i
  sample := d.sample i

end Drift

theorem same_integer {x y : K} (a : IntK x) (b : IntK y) (h : High 0 (x - y)) : x = y := by
  rcases lt_trichotomy x y with hx|hx|hx
  · exact ((le_sub_iff_add_le'.mpr (a.add_one_le b hx)).not_gt (bright_one.gt_high h.sub_symm)).elim
  · exact hx
  · exact ((le_sub_iff_add_le'.mpr (b.add_one_le a hx)).not_gt (bright_one.gt_high h)).elim

section
variable {q' : Spot} (d : Drift v e q v q')
local notation "B'" => Snap.badge (snap v) e i q'
include d

theorem freeze_v0 (h : (B).OK) : (B').v0 = (B).v0 := by
  apply mul_left_cancel₀ badged.slot.low.ne_zero
  apply same_integer (ok_clear (d.ok_imp i h)).aligned (ok_clear h).aligned
  rw [← mul_sub]
  exact (badged.slot.price.mul_high (d.v0 i)).mono (by penfee [])

theorem freeze_knit (h : (B).OK) : (W).knit (B').l0 = (W).knit (B).l0 := by
  funext j
  have a := d.here.aligned i (ok_clear (d.ok_imp i h)) j
  have b := d.root.aligned i (ok_clear h) j
  rw [freeze_v0 i d h] at a
  refine add_right_cancel (same_integer a b ?_)
  rw [add_sub_add_right_eq_sub, d.here.knit_eq i, d.root.knit_eq i, Pi.sub_apply,
    Pi.sub_apply, sub_sub_sub_comm]
  exact (d.knit.apply j).sub (Drift.trim_sub le_rfl (d.tooth_sub i j))

theorem freeze_l0 (h : (B).OK) : (B').l0 = (B).l0 := by
  have my := (pen v e).mesh (d.root.motion i).lit
  have he := my.knit ((d.l0 i).mono Width.gap)
  change (W).knit ((B).l0 + _) = (W).knit (B).l0 + ((W).mesh (B).l0).mulVec _ at he
  rw [add_sub_cancel, freeze_knit i d h, left_eq_add] at he
  have he' := congrArg (((W).mesh (B).l0)⁻¹.mulVec) he
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ my.det_low.ne_zero.isUnit,
    Matrix.one_mulVec, Matrix.mulVec_zero, sub_eq_zero] at he'

end

theorem freeze {q' : Spot} (hx : Here v e q) (h : (B).OK)
    (dl : High slot (q'.l - q.l)) (dt : High slot (q'.t - q.t)) :
    (S).SpotFreeze e i q q' := by
  -- Only launch and mask time need be close. First park the
  -- remaining coordinates.
  let y : Spot := (q.z, (q'.l, q.r), q'.t)
  have d : Drift v e q v y :=
    ⟨hx, (mem_disc.mp mem_disc_self).pair
      ((mem_disc.mp mem_disc_self).pair ((dl.pair (mem_disc.mp mem_disc_self)).pair dt))⟩
  have hy := d.ok_imp i h
  have el : ((S).badge e i q').l0 = (B).l0 := freeze_l0 i (q' := y) d h
  have ev : ((S).badge e i q').v0 = (B).v0 := freeze_v0 i (q' := y) d h
  have m : (S).mix e i q' = (S).mix e i q := by simp only [mix_eq, mark0, el, ev]
  exact {
    ok := ⟨hy.trust, hy.v, hy.r⟩
    v0 := ev
    l0 := el
    psi := by rw [psi_eq, psi_eq, ev]
    z0 := by
      rw [z0_eq, z0_eq, clkT_eq, clkT_eq, el, ← mul_sub,
        ← mul_assoc, show (Wing.sign e : K) * Wing.sign e = 1 by cases e <;> simp [Wing.sign]]
      kring
    mix := m
    weights := by rw [weights_eq, weights_eq, m]
  }

/-! ## Width in spacetime -/

section

variable {i} {v' : V} {q' : Spot} {x x' : K4} {ct ct' cm cm' : K}
local notation "S'" => snap v'

theorem face_imp (d : High gear.b ((v', q') - (v, q))) :
    (S).face e q → (S').face e q' :=
  fun h => qual.face_joint h d.fst (d.snd.fst.mono valid.offset_le) d.snd.snd.fst

theorem face_wide (d : High gear.b ((v', q') - (v, q))) :
    (S).face e q ↔ (S').face e q' :=
  ⟨face_imp d, face_imp d.sub_symm⟩

theorem live_imp (d : High slot ((v', q') - (v, q))) (h : (S).live e i q) : (S').live e i q' :=
  have dr : Drift v e q v' q' := ⟨(face h.1).lit, d⟩
  ⟨face_imp (d.mono gear_slot) h.1, dr.ok_imp i h.2⟩

theorem live_wide (d : High slot ((v', q') - (v, q))) :
    (S).live e i q ↔ (S').live e i q' :=
  ⟨live_imp d, live_imp d.sub_symm⟩

theorem mask_imp (d : High (key.w 20001) ((v', x', ct') - (v, x, ct))) (h : (S).maskFoot e x ct) :
    (S').maskFoot e x' ct' := by
  obtain ⟨q, rfl, ht, hf⟩ := h
  have dg := d.mono (show 0 + gear.pitch + 30 * gear.b ≤ key.w 20001 by
    penfee [badged.b, badged.pitch])
  have through : (S).stave.Through ct e q.z q.a := ⟨hf, ht⟩
  obtain ⟨z, a, ha, hx, -⟩ := qual.hitch_joint through (le_refl 0)
    dg.fst (dg.snd.snd.mono (by penfee [badged.pitch])) dg.snd.fst
  exact ⟨(z, a, 0), hx.symm, ha.leaf, ha.face⟩

theorem mask_wide (d : High (key.w 20001) ((v', x', ct') - (v, x, ct))) :
    (S).maskFoot e x ct ↔ (S').maskFoot e x' ct' :=
  ⟨mask_imp d, mask_imp d.sub_symm⟩

local notation "margin" => (4 * key.w 400000)

theorem maskTerm_sub (hl : Here v e q) (dv : High margin (v' - v))
    (dz : High margin (q'.z - q.z)) (da : High margin (q'.a - q.a)) :
    High slot (maskTerm v' e q' - maskTerm v e q) := by
  have m := (varies e).motion hl.lit ((dv.pair da).mono (by penfee [badged.b])) (dv.pair da).price
  have du : Price (margin - gear.b) ((wing v' e).u q'.z q'.l - (W).u q.z q.l) :=
    (m.u q'.z).sub_trans (((pen v e).u_motion hl.lit dz.price).mono (by penfee [badged.pitch]))
  have pr : Price (-2 * key.w 400000) mill.ratio :=
    (badged.hc.price.div (badged.α.low.pow 2)).mono (by penfee [])
  unfold maskTerm Wing.mask
  rw [add_sub_add_comm, ← mul_sub]
  exact ((pr.mul du).high (by penfee [badged.b])).add (m.fine.high (by penfee [badged.b]))

theorem hard_imp (d : High (key.w 400001) ((v', x', ct', cm') - (v, x, ct, cm)))
    (h : (S).hardFoot e i x ct cm) :
    (S').hardFoot e i x' ct' cm' := by
  obtain ⟨q, ⟨rfl, ht, hm⟩, hl⟩ := h
  have dg := d.mono (show margin + gear.pitch + 30 * gear.b ≤ key.w 400001 by
    penfee [badged.b, badged.pitch])
  have through : (S).stave.Through ct e q.z q.a := ⟨hl.1, ht⟩
  obtain ⟨z, a, ha, hx, dz, da⟩ := qual.hitch_joint through (show 0 ≤ margin by penfee [])
    dg.fst (dg.snd.snd.fst.mono (by penfee [badged.pitch])) dg.snd.fst
  -- Now adjust mask time.
  let y : Spot := (z, a, q.t + ((maskTerm v' e (z, a, 0) - maskTerm v e q) + (cm' - cm)))
  have dy : y.t - q.t = (maskTerm v' e y - maskTerm v e q) + (cm' - cm) := add_sub_cancel_left ..
  have hm' : IntK (cm' - (S').clkM e y) := by
    rw [show cm' - (S').clkM e y = cm - (S).clkM e q by rw [clkM_eq, clkM_eq]; kring [dy]]
    exact hm
  have dv : High margin (v' - v) := d.fst.mono (by penfee [])
  have dz' : High margin (y.z - q.z) := dz.mono (by penfee [b_nonneg])
  have da' : High margin (y.a - q.a) := da.mono (by penfee [badged.pitch])
  have dt : High slot (y.t - q.t) := by
    rw [dy]
    exact (maskTerm_sub (face hl.1).lit dv dz' da').add (d.snd.snd.snd.mono (by penfee []))
  have gap : slot ≤ margin := by penfee []
  have close : High slot ((v', y) - (v, q)) :=
    (dv.mono gap).pair ((dz'.mono gap).pair ((da'.mono gap).pair dt))
  exact ⟨y, ⟨hx.symm, ha.leaf, hm'⟩, live_imp close hl⟩

theorem hard_wide (d : High (key.w 400001) ((v', x', ct', cm') - (v, x, ct, cm))) :
    (S).hardFoot e i x ct cm ↔ (S').hardFoot e i x' ct' cm' :=
  ⟨hard_imp d, hard_imp d.sub_symm⟩

end

/-! ## Assembly -/

variable (v)

theorem attach {A : Type} [AddCommGroup A] [Prices A] {x y : A} {r}
    (h : y ∈ disc r x) : High r ((v, y) - (v, x)) :=
  (mem_disc.mp mem_disc_self).pair (mem_disc.mp h)

theorem api : Snap.SpotAPI key gear (snap v) where
  rich := rich v
  badged := badged
  charges := charges v
  badge := badge v
  face := face
  payment hl i := Here.payment i hl
  rates hl hz i := Here.rates i hl hz
  freeze := freeze _
  deck ha hz ht := Same.deck ⟨⟨ha, hz⟩, ht⟩
  compare := compare
  separate mast {_ _ _ _ _ _} hl hz hx ht hl' := separate mast hl hz hx ht hl'
  face_iff := face_iff
  live_iff hl hf i := live_iff i hl hf
  exact_fit := exact_fit
  lifts := lifts ((LiftsOn.const v).pair LiftsOn.id)
  hol {_ q} hl := hol (x := (v, q)) hl ((Hol.const v).pair Hol.id) (fun _ => attach v)
  move hl d i := Drift.move i ⟨hl, attach v d⟩
  copy_hol {_ q} hl hz i c :=
    (copy_hol (x := (v, q)) hl hz i c).comp (f := fun y => (v, y))
      ((Hol.const v).pair Hol.id) (fun _ => attach v)
  face_wide d _ := face_wide (attach v d)
  live_wide d _ _ := live_wide (attach v d)
  mask_wide d _ := mask_wide (attach v d)
  hard_wide d _ _ := hard_wide (attach v d)

theorem family : Snap.SpotFamily key gear snap where
  at_snap := api
  lifts := lifts LiftsOn.id
  hol {v _ q} hl := hol (x := (v, q)) hl Hol.id fun _ d => d
  move hl d i := Drift.move i ⟨hl, d⟩
  copy_hol {v _ q} := copy_hol (x := (v, q))
  face_wide d _ := face_wide d
  live_wide d _ _ := live_wide d
  mask_wide d _ := mask_wide d
  hard_wide d _ _ := hard_wide d

end SpotProof
end

open ZoomCalc

theorem makeSpotTheory [ArcTheory] [ElemTheory] [Stave.Theory] [Stave.ShadeTheory] :
    SpotTheory := by
  constructor
  intro _ ρ _ s k r mill p h hmill q
  let : SpotProof.Desk := {
    ρ := ρ
    staff := s
    key := k
    gear := r
    mill := mill
    staves := fun v => (p v).stave
    noms := fun v => (p v).nom
    glasses := fun v => (p v).glass
    badged := h
    qual := q
  }
  have e : p = SpotProof.snap := by
    funext v
    change p v = ⟨mill, (p v).stave, (p v).nom, (p v).glass⟩
    rw [← hmill v]
  rw [e]
  exact SpotProof.family

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.Pen.makeSpotTheory

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Pen
