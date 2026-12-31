module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.SysRecoveryAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldModeTheory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldAPI
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Soft.Handbook
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Recovery.Torque
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Seat
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.Book.SysWords
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J.FieldTransform
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.XPay

/-!
# Proof of low recovery

ADS jbelt. Completes `Torque` by checking against the APIs:
exact pin reading, band wage estimates, and feeding in a tuned run.

The last step invokes also the charge contract
(`ChargeTheory`): we get improved divergence in Penrose
coordinates from the properties of the silent take.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J

set_option autoImplicit false

noncomputable section
open scoped XPay

/-!
# The exact reading

ADS jbelt. Reading against a marked pin recovers exactly the
marked slot amplitude:

* On the pin's support the wing cutoffs select the correct side.
* A product with a metric term is again in a cane. If hard it is
  killed by axial averaging; if soft it's a clear word and we
  read the exact beat. A match puts us at the desired slot.
* The listening equations now apply, giving just one contribution
  to the sweep.

Here we also prove that the hard sub-sum of density used in the
charge argument is suitable as-is for the divergence recovery
tool (see the properties of a split).
-/

section
namespace Recovery
open ZoomCalc Pod
open scoped Matrix ZoomCalc.Tablet FastAdd ComplexConjugate

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {c : Chamber} {b : Book} {G : Rest} {n : ℕ} {σ : Type} [Finite σ]

theorem seed (hs : s.Valid) {i} (hi : Soft.Tick s i) : s.seed (s.sound i) :=
  (hs.price_sound hi.2).mono (by xpay s.weight_pos [])

/-! ## Reading pin × cane -/

namespace Press

abbrev bulb (_z : Press s c b G n σ) := pin s G b

variable (z : Press s c b G n σ)

/-- Pin input to the reading calculation. -/
structure Notes : Prop where
  opp (a) : z.bulb (b.twin a) = bar (z.bulb a)
  stage (a X) : z.bulb a X ≠ 0 →
    ∀ e, wing s e (X 2) = if b.side a.2 = e then 1 else 0
  cane (a) : b.Cane s {a} 0 (z.bulb a)
  price (a X) : Price (-s.fy (s.v 230.85)) (z.bulb a X)
  lifts : Lifts (Function.uncurry z.bulb)

namespace Notes

variable {z} (h : z.Notes)
include h

theorem price_flag (a X) : Price (-s.fy (s.v 230.85)) (z.flag a X) :=
  ((price_plume ..).smul (h.price _ _)).mono (zero_add _).ge

theorem lifts_flag : Lifts (Function.uncurry z.flag) :=
  (((LiftsOn.id.fst.post lifts_twin).ms_singleton.pair LiftsOn.id.snd).post
    (lifts_plume z.motion)).smul
    (((LiftsOn.id.fst.post lifts_twin).pair LiftsOn.id.snd).post h.lifts)

theorem strip {a X} (hx : z.bulb a X ≠ 0) : X ∈ strip s :=
  z.chart.wing_strip (e := b.side a.2) (by rw [h.stage a X hx, ite_eq_left rfl]; exact one_ne_zero)

theorem listen_read (a k) (f : MF) :
    pave (fun X => tone s (-k) X * EE.pair (z.bulb (b.twin a) X) (f X)) =
      listen (sticker s G b a k) f := by
  rw [h.opp]
  unfold listen couple
  refine congrArg pave (funext fun X => ?_)
  rw [← pair_smul]
  refine congrArg (fun m => EE.pair m (f X)) ?_
  ext i j : 1
  change tone s (-k) X * conj _ = conj (tone s k X * _)
  rw [tone, tone, map_mul, s.sound_neg, neg_mul, KC.conj_phase]

theorem cane_read {m i} {f : MF} (a) (hm : m.card < s.shelves) (hi : Soft.Tick s i)
    (hf : b.Cane s m (s.sound i) f) :
    b.Cane s (m + {a}) (s.sound i) (fun X => EE.pair (z.bulb a X) (f X)) := by
  rw [add_comm]
  exact z.bark.sum fun i' _ => z.bark.sum fun j _ => zero_add (s.sound i) ▸
    z.bark.mul (z.bark.matrix.mp (h.cane a) i' j) (z.bark.matrix.mp hf i' j)
      Price.zero (seed z.hs hi)
      (by rw [Multiset.card_add, Multiset.card_singleton, add_comm]; exact hm)

variable [IntegrationTheory] [GenericTheory] {k : Beat}

open Classical in
omit h in
theorem test_cane (z : Press s c b G n σ) (hk : CalmBeat s k)
    {m i} (hm : m.card ≤ s.storeCap) (hi : Soft.Tick s i)
    {f : K4 → KC} (hf : b.Cane s m (s.sound i) f)
    (supp : ∀ X, f X ≠ 0 → X ∈ Recovery.strip s) :
    test s k (fun X => plume s z.v m X * f X) =
      if b.Clear m ∧ k = i + b.cue m then pave (fun X => tone s (-k) X * f X)
      else 0 := by
  have flo : Flo (s.frame.lab (freq s b m i)) f := hf.flo
  by_cases clear : b.Clear m
  · simp only [plume_clear z.valid clear, one_mul, clear, true_and]
    split
    · next eq =>
        exact test_match hf.reg.lifts (by rw [eq, solo, ← freq_clear z.hb clear]; exact flo) supp
    · next ne =>
        refine test_miss z.hs (hf.reg.lifts.restrict _)
          (mesh_sub z.hs (z.mesh m i) k) ?_ flo
        rw [freq_clear z.hb clear]
        exact fun eq => ne (solo_inj z.hs hk.tick (hi.add (tick_cue z.hb m)) eq.symm)
  rw [ite_eq_right fun h => clear h.1]
  by_cases silent : f = 0
  · simp only [silent, Pi.zero_apply, mul_zero, test_zero]
  exact test_axis z.hs k (((uniform_plume z.hs z.motion le_rfl _).lifts.mul hf.reg.lifts).restrict _)
    (z.mesh m i).2 (hard_of_sector z.hb hm (hf.sector silent) clear i)
    ((Axle.of_flo flo).weight (plume_shift s z.v m))

variable (w : Mark s b)

omit [IntegrationTheory] [GenericTheory] in
theorem flash_side (a) (x : Slip b σ) (X : K4) :
    EE.pair (z.flag a X) (z.flash w (b.side a.2) x X) =
      w.mask x.1.2 x.2 * (plume s z.v (x.1.2 + {b.twin a}) X *
        EE.pair (z.bulb (b.twin a) X) (z.T.g (b.side a.2) x.1.1 x.1.2 x.2 X)) := by
  rw [flag, flash, term]
  change EE.pair (_ • z.bulb _ _) _ = _
  by_cases van : z.bulb (b.twin a) X = 0
  · rw [van, smul_zero, pair_zero, pair_zero, mul_zero, mul_zero]
  rw [h.stage _ _ van, show (b.twin a).2 = a.2 from rfl, ite_eq_left rfl, one_smul, plume_add,
    pair_smul, pair_comm, pair_smul, pair_smul, pair_comm]
  ring

omit h [IntegrationTheory] [GenericTheory] [Request] [Design] [Forecast] in
theorem twin_clear (a : Atom b) : b.Clear ({a} + {b.twin a}) := by
  rw [add_comm]
  exact clear_twin _

omit h [IntegrationTheory] [GenericTheory] in
theorem twin_cue (z : Press s c b G n σ) (a) : b.cue ({a} + {b.twin a}) = 0 := by
  apply z.hb.cue_of_word_zero z.hs
  rw [Ink.word_add, word_twin, add_neg_cancel]

open Classical in
/-- Reading one shaded term. -/
theorem flash_read (hk : CalmBeat s k) (a) (d : Degree σ) (hd : d.size ≤ n)
    (m) (hm : m.card ≤ n) {i} (hi : Soft.Tick s i) :
    pairTest s k (z.flag a) (z.flash w (b.side a.2) ((d,m),i)) =
      if (d = cost b a ∧ m = {a}) ∧ i = k then w.hue {a} k * z.r.strike a k else 0 := by
  let g := z.T.g (b.side a.2) d m i
  let v := fun X => EE.pair (z.bulb (b.twin a) X) (g X)
  have cane : b.Cane s (m+{b.twin a}) (s.sound i) v :=
    h.cane_read _ (hm.trans_lt z.cap) hi (z.story.metric.cane _ _ hd _ _)
  have supp (X) (hv : v X ≠ 0) : X ∈ Recovery.strip s := by
    unfold v at hv
    exact h.strip (a := b.twin a) fun eq => hv (by rw [eq, pair_zero])
  have card : (m+{b.twin a}).card ≤ s.storeCap := by
    rw [Multiset.card_add, Multiset.card_singleton]
    exact hm.trans_lt z.store
  simp only [pairTest, h.flash_side]
  change test s k (fun X => _ * (_ * v X)) = _
  rw [test_mul, test_cane z hk card hi cane supp]
  split
  · rename_i hit
    have slot : b.slot s (freq s b m i) = some (a,k) := by
      rw [z.alias_slot hit.1 hk hit.2, twin_twin]
    have axial : (freq s b m i).2 ≠ 0 := by
      intro e
      rw [z.laws.slot_axial e] at slot
      cases slot
    have hard : ¬ b.Clear m := fun eq => axial (soft_clear z.hb eq _)
    have listen_slot := ((z.story.cell d hd m i).hard axial).2
    rw [slot] at listen_slot
    unfold v g
    rw [h.listen_read, listen_slot.2, Mark.mask, ite_eq_right hard]
    split
    · next hm =>
        have eq := hit.2
        rw [hm.2, twin_cue z, add_zero] at eq
        rw [ite_eq_left ⟨hm,eq.symm⟩, hm.2, eq]
    · next ne => rw [ite_eq_right fun hm => ne hm.1, mul_zero]
  · rename_i miss
    rw [mul_zero]
    exact (ite_eq_right fun yes => miss (by
      rw [yes.1.2, yes.2, twin_cue z, add_zero]; exact ⟨twin_clear _,rfl⟩)).symm

omit [IntegrationTheory] [GenericTheory] in
theorem wrong_side (a k) {e} (he : e ≠ b.side a.2) :
    pairTest s k (z.flag a) (z.shade w e) = 0 := by
  refine Eq.trans (test_congr s k ?_) (test_zero ..)
  intro X _
  dsimp only [flag]
  change EE.pair (_ • z.bulb _ X) _ = 0
  by_cases van : z.bulb (b.twin a) X = 0
  · rw [van, smul_zero, pair_zero]
  · have y : wing s e (X 2) = 0 := (h.stage _ _ van e).trans (ite_eq_right (Ne.symm he))
    simp only [shade, flash, y, zero_smul, smul_zero, integralZ_zero, pair_zero']

theorem read (a) (hk : CalmBeat s k) :
    pairTest s k (z.flag a) (z.lamp w) = w.hue {a} k * z.r.strike a k := by
  rw [lamp, pairTest_sum, Finset.sum_eq_single_of_mem (b.side a.2) (Finset.mem_univ _)
    (fun _ _ => h.wrong_side w a k), pairTest_comm]
  unfold shade
  rw [pairTest_integral k (f := z.flag a) ((z.lifts_flash w _).mono fun _ g => ⟨g.1,trivial⟩)
    (LiftsOn.post (f := fun X => (a,X)) (p := Function.uncurry z.flag)
      ((LiftsOn.const a).pair .id) h.lifts_flag)]
  let u : Slip b σ := ((cost b a,{a}),k)
  have mem : u ∈ (rolls s b σ n).set :=
    ⟨⟨by change (cost b a : Degree σ).size ≤ n; rw [size_cost]; exact z.one,
      show ({a} : Ink b.Wave).card ≤ n from by rw [Multiset.card_singleton]; exact z.one⟩,hk.mem⟩
  rw [rolls_counts.single mem]
  · exact (pairTest_comm ..).trans ((h.flash_read w hk a _ mem.1.1 _ mem.1.2 hk.tick).trans
      (ite_eq_left ⟨⟨rfl,rfl⟩,rfl⟩))
  · intro x hx ne
    by_cases v : z.flash w (b.side a.2) x = 0
    · simp only [v, pairTest, Pi.zero_apply, pair_zero, test_zero]
    have tick := (z.lit_flash w hx.1.1 v).2.1
    refine (pairTest_comm ..).trans ((h.flash_read w hk a _ hx.1.1 _ hx.1.2 tick).trans
      (ite_eq_right fun yes => ne ?_))
    exact Prod.ext (Prod.ext yes.1.1 yes.1.2) yes.2

end Notes

/-! ## Tight hard band -/

open Recoil

/-- Stronger width and axial cancellation enjoyed by hard terms. -/
structure Tight (s : Stage) (f : MF) : Prop where
  uniform : UniformZ (width s) f
  belt (X) : f X ≠ 0 → Price (-Recoil.radius s) (X 2)
  null (X) : Null (width s) (fun t => f (up X t))

theorem Tight.zero : Tight s 0 where
  uniform := .const _
  belt _ ne := (ne rfl).elim
  null _ := by simp only [Null, Pi.zero_apply, smul_zero, integralZ_zero]

variable [RecoveryKit]

include z in
omit [RecoveryKit] in
theorem hard_charge {m} (hm : m.card ≤ s.storeCap) (hc : ¬ b.Clear m)
    (sector : b.Sector s m) (i) :
    Low 0 (s.frame.lab (freq s b m i)).q := by
  have nq : (b.charge m.word).2 ≠ 0 := by
    simpa only [freq, Prod.snd_add, add_zero] using hard_of_sector z.hb hm sector hc i
  rw [freq]
  have q : (s.frame.lab (b.charge m.word + (s.sound i,0))).q =
      (s.frame.lab (b.charge m.word)).q :=
    congrArg (_ * ·) (add_zero _)
  rw [q]
  rcases z.laws.band hm sector nq with e|e
  · exact e.low.mono (by xpay s.weight_pos [])
  · exact e.low

theorem tight_plume {m i} (hm : m.card ≤ n) (hc : ¬ b.Clear m)
    {f : MF} (hf : b.Cane s m (s.sound i) f) (hi : Soft.Tick s i) :
    Tight s (fun X => plume s z.v m X • f X) := by
  by_cases silent : f = 0
  · simp only [silent, Pi.zero_apply, smul_zero]
    exact .zero
  have low := z.hard_charge (hm.trans z.store.le) hc (hf.sector silent) i
  have ax : Axle s (freq s b m i).2 (fun X => plume s z.v m X • f X) :=
    (Axle.of_flo hf.flo).weight (plume_shift s z.v m)
  have entry := z.bark.matrix.mp hf
  have near (a b) := z.bark.near (entry a b) (seed z.hs hi) (hm.trans z.cap.le) low.ne_zero
  refine ⟨(uniform_plume z.hs z.motion (by xpay s.weight_pos []) _).smul ?_, ?_, ?_⟩
  · have w : UniformZ s.bandR f := .matrix fun a b =>
      z.bark.uniform (entry a b) (seed z.hs hi) (hm.trans z.cap.le) (near a b).1
    exact ⟨w.lifts, fun X => (w.hol X).mono (disc_anti (by xpay s.weight_pos []))⟩
  · intro X g
    by_contra h
    apply (right_ne_zero_of_smul g)
    exact Matrix.ext fun a b => not_ne_iff.mp fun ne => h
      (((near a b).2 X ne).mono (by xpay s.weight_pos []))
  · intro X
    rw [show (fun t => plume s z.v m (up X t) • f (up X t)) = _ from funext (ax X)]
    exact RecoveryKit.null_phase (by xpay s.weight_pos []) low _

theorem tight_hardTerm (e x) (hx : x ∈ (rolls s b σ n).set) :
    Tight s (z.hardTerm e x) := by
  rw [hardTerm]
  split
  · exact .zero
  rename_i hc
  unfold term
  by_cases van : z.D e x.1.1 x.1.2 x.2 = 0
  · simp only [van, Pi.zero_apply, smul_zero]
    exact .zero
  exact z.tight_plume hx.1.2 hc (z.story.defect.cane e _ hx.1.1 _ _)
    (z.story.defect.fits e _ hx.1.1 _ _ van).2

omit [Request] [Design] [Forecast] [RecoveryKit] in
theorem lifts_up (X) : Lifts (up X) := by
  unfold up
  refine (LiftsOn.const X).add (.pi ?_)
  intro i; fin_cases i
  · exact .const _
  · exact .id
  · exact .const _
  · exact .const _

variable [GenericTheory] [IntegrationTheory]

theorem tight_hard (e) : Tight s (z.hard e) where
  uniform := Palette.total
    ⟨z.hard_rows e, fun _ h => (z.tight_hardTerm e _ h).uniform.hol⟩
  belt X nz := by
    by_contra h
    apply nz
    rw [hard]
    exact (integralZ_congr (g := fun _ => 0)
      fun x hx => not_ne_iff.mp fun ne => h ((z.tight_hardTerm e x hx).belt X ne)).trans
        (integralZ_zero _)
  null X := RecoveryKit.null_integral (rolls s b σ n)
    (f := fun x t => z.hardTerm e x (up X t))
    ((z.hard_rows e).comp (.pair (.fst .id) (LiftsOn.id.snd.post (lifts_up X)))
      fun _ h => ⟨h.1,trivial⟩)
    (fun _ h => (z.tight_hardTerm e _ h).null X)

theorem split (e) : Split s (zone s c e) (z.sheets.D e) (z.hard e) where
  stable X _ := Axle.zero_iff.mp (z.soft_axle e) X
  adapted := ⟨(z.tight_hard e).uniform.lifts.restrict _, fun _ _ => (z.tight_hard e).uniform.hol _⟩
  belt X _ := (z.tight_hard e).belt X
  null X _ := (z.tight_hard e).null X

theorem lens (notes : z.Notes) (turns : z.Turns) (window : z.Window) :
    z.Lens where
  turns := turns
  window := window
  split := z.split
  price := notes.price_flag
  lifts := notes.lifts_flag
  read w a _ hk := notes.read w a hk

end Press

end Recovery
end

/-!
# Band wages for recovery

ADS jbelt. Price estimates for raw solves with recovery inputs.
See especially `Terms.high` for smallness of nonstationary soft inputs to
the time-translation pairing, and `Terms.top` for the salary margin
that permits dropping the cap degree in accounting for payments.
-/

section
namespace Recovery
open ZoomCalc Pod
open scoped Matrix ZoomCalc.Tablet FastAdd

variable [Request] [Design] [Forecast] [Zoom]
variable {s : Stage} {c : Chamber} {b : Book}

namespace Salary

/-- A uniformly discounted wage, permitting Lipschitz comparison
to the row with nonzero offsets deleted. -/
abbrev penny (s : Stage) (b : Book) : Wage b where
  strike _ := s.fy (s.v 219.5)
  pace _ := s.fy (s.v 219.5)
  reset := s.fy (s.v 219.5)
  thru := s.fy (s.v 219.5)
  needle := s.fy (s.v 219.5)

abbrev ac (s : Stage) := s.fy (s.v 231.22)
abbrev dc (s : Stage) := s.fy (s.v 219)

section
variable (cc : c.Currency s.toParams)

/-- The price required in recovery: `ac` per stamp,
`dc` per degree and volume per ink letter. -/
abbrev bed (s : Stage) {c : Chamber} {b : Book} (d : Degree (Stamp c)) (m : Ink b.Wave) :=
  dc s * d.size + s.volume * m.card + ac s * d.stamps.size

include cc

theorem bound {d : Degree (Stamp c)} {m} (h : Count b d m) :
    bed s d m ≤ (penny s b).net s c d m := by
  refine (penny s b).net_ge _ _ _ _ (fun d => ac s * d.stamps.size) ?_ ?_ ?_ ?_ _ _ h
  · simp [mul_add]
  · intro t ht
    rw [Degree.stamps_ofToken, MI.size_zero, Nat.cast_zero, mul_zero, add_zero]
    simp only [penny, Wage.bill]
    cases t with
    | wave w => exact (ht _ rfl).elim
    | _ =>
      simp only [Wage.token]
      split <;> try contradiction
      xpay s.weight_pos [cc.future, cc.advance]
  · intro k
    rw [Degree.stamps_ofStamp, MI.size_basis, Nat.cast_one, mul_one]
    simp only [stamp, Chamber.p, Year.cheap, Year.p, Fin.val_zero, pow_zero, mul_one]
    split <;> xpay s.weight_pos [cc.future, cc.advance]
  · intro a
    rw [toll, Degree.stamps_ofToken, MI.size_zero, Nat.cast_zero, mul_zero, add_zero]
    change _ ≤ s.fy (s.v 219.5) - _
    xpay s.weight_pos []

end

variable {d : Degree (Stamp c)} {m : Ink b.Wave}

theorem size_bed (s : Stage) (d : Degree (Stamp c)) (m : Ink b.Wave) :
    dc s * d.size + m.card * s.volume ≤ bed s d m := by
  rw [bed, mul_comm _ s.volume]
  exact le_add_of_nonneg_right (mul_nonneg (by xpay s.weight_pos []) (by positivity))

theorem bed_dc (s : Stage) (hd : d ≠ 0) (m : Ink b.Wave) :
    dc s + m.card * s.volume ≤ bed s d m := by
  refine le_trans (add_le_add_left ?_ _) (size_bed ..)
  exact le_mul_of_one_le_right (by xpay s.weight_pos []) (by exact_mod_cast MI.size_pos.mpr hd)

theorem bed_stamp (s : Stage) (hd : ¬d.Dry) (m : Ink b.Wave) :
    ac s + m.card * s.volume ≤ bed s d m := by
  have stamp : 1 ≤ d.stamps.size :=
    MI.size_pos.mpr fun h => hd fun a => congrFun h a
  rw [bed, mul_comm _ s.volume, add_comm _ (ac s * _)]
  exact add_le_add
    (le_mul_of_one_le_right (by xpay s.weight_pos []) (by exact_mod_cast stamp))
    (le_add_of_nonneg_left (mul_nonneg (by xpay s.weight_pos []) (by positivity)))

theorem bed_cue (laws : b.Laws s) (h : Count b d m) (hm : b.cue m ≠ 0) :
    ac s + m.card * s.volume ≤ bed s d m := by
  refine le_trans (add_le_add_left ?_ _) (size_bed ..)
  calc
    _ ≤ dc s * s.v 231.49 := by xpay s.weight_pos []
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((laws.cue_cost hm).le.trans h.card_le))
      (by xpay s.weight_pos [])

theorem bed_top (cc : c.Currency s.toParams) (hd : d.size = c.z.depth) (m : Ink b.Wave) :
    60*c.p + m.card * s.volume ≤ bed s d m := by
  refine le_trans (add_le_add_left ?_ _) (size_bed ..)
  simp only [hd, Chamber.p, Year.p, Fin.val_zero, pow_zero, mul_one]
  xpay s.weight_pos [cc.future, cc.advance]

theorem bound_cold (cc : c.Currency s.toParams) (h : Count b d m) (hd : d.Dry)
    (hv : d.grade .venue = 0) :
    bed s d m ≤ (penny s b).sum s d.purePart m -
      chargeFee (rent s) (overhead s) d.purePart m := by
  refine le_trans (bound cc h) ?_
  rw [Wage.net, Wage.gross, hv, show d.stamps = 0 from funext hd, MI.weight_zero,
    Nat.cast_zero, zero_mul, add_zero, add_zero]
  refine sub_le_sub le_rfl ?_
  rw [chargeFee, hd.size_purePart]
  calc
    _ ≤ m.card * hotFee s + (d.size - (m.card : ℝ)) * hotFee s :=
      add_le_add (mul_le_mul_of_nonneg_left (by xpay s.weight_pos []) (by positivity))
        (mul_le_mul_of_nonneg_left (by xpay s.weight_pos [])
          (sub_nonneg.mpr (Nat.cast_le.mpr h.card_le)))
    _ = _ := by rw [← add_mul, add_sub_cancel]

/-! ## Removing nonzero offsets -/

variable {r : Row b} {w : ℝ}

/-- Comparison row: DC only; discard through input. -/
def stillRow (r : Row b) : Row b where
  strike a i := if i = 0 then r.strike a i else 0
  pace k i := if i = 0 then r.pace k i else 0
  needle i := if i = 0 then r.needle i else 0
  reset := r.reset
  thru := 0

omit [Request] [Design] [Forecast] in
theorem even (r : Row b) : (stillRow r).DC where
  strike _ _ h := by_contradiction fun g => h (ite_eq_right g)
  pace _ _ h := by_contradiction fun g => h (ite_eq_right g)
  needle _ h := by_contradiction fun g => h (ite_eq_right g)
  thru _ _ h := (h rfl).elim

theorem valid (hb : Cold.Handbook s b) (h : r.Valid s w) :
    (stillRow r).Valid s w where
  width := h.width
  lifts_strike := (LiftsOn.id.snd.eq (.const 0)).if_then_else h.lifts_strike (.const 0)
  lifts_pace := (LiftsOn.id.snd.eq (.const 0)).if_then_else h.lifts_pace (.const 0)
  lifts_thru _ := .const _
  lifts_needle := by
    unfold Function.uncurry
    simp only [stillRow, ite_apply]
    exact (LiftsOn.id.fst.eq (.const 0)).if_then_else h.lifts_needle (.const 0)
  reset := h.reset
  normal := h.normal
  strike a _ g := h.strike a _ fun van => g (by simp [stillRow, van])
  pace k _ g := h.pace k _ fun van => g (by simp [stillRow, van])
  needle _ g := h.needle _ fun van => g (by simp [stillRow, van])
  thru _ _ g := (g rfl).elim
  tine := (hb.zero h.width).tine
  high i := by
    simp only [stillRow]
    split
    · exact h.high i
    · exact (hb.zero h.width).high i

theorem pays (h : Report s r) : (penny s b).Pays r := by
  refine ⟨fun a => (h.basic.strike a).mono ?_, fun k => (h.basic.pace k).mono ?_,
    fun X hx => (h.basic.reset X hx).mono ?_, h.basic.thru.mono ?_, h.basic.needle.mono ?_⟩
  all_goals simp only [basicWage]
  all_goals xpay s.weight_pos []

theorem still_pays (h : Report s r) : (penny s b).Pays (stillRow r) where
  strike a i := by
    simp only [stillRow]
    split
    · exact (pays h).strike a i
    · exact .zero
  pace k i := by
    simp only [stillRow]
    split
    · exact (pays h).pace k i
    · exact .zero
  needle i := by
    simp only [stillRow]
    split
    · exact (pays h).needle i
    · exact .zero
  reset := (pays h).reset
  thru := .zero

theorem diff_pays (h : Report s r) : (penny s b).Pays (r - stillRow r) Set.univ (ac s) := by
  have p : s.fy (s.v 219.5) + ac s ≤ s.fy (s.v 231.4) := by xpay s.weight_pos []
  refine ⟨fun a i => ?_, fun k i => ?_, fun X _ => ?_, ?_, fun i => ?_⟩
  · change Price _ (r.strike a i - if i = 0 then _ else 0)
    split
    · rw [sub_self]; exact .zero
    · rw [sub_zero]; exact (h.strike _ _ ‹_›).mono p
  · change Price _ (r.pace k i - if i = 0 then _ else 0)
    split
    · rw [sub_self]; exact .zero
    · rw [sub_zero]; exact (h.pace _ _ ‹_›).mono p
  · change Price _ (r.reset X - r.reset X)
    rw [sub_self]; exact .zero
  · change Price _ (r.thru - 0)
    rw [sub_zero]
    exact h.basic.thru.mono (by rw [add_zero]; exact p)
  · change Price _ (r.needle i - if i = 0 then _ else 0)
    split
    · rw [sub_self]; exact .zero
    · rw [sub_zero]; exact (h.needle _ ‹_›).mono p

/-! ## Wages in a warm solver -/

/-- The raw solution properties used to check wages in recovery. -/
structure Terms (c : Chamber) (R : Engine (Stamp c) s b) (w : ℝ) : Prop
    extends Engine.Vault R w (cap c), valid : Drive.Valid R.toDrive w where
  currency : c.Currency s.toParams
  cap_depth : cap c = c.z.depth
  laws : b.Laws s
  report : Report s R.row
  dry (d m i) : d.size ≤ cap c → d.Dry → Copy s (R.brew R.row) (R.solve (cap c)) d m i
  warm (W : Wage b) : W.Pays R.row → ∀ d m, d.size ≤ cap c →
    (R.solve (cap c)).Paid s Set.univ d m (W.net s c d m)

namespace Terms

variable {R : Engine (Stamp c) s b} (t : Terms c R w) {i : Beat} {e : ℤˣ}
include t

theorem limit : cap c < s.shelves := by
  rw [t.cap_depth]
  exact_mod_cast show (c.z.depth : ℝ) < s.shelves by xpay [t.currency.advance]

theorem top (hd : d.size = cap c) (m i) :
    Price (60*c.p + m.card*s.volume) ((R.solve (cap c)).sec d m i) := by
  by_cases nz : (R.solve (cap c)).sec d m i = 0
  · rw [nz]; exact .zero
  have count := ((t.barrel d hd.le).residual _ m i nz).count
  exact ((t.warm _ (pays t.report) d m hd.le).sec i).mono
    ((bed_top t.currency (hd.trans t.cap_depth) m).trans (bound t.currency count))

theorem stock (nz : (R.solve (cap c)).g e d m i ≠ 0) :
    Stock s R.row w d m i :=
  (((t.cut _ le_rfl).fine e d).stock m i nz).toStock

theorem price (hd : d.size ≤ cap c) (ne : d ≠ 0) (m i e X) :
    Price (bed s d m) ((R.solve (cap c)).g e d m i X) := by
  by_cases nz : (R.solve (cap c)).g e d m i = 0
  · rw [nz]; exact .zero
  exact ((t.warm _ (pays t.report) d m hd).g e i X ne (.inl trivial)).mono
    (bound t.currency (t.stock nz).count)

theorem wage (hd : d.size ≤ cap c) (ne : d ≠ 0) (m i e X) :
    Price (dc s + m.card*s.volume) ((R.solve (cap c)).g e d m i X) :=
  (t.price hd ne m i e X).mono (bed_dc s ne m)

omit t in
private theorem near (π : Prism s b) (d z) : Cold.Near π π d z where
  pilot := ⟨by rw [sub_self]; exact .zero, by rw [sub_self]; exact .zero⟩
  rho := by rw [sub_self]; exact .zero
  delta := by rw [sub_self]; exact .zero
  shift _ := by rw [sub_self]; exact .zero

/-- Additional earnings needed for nonstationarity.

The cue or a stamp is expensive on its own. On dry terms with
nonzero offset we compare to the DC-only solve. This comparison uses
the agreement of dry terms with the cold solves, so that the pace
contribution intertwined with loading does not cost Lipschitz here.
-/
theorem high [ColdTheory] (hd : d.size ≤ cap c) (hac : i + b.cue m ≠ 0) (e X) :
    Price (ac s + m.card*s.volume) ((R.solve (cap c)).g e d m i X) := by
  by_cases nz : (R.solve (cap c)).g e d m i = 0
  · rw [nz]; exact .zero
  have ne : d ≠ 0 := by
    rintro rfl
    apply nz
    change R.run (cap c) e 0 m i = 0
    rw [(t.cut _ le_rfl).base, Drive.constant, unit]
    split
    · rename_i hb
      obtain ⟨_,rfl,rfl⟩ := hb
      rw [zero_add] at hac
      exact absurd (t.laws.cue_cost hac) (not_lt.mpr (by simp))
    · rfl
  have st := t.stock nz
  by_cases dry : d.Dry
  swap
  · exact (t.price hd ne m i e X).mono (bed_stamp _ dry m)
  by_cases cue : b.cue m = 0
  swap
  · exact (t.price hd ne m i e X).mono (bed_cue t.laws st.count cue)
  rw [cue, add_zero] at hac
  have vp := t.valid.toValid
  have alt := Salary.valid (ColdTheory.handbook vp.stage vp.book) t.row
  have van : (R.brew (stillRow R.row)).g e d.purePart m i = 0 :=
    of_not_not fun h => hac
      ((((vp.sound alt).plate e _).stock m i h).dc (Degree.dry_empty _) (even _))
  have cap' : d.purePart.size ≤ s.shelves := by
    rw [dry.size_purePart]
    exact hd.trans t.limit.le
  have ne' : d.purePart ≠ 0 :=
    MI.size_pos.mp (by rw [dry.size_purePart]; exact MI.size_pos.mpr ne)
  have p := ((vp.sound t.row).lip d.purePart m cap' .all (penny s b) (ac s)
    vp alt (pays t.report) (still_pays t.report) (near ..) (diff_pays t.report)).g
      e i X ne' (.inl trivial)
  change Price _ ((R.brew R.row).g e d.purePart m i X -
    (R.brew (stillRow R.row)).g e d.purePart m i X) at p
  rw [van, Pi.zero_apply, sub_zero] at p
  rw [(t.dry d m i hd dry).g]
  refine p.mono ?_
  rw [add_comm (ac s)]
  exact add_le_add_left
    ((le_add_of_nonneg_left (show 0 ≤ dc s by xpay s.weight_pos [])).trans
      ((bed_dc s ne m).trans (bound_cold t.currency st.count dry (st.venue dry)))) _

end Terms
end Salary

end Recovery
end

/-!
# Feeding in a tuned run
-/

section

open ZoomCalc Pod
open scoped Matrix ZoomCalc.Tablet FastAdd

namespace Recovery
variable [Zoom] [Request] [Design] [Forecast]

variable {s : Stage} {c : Chamber} {b : Book} {G : Rest}
variable {n : ℕ} {σ : Type} [Finite σ]

namespace Press

/-! ## Lens by hard localization -/

variable (z : Press s c b G n σ)

theorem lane [BookTheory] (e) (x : Slip b σ) (hx : x ∈ (rolls s b σ n).set)
    (hard : ¬ b.Clear x.1.2) (X)
    (nz : z.T.g e x.1.1 x.1.2 x.2 X ≠ 0) :
    ExactPrice (-s.belt) (Soft.lane s X) := by
  have ne : z.T.g e x.1.1 x.1.2 x.2 ≠ 0 := fun h => nz (congrFun h X)
  have cane := z.story.metric.cane e _ hx.1.1 x.1.2 x.2
  have tick := (z.story.metric.fits e _ hx.1.1 _ _ ne).2
  have q := hard_of_sector z.hb (hx.1.2.trans z.store.le) (cane.sector ne) hard x.2
  refine Seat.lane z.hs z.hb z.bark cane (seed z.hs tick) (hx.1.2.trans z.cap.le) ?_ nz
  simpa only [freq, Prod.snd_add, add_zero] using q

theorem turns [BookTheory] : z.Turns := by
  intro e x hx hard X hX
  by_contra nz
  have price : Price 0 (Soft.lane s X) :=
    (Price.ofNat 2).of_abs_le (by simpa using middle.small _ hX)
  exact (z.lane e x hx hard X nz).low (price.high (by xpay s.weight_pos []))

theorem wing_shutter [PlaneTheory] (hs : s.Valid)
    {X} (h : ExactPrice (-s.belt) (Soft.lane s X)) (e) :
    Recovery.wing s e (X 2) = shutter s e X := by
  have sh (f : ℤˣ) (hf : 0 < ((f : ℤ) : K) * Soft.lane s X) : shutter s f X = 1 := by
    have wf : Recovery.wing s f (X 2) ≠ 0 := by
      rw [Pay.wing_exact hs h, ite_eq_left hf]
      exact one_ne_zero
    exact shutter_one (le_trans (by norm_num) (Pay.wing_far hs wf).le)
  rw [Pay.wing_exact hs h]
  have ne : ((e : ℤ) : K) * Soft.lane s X ≠ 0 := mul_ne_zero (by simp) h.ne_zero
  rcases ne.gt_or_lt with pos|neg
  · rw [ite_eq_left pos, sh e pos]
  · have n := sh (-e) (by simpa using neg)
    rw [shutter_neg, sub_eq_self] at n
    rw [ite_eq_right neg.asymm, n]

theorem window [BookTheory] [PlaneTheory] : z.Window :=
  fun e x hx hard X nz => wing_shutter z.hs (z.lane e x hx hard X nz) e

theorem twin_note (s : Stage) (a : Atom b) :
    b.letterNote s (b.twin a) = (b.letterNote s a).opp := by
  have v : b.letterVoice (b.twin a) = (b.letterVoice a).opp := by
    obtain ⟨ε,i⟩ := a
    rcases Int.units_eq_one_or ε with rfl|rfl <;>
      simp [Book.letterVoice, Book.twin, Voice.opp_opp]
  rw [Book.letterNote, Book.letterNote, letter_twin, v, Frame.lab_neg]
  rfl

theorem notes [PlaneTheory] [WF.HardTheory] [ModeTheory] : z.Notes := by
  have p := (ModeTheory.ensemble z.hs).keys z.calm.timber
  have play (a) := p.playing (z.laws.tuned_letterNote a)
  have can := Seat.cane_pin z.hs z.laws z.calm.timber
  refine ⟨fun a => ?_, fun a _ hx => Seat.wing_letter z.hs z.hb z.laws z.bark (can a) hx,
    can, fun a X => ?_, ?_⟩
  · rw [bulb, Recovery.pin, twin_note]
    exact (play a).pin_opp
  · exact ((play a).pin_price X).mono (by xpay s.weight_pos [])
  · exact p.liftable.pin.comp
      (f := fun v : Atom b × K4 => (b.letterNote s v.1, v.2))
      ((LiftsOn.id.fst.post z.laws.lifts_letterNote).pair (.snd .id))
      fun _ _ => z.laws.tuned_letterNote _

end Press

/-! ## Bill lifting -/

theorem lifts_ww [GenericTheory]
    {R : Engine σ s b} {w} (hs : s.Valid) (hb : b.Valid s) (h : R.Vault w n)
    (l : b.Wave → b.Wave → K) (hl : Lifts (Function.uncurry l))
    (rot : ∀ a, Rot s b (l a)) (i) :
    Lifts (fun a => (bill (R.solve n) n).ww i (l a)) := by
  simp only [Bill.ww, bill, Tree.tally, settle, one_mul]
  refine .sum fun d hd => .integralZ_finite ?_
  have slot := (h.barrel d (MI.mem_cap.mp hd)).lifts_wws l hl rot
  have cue := hb.lifts_cue hs
  exact (LiftsOn.id.snd.pair (((LiftsOn.const i).sub (LiftsOn.id.snd.post cue)).pair
    LiftsOn.id.fst)).post slot

end Recovery

variable [ArcTheory] [ElemTheory] [IntegrationTheory] [GenericTheory] [TransferTheory]
variable [FilterTheory] [RawTheory] [RecoveryKit] [Soft.Test] [Soft.Edge] [ProfileTheory]
variable [PlaneTheory] [BookTheory] [FaintTheory] [BarkTheory] [WF.HardTheory] [ModeTheory]
variable [Request] [Design] [Forecast] [ColdTheory]

namespace Recovery
variable [Zoom] {s : Stage} {c : Chamber} {b : Book}

/-- Recovery for a solved engine. -/
theorem recovered {R : Engine (Stamp c) s b} {w}
    (t : Salary.Terms c R w) {k : b.Net} (hk : Book.Net.FrameOK s k)
    (proper : c.Proper s R.G)
    {v : Speed b} (hv : v.Valid s w)
    {g F : MF} (earns : c.Earns s R.G g F)
    (gear : Gear k (bill (R.solve (cap c)) (cap c)) (100*c.p))
    {D : Sides (Stamp c) b MF}
    (story : Story s R.G c R.row (cap c) (R.solve (cap c)) D)
    (delivery : Delivery s R.G c (cap c) v (R.solve (cap c)) D g F) :
    Raw.PriceOn (c.lowTrail s) (40.45*c.p) F := by
  have hs := t.stage
  have hb := t.book
  have row := t.row
  have full : v.Valid s s.fullWidth :=
    { hv with allowed := fun i u h =>
        (hv.allowed i u h).mono (row.width.2.trans (by xpay s.weight_pos [])) }
  let z : Press s c b R.G (cap c) (Stamp c) := {
    r := R.row
    v := v
    k := k
    T := R.solve (cap c)
    D := D
    g0 := g
    F0 := F
    hs := hs
    hb := hb
    hk := hk
    laws := t.laws
    bark := hb.bark hs
    one := by rw [t.cap_depth]; exact_mod_cast show (1:ℝ) ≤ c.z.depth by xpay []
    cap := t.limit
    store := t.limit.trans
      (by exact_mod_cast show (s.shelves : ℝ) < s.storeCap by xpay [])
    chart := chart hs proper
    currency := t.currency
    calm := t.pilot
    earns := earns
    valid := full
    motion := FaintTheory.motion hs full le_rfl
    story := story
    delivery := delivery
    gear := gear
    ww := lifts_ww hs hb t.toVault
    report := t.report
    slow := fun a i h => (row.strike a i h).2
    strike := row.lifts_strike
    wage := fun _ hd ne m i e X _ => t.wage hd ne m i e X
    high := fun _ hd _ _ _ hac e X _ => t.high hd hac e X
    top := fun _ hd => t.top hd
  }
  refine (z.lens z.notes z.turns z.window).trail.mono ?_
  simp only [Chamber.p, Year.p, Fin.val_zero, pow_zero, mul_one]
  xpay c.z.pos []

end Recovery

public theorem makeRecoveryTheory [PodTheory] [ChargeTheory] : RecoveryTheory where
  sleep := by
    intro _ s c b R z j h report k hk gear σ _ t dry wears delivery
    have u := h.warm.warrant
    have terms : Recovery.Salary.Terms c (R.stove c) s.lastBand := {
      toVault := u.toVault
      valid := h.valid
      currency := h.grant.currency
      cap_depth := h.grant.blank.cap
      laws := h.book.laws h.stage
      report := report
      dry := u.dry
      warm := fun _ => u.tree_paid
    }
    exact ⟨_, _, t, dry, rfl, Recovery.recovered terms hk h.grant.proper h.speed
      (ChargeTheory.earns h.grant t dry wears) gear (u.story h.pin) delivery⟩

end

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.ADS.Ext.J.makeRecoveryTheory

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.J
