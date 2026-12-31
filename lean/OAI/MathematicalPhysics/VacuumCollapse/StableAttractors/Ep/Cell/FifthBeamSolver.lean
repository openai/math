module
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamOperators
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewSat
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FifthCarrierRules
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewBasic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewAlgebra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewRegular
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Price
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcDirections
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.BeamOK
import all OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamCore
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamDriver
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell.FifthBeamTraceAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.FifthBeamSupport
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcXLemmas
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthFarPeriodic
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.ER.FifthCarrierRemAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Pel.Bounds
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthPelInstallAPI
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.View.FourthViewExtra
import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.FifthBeamSafeOps
public import OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.CalcFastAdditive

/-!
# The cell solver

Amplitude and driver equations lean on each other. Iterate them
together, with a slight stagger in exponents. A saturated selector
gives internal output *functions of the inputs*.

Main steps:
* Combine the raw amplitude and low driver estimates of Operators;
  one contraction gives convergence and uniqueness by varying
  the choice of comparison region, including at the edges.
* Iterate and find a limit in powers *as an internal field*,
  by saturation. Obtain the fixed point equations, then quadratic
  estimates and support.
* Read off the fields and their balance laws. For reality,
  epoch-shift locality and spatial localization, use uniqueness
  on these physical laws. Rather than attempting exact choices
  that commute with shifts or conjugation, we move the fields
  themselves into a common cell where uniqueness applies.

Compare Beam.2–3. Private implementation for CellAPI,
More and later applications to pasting.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell

set_option autoImplicit false
open scoped Accelerate FastAdditive
noncomputable section
@[expose] public section

open scoped Price Sat.Tactic

open Fifth Fourth ER Filter
open Far (Charge)
open scoped Matrix.Norms.Elementwise

-- Keep the setup hypotheses [BeamOK] available uniformly.

set_option linter.unusedSectionVars false

variable [Epoch] [BeamOK] {c : ℋ Cell} {d d' : View K (X 4)} {e b t cost : ℝ}
  {f : ℋ LF} {u v : ℋ Feed} {s r S T : ℋ Stage}

/-! ## Joint contraction -/

/-- Joint growth exponent: based on high displacement; low source
two exponents up, driver slightly more. -/
structure Grade (d : View K (X 4)) (e b : ℝ) (s : ℋ Stage) : Prop where
  act : Gran d e b s.act
  cmp : Gran d e b s.cmp
  driver : d.Band 0 e (b+2.1) s.R

/-- Negligible in all stage coordinates. -/
structure StageNull (d : View K (X 4)) (s : ℋ Stage) : Prop where
  act : d.EnvNull carrier s.act
  cmp : d.EnvNull carrier s.cmp
  driver : d.Null s.R

namespace Grade

theorem zero : Grade d e b 0 := ⟨.zero, .zero, .zero⟩

theorem sub (h : Grade d e b s) (k : Grade d e b r) : Grade d e b (s-r) :=
  ⟨h.act.sub k.act, h.cmp.sub k.cmp, h.driver.sub k.driver⟩

theorem grow (h : Grade d e b s) (hb : b ≤ t) : Grade d e t s :=
  ⟨h.act.grow hb, h.cmp.grow hb, h.driver.grow (by price only [hb])⟩

theorem restrict (h : Grade d e b s) (hs : d'.Sub d) : Grade d' e b s :=
  ⟨h.act.restrict hs, h.cmp.restrict hs, h.driver.restrict hs⟩

theorem congr (h : Grade d e b s) (he : Ev (s = r)) : Grade d e b r :=
  ⟨h.act.congr (he.mono (congrArg Stage.act)),
   h.cmp.congr (he.mono (congrArg Stage.cmp)),
   h.driver.congr (he.mono (congrArg Stage.R))⟩

theorem drive (h : Grade d e b s) : Drive d e (b+2.1) s.delta s.R :=
  ⟨(h.act.low.sub h.cmp.low).grow (by price), h.driver⟩

theorem drive_sub (h : Grade d e b (s-r)) :
    Drive d e (b+2.1) (s.delta-r.delta) (s.R-r.R) :=
  ⟨h.drive.delta.congr (Ev.all (sub_sub_sub_comm ..)), h.driver⟩

theorem all_null (h : ∀ b, Grade d e b s) : StageNull d s :=
  ⟨null_of_gran (fun b => (h b).act), null_of_gran (fun b => (h b).cmp),
   (View.null_iff_band 0 e).mpr fun b => (h (b-2.1)).driver.grow (by price)⟩

end Grade

theorem Paid.grade (p : Paid d t) (h : Grade d.bare e b s) : Grade d e (b+t) s :=
  ⟨p.gran h.act, p.gran h.cmp, (p.band h.driver).grow (by price)⟩

theorem Room.region (P : Room d c e) : Region d c e where
  toPatch := P.toPatch
  reg := P.weighted.reg
  stable hx h := (P.thick hx (.congr .zero (by evt [h]; rw [h, sub_self]))).1

theorem Patch.low_input (P : Patch d c e) (hf : BeamLF e f) :
    d.bare.Band 0 e (-1.001) f :=
  hf.good.restrict P.ambient

theorem Grade.raw_act (P : Room d c e) (hf : BeamLF e f)
    (h : Grade d.bare e (-10) s) :
    RawFit d.bare e f (c.correction s.R) s.act :=
  ⟨P.low_input hf, (P.bare.correct h.driver).grow (by price), h.act⟩

theorem Grade.raw_cmp (P : Room d c e) (hf : BeamLF e f)
    (h : Grade d.bare e (-10) s) :
    RawFit d.bare e f 0 s.cmp :=
  ⟨P.low_input hf, .zero, h.cmp⟩

theorem Grade.drive_ok (h : Grade d e (-10) s) : Drive d e (-1.001) s.delta s.R :=
  h.drive.grow (by price)

/-- Picard step relation. -/
structure Step (d : View K (X 4)) (c : ℋ Cell) (e : ℝ) (f : ℋ LF)
    (s S : ℋ Stage) : Prop where
  grade : Grade d e (-10) s
  act : Mild d e S.act
  cmp : Mild d e S.cmp
  gapAct : d.EnvNull carrier (gap f (c.correction s.R) s.act S.act)
  gapCmp : d.EnvNull carrier (gap f 0 s.cmp S.cmp)
  driver : d.Null (S.R - c.updateLow f s.delta s.R)

/-- Coupled equations for the full solver (no reference to a
choice of traces). -/
structure Fixed (d : View K (X 4)) (c : ℋ Cell) (e : ℝ) (f : ℋ LF)
    (s : ℋ Stage) : Prop where
  grade : Grade d e (-10) s
  act : d.Null (physical f (c.correction s.R) s.act)
  cmp : d.Null (physical f 0 s.cmp)
  driver : d.Null (c.driverResid f s.delta s.R)

theorem Fixed.step (P : Room d c e) (hf : BeamLF e f)
    (h : Fixed d.bare c e f s) : Step d.bare c e f s s where
  grade := h.grade
  act := .here h.grade.act.env
  cmp := .here h.grade.cmp.env
  gapAct := ((h.grade.raw_act P hf).physical_null P.toPatch P.bare.reg).mp h.act
  gapCmp := ((h.grade.raw_cmp P hf).physical_null P.toPatch P.bare.reg).mp h.cmp
  driver := (h.grade.drive_ok.residual P (P.low_input hf)).mp h.driver

theorem Step.fixed (P : Room d c e) (hf : BeamLF e f)
    (h : Step d.bare c e f s S) (hs : StageNull d.bare (s-S)) :
    Fixed d.bare c e f s where
  grade := h.grade
  act := ((h.grade.raw_act P hf).physical_null P.toPatch P.bare.reg).mpr
    (gap_congr P.bare.toPatch (.here h.grade.act.env) h.act hs.act h.gapAct)
  cmp := ((h.grade.raw_cmp P hf).physical_null P.toPatch P.bare.reg).mpr
    (gap_congr P.bare.toPatch (.here h.grade.cmp.env) h.cmp hs.cmp h.gapCmp)
  driver := (h.grade.drive_ok.residual P (P.low_input hf)).mpr
    ((hs.driver.add h.driver).congr (Ev.all (sub_add_sub_cancel ..)))

theorem Fixed.zero : Fixed d c e f 0 where
  grade := .zero
  act := physical_zero f _
  cmp := physical_zero f _
  driver := by
    refine .congr .zero ?_
    evt []
    change (0 : CTenF) = c.driverResid f (0-0) 0
    simp [driverResid, correction, leftover, filtered]

theorem Fixed.restrict (h : Fixed d c e f s) (hs : d'.Sub d) : Fixed d' c e f s :=
  ⟨h.grade.restrict hs, h.act.restrict hs, h.cmp.restrict hs, h.driver.restrict hs⟩

/-- Full step contraction on thick subregions. -/
theorem Step.contract (P : Room d c e) (hf : BeamLF e f)
    (h : Step d.bare c e f s S) (k : Step d.bare c e f r T)
    (wa : Within d c (S.act-T.act)) (wc : Within d c (S.cmp-T.cmp))
    (ha : Initial d c (allowance c b) (S.act-T.act))
    (hc : Initial d c (allowance c b) (S.cmp-T.cmp))
    (hd : Grade (withGain d c) e b (s-r)) :
    Grade (withGain d c) e (b-z) (S-T) where
  act :=
    contract_raw P.region (h.grade.raw_act P hf) (k.grade.raw_act P hf)
      h.act k.act wa ha (P.paid.vanish_env h.gapAct).env (P.paid.vanish_env k.gapAct).env
      hd.act ((P.weighted.correct hd.driver).congr (Ev.all (correct_sub ..)))
  cmp :=
    contract_raw P.region (h.grade.raw_cmp P hf) (k.grade.raw_cmp P hf)
      h.cmp k.cmp wc hc (P.paid.vanish_env h.gapCmp).env (P.paid.vanish_env k.gapCmp).env
      hd.cmp null_refl.band
  driver := by
    have hg := h.grade.drive_ok.update_sub P.weighted (P.low_input hf)
      k.grade.drive_ok hd.drive_sub
    refine ((P.paid.vanish (h.driver.sub k.driver)).band.add (hg.grow (by price))).congr ?_
    evt []
    funext x
    simp only [Pi.sub_apply]
    rw [sub_sub_sub_comm, sub_add_cancel]
    rfl

theorem Fixed.unique (P : Room d c e) (hf : BeamLF e f)
    (h : Fixed d.bare c e f s) (k : Fixed d.bare c e f r)
    (wa : Within d c (s.act-r.act)) (wc : Within d c (s.cmp-r.cmp))
    (ha : ∀ b, Initial d c b (s.act-r.act))
    (hc : ∀ b, Initial d c b (s.cmp-r.cmp)) :
    StageNull d.bare (s-r) :=
  Grade.all_null fun t =>
    (bootstrap (fun b => Grade (withGain d c) e b (s-r)) Grade.grow
      (P.paid.grade (h.grade.sub k.grade))
      (fun _ => (h.step P hf).contract P hf (k.step P hf) wa wc (ha _) (hc _))
      (t := t)).restrict P.under

/-! ## Actual iteration -/

/-- Input licenses. -/
structure Tickets (c : ℋ Cell) (e cost : ℝ) (f : ℋ LF) (u v : ℋ Feed) : Prop where
  floor : 20 ≤ cost
  lf : BeamLF e f
  act : Fed c.inputs e (cost + duration c) u
  cmp : Fed c.inputs e (cost + duration c) v

namespace Tickets

/-- Base iteration bound, in the weighted norm. -/
def floorhead (cost : ℝ) : ℝ := 0.1 - cost

variable (h : Tickets c e cost f u v)
include h

theorem room : Room (view c) c e := .full _ h.lf.cap

theorem head_le : floorhead cost ≤ -10 := by
  dsimp [floorhead]; price only [h.floor]

theorem grade (hs : Grade (viewGain c) e (floorhead cost) s) :
    Grade (view c) e (-10) s :=
  (hs.restrict (view_sub_gain c)).grow h.head_le

theorem pic_ok (hs : Grade (view c) e (-10) s) :
    Step (view c) c e f s (c.pic f u v s) ∧
    Takes c (c.pic f u v s).act u ∧ Takes c (c.pic f u v s).cmp v := by
  obtain ⟨ha, hu, hga⟩ :=
    (hs.raw_act h.room h.lf).update_ok h.lf.cap h.act
  obtain ⟨hc, hv, hgc⟩ :=
    (hs.raw_cmp h.room h.lf).update_ok h.lf.cap h.cmp
  exact ⟨⟨hs, ha, hc, hga, hgc, null_refl⟩, hu, hv⟩

theorem pic_grade (hs : Grade (viewGain c) e (floorhead cost) s) :
    Grade (viewGain c) e (floorhead cost) (c.pic f u v s) := by
  obtain ⟨hk, ha, hc⟩ := h.pic_ok (h.grade hs)
  have aux {z : ℋ Entry} {w : ℋ Feed}
      (hz : Takes c z w) (hw : Fed c.inputs e (cost + duration c) w) :
      Initial (view c) c (allowance c (floorhead cost)) (z-0) := by
    simp only [sub_zero]
    exact Initial.grow (hz.initial_fed hw) (by dsimp only [floorhead, allowance]; price)
  have hh := hk.contract h.room h.lf (Fixed.zero.step h.room h.lf) .full .full
    (aux ha h.act) (aux hc h.cmp) (hs.sub .zero)
  exact (hh.grow (by price only [pos_z])).congr (Ev.all (sub_zero _))

theorem pic_sub (hs : Grade (view c) e (-10) s) (hr : Grade (view c) e (-10) r)
    (hd : Grade (viewGain c) e b (s-r)) :
    Grade (viewGain c) e (b-z) (c.pic f u v s - c.pic f u v r) := by
  obtain ⟨hk, ha, hc⟩ := h.pic_ok hs
  obtain ⟨hl, hb, hd'⟩ := h.pic_ok hr
  exact hk.contract h.room h.lf hl .full .full
    (ha.initial_eq hb .refl) (hc.initial_eq hd' .refl) hd

theorem uniform (n : ℕ) :
    Grade (viewGain c) e (floorhead cost) (c.iter f u v n) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    simp only [iter_succ]
    exact h.pic_grade ih

theorem cauchy {n m : ℕ} (hn : n ≤ m) :
    Grade (viewGain c) e (floorhead cost - n*z)
      (c.iter f u v m - c.iter f u v n) := by
  induction n generalizing m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, sub_zero]
    exact (h.uniform m).sub (h.uniform 0)
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      simp only [iter_succ, Nat.cast_succ, add_mul, one_mul, ← sub_sub]
      exact h.pic_sub (h.grade (h.uniform m)) (h.grade (h.uniform n)) (ih (by omega))

/-- Fixed equations and input matching follow by a last step. -/
theorem fixed_of_series
    (hs : ∀ n : ℕ, Grade (viewGain c) e (floorhead cost - n*z) (s - c.iter f u v n)) :
    Grade (viewGain c) e (floorhead cost) s ∧
    Fixed (view c) c e f s ∧ Takes c s.act u ∧ Takes c s.cmp v := by
  have hg := hs 0
  rw [Nat.cast_zero, zero_mul, sub_zero] at hg
  have hg' := hg.congr (Ev.all (sub_zero s))
  have he := h.grade hg'
  have hnul : StageNull (view c) (s - c.pic f u v s) := by
    refine Grade.all_null (e := e) fun t => ?_
    obtain ⟨n, hn⟩ := (late (floorhead cost) t).exists
    have hb := h.pic_sub he (h.grade (h.uniform n)) (hs n)
    have hk := hs (n+1)
    simp only [iter_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← sub_sub] at hk
    exact (((hk.sub hb).congr (Ev.all (sub_sub_sub_cancel_right ..))).restrict
      (view_sub_gain _)).grow (by price only [pos_z, hn])
  obtain ⟨hk, ha, hc⟩ := h.pic_ok he
  exact ⟨hg', hk.fixed h.room h.lf hnul, ha.congr hnul.act, hc.congr hnul.cmp⟩

end Tickets

/-! ## Quadratic conclusion -/

/-- On fixed solutions, the low source and driver enjoy roughly
double exponent with squared exponential weight. -/
theorem Fixed.quadratic (hf : BeamLF e f) (hs : Fixed (view c) c e f s)
    (hu : Grade (viewGain c) e b s) :
    (viewGainSq c).Band 0 e (2*b + 3) s.act.low ∧
    (viewGainSq c).Band 0 e (2*b + 3) s.cmp.low ∧
    (viewGainSq c).Band 0 e (2*b + 3) s.R := by
  have P := Room.full c hf.cap
  have k := hs.step P hf
  have ha := (hs.grade.raw_act P hf).quadratic hf.cap k.gapAct hu.act
  have hc := (hs.grade.raw_cmp P hf).quadratic hf.cap k.gapCmp hu.cmp
  have ht : 2*b+2+z ≤ 2*b+3 := by price only [tinyZ.2]
  refine ⟨ha.grow ht, hc.grow ht, bootstrap
    (fun t => (viewGainSq c).Band 0 e t s.R) View.Band.grow
      ((paidSq c).band hs.grade.driver) ?_⟩
  intro t hr hd
  have hb := hs.grade.drive_ok.update_band (Room.sq c hf.cap)
    (P.low_input hf) ⟨(ha.sub hc).grow (by price only [hr, tinyZ.2]), hd⟩
  exact (((paidSq c).vanish k.driver).band.add hb).congr
    (Ev.all (sub_add_cancel ..))

/-! ## Saturation

The selector in Pic tests only one coordinate sequence and its cell.
It needs no access to the particular field or charge being produced.
The domain condition is open for this logic because of strict
standard aperture margins. The default test uses the largest cap and
a tiny required convergence rate; comparing limits then retains any
finer bounds too.
-/

private theorem view_miss (c : ℋ Cell) (x : ℋ (X 4)) :
    (¬(viewGain c).has x) ↔
      ∀ p : ℋ Port, Ev (c.Has p) →
        ∀ q : {q : ℚ // (q : ℝ) < 1}, ¬Ev (c.Aperture p q x) := by
  constructor
  · exact fun h p hp q hq => h ⟨p, hp, q, q.property, hq⟩
  · rintro h ⟨p, hp, r, hr, hx⟩
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn hr
    apply h p hp ⟨q, q2⟩
    evt [hx]
    exact hx.mono q1.le

private theorem sat_gain {X' : ℋ Type} (c : ℋ (X' → Cell)) (h : ℋ (X' → CTenF)) :
    Sat (fun z => (viewGain (c z)).Band 0 e b (h z)) := by
  simp only [View.Band, View.Low, imp_iff_not_or, view_miss]
  sati

private theorem picks :
    ∀ p : ℋ (Cell × (ℕ → CTenF)), (∃ g : ℋ CTenF, Series p.1 0.051 0 p.2 g) →
      Series p.1 0.051 0 p.2 (pick p) := by
  refine Classical.epsilon_spec (Sat.selector
    (R := fun (p : ℋ (Cell × (ℕ → CTenF))) (g : ℋ CTenF) => Series p.1 0.051 0 p.2 g) ?_)
  exact Sat.all fun n : ℕ =>
    sat_gain (e := 0.051) (b := 0 - n*z)
      (fun z : (Cell × (ℕ → CTenF)) × CTenF => z.1.1) (fun z => z.2 - z.1.2 n)

/-- Under a Cauchy condition, the coordinate selector in Pic
does usefully converge: the selected value has the same estimates
as any limit chosen by saturation. Indeed both serve for the
coarse convergence test, so they agree modulo negligible. -/
theorem pick_series (c : ℋ Cell) (w : ℋ (ℕ → CTenF))
    (he : e ≤ 0.051) (hb : b ≤ 0)
    (h : ∀ n m : ℕ, n ≤ m → (viewGain c).Band 0 e (b-n*z) (w m - w n)) :
    Series c e b w (pick (c, w)) := by
  have hex : ∃ g : ℋ CTenF, Series c e b w g :=
    Sat.compact_nat (P := fun n (g : ℋ CTenF) =>
        (viewGain c).Band 0 e (b-n*z) (g - w n))
      (fun n => sat_gain (fun _ => c) (fun g => g - w n))
      (fun m => ⟨w m, fun n hn => h n m hn⟩)
  obtain ⟨g, hg⟩ := hex
  have hl : Series c 0.051 0 w g :=
    fun n => ((hg n).widen he).grow (by price only [hb])
  have hp := picks (c, w) ⟨g, hl⟩
  have hn : (viewGain c).Null (pick (c, w) - g) := by
    refine (View.null_iff_band 0 0.051).mpr fun t => ?_
    obtain ⟨n, hn⟩ := (late 0 t).exists
    exact (((hp n).sub (hl n)).grow hn).congr (Ev.all (sub_sub_sub_cancel_right ..))
  exact fun n => (hn.band.add (hg n)).congr (Ev.all (sub_add_sub_cancel ..))

/-- In the amplitude entries one picks the limit coordinatewise.
It also preserves the support condition: to see arbitrary decay
off support, compare with a sufficiently late term. -/
theorem pick_gran (w : ℋ (ℕ → Entry)) (he : e ≤ 0.051) (hb : b ≤ -10)
    (h : ∀ n m : ℕ, n ≤ m → Gran (viewGain c) e (b-n*z) (w m - w n)) (n : ℕ) :
    Gran (viewGain c) e (b-n*z) (((fun q => pick (c, fun i => w i q)) : Entry) - w n) := by
  intro q hq
  have hp := pick_series c (fun i => w i q) he
    (show b + lag q ≤ 0 by price only [hb, (lag_range q).2])
    fun i j hij => (h i j hij q hq).band.grow (by price)
  refine ⟨(hp n).grow (by price), (View.null_iff_band 0 e).mpr fun t => ?_⟩
  obtain ⟨k, hk, hl⟩ := ((eventually_ge_atTop n).and (late (b + lag q) t)).exists
  exact ((((hp k).grow hl).restrict View.restrict_sub).add (h n k hk q hq).off.band).congr
    (Ev.all (sub_add_sub_cancel ..))

namespace Tickets

variable (h : Tickets c e cost f u v)
include h

/-- Grade convergence of the iteration to the stage produced
by Pic's internal computation. -/
theorem converges (n : ℕ) :
    Grade (viewGain c) e (floorhead cost - n*z)
      (c.last f u v - c.iter f u v n) where
  act := pick_gran (fun i => (c.iter f u v i).act) h.lf.cap.2 h.head_le
    (fun _ _ hij => (h.cauchy hij).act) n
  cmp := pick_gran (fun i => (c.iter f u v i).cmp) h.lf.cap.2 h.head_le
    (fun _ _ hij => (h.cauchy hij).cmp) n
  driver :=
    (pick_series c (fun i => (c.iter f u v i).R) h.lf.cap.2
      (b := floorhead cost + 2.1) (by price only [h.head_le])
      (fun _ _ hij => (h.cauchy hij).driver.grow (by price)) n).grow (by price)

theorem value : Grade (viewGain c) e (floorhead cost) (c.last f u v) ∧
    Fixed (view c) c e f (c.last f u v) ∧
    Takes c (c.last f u v).act u ∧ Takes c (c.last f u v).cmp v :=
  h.fixed_of_series h.converges

end Tickets

/-! ## No illumination

For the support condition it suffices to turn off all harmonic
charges. There we compare to a zero solution; comparison is possible
because no input is available. This subregion is thick since
harmonic allowance tests a wake and label condition at cost a.
-/

variable {p : ℋ Port} {n : ℋ ℤ} {x : ℋ (X 4)}

def unlit (c : ℋ Cell) :=
  (view c).restrict fun x => ∀ (p : ℋ Port) (n : ℋ ℤ), ¬ On (.harm p n) x

theorem room_unlit (c : ℋ Cell) (he : BeamCap e) : Room (unlit c) c e where
  sub _ hx := ⟨hx.1, .refl⟩
  cap := he
  thick hx hd := by
    have hd' := hd.mono (neg_le_neg a_reach)
    have hy := view_ball hx.1 hd'
    exact ⟨⟨hy, fun _ _ ho => hx.2 _ _ (allowed_ball ho (by simpa using hd'.neg))⟩, .refl⟩

theorem Within.unlit {w : ℋ Entry} : Within (Cell.unlit c) c w where
  back _ hx ho := (hx.2 _ _ ho).elim

theorem Launch.on {Y : ℋ (X 3)} (h : Launch c p n Y) (hl : Loaded c p) :
    On (.harm p n) (c.spot p c.lo (c.home p Y)) :=
  h.start.on_iff.mpr ⟨h.tone, h.width, loaded_woke h.port hl h.start.window⟩

theorem Initial.unlit {w : ℋ Entry} : Initial (Cell.unlit c) c b w :=
  fun h hl hx => (hx.2 _ _ (h.on hl)).elim

theorem unlit_sub (c : ℋ Cell) :
    ((view c).restrict fun x => ¬beamActive x).Sub (unlit c) :=
  fun _ hx => ⟨⟨hx.1, fun _ _ ho => hx.2 ⟨_, Ev.all (by simp), ho⟩⟩, .refl⟩

/-! ## Reading pages -/

theorem Grade.page (P : Room d c e) (h : Grade d e b s) (i : FieldTag) :
    d.Env carrier e (b+3) (c.page s i) := by
  cases i
  · exact h.act.env.mono (by price)
  · exact h.cmp.env.mono (by price)
  · exact .pure carOK ((P.correct h.driver).grow (by price))
  · exact .pure carOK (h.driver.grow (by price))
  · exact .pure carOK ((P.left h.driver).grow (by price only [tinyZ.2]))

theorem StageNull.grade (h : StageNull d s) : Grade d e b s :=
  ⟨.of_env h.act.env, .of_env h.cmp.env, h.driver.band⟩

theorem Fixed.support (hf : BeamLF e f) (h : Fixed (view c) c e f s)
    (i : FieldTag) :
    ((view c).restrict fun x => ¬beamActive x).EnvNull carrier (c.page s i) := by
  have P := room_unlit c hf.cap
  have hg : StageNull (unlit c) s := by
    simpa only [sub_zero] using!
      (h.restrict P.sub).unique P hf .zero .unlit .unlit
        (fun _ => Initial.unlit) (fun _ => Initial.unlit)
  refine .restrict (null_of_gran (fun t => .of_env
    ((hg.grade.page (b := t-3) P i).mono (by price)))) (unlit_sub _)

namespace Tickets

theorem page_bounds (h : Tickets c e cost f u v) :
    PageBounds c e cost (c.solve f u v) := by
  obtain ⟨hg, hf, _⟩ := h.value
  refine ⟨fun i => ?_, fun i hi => .congr .zero (Ev.all (page_high _ _ hi).symm)⟩
  have hw := (hg.page h.room.weighted i).mono
    (show _ ≤ 5 - cost by dsimp only [floorhead]; price)
  refine ⟨hw.restrict h.room.under, hw, ?_, hf.support h.lf i⟩
  obtain ⟨ha, hc, hr⟩ := hf.quadratic h.lf hg
  have P := Room.sq c h.lf.cap
  have ht : 2*floorhead cost + 3 ≤ 10-2*cost := by dsimp only [floorhead]; price
  unfold solve
  cases i
  · exact ha.grow ht
  · exact hc.grow ht
  · simp only [page_bound]; exact (P.correct hr).grow ht
  · simp only [page_driver]; exact hr.grow ht
  · simp only [page_rem]; exact (P.left hr).grow (by dsimp only [floorhead]; price only [tinyZ.2])

variable (h : Tickets c e cost f u v)
include h

theorem takes : Takes c (c.solve f u v .act) u ∧ Takes c (c.solve f u v .cmp) v :=
  h.value.2.2

theorem start_act (hc : Ev c.Ok) :
    FedEq c.inputs (c.take (c.solve f u v .act)) u :=
  Takes.take h.takes.1 hc (h.page_bounds.at_field _).env h.act

theorem start_cmp (hc : Ev c.Ok) :
    FedEq c.inputs (c.take (c.solve f u v .cmp)) v :=
  Takes.take h.takes.2 hc (h.page_bounds.at_field _).env h.cmp

theorem finish (hc : Ev c.Ok) (i : FieldTag) :
    Fed c.slots e (cost-5) (c.give (c.solve f u v i)) :=
  (give_safe hc h.lf.cap
    ((h.value.1.page h.room.weighted i).restrict h.room.under)).mono le_rfl
      (by dsimp only [floorhead]; price)

end Tickets

/-! ## Intrinsic equations

Applications move the solution: restricting it, comparing its
physical equations with other equations, sometimes in a different
cell or epoch. Package these equations intrinsically: the field
envelopes, three balance laws, and (separately) the link to the
localized elliptic operators on a given cell.

Then recover the fixed point equations. This
allows us to use uniqueness, instead of handling symmetries
operator by operator in the iteration.
-/

variable {w w' : ℋ Page} {f' : ℋ LF}
  {D D' A A' Q Q' : ℋ CTenF} {z₁ z₂ : ℋ Entry}

/-- Balance law (two accelerations, one source). -/
structure Balance (d : View K (X 4)) (f : ℋ LF) (D A Q : ℋ CTenF) : Prop where
  lo : CanF d 1 f D
  hi : CanF d 1 f A
  law : d.Null (beamF f A - beamF f D + Q)

/-- Envelope solution over the local low input and a displacement. -/
structure Radiation (d : View K (X 4)) (e : ℝ) (f : ℋ LF) (D : ℋ CTenF)
    (z : ℋ Entry) : Prop where
  fit : RawFit d e f D z
  law : d.Null (physical f D z)

def stage (w : Page) : Stage :=
  (w .act, w .cmp, (w .driver).low)

/-- Intrinsic record of the solution fields: envelopes and
balance laws. Independent of cell and elliptic operations. -/
structure Record (d : View K (X 4)) (e : ℝ) (f : ℋ LF) (w : ℋ Page) : Prop where
  env (i) : d.Env carrier e (-15) (w i)
  high (i) : i.lowOnly → d.EnvNull carrier (w i).high
  act : Balance d f (w .bound).low ((w .bound).low + (w .act).wave) (w .act).low
  cmp : Balance d f 0 (0 + (w .cmp).wave) (w .cmp).low
  driver : Balance d f 0 (w .bound).low ((w .rem).low - (stage w).delta)

/-- Operator compatibility for given cell. -/
structure Link (d : View K (X 4)) (c : ℋ Cell) (w : ℋ Page) : Prop where
  bound : d.Null ((w .bound).low - c.correction (w .driver).low)
  rem : d.Null ((w .rem).low - c.leftover (w .driver).low)

theorem Balance.restrict (h : Balance d f D A Q) (hs : d'.bare.Sub d) :
    Balance d'.bare f D A Q :=
  ⟨h.lo.restrict hs, h.hi.restrict hs, h.law.restrict hs⟩

theorem Balance.congr (h : Balance d f D A Q) (hf : d.Null (f-f'))
    (hd : d.Null (D-D')) (ha : d.Null (A-A')) (hq : d.Null (Q-Q')) :
    Balance d f' D' A' Q' := by
  obtain ⟨lo, hl⟩ := h.lo.transfer hf hd
  obtain ⟨hi, hh⟩ := h.hi.transfer hf ha
  refine ⟨lo, hi, (h.law.sub ((hh.sub hl).add hq)).congr ?_⟩
  evt []
  funext x
  simp only [Pi.add_apply, Pi.sub_apply]
  abel

namespace Record

variable (h : Record d e f w)
include h

theorem restrict (hs : d'.bare.Sub d) : Record d'.bare e f w :=
  ⟨fun i => (h.env i).restrict hs, fun i hi => (h.high i hi).restrict hs,
   h.act.restrict hs, h.cmp.restrict hs, h.driver.restrict hs⟩

theorem switchLF (hf : d.Null (f-f')) : Record d e f' w :=
  ⟨h.env, h.high,
   h.act.congr hf null_refl null_refl null_refl,
   h.cmp.congr hf null_refl null_refl null_refl,
   h.driver.congr hf null_refl null_refl null_refl⟩

theorem grade : Grade d e (-10) (stage w) :=
  ⟨.of_env ((h.env _).mono (by price)),
   .of_env ((h.env _).mono (by price)),
   (h.env _).low.grow (by price)⟩

theorem identity : Balance d f 0 ((w .bound).low + (w .act).wave)
    ((w .cmp).low + (w .rem).low) := by
  refine ⟨h.cmp.lo, h.act.hi, (h.act.law.add h.driver.law).congr ?_⟩
  evt []
  funext x
  simp only [stage, Stage.delta, Pi.add_apply, Pi.sub_apply]
  abel

theorem fixed (hl : Link d c w) : Fixed d c e f (stage w) where
  grade := h.grade
  act := (h.act.congr null_refl hl.bound
    (hl.bound.congr (Ev.all (add_sub_add_right_eq_sub ..).symm)) null_refl).law
  cmp := h.cmp.law
  driver := (h.driver.congr null_refl null_refl hl.bound
    (hl.rem.congr (Ev.all (sub_sub_sub_cancel_right ..).symm))).law

end Record

theorem Link.restrict (hl : Link d c w) (hs : d'.Sub d) : Link d' c w :=
  ⟨hl.bound.restrict hs, hl.rem.restrict hs⟩

theorem null_base (hd : d.Null (z₁.low - z₂.low))
    (h₁ : d.EnvNull carrier z₁.high) (h₂ : d.EnvNull carrier z₂.high) :
    d.EnvNull carrier (z₁ - z₂) := by
  intro q hq
  by_cases h : Ev (q = .lf)
  · exact hd.congr (by evt [h]; rw [h]; rfl)
  · exact ((h₁.sub h₂) _ hq).congr (by evt [Ev.not_iff.mpr h] with hh; simp [Entry.high, hh])

theorem Room.correct_null (P : Room d c e) (h : d.Null (A-A')) :
    d.Null (c.correction A - c.correction A') :=
  (View.null_iff_band 0 e).mpr fun _ =>
    (P.correct h.band).congr (Ev.all (correct_sub ..))

theorem Room.left_null (P : Room d c e) (h : d.Null (A-A')) :
    d.Null (c.leftover A - c.leftover A') :=
  (View.null_iff_band 0 e).mpr fun t =>
    ((P.left (b := t-z) h.band).grow (by price)).congr (Ev.all (leftover_sub ..))

/-- Full uniqueness: if both records use the same elliptic
operators locally, and their harmonic displacement fields
have the same traces, they agree channel by channel. -/
theorem Record.unique (P : Room d c e) (hf : BeamLF e f)
    (h : Record d.bare e f w) (k : Record d.bare e f w')
    (hl : Link d.bare c w) (kl : Link d.bare c w')
    (wa : Within d c (w .act - w' .act)) (wc : Within d c (w .cmp - w' .cmp))
    (ha : ∀ b, Initial d c b (w .act - w' .act))
    (hc : ∀ b, Initial d c b (w .cmp - w' .cmp))
    (i : FieldTag) : d.bare.EnvNull carrier (w i - w' i) := by
  have hh := (h.fixed hl).unique P hf (k.fixed kl) wa wc ha hc
  have hd : d.bare.Null ((w .driver).low - (w' .driver).low) := hh.driver
  cases i
  · exact hh.act
  · exact hh.cmp
  · exact null_base ((hl.bound.trans (P.bare.correct_null hd)).trans kl.bound.symm)
      (h.high _ trivial) (k.high _ trivial)
  · exact null_base hd (h.high _ trivial) (k.high _ trivial)
  · exact null_base ((hl.rem.trans (P.bare.left_null hd)).trans kl.rem.symm)
      (h.high _ trivial) (k.high _ trivial)

theorem Patch.fit (P : Patch d c e) (hf : BeamLF e f)
    (hd : d.bare.Band 0 e (-15) D)
    (hz : d.bare.Env carrier e (-15) z₁) : RawFit d.bare e f D z₁ :=
  ⟨P.low_input hf, hd.grow (by price), .of_env (hz.mono (by price))⟩

theorem Record.raw_act (P : Patch d c e) (hf : BeamLF e f)
    (h : Record d.bare e f w) :
    Radiation d.bare e f (w .bound).low (w .act) :=
  ⟨P.fit hf (h.env _).low (h.env _), h.act.law⟩

theorem Record.raw_cmp (P : Patch d c e) (hf : BeamLF e f)
    (h : Record d.bare e f w) : Radiation d.bare e f 0 (w .cmp) :=
  ⟨P.fit hf .zero (h.env _), h.cmp.law⟩

theorem Radiation.unique (P : Region d c e)
    (h : Radiation d.bare e f D z₁) (k : Radiation d.bare e f D' z₂)
    (hw : Within d c (z₁-z₂))
    (hd : d.bare.Null (D-D')) (hi : ∀ b, Initial d c b (z₁-z₂)) :
    d.bare.EnvNull carrier (z₁-z₂) :=
  unique_raw P h.fit k.fit hw hi h.law k.law hd

/-! ## Applications to the cell solver -/

theorem solve_link : Link d c (c.solve f u v) where
  bound := by simp only [solve_bound]; exact null_refl
  rem := by simp only [solve_rem]; exact null_refl

theorem tickets (hf : BeamLF e f) (hu : disk c e u) (hv : disk c e v) :
    Tickets c e 20 f u v := ⟨le_rfl, hf, hu, hv⟩

theorem stage_page [Cur] (c : Cell) (s : Stage) : stage (c.page s) = s := by
  rw [stage, page_driver]; rfl

theorem Tickets.record (h : Tickets c e cost f u v) :
    Record (view c) e f (c.solve f u v) := by
  have P := h.room.toPatch
  have hs := h.value.2.1
  have ha := hs.grade.raw_act h.room h.lf
  have hc := hs.grade.raw_cmp h.room h.lf
  refine ⟨fun i => (h.page_bounds.at_field i).env.mono (by price only [h.floor]),
    h.page_bounds.low, ?_, ⟨hc.can_lo P, hc.can_hi P, hs.cmp⟩, ?_⟩
  · simp only [solve, page_bound]
    exact ⟨ha.can_lo P, ha.can_hi P, hs.act⟩
  · simp only [solve, page_bound, page_rem, stage_page]
    exact ⟨hc.can_lo P, ha.can_lo P, hs.driver⟩

theorem Record.eqns (h : Record (view c) e f w) : Eqns c f w where
  act := h.act.law
  cmp := h.cmp.law
  identity := h.identity.law.congr (Ev.all (add_assoc ..).symm)

/-- Raw channel uniqueness, stated for competitors. -/
theorem raw_versus (hf : BeamLF e f) (hu : disk c e u)
    (h : (view c).Env carrier e (-15) z₁)
    (he : RawEq c f 0 z₁) (ht : Takes c z₁ u) :
    (view c).EnvNull carrier (c.raw f u - z₁) := by
  have t := tickets hf hu hu
  exact (t.record.raw_cmp t.room.toPatch hf).unique t.room.region
    ⟨t.room.fit hf .zero h, he⟩ .full null_refl (fun _ => Takes.initial_eq t.takes.2 ht .refl)

theorem raw_from_zero (hf : BeamLF e f) :
    (view c).EnvNull carrier (c.raw f 0) :=
  (raw_versus hf Fed.zero .zero (physical_zero f 0) Takes.zero).congr (Ev.all (sub_zero _))

/-- On diagonal inputs, radiate the same field twice; no correction is needed. -/
def twin (z : Entry) : Page
  | .act | .cmp => z
  | _ => 0

theorem Record.twin (h : Record d e f w) :
    Record d e f (Cell.twin (w .cmp)) where
  env i := by cases i <;> first | exact h.env .cmp | exact .zero
  high i hi := by
    have hh : d.EnvNull carrier (Entry.high 0) := View.EnvNull.zero.high
    cases i <;> first | exact hi.elim | exact hh
  act := h.cmp
  cmp := h.cmp
  driver := by
    refine ⟨h.cmp.lo, h.cmp.lo, .congr .zero ?_⟩
    evt []
    change (0 : CTenF) = beamF f 0 - beamF f 0 +
      (0 - ((w .cmp).low - (w .cmp).low))
    simp

theorem link_twin : Link d c (twin z₁) where
  bound := by
    change d.Null (0 - c.correction 0)
    simpa [correction] using! View.Null.zero
  rem := by
    change d.Null (0 - c.leftover 0)
    simpa [leftover, filtered] using! View.Null.zero

theorem raw_diagonal (hf : BeamLF e f) (hu : disk c e u) :
    (view c).EnvNull carrier (c.solve f u u .act - c.raw f u) ∧
    ∀ i : FieldTag, i.lowOnly → (view c).EnvNull carrier (c.solve f u u i) := by
  have t := tickets hf hu hu
  have h := t.record.unique t.room hf t.record.twin solve_link link_twin .full .full
    (fun _ => Takes.initial_eq t.takes.1 t.takes.2 .refl)
    (fun _ => Takes.initial_eq t.takes.2 t.takes.2 .refl)
  refine ⟨h .act, fun i hi => (h i).congr ?_⟩
  evt []
  cases i <;> first | exact hi.elim | exact sub_zero _

/-! ## Reality -/

def mirror (w : Page) : Page := fun i => (w i).flip

def flipFeed (u : Feed) : Feed := fun i => (u i).flip

theorem high_flip (z : Entry) : z.flip.high = z.high.flip := by
  funext q
  have hq : q.flip = .lf ↔ q = .lf :=
    ⟨fun h => by rw [← q.flip_flip, h]; rfl, fun h => by rw [h]; rfl⟩
  simp only [Entry.high, Entry.flip, hq]
  split <;> simp

theorem wave_flip (z : ℋ Entry) : Ev (z.flip.wave = star z.wave) := by
  simp only [Entry.wave, high_flip]
  exact (view_carrier default).realize_rev _

theorem pd_star (i : Fin 4) (A : CTenF) : pd i (star A) = star (pd i A) := by
  funext x
  exact DFunLike.congr_fun ((starL' ℝ).comp_fderiv (f := A) (x := x)) _

theorem jet_star (A : CTenF) (x : X 4) : jetC (star A) x = star (jetC A x) := by
  funext i
  cases i <;> simp [jetC, Inp.mk, grad4, hes4, pd_star]

theorem beam_star [Cur] (f : LF) (A : CTenF) : beamF f (star A) = star (beamF f A) := by
  funext x
  have hin : beamInput f (star A) x = star (beamInput f A x) := by
    funext i
    simp [beamInput, jet_star]
  rw [beamF, hin, Inp.acc_star]
  rfl

theorem Balance.congr_ev (h : Balance d f D A Q) (hd : Ev (D=D'))
    (ha : Ev (A=A')) (hq : Ev (Q=Q')) :
    Balance d f D' A' Q' :=
  h.congr null_refl (.congr .zero (hd.mono fun h => (sub_eq_zero.mpr h).symm))
    (.congr .zero (ha.mono fun h => (sub_eq_zero.mpr h).symm))
    (.congr .zero (hq.mono fun h => (sub_eq_zero.mpr h).symm))

theorem Balance.starred (h : Balance d f D A Q) :
    Balance d f (star D) (star A) (star Q) where
  lo := { h.lo with inc := h.lo.inc.star }
  hi := { h.hi with inc := h.hi.inc.star }
  law := by
    simp only [beam_star, ← star_sub, ← star_add]
    exact h.law.star

theorem Record.mirror (h : Record d e f w) : Record d e f (Cell.mirror w) where
  env i := (h.env i).rev carOK
  high i hi := by
    simp only [Cell.mirror, high_flip]
    exact fun _ hq => (h.high i hi _ (flipMem hq)).star
  act := h.act.starred.congr_ev (Ev.all rfl) (by
    evt [wave_flip (w .act)] with he
    rw [star_add, ← he]
    rfl) (Ev.all rfl)
  cmp := h.cmp.starred.congr_ev (Ev.all (star_zero _)) (by
    evt [wave_flip (w .cmp)] with he
    rw [zero_add, zero_add, ← he]
    rfl) (Ev.all rfl)
  driver := h.driver.starred.congr_ev (Ev.all (star_zero _)) (Ev.all rfl) (by
    evt []
    rw [star_sub, Stage.delta, star_sub]
    rfl)

theorem Link.mirror (h : Link d c w) : Link d c (Cell.mirror w) where
  bound := by
    change d.Null (star (w .bound).low - c.correction (star (w .driver).low))
    simp only [correction, elPi, Pel.pi_star, ← star_sub]
    exact h.bound.star
  rem := by
    change d.Null (star (w .rem).low - c.leftover (star (w .driver).low))
    simp only [leftover, filtered, elPi, Pel.pi_star, ← star_sub]
    exact h.rem.star

theorem Takes.flip (h : Takes c z₁ u) : Takes c z₁.flip (flipFeed u) := by
  intro p n Y hj hl
  have hj' : Launch c p (-n) Y := ⟨hj.port, hj.tone.neg, hj.thin⟩
  intro b
  refine (h hj' hl b).mono_left ?_
  evt [grab_flip (c.inCut p)] with he
  rw [launch, launch, he]
  exact le_trans (le_of_eq (congrArg _ (star_sub _ _).symm)) (norm_star _).le

theorem disk_flipped (hu : disk c e u) : disk c e (flipFeed u) :=
  fun i hi => (hu i hi).flip

variable {u' v' : ℋ Feed}

/-- For inputs related by mirroring, the results are related too. -/
theorem tickets_mirror (t : Tickets c e cost f u v) (t' : Tickets c e cost f u' v')
    (hu : FedEq c.inputs u' (flipFeed u)) (hv : FedEq c.inputs v' (flipFeed v))
    (i : FieldTag) :
    (view c).EnvNull carrier (c.solve f u' v' i - (c.solve f u v i).flip) :=
  t'.record.unique t.room t.lf t.record.mirror solve_link solve_link.mirror
    .full .full (fun _ => Takes.initial_eq t'.takes.1 (Takes.flip t.takes.1) hu)
    (fun _ => Takes.initial_eq t'.takes.2 (Takes.flip t.takes.2) hv) i

/-! ## Reading in a shifted cell

From a solution in the shifted cell get a solution here: envelopes,
physical equations and elliptic compatibility transfer. Use exact
periodicity of the foundation fields and of carrier phases.
-/

section
variable {E : Type}

def ahead (i : ℤ) (g : X 4 → E) := fun x => g (x + stamp i)

theorem grad_ahead [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ℤ) (g : X 4 → E) (x : X 4) :
    grad4 (ahead i g) x = grad4 g (x + stamp i) :=
  funext fun j => congrFun (pd_comp_add_right j g _) x

theorem hes_ahead [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ℤ) (g : X 4 → E) (x : X 4) :
    hes4 (ahead i g) x = hes4 g (x + stamp i) :=
  funext fun j => funext fun k => congrFun (pds_comp_add_right [j, k] g _) x

theorem beam_ahead [Cur] {i : ℤ} (h : NominalPeriod i) (f : LF) (A : CTenF) :
    beamF (ahead i f) (ahead i A) = ahead i (beamF f A) := by
  have hm : metric (ahead i f) = ahead i (metric f) := by
    funext x; simp [metric, ahead, h.g]
  have ha : (frozen (ahead i f)).a = ahead i (frozen f).a := by
    funext x; simp [frozen, ahead, h.a]
  have hf : (frozen (ahead i f)).f = ahead i (frozen f).f := by
    funext x; simp [frozen, ahead, h.f]
  funext x
  have hd : (frozen (ahead i f)).data x = (frozen f).data (x + stamp i) := by
    rw [Frozen.data, ha, hf, grad_ahead]
    rfl
  rw [beamF, beamInput, hm, Frozen.input, grad_ahead, hes_ahead, hd, jetC, grad_ahead, hes_ahead]
  rfl

def future (i : ℤ) (w : Page) : Page :=
  fun r => readLater i (w r)

theorem high_later (i : ℤ) (z : Entry) :
    (readLater i z).high = readLater i z.high := by
  funext q x
  unfold readLater Entry.high
  split <;> rfl

theorem wave_later [Cur] (i : ℤ) (z : Entry) :
    (readLater i z).wave = ahead i z.wave := by
  funext x
  rw [Entry.wave, high_later, ahead, Entry.wave]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Carrier.wave, Carrier.wave, stamp, carrierPeriodic.phase i q x]
  rfl

end

section

variable {i : ℋ ℤ} {q : ℋ Charge}

theorem on_now (h : On q (x + stamp i)) : On q x :=
  ⟨h.mem, h.radius.congr (Ev.all (carrierPeriodic.radius i q x)), h.tight⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℋ (X 4 → E)}

theorem band_ahead (h : (view (c.shift i)).Band 0 e b g) :
    (view c).Band 0 e b (ahead i g) :=
  h.translate (fun _ hx => ⟨(view_shift i).mpr hx, .refl⟩)

theorem null_ahead (h : (view (c.shift i)).Null g) :
    (view c).Null (ahead i g) :=
  h.translate (fun _ hx => ⟨(view_shift i).mpr hx, .refl⟩)

theorem env_later (h : (view (c.shift i)).Env carrier e b z₁) :
    (view c).Env carrier e b (readLater i z₁) :=
  ⟨fun _ hq => band_ahead (h.band _ hq),
   fun _ hq => (h.support _ hq).translate fun _ hx =>
     ⟨⟨(view_shift i).mpr hx.1, fun ho => hx.2 (on_now ho)⟩, .refl⟩⟩

theorem can_ahead (h : CanF (view (c.shift i)) e f D) :
    CanF (view c) e (ahead i f) (ahead i D) :=
  ⟨h.min, h.max, view_sub _, rfl, band_ahead h.lf, band_ahead h.inc⟩

theorem Balance.read (h : Balance (view (c.shift i)) f D A Q) :
    Balance (view c) (ahead i f) (ahead i D) (ahead i A) (ahead i Q) where
  lo := can_ahead h.lo
  hi := can_ahead h.hi
  law := (null_ahead h.law).congr (by
    evt [nominalPeriod i] with hn
    rw [beam_ahead hn, beam_ahead hn]
    rfl)

theorem Record.read (h : Record (view (c.shift i)) e f w) :
    Record (view c) e (ahead i f) (future i w) where
  env k := env_later (h.env k)
  high k hk := by
    simp only [future, high_later]
    exact fun _ hq => null_ahead (h.high k hk _ hq)
  act := by simp only [future, wave_later]; exact h.act.read
  cmp := by simp only [future, wave_later]; exact h.cmp.read
  driver := h.driver.read

theorem Link.read (hl : Link (view (c.shift i)) (c.shift i) w) :
    Link (view c) c (future i w) := by
  have comm (T : Pel) :
      Ev (c.elPi T (future i w .driver).low =
        ahead i ((c.shift i).elPi T (w .driver).low)) := by
    change Ev (c.elPi T (ahead i (w .driver).low) = _)
    evt [nominalPeriod i] with h
    have hp := h.g
    unfold stamp at hp
    funext x j
    simp only [elPi, ahead, stamp, Pel.pi_apply, Pel.op_apply, elQ_eq, elMask_shift, hp,
      add_right_comm]
  constructor
  · refine (null_ahead hl.bound).congr ?_
    evt [comm .W] with eq
    unfold correction
    rw [eq]
    rfl
  · refine (null_ahead hl.rem).congr ?_
    evt [comm .S] with eq
    unfold leftover filtered
    rw [eq]
    rfl

theorem Takes.read (h : Takes (c.shift i) z₁ u) : Takes c (readLater i z₁) u := by
  intro p n Y hj hl
  have hj' : Launch (c.shift i) p n Y := ⟨hj.port, hj.tone, hj.thin⟩
  refine (h hj' hl).congr ?_
  evt [nominalPeriod i] with hn
  rw [launch, launch, ← later_in, later_grab _ hn]
  rfl

end

/-! ## Local ray helpers, macroscopic past -/

section

variable {τ : RefTime} {t t' : ℋ ℝ} {Y : ℋ (X 3)}

def past (c : ℋ Cell) (τ : RefTime) :=
  (view c).restrict fun x => τ.has (x 0)

theorem Passage.time (h : Passage c p t Y) : Ev ((c.tube p).time (c.spot p t Y) = t) := by
  evt [h.back] with hb
  rw [Duct.time, hb]
  rfl

theorem Passage.labels (h : Passage c p t Y) : Ev ((c.tube p).labels (c.spot p t Y) = Y) := by
  evt [h.back] with hb
  rw [Duct.labels, hb, X.tail_cons]

theorem Launch.label (h : Launch c p n Y) :
    Ev ((c.inCut p).label (c.spot p c.lo (c.home p Y)) = Y) := by
  evt [h.start.labels, to_from (at_vertex h.port)] with he hl
  change toLocal p c.vertex ((c.tube p).labels _) = Y
  rw [he]
  exact hl Y

theorem Passage.spot_by (h : Passage c p t Y) (hs : Shorter c t t') :
    By (c.spot p t' Y 0) (c.spot p t Y 0) := by
  refine (By.pair (h.shorter hs).clock_gap).1.trans (By.trans ?_ (By.pair h.clock_gap).2)
  by_cases he : Ev (t' ≤ t)
  · exact By.mono he
  · refine (By.mono ?_).trans h.window.lo
    evt [hs, Ev.not_iff.mpr he]
    rcases Set.mem_uIcc.mp hs with h|h <;> price

theorem Room.past (c : ℋ Cell) (τ : RefTime) (he : BeamCap e) :
    Room (Cell.past c τ) c e where
  cap := he
  sub _ hx := ⟨hx.1, .refl⟩
  thick hx hd := by
    have h := hd.mono (neg_le_neg a_reach)
    exact ⟨⟨view_ball hx.1 h, (by_ball h).has hx.2⟩, .refl⟩

theorem Within.past : Within (Cell.past c τ) c z₁ where
  back h hx _ := .inl fun hs => ⟨(h.shorter hs).at_view, (h.spot_by hs).has hx.2⟩

theorem initial_past (h : Takes c z₁ u) (k : Takes c z₂ v)
    (he : τ.has (mark c.ep) → FedEq c.inputs u v) :
    Initial (past c τ) c b (z₁-z₂) :=
  fun hj hl hx => h.initial_eq k (he (view_in_epoch τ hx.1 hx.2)) hj hl hx

/-- Macroscopic-past locality and periodicity. -/
theorem Tickets.sync (t : Tickets c e cost f u v) (k : Tickets c e cost f' u' v')
    (sf : τ.Agrees (view c) f f')
    (su : τ.has (mark c.ep) → FedEq c.inputs u u')
    (sv : τ.has (mark c.ep) → FedEq c.inputs v v')
    (r : FieldTag) :
    EntrySync (view c) τ (c.solve f u v r) ((c.shift τ.epochs).solve f' u' v' r) := by
  have t' : Tickets (c.shift τ.epochs) e cost f' u' v' :=
    ⟨k.floor, k.lf, by rw [duration_shift]; exact k.act, by rw [duration_shift]; exact k.cmp⟩
  have P := Room.past c τ t.lf.cap
  have hb := band_ahead (t'.room.low_input t'.lf)
  have hd : (past c τ).bare.Null (f - ahead τ.epochs f') :=
    P.bare.reg.null ((P.low_input t.lf).sub (hb.restrict P.sub)).cap fun b =>
      View.bd_bare.mpr fun x hx => sf x hx.1 hx.2 b
  have hu := (t.record.restrict P.sub).unique P t.lf
    ((t'.record.read.restrict P.sub).switchLF hd.symm) solve_link
    (solve_link.read.restrict P.sub)
    .past .past (fun _ => initial_past t.takes.1 (Takes.read t'.takes.1) su)
    (fun _ => initial_past t.takes.2 (Takes.read t'.takes.2) sv) r
  exact fun q hq x hx ht b => ((hu q hq).bd b).bare_val x ⟨hx, ht⟩

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.StableAttractors.Ep.Cell
