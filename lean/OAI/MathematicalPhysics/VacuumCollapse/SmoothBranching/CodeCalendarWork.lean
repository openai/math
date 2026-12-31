module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CodeCalendarAlive
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ExecSession

/-!
# Computing on the calendar

For execution, as for the coherence proofs which also use this
machinery, we specify only a little information about the current
place on the calendar.

* Year, plate: we know the label.
* Print of a macro: we also know if first / middle / last in plate.
* Print of a stack: as above for its macro; also position within macro.

We will not in general be able to know absolute time / cycle /
stack / macro number, or even offsets from the beginning of the plate!

Primitive feasibility results on year, plate and print inputs.
Only the local calendar information is provided. In particular,
from stack or cycle **relative offsets** for the current macro
or its immediate neighbors, one can compute the relevant plate
labels as well as relative durations.

See Vg, Vn–o.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

@[expose] public section

noncomputable section

section
namespace CPU

open Ultra Feas Param Cal

variable [Device] [Session]

/-! ## Inputs -/

structure YearHere (W : Work) (y : Var ℕ) : Prop where
  alive : ∀ [Point], Active W → AliveYear y
  safe : Safe model W y

structure PlateHere (W : Work) (p : Var Plate) : Prop where
  year : YearHere W p.yr
  valid : Here W (cal.Valid p)
  ix : Safe model W p.ix

structure SlotHere (W : Work) (a : Var ℤ) : Prop where
  plate : PlateHere W (cal.labelMacro a)
  slot : Safe model W (cal.slot a).val

structure PrintHere (W : Work) (k : Var ℤ) : Prop where
  macroSlot : SlotHere W (cal.macroOfStack k)
  pos : Safe model W (k % cal.macroStacks).toNat

variable {W V : Work} {y z : Var ℕ} {p q : Var Plate} {a b k l : Var ℤ}
variable {r : Var Prop}

namespace YearHere

lemma mono (h : YearHere W y) (e : V ⊒[model] W) : YearHere V y :=
  ⟨fun g => h.alive (g.up e), h.safe.mono e⟩

lemma congr (h : YearHere W y) (e : Here W (y = z)) : YearHere W z :=
  ⟨fun g => (h.alive g).congr (e.ev g), h.safe.congr e⟩

lemma branch (d : Flag model W r) (t : YearHere (cut W r) y) (f : YearHere (cut W (¬ r)) y) :
    YearHere W y := by
  refine ⟨fun g => ?_, .branch d t.safe f.safe⟩
  by_cases h : Ev r
  · exact t.alive (ev_and.mpr ⟨g, h⟩)
  · exact f.alive (ev_and.mpr ⟨g, ev_not.mpr h⟩)

lemma pos (h : YearHere W y) : Here W (0 < y) :=
  .of fun g => (h.alive g).pos

end YearHere

namespace PlateHere

lemma mono (h : PlateHere W p) (e : V ⊒[model] W) : PlateHere V p :=
  ⟨h.year.mono e, h.valid.mono e, h.ix.mono e⟩

lemma congr (h : PlateHere W p) (e : Here W (p = q)) : PlateHere W q :=
  ⟨h.year.congr (e.map (congrArg _)),
    here_all Eq.mp (congrArg cal.Valid ¿e) ¿h.valid,
    h.ix.congr (e.map (congrArg _))⟩

lemma branch (d : Flag model W r) (t : PlateHere (cut W r) p) (f : PlateHere (cut W (¬ r)) p) :
    PlateHere W p :=
  ⟨.branch d t.year f.year, .branch t.valid f.valid, .branch d t.ix f.ix⟩

lemma alive (h : PlateHere W p) [Point] (g : Active W) : AlivePlate p :=
  ⟨h.year.alive g, h.valid.ev g⟩

lemma pos (h : PlateHere W p) : Here W (0 < p) :=
  .of fun g => (h.alive g).pos

end PlateHere

namespace SlotHere

lemma mono (h : SlotHere W a) (e : V ⊒[model] W) : SlotHere V a :=
  ⟨h.plate.mono e, h.slot.mono e⟩

lemma congr (h : SlotHere W a) (e : Here W (a = b)) : SlotHere W b :=
  ⟨h.plate.congr (e.map (congrArg _)), h.slot.congr (e.map (congrArg fun i => (cal.slot i).val))⟩

lemma branch (d : Flag model W r) (t : SlotHere (cut W r) a) (f : SlotHere (cut W (¬ r)) a) :
    SlotHere W a :=
  ⟨.branch d t.plate f.plate, .branch d t.slot f.slot⟩

lemma year (h : SlotHere W a) : YearHere W (cal.yearOfMacro a) :=
  h.plate.year

lemma alive (h : SlotHere W a) [Point] (g : Active W) : AliveMacro a :=
  h.year.alive g

end SlotHere

namespace PrintHere

lemma mono (h : PrintHere W k) (e : V ⊒[model] W) : PrintHere V k :=
  ⟨h.macroSlot.mono e, h.pos.mono e⟩

lemma congr (h : PrintHere W k) (e : Here W (k = l)) : PrintHere W l :=
  ⟨h.macroSlot.congr (e.map (congrArg _)),
    h.pos.congr (e.map (congrArg fun i : ℤ => (i % cal.macroStacks).toNat))⟩

lemma branch (d : Flag model W r) (t : PrintHere (cut W r) k) (f : PrintHere (cut W (¬ r)) k) :
    PrintHere W k :=
  ⟨.branch d t.macroSlot f.macroSlot, .branch d t.pos f.pos⟩

lemma plate (h : PrintHere W k) : PlateHere W (cal.labelStack k) :=
  h.macroSlot.plate

lemma year (h : PrintHere W k) : YearHere W (cal.yearOfStack k) :=
  h.plate.year

lemma alive (h : PrintHere W k) [Point] (g : Active W) : AliveStack k :=
  h.year.alive g

end PrintHere

end CPU
end

open scoped Ultra.Grow

open Ultra Feas Param Cal

namespace Feas

variable {M : Model} {P : Plan} {W : Work} {x : Var ℝ} {i : Var ℤ}

/-! ## A few discrete operations -/

private lemma round_eq {x : ℝ} {i : ℤ} (e : |(i : ℝ) - x| < 1 / 2) :
    ⌊x + 1 / 2⌋₊ = i.toNat := by
  rw [abs_lt] at e
  have h : ⌊x + 1 / 2⌋ = i := Int.floor_eq_iff.mpr (by constructor <;> linarith)
  exact congrArg Int.toNat h

private lemma exact_half : ExactRat M W (1 / 2) :=
  (ExactRat.rat (1 / 2)).congr (here_all by norm_num)

private lemma exact_close (h : ExactRat M W x)
    (e : Here W (|(i : ℝ) - x| < 1 / 2)) : Safe M W i.toNat :=
  (h.add exact_half).floor.congr (here_all round_eq ¿e)

lemma ExactRat.ztoNat (h : ExactRat M W i) : Safe M W i.toNat :=
  exact_close h (here_all by dsimp only; rw [sub_self, abs_zero]; norm_num)

private lemma exact_near (h : ExactRat M W x)
    (e : Here W (|(i : ℝ) - x| < 1 / 2)) : ExactRat M W i := by
  have e' : Here W (|((-i : ℤ) : ℝ) - -x| < 1 / 2) := here_all by
    dsimp only at *
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm]
    exact (¿e)
  exact ((ExactRat.nat (exact_close h e)).sub (.nat (exact_close h.neg e'))).congr
    (here_all by dsimp only; exact_mod_cast Int.toNat_sub_toNat_neg i)

lemma Comp.zexact (h : Comp P W (E := ℝ) i) : ExactRat P W i := by
  obtain ⟨x, ex, ne⟩ := h.approx
  refine exact_near ex (.of fun a => ?_)
  ugrow [ne.strict a]

lemma Comp.zsub_exact {j : Var ℤ} (h : Comp P W (E := ℝ) ((i : ℝ) - j)) :
    ExactRat P W ((i : ℝ) - j) := by
  simpa only [Int.cast_sub] using
    (Comp.zexact (P := P) (W := W) (i := i - j) (by simpa only [Int.cast_sub] using h))

lemma Safe.nsqrt {n : Var ℕ} (h : Safe M W n) : Safe M W (Nat.sqrt n) := by
  have e : Here W (Nat.sqrt n ≤ n) := .of_all (Nat.sqrt_le_self n)
  refine h.down (Runs.by_eq (here_all lt_of_le_of_lt ¿e ¿h.run.bound) ?_) e
  intro V r i hi
  have n' := h.mono r
  have j : Safe M V (min i n) :=
    n'.down (hi.min n'.run) (.of_all (min_le_right _ _))
  have k := j.add Safe.one
  refine ((hi.le n'.run).and (((j.mul j).run.le n'.run).and
    (n'.run.lt (k.mul k).run))).congr (.of_all ?_)
  intro _ _
  rw [← Nat.eq_sqrt]
  constructor
  · rintro ⟨b, g⟩; exact (min_eq_left b ▸ g).symm
  · intro e
    rw [← e, min_eq_left (Nat.sqrt_le_self n)]
    exact ⟨Nat.sqrt_le_self n, rfl⟩

end Feas

namespace CPU

variable [Session] {W : Work} {p : Precision}

private lemma exact_two_inv {n : Var ℕ} (h : Safe model W (2 ^ n)) :
    ExactRat model W ((2 ^ n)⁻¹) := by
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using (ExactRat.nat h).inv

private lemma comp_two_inv {n : Var ℕ} (h : Safe model W (2 ^ n)) :
    Comp (plan p) W (E := ℝ) ((2 ^ n)⁻¹) := by
  refine (exact_two_inv h).comp (P := plan p) (.of fun _ => .of_le
    (.of_forall (by intro; positivity)) (.of_forall ?_))
  intro
  exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)

private lemma one_base [Point] : 1 ≺[sub] model.base := by
  ugrow [hh_session, level_le_sub, session_ok.strict, model.huge_base.pos]

lemma safe_two_pow {n : Var ℕ} (h : Safe model W n)
    (m : ∀ [Point], Active W → ↑n ≲[sub] 1) :
    Safe model W (2 ^ n) := by
  refine .of_mod ((Runs.const 2).pow_mod h.run) (.const 1) (.of fun a => ?_)
  have e : Ev ((n : ℝ) < model.base) := by
    ugrow [m a, one_base, model.huge_base.pos]
  filter_upwards [e] with i e
  rw [pow_one]
  exact Nat.pow_le_pow_right (by decide) (Nat.cast_lt.mp e).le

private lemma sub_real {x : Hy ℝ} [Point] (h : Std YY x) : x ≲[sub] 1 :=
  h.level_bound.mono level_le_sub

private lemma sub_nat {x : Hy ℕ} [Point] (h : Std YY x) : ↑x ≲[sub] 1 :=
  sub_real (h.map Nat.cast)

private lemma safe_nat {x : Hy ℕ} (h : Std YY x) : Safe model W x :=
  .std (h.mono YY_le_TicketLvl)

omit [Session] in
private lemma grid_std : Std YY grid := std_grid.mono (by decide)

lemma _root_.OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Feas.ExactRat.computes {x : Var ℝ} (h : ExactRat model W x)
    (b : ∀ [Point], Active W → x ≲[(plan p).poly] 1) :
    Comp (plan p) W x :=
  h.comp (P := plan p) (.of b)

private lemma comp_nat {n : Var ℕ} (e : Safe model W n)
    (b : ∀ [Point], Active W → ↑n ≲[sub] 1) :
    Comp (plan p) W (E := ℝ) n :=
  (ExactRat.nat e).computes fun a => (b a).mono p.sub_le

variable [Device] [DeviceOK]

lemma exact_slipSlope : ExactRat model W slipSlope := by
  have h : Std YY (fun q : ℚ => (q : ℝ) = slipSlope) := by ustd [std_slipSlope]
  have e : Ev (∃ q : ℚ, (q : ℝ) = slipSlope) := by
    filter_upwards with _
    refine ⟨(1 - (invHalf + 0.5 : ℚ)⁻¹ / 5) / (m - (1 : ℚ) / 3) * (S - (0.2 : ℚ)) /
      (6 * (r : ℚ)) * (256 * (bY : ℚ)) / periodUnit, ?_⟩
    push_cast
    exact (slipSlope_eq).symm
  obtain ⟨q, hq, eq⟩ := h.ev_exists.mp e
  exact (ExactRat.rat_std (hq.mono YY_le_TicketLvl)).congr (.of_ev eq)

/-! ## Year -/

namespace YearHere

variable {y : Var ℕ}

lemma of_index (e : Here W (model.index = cal.level y))
    (l : ∀ [Point], Active W → LateYear y) :
    YearHere W y := by
  refine ⟨fun a => ⟨session_ok, l a, ?_⟩, ?_⟩
  · have eq : Ev (cal.h y = ((model.base : ℝ) ^ 256)⁻¹) :=
      (e.ev a).mono (by intro _ he; rw [Calendar.h, Calendar.H, Calendar.base_eq, Model.base, he])
    ugrow [hh_session, eq]
  · exact (Safe.index.div (safe_nat std_cal_b)).congr
      (e.map fun he => he.symm ▸ Nat.mul_div_cancel_left y cal.b_pos)

variable (h : YearHere W y)
include h

lemma «next» : YearHere W (y + 1) :=
  ⟨fun a => (h.alive a).next, h.safe.add .one⟩

lemma prev : YearHere W (y - 1) :=
  ⟨fun a => (h.alive a).prev, h.safe.sub .one⟩

omit [DeviceOK] in
lemma bank (b : Bool) : Flag model W (Calendar.bank y = b) := by
  have f := (h.safe.mod (.const 2)).run.eq Runs.one
  cases b
  · exact f.not.congr (.of_all (by intro _ _; simp [Calendar.bank]))
  · exact f.congr (.of_all (by intro _ _; simp [Calendar.bank]))

lemma bound [Point] (a : Active W) : ↑y ≲[sub] 1 :=
  ((h.alive a).same_year.1.mono level_le_sub).trans session_ok.L_sub.1

lemma two_pow {k : Hy ℕ} (hk : Std YY k) : Safe model W (2 ^ (k * y)) := by
  refine safe_two_pow ((safe_nat hk).mul h.safe) (fun a => ?_)
  simp only [Nat.cast_mul]
  exact (sub_nat hk).mul_right (h.bound a)

lemma safe_level : Safe model W (cal.level y) :=
  (safe_nat std_cal_b).mul h.safe

lemma bound_level [Point] (a : Active W) : ↑(cal.level y) ≲[sub] 1 := by
  simp only [Calendar.level, Nat.cast_mul]
  exact (sub_nat std_cal_b).mul_right (h.bound a)

lemma safe_base : Safe model W (cal.base y) := by
  simp only [Calendar.base_eq]
  exact h.two_pow std_cal_b

lemma divisions : Safe model W (cal.divisions y) := by
  simp only [Calendar.divisions_eq]
  refine safe_two_pow (h.safe_level.pow (.const 3)) (fun a => ?_)
  simp only [Nat.cast_pow]
  ugrow [h.bound_level a]

lemma finalPlate : Safe model W (cal.finalPlate y) :=
  (Safe.const 8).mul h.divisions

lemma safe_slip : Safe model W (cal.slip y) :=
  ((exact_slipSlope.mul (ExactRat.nat h.safe)).floor.add Safe.one).congr
    (.of_all (Calendar.slipRound_eq slipSlope y).symm)

lemma safe_stackCycles : Safe model W (cal.stackCycles y) :=
  (safe_nat std_cal_stackAtoms).mul h.safe_slip

lemma safe_macroCycles : Safe model W (cal.macroCycles y) :=
  (safe_nat std_cal_macroStacks).mul h.safe_stackCycles

lemma exact_H : ExactRat model W (cal.H y) := by
  simpa only [Calendar.H, Nat.cast_pow] using ExactRat.nat (h.safe_base.pow (.const 256))

lemma exact_h : ExactRat model W (cal.h y) :=
  h.exact_H.inv

lemma comp : Comp (plan p) W (E := ℝ) y :=
  comp_nat h.safe h.bound

lemma sqrt : Comp (plan p) W (E := ℝ) (Nat.sqrt y) :=
  comp_nat h.safe.nsqrt fun a =>
    Ultra.Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
      (.of_forall (Nat.cast_le.mpr (Nat.sqrt_le_self y)))) (h.bound a)

lemma level : Comp (plan p) W (E := ℝ) (cal.level y) :=
  comp_nat h.safe_level h.bound_level

lemma bound_slip [Point] (a : Active W) : ↑(cal.slip y) ≲[sub] 1 :=
  ((h.alive a).same_slip.1.mono level_le_sub).trans session_ok.L_sub.1

lemma slip : Comp (plan p) W (E := ℝ) (cal.slip y) :=
  comp_nat h.safe_slip h.bound_slip

lemma bound_stackCycles [Point] (a : Active W) : ↑(cal.stackCycles y) ≲[sub] 1 :=
  ((h.alive a).same_stackCycles.1.mono level_le_sub).trans session_ok.L_sub.1

lemma stackCycles : Comp (plan p) W (E := ℝ) (cal.stackCycles y) :=
  comp_nat h.safe_stackCycles h.bound_stackCycles

lemma bound_macroCycles [Point] (a : Active W) : ↑(cal.macroCycles y) ≲[sub] 1 :=
  ((h.alive a).same_macroCycles.1.mono level_le_sub).trans session_ok.L_sub.1

lemma macroCycles : Comp (plan p) W (E := ℝ) (cal.macroCycles y) :=
  comp_nat h.safe_macroCycles h.bound_macroCycles

lemma H : Comp (plan p) W (cal.H y) := by
  refine h.exact_H.computes fun a => ?_
  ugrow [(h.alive a).same_H, level_le_sub, p.sub_le, p.hh_same]

lemma base : Comp (plan p) W (E := ℝ) (cal.base y) := by
  refine (ExactRat.nat h.safe_base).computes fun a => ?_
  have e := (h.H (p := p)).bound a
  simp only [Calendar.H] at e
  ugrow [e]

lemma wavelength : Comp (plan p) W (cal.h y) :=
  h.exact_h.computes fun _ => .of_le (.of_forall (cal.h_pos y).le) (.of_forall (cal.h_le_one _))

/-! ## Grid -/

lemma safe_half : Safe model W (grid.half y) := by
  simp only [Code.Grid.half_eq]
  exact h.two_pow (grid_std.map (fun g => g.tile - g.edge))

lemma count : Safe model W (grid.count y) :=
  (Safe.const 2).mul h.safe_half

lemma inner : Safe model W (grid.inner y) := by
  simp only [Code.Grid.inner_eq]
  have g := grid_std.map (fun g => g.tile - g.edge)
  refine safe_two_pow (((safe_nat g).mul h.safe).sub (safe_nat (grid_std.map _))) fun a => ?_
  refine Ultra.Budget.Bound.trans (.of_le (.of_forall (Nat.cast_nonneg _))
    (.of_forall (Nat.cast_le.mpr (Nat.sub_le _ _)))) ?_
  simp only [Nat.cast_mul]
  exact (sub_nat g).mul_right (h.bound a)

lemma offset : Safe model W (grid.offset y) :=
  h.safe_half.sub h.inner

lemma exact_radius : ExactRat model W (grid.radius y) :=
  exact_two_inv (h.two_pow (grid_std.map Code.Grid.edge))

lemma radius : Comp (plan p) W (grid.radius y) :=
  comp_two_inv (h.two_pow (grid_std.map Code.Grid.edge))

lemma exact_width : ExactRat model W (grid.width y) :=
  exact_two_inv (h.two_pow (grid_std.map Code.Grid.tile))

lemma width : Comp (plan p) W (grid.width y) :=
  comp_two_inv (h.two_pow (grid_std.map Code.Grid.tile))

lemma exact_spacing : ExactRat model W (grid.spacing y) :=
  exact_two_inv (h.two_pow (grid_std.map Code.Grid.pitch))

lemma spacing : Comp (plan p) W (grid.spacing y) :=
  comp_two_inv (h.two_pow (grid_std.map Code.Grid.pitch))

lemma exact_point {i : Var ℤ} (hi : ExactRat model W i) :
    ExactRat model W (grid.point y i) :=
  (ExactRat.one.sub h.exact_radius).add (hi.mul h.exact_width)

lemma point {i : Var ℤ} (hi : ExactRat model W i) (e : Here W (0 ≤ i ∧ i < grid.count y)) :
    Comp (plan p) W (grid.point y i) := by
  refine (h.exact_point hi).computes fun a => ?_
  have l : Ev (1 - grid.radius y ≤ grid.point y i) :=
    (e.ev a).mono fun f => grid.point_zero y ▸ (grid.point_strictMono y).monotone f.1
  have r : Ev (grid.point y i < 1 + grid.radius y) :=
    (e.ev a).mono fun f => grid.point_count y ▸ grid.point_strictMono y f.2
  ugrow [l, r, (h.radius (p := p)).bound a]

omit [DeviceOK] in
lemma first : PlateHere W (Calendar.first y) :=
  ⟨h, .of_all (cal.valid_first _), .zero⟩

lemma last : PlateHere W (cal.last y) :=
  ⟨h, .of_all (cal.valid_last _), h.finalPlate⟩

end YearHere

/-! ## Plate -/

namespace PlateHere

variable {x : Var Plate} (h : PlateHere W x)

include h

lemma exact_phase {i : Var ℕ} (hi : Safe model W i) :
    ExactRat model W (cal.phase x i) :=
  ExactRat.one.min (ExactRat.zero.max ((ExactRat.of_ratio h.ix h.year.divisions).sub (.nat hi)))

lemma phase {i : Var ℕ} (hi : Safe model W i) :
    Comp (plan p) W (cal.phase x i) :=
  (h.exact_phase hi).computes fun _ => .of_le
    (.of_forall (cal.phase_nonneg ..)) (.of_forall (cal.phase_le_one ..))

lemma exact_age : ExactRat model W (cal.age x) :=
  h.exact_phase (Safe.const 7)

lemma age : Comp (plan p) W (cal.age x) :=
  h.phase (Safe.const 7)

omit [DeviceOK] in
lemma eq {z : Var Plate} (g : PlateHere W z) : Flag model W (x = z) :=
  ((h.year.safe.run.eq g.year.safe.run).and (h.ix.run.eq g.ix.run)).congr
    (.of_all Plate.ext_iff.symm)

lemma «next» : PlateHere W (cal.next x) := by
  apply branch (h.ix.run.lt h.year.finalPlate.run)
  · refine congr (p := ⟨x.yr, x.ix + 1⟩)
      ⟨h.year.mono (.cut _), (here_cut _).map (fun b => b),
        (h.ix.add Safe.one).mono (.cut _)⟩ ?_
    exact (here_cut _).map fun b => (ite_eq_left b).symm
  · exact ((h.year.next.first).mono (.cut _)).congr ((here_cut _).map fun b => (ite_eq_right b).symm)

lemma prev : PlateHere W (cal.prev x) := by
  apply branch (Runs.zero.lt h.ix.run)
  · refine congr (p := ⟨x.yr, x.ix - 1⟩)
      ⟨h.year.mono (.cut _), ((h.mono (.cut _)).valid).map (Nat.le_trans (Nat.sub_le _ _)),
        (h.ix.sub Safe.one).mono (.cut _)⟩ ?_
    exact (here_cut _).map fun b => (ite_eq_left b).symm
  · refine ((h.year.prev.last).mono (.cut _)).congr ?_
    exact here_all ((ite_eq_right ¿(here_cut _)).trans (ite_eq_left ¿((h.year.mono (.cut _)).pos))).symm

end PlateHere

end CPU

/-! ## Slots -/

namespace Calendar

variable (c : Calendar)

lemma slot_eq [c.Runs] (a) : c.slot a =
    if a = c.baseMacro (c.labelMacro a) then 0
    else if a + 1 = c.baseMacro (c.next (c.labelMacro a)) then 2 else 1 := by
  simp only [baseMacro_next, add_left_inj]
  exact c.slot_def a

lemma slot_first [c.Runs] {a} : c.slot a = 0 ↔ a = c.baseMacro (c.labelMacro a) := by
  rw [slot_eq]; split
  · exact iff_of_true rfl ‹_›
  · split <;> exact iff_of_false (by decide) ‹_›

lemma slot_last [c.Runs] {a} : c.slot a = 2 ↔ a + 1 = c.baseMacro (c.next (c.labelMacro a)) := by
  rw [slot_eq]
  split
  · refine iff_of_false (by decide) ?_
    have := c.baseMacro_gap (c.valid_labelMacro a)
    have := c.one_lt_M (c.labelMacro a).yr
    omega
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (by decide) ‹_›

lemma labelMacro_add_one (a) : c.labelMacro (a + 1) =
    if c.slot a = 2 then c.next (c.labelMacro a) else c.labelMacro a := by
  rcases c.mode with ⟨_, e⟩ | _run
  · rw [c.slot_stop e, ite_eq_right (by decide), c.labelMacro_stop e, c.labelMacro_stop e]
  split
  · rename_i e
    exact (congrArg c.labelMacro (c.slot_last.mp e)).trans
      (c.labelMacro_baseMacro (c.valid_next _))
  · rename_i e
    refine le_antisymm (c.labelMacro_le_iff.mpr ?_) (c.labelMacro_monotone (by omega))
    exact lt_of_le_of_ne (Int.add_one_le_iff.mpr (c.lt_baseMacro_next _)) (c.slot_last.not.mp e)

lemma labelMacro_sub_one {a} (h : 0 < c.labelMacro a) : c.labelMacro (a - 1) =
    if c.slot a = 0 then c.prev (c.labelMacro a) else c.labelMacro a := by
  rcases c.mode with ⟨_, e⟩ | _run
  · rw [c.slot_stop e, ite_eq_right (by decide), c.labelMacro_stop e, c.labelMacro_stop e]
  have v := c.valid_labelMacro a
  simp only [slot_first]
  split
  · have hv := v.prev
    apply (c.labelMacro_eq_iff hv).mpr
    have := c.baseMacro_gap hv
    have := c.M_pos (c.prev (c.labelMacro a)).yr
    rw [c.next_prev v h] at *
    exact ⟨fun _ => by omega, by omega⟩
  · refine le_antisymm (c.labelMacro_monotone (by omega)) ((c.le_labelMacro_iff v h).mpr ?_)
    have := c.baseMacro_le h
    omega

lemma stack_position (k : ℤ) :
    (k : ℝ) - c.macroStack (c.macroOfStack k) = (k % c.macroStacks).toNat := by
  rw [sub_eq_iff_eq_add]
  have e := Int.toNat_of_nonneg (Int.emod_nonneg k (Int.natCast_pos.mpr c.macroStacks_pos).ne')
  exact_mod_cast ((congrArg (· + c.macroStack (c.macroOfStack k)) e).trans
    (Int.emod_add_ediv_mul ..)).symm

lemma stackCycle_gap (k : ℤ) :
    (c.stackCycle k : ℝ) - c.macroCycle (c.macroOfStack k) =
      ((k : ℝ) - c.macroStack (c.macroOfStack k)) * c.stackCycles (c.yearOfStack k) := by
  rw [← stackCycle_macroStack]
  simp only [stackCycle, macroOfStack_macroStack, yearOfStack]
  push_cast
  rw [add_sub_add_left_eq_sub, ← sub_mul, sub_sub_sub_cancel_right]

end Calendar

/-! ## Relative positions -/

namespace Feas.ExactRat

variable {M : Model} {W : Work} {x y z : Var ℤ}

lemma ztrans (h : ExactRat M W ((x : ℝ) - y)) (g : ExactRat M W ((y : ℝ) - z)) :
    ExactRat M W ((x : ℝ) - z) :=
  (h.add g).congr (.of_all (sub_add_sub_cancel ..))

lemma zrefl : ExactRat M W ((x : ℝ) - x) :=
  zero.congr (.of_all (sub_self _).symm)

lemma zsymm (h : ExactRat M W ((x : ℝ) - y)) :
    ExactRat M W ((y : ℝ) - x) :=
  h.neg.congr (.of_all (neg_sub ..))

end Feas.ExactRat

namespace CPU

variable [Device] [Session] {W : Work} {p : Precision}
variable {a b k l i : Var ℤ}

/-- Recovered a plate label and relative stack and cycle offsets
to a certain macro. -/
structure MacroOffset (W : Work) (a b : Var ℤ) : Prop where
  plate : PlateHere W (cal.labelMacro b)
  stack : ExactRat model W ((cal.macroStack b : ℝ) - cal.macroStack a)
  cycle : ExactRat model W ((cal.macroCycle b : ℝ) - cal.macroCycle a)

namespace MacroOffset

lemma mono (h : MacroOffset W a b) {V : Work} (e : V ⊒[model] W) : MacroOffset V a b :=
  ⟨h.plate.mono e, h.stack.mono e, h.cycle.mono e⟩

lemma congr (h : MacroOffset W a b) {d : Var ℤ} (e : Here W (b = d)) : MacroOffset W a d :=
  ⟨h.plate.congr (e.map (congrArg _)),
    h.stack.congr (e.map fun he => by rw [he]), h.cycle.congr (e.map fun he => by rw [he])⟩

lemma branch {r : Var Prop} (d : Flag model W r)
    (t : MacroOffset (cut W r) a b) (f : MacroOffset (cut W (¬ r)) a b) : MacroOffset W a b :=
  ⟨.branch d t.plate f.plate, .branch d t.stack f.stack, .branch d t.cycle f.cycle⟩

lemma refl (h : SlotHere W a) : MacroOffset W a a :=
  ⟨h.plate, .zrefl, .zrefl⟩

end MacroOffset

lemma SlotHere.test (h : SlotHere W a) (v : Fin 3) : Flag model W (cal.slot a = v) :=
  (h.slot.run.eq (Runs.const v.val)).congr (.of_all Fin.ext_iff.symm)

variable [DeviceOK]

lemma safe_macroStacks : Safe model W cal.macroStacks :=
  safe_nat std_cal_macroStacks

private lemma stack_one : ExactRat model W ((cal.macroStack (a + 1) : ℝ) - cal.macroStack a) :=
  (ExactRat.nat safe_macroStacks).congr (.of_all (by
    intro _ _; rw [Calendar.macroStack_add_one, Int.cast_add, Int.cast_natCast, add_sub_cancel_left]))

private lemma cycle_one (h : PlateHere W (cal.labelMacro a)) :
    ExactRat model W ((cal.macroCycle (a + 1) : ℝ) - cal.macroCycle a) :=
  (ExactRat.nat h.year.safe_macroCycles).congr (.of_all (by
    intro _ _; rw [Calendar.macroCycle_add_one, Int.cast_add, Int.cast_natCast,
      add_sub_cancel_left, Calendar.yr_labelMacro]))

namespace SlotHere

variable (h : SlotHere W a)
include h

lemma right : MacroOffset W a (a + 1) := by
  refine ⟨?_, stack_one, cycle_one h.plate⟩
  apply PlateHere.branch (h.test 2)
  · refine (h.plate.next.mono (.cut _)).congr ((here_cut _).map fun b => ?_)
    rw [Calendar.labelMacro_add_one, ite_eq_left b]
  · refine (h.plate.mono (.cut _)).congr ((here_cut _).map fun b => ?_)
    rw [Calendar.labelMacro_add_one, ite_eq_right b]

lemma left : MacroOffset W a (a - 1) := by
  have e : PlateHere W (cal.labelMacro (a - 1)) := by
    apply PlateHere.branch (h.test 0)
    · have g := h.plate.mono (.cut (cal.slot a = 0))
      exact g.prev.congr (here_all by
        dsimp only
        rw [cal.labelMacro_sub_one ¿g.pos, ite_eq_left ¿(here_cut _)])
    · have g := h.plate.mono (.cut (¬ cal.slot a = 0))
      exact g.congr (here_all by
        dsimp only
        rw [cal.labelMacro_sub_one ¿g.pos, ite_eq_right ¿(here_cut _)])
  refine ⟨e, ?_, ?_⟩
  · simpa only [sub_add_cancel] using (stack_one (a := a - 1) (W := W)).zsymm
  · simpa only [sub_add_cancel] using (cycle_one e).zsymm

lemma split (e : Here W (|b - a| ≤ 1))
    (fl : Flag model W (b < a)) (fr : Flag model W (a < b)) :
    MacroOffset W a b := by
  apply MacroOffset.branch fl
  · refine (h.left.mono (.cut _)).congr ?_
    exact here_all by
      have l : b < a := (¿(here_cut _))
      have := (¿(e.mono (Ref.cut (M := model) _)))
      dsimp only at *
      rw [abs_le] at this
      omega
  apply MacroOffset.branch (fr.mono (.cut _))
  · refine ((h.right.mono (.cut _)).mono (.cut _)).congr ?_
    exact here_all by
      have r : a < b := (¿(here_cut _))
      have := (¿(e.mono (Ref.trans (M := model) (.cut _) (.cut _))))
      dsimp only at *
      rw [abs_le] at this
      omega
  · refine (((MacroOffset.refl h).mono (.cut _)).mono (.cut _)).congr ?_
    exact here_all le_antisymm
      (le_of_not_gt ¿((here_cut _).mono (Ref.cut (M := model) _))) (le_of_not_gt ¿(here_cut _))

lemma stack (e : Here W (|cal.macroOfStack k - a| ≤ 1))
    (d : ExactRat model W ((k : ℝ) - cal.macroStack a)) :
    MacroOffset W a (cal.macroOfStack k) :=
  h.split e
    ((d.lt .zero).congr (.of_all
      (sub_neg.trans (Int.cast_lt.trans cal.macroOfStack_lt_iff.symm))))
    ((stack_one.le d).congr (.of_all (by
      intro _ _; rw [sub_le_sub_iff_right, Int.cast_le, ← cal.le_macroOfStack_iff,
        Int.add_one_le_iff])))

lemma cycle (e : Here W (|cal.macroOfCycle i - a| ≤ 1))
    (d : ExactRat model W ((i : ℝ) - cal.macroCycle a)) :
    MacroOffset W a (cal.macroOfCycle i) :=
  h.split e
    ((d.lt .zero).congr (.of_all
      (sub_neg.trans (Int.cast_lt.trans cal.macroOfCycle_lt_iff.symm))))
    (((cycle_one h.plate).le d).congr (.of_all (by
      intro _ _; rw [sub_le_sub_iff_right, Int.cast_le, ← cal.le_macroOfCycle_iff,
        Int.add_one_le_iff])))

end SlotHere

private lemma exact_stackCycle_gap (g : PlateHere W (cal.labelStack k))
    (d : ExactRat model W ((k : ℝ) - cal.macroStack (cal.macroOfStack k))) :
    ExactRat model W ((cal.stackCycle k : ℝ) - cal.macroCycle (cal.macroOfStack k)) :=
  (d.mul (ExactRat.nat g.year.safe_stackCycles)).congr
    (.of_all (cal.stackCycle_gap k).symm)

namespace PrintHere

variable (h : PrintHere W k)
include h

omit [DeviceOK] in
lemma exact_pos : ExactRat model W ((k : ℝ) - cal.macroStack (cal.macroOfStack k)) :=
  (ExactRat.nat h.pos).congr (.of_all (cal.stack_position _).symm)

lemma exact_gap :
    ExactRat model W ((cal.stackCycle k : ℝ) - cal.macroCycle (cal.macroOfStack k)) :=
  exact_stackCycle_gap h.plate h.exact_pos

lemma plate_cycle (e : Here W (|cal.macroOfCycle i - cal.macroOfStack k| ≤ 1))
    (d : Comp (plan p) W (E := ℝ) ((i : ℝ) - cal.stackCycle k)) :
    PlateHere W (cal.label i) :=
  (h.macroSlot.cycle e (d.zsub_exact.ztrans h.exact_gap)).plate

lemma plate_stack (e : Here W (|cal.macroOfStack l - cal.macroOfStack k| ≤ 1))
    (d : Comp (plan p) W (E := ℝ) ((l : ℝ) - k)) :
    PlateHere W (cal.labelStack l) :=
  (h.macroSlot.stack e (d.zsub_exact.ztrans h.exact_pos)).plate

lemma stack_delta (e : Here W (|cal.macroOfStack l - cal.macroOfStack k| ≤ 1))
    (d : Comp (plan p) W (E := ℝ) ((l : ℝ) - k)) :
    Comp (plan p) W (E := ℝ) ((cal.stackCycle l : ℝ) - cal.stackCycle k) := by
  have g := d.zsub_exact.ztrans h.exact_pos
  have o := h.macroSlot.stack e g
  have u := exact_stackCycle_gap o.plate (g.ztrans o.stack.zsymm)
  refine ((u.ztrans o.cycle).ztrans h.exact_gap.zsymm).computes fun a => ?_
  simpa only [mul_one] using
    (((h.alive a).delta ((d.bound a).mono p.le_powb)).mono (level_le_sub.trans p.sub_le)).trans
      ((d.bound a).mul (session_ok.L_sub.1.mono p.sub_le))

end PrintHere

namespace SlotHere

variable (h : SlotHere W a)
include h

omit [DeviceOK] in
lemma print (e : Here W (cal.macroOfStack k = a))
    (d : ExactRat model W ((k : ℝ) - cal.macroStack a)) : PrintHere W k := by
  refine ⟨h.congr (e.map Eq.symm), d.floor.congr (e.map fun ea => ?_)⟩
  rw [← ea, Calendar.stack_position, Nat.floor_natCast]

omit [DeviceOK] in
lemma base : PrintHere W (cal.macroStack a) :=
  h.print (.of_all (cal.macroOfStack_macroStack _)) .zrefl

lemma plate_cycle (e : Here W (|cal.macroOfCycle i - a| ≤ 1))
    (d : Comp (plan p) W (E := ℝ) ((i : ℝ) - cal.macroCycle a)) :
    PlateHere W (cal.label i) :=
  (h.cycle e d.zsub_exact).plate

lemma plate_stack (e : Here W (|cal.macroOfStack k - a| ≤ 1))
    (d : Comp (plan p) W (E := ℝ) ((k : ℝ) - cal.macroStack a)) :
    PlateHere W (cal.labelStack k) :=
  (h.stack e d.zsub_exact).plate

lemma stack_delta (e : Here W (|cal.macroOfStack k - a| ≤ 1))
    (d : Comp (plan p) W (E := ℝ) ((k : ℝ) - cal.macroStack a)) :
    Comp (plan p) W (E := ℝ) ((cal.stackCycle k : ℝ) - cal.macroCycle a) := by
  simpa only [Calendar.stackCycle_macroStack] using h.base.stack_delta
    (by simpa only [Calendar.macroOfStack_macroStack] using e) d

end SlotHere

end CPU

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
