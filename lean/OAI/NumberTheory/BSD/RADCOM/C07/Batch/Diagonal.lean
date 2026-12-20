module
public import OAI.NumberTheory.BSD.RADCOM.C07.Batch.Clip
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracCone
import OAI.NumberTheory.BSD.RADCOM.C07.A.FracBasic
import OAI.NumberTheory.BSD.RADCOM.C07.B.Cap
import OAI.NumberTheory.BSD.RADCOM.C03.Coh.Tensor

/-!
# Reading on the diagonal

For clipped cones the base score under diagonal shifts is the
integral of the wave(s). This uses the event fraction formula
in `VMark.PECTheory`, including the slot multiplier. Supports
move only on measured axes; all other diagonal factors cancel
by normalization.

-/

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace OAI.NumberTheory.BSD.RADCOM.Trials

open Sheet Pen Cones Eul
set_option linter.unusedSectionVars false

namespace Kit

variable {T : Tower} [T.Laws] [T.Levels] [T.Bridge]
  {W : Coh} [W.Coords] [W.Scaled] [W.TorComplete]
  {P : GoodSet} [W.RRegular P] {k : Kit T W P}
  {L : Arena T W P} {D : Finset Draw}
  [FrameLaw] [Coh.MarkerAPI] [Pen.Laws] [VMark.PECTheory]
  {a b : Ask} {A : Box}

open MeasureTheory

def factor (U : HMat ℕ) (t : Draw) : ℝ := U.diagonal t.y * U.diagonal t.z

/-- Allowable diagonal shifts; unmeasured axes fixed. -/
structure Shift (L : Arena T W P) (D : Finset Draw) (U : HMat ℕ) : Prop where
  mem : U ∈ L.fieldDom D
  diagonal : U.Diagonal
  fixed : ∀ i ∈ L.v.y \ eyes D, U.diagonal i = L.A.diagonal i

/-- Widths at measured pair. -/
structure Read (U : HMat ℕ) (t : Draw) (y z : ℚ) : Prop where
  y_nonneg : 0 ≤ y
  z_nonneg : 0 ≤ z
  left : U.diagonal t.y = (t.w.a : ℝ) + y
  right : U.diagonal t.z = (t.w.c : ℝ) + z

namespace Active
variable (h : k.Active L D)
include h

variable {U : HMat ℕ} {t : Draw} {y z : ℚ}

theorem shift_base : Shift L D (L.fieldPt D) :=
  ⟨h.field_mem, h.plays.field_dp.diag, fun _ hi => h.plays.field_at (Finset.mem_sdiff.mp hi).1⟩

theorem bump_shift (m : Shift L D U) (ht : t ∈ D) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Shift L D (U + t.bump y z) := by
  have g := h.plays.tuned ht
  have on {i} (hi : i ∈ fieldAxes L.v.y D) (r) :
      (toneAxis i r).Width (fieldAxes L.v.y D) :=
    ((HMat.Width.diagId _).mono (Finset.singleton_subset_iff.mpr hi)).rat_smul r
  have pos (i) {r} (hr : 0 ≤ r) : 0 ≤ toneAxis i r :=
    smul_nonneg hr (HMat.diagId_nonneg _)
  have diag (i r) : (toneAxis i r).Diagonal := (HMat.Diagonal.diagId _).rat_smul _
  refine ⟨(tail_domain ..).upper m.mem ((h.field_pd m.mem).width.add
    ((on g.y y).add (on g.z z))) (le_add_of_nonneg_right (add_nonneg (pos _ hy) (pos _ hz))),
    m.diagonal.add ((diag ..).add (diag ..)), fun i hi => ?_⟩
  have l : i ≠ t.y := fun e => (Finset.mem_sdiff.mp hi).2 (e.symm ▸ in_eyes ht)
  have r : i ≠ t.z := fun e => Finset.disjoint_left.mp h.plays.apart (Finset.mem_sdiff.mp hi).1
    (e.symm ▸ in_legs ht)
  simp [Draw.bump, toneAxis, HMat.diagonal_add, HMat.diagonal_rat_smul,
    HMat.diagonal_diagId, m.fixed i hi, l, r]

theorem bump_read (ht : t ∈ D) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    Read (L.fieldPt D + t.bump y z) t y z := by
  refine ⟨hy,hz,?_,?_⟩ <;>
    simp [Arena.fieldPt, Draw.bump, toneAxis, HMat.diagonal_add, HMat.diagonal_rat_smul,
      HMat.diagonal_diagId, h.plays.field_y ht, h.plays.field_z ht, t.y_ne_z, t.y_ne_z.symm]

theorem off_read (m : Read U t y z) {u : Draw} (ht : t ∈ D) (hu : u ∈ D)
    (hne : t ≠ u) (x w) : Read (U + u.bump x w) t y z := by
  have b : (u.bump x w).On u.supp :=
    (toneAxis_on u.y_supp x).add (toneAxis_on u.z_supp w)
  have eq {i} (hi : i ∈ t.supp) : (U + u.bump x w).diagonal i = U.diagonal i := by
    rw [HMat.diagonal_add, b.diagonal_eq_zero
      (Finset.disjoint_left.mp (h.compat ht hu hne) hi), add_zero]
  exact ⟨m.y_nonneg, m.z_nonneg, (eq t.y_supp).trans m.left, (eq t.z_supp).trans m.right⟩

theorem factorize (m : Shift L D U) :
    ∏ i ∈ fieldAxes L.v.y D, U.diagonal i =
      (∏ i ∈ L.v.y \ eyes D, L.A.diagonal i) * ∏ t ∈ D, factor U t := by
  rw [fieldAxes, Finset.prod_union h.plays.apart,
    ← Finset.prod_sdiff h.plays.eyes_sub, Finset.prod_congr rfl m.fixed,
    eyes, Finset.prod_image h.compat.y_inj, legs, Finset.prod_image h.compat.z_inj,
    mul_assoc, ← Finset.prod_mul_distrib]
  rfl

theorem mult_rest : k.mult L D = ∏ i ∈ L.v.y \ eyes D, L.A.diagonal i := by
  have c : (L.desk D).mult =
      (∏ i ∈ L.v.y \ eyes D, L.A.diagonal i) *
      ∏ t ∈ D, (L.A.diagonal t.y * (scan D).diagonal t.z) := by
    rw [Arena.desk, h.pec.mult h.dp (scan_dp D), one_mul, ← Finset.prod_sdiff h.plays.eyes_sub,
      eyes, Finset.prod_image h.compat.y_inj, legs, Finset.prod_image h.compat.z_inj,
      mul_assoc, ← Finset.prod_mul_distrib]
  rw [k.mult_passive, passive, W.r_mul, k.seat_rate h.compat, h.compat.spin_rate W, c,
    mul_assoc, ← Finset.prod_const, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

  refine (congrArg (_ * ·) (Finset.prod_eq_one ?_)).trans (mul_one _)
  intro t ht
  rw [(h.plays.each ht).coord, h.compat.scan_at ht, spinRate]
  have y : (t.w.a : ℝ) ≠ 0 := by exact_mod_cast t.w.a_pos.ne'
  have z : (t.w.c : ℝ) ≠ 0 := by exact_mod_cast t.w.c_pos.ne'
  field_simp

end Active

theorem rect_measure (A : Box) :
    volume.restrict (rect A) = volume.restrict A.cell.half := by
  change volume.restrict (Set.Ioo A.lo A.hi ×ˢ Set.Ico 0 A.h) =
    volume.restrict (Set.Ioc A.lo A.hi ×ˢ Set.Ioc 0 A.h)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ico_ae_eq_Ioc]

theorem clip_integral {A B : Box} (c : A ≤ B) (e : Event) (H) :
    B.cell.integral ((clip A e).frac H) = ∫ x in A.cell.half, e.frac H x := by
  have sub : A.cell.half ⊆ B.cell.half := Cones.Cell.half_mono ⟨c, le_rfl⟩
  simp_rw [Cones.Cell.integral, clip, Event.frac_inf_box]
  rw [integral_indicator A.cell.measurableSet_half, Measure.restrict_restrict A.cell.measurableSet_half,
    Set.inter_eq_self_of_subset_left sub]

def price (D : Finset Draw) (U : HMat ℕ) (i : ℕ) :=
  cap (U.diagonal i) (U.diagonal (mate D i))

theorem meas_price (D U i) : Measurable (price D U i) := by
  unfold price cap harm
  fun_prop

namespace Active
variable (h : k.Active L D)
include h
variable {U : HMat ℕ}

theorem diagonal (m : Shift L D U) {e} (he : Small L.B D e) (c : A ≤ L.B)
    {f} (eqn : ∀ x ∈ L.B.cell.half, (∏ t ∈ D, factor U t) * e.frac (price D U) x = f x) :
    Shadow A (k.scale L D (clip A e) ∅ U) f := by
  have g : (fun x => (∏ t ∈ D, factor U t) * e.frac (price D U) x) =ᵐ[volume.restrict A.cell.half] f :=
    (ae_restrict_mem A.cell.measurableSet_half).mono fun _ hx =>
      eqn _ (Cones.Cell.half_mono (show A.cell ≤ L.B.cell from ⟨c,le_rfl⟩) hx)
  constructor
  · rw [IntegrableOn, rect_measure]
    exact ((he.valid.integrableOn_frac (fun i _ => meas_price D U i)
      (A.cell.measure_half_lt_top volume)).const_mul _).congr g
  · have y : Small L.B D (clip A e) := .inf he (.box c)
    rw [rect_measure, ← integral_congr_ae g, integral_const_mul,
      h.scale_base y m.mem, h.eventCuts.rank y.valid ⟨h.field_pd m.mem,m.diagonal⟩,
      one_mul, clip_integral c]
    change _ * ((∏ i ∈ fieldAxes L.v.y D, U.diagonal i) * _) = _
    rw [h.factorize m, ← h.mult_rest, mul_assoc (k.mult L D), inv_mul_cancel_left₀ h.mult_pos.ne']
    rfl

theorem wave (ha : a.Live L.B D) {y z} (r : Read U a.t y z) {x} (hx : x ∈ L.B.cell.half) :
    factor U a.t * a.cone.frac (price D U) x = a.wave y z x := by
  have a₀ : 0 < (a.t.w.a : ℝ) := by exact_mod_cast a.t.w.a_pos
  have c₀ : 0 < (a.t.w.c : ℝ) := by exact_mod_cast a.t.w.c_pos
  have l : (a.t.w.a : ℝ) ≤ U.diagonal a.t.y := by
    rw [r.left]; exact le_add_of_nonneg_right (by exact_mod_cast r.y_nonneg)
  have r' : (a.t.w.c : ℝ) ≤ U.diagonal a.t.z := by
    rw [r.right]; exact le_add_of_nonneg_right (by exact_mod_cast r.z_nonneg)
  have ap := a₀.trans_le l
  have cp := c₀.trans_le r'
  have p : price D U a.t.y = cap (U.diagonal a.t.y) (U.diagonal a.t.z) := by
    rw [price, h.compat.mate_y ha.mem]
  have pos : 0 < price D U a.t.y x.1 := by rw [p]; exact cap_pos ap cp _
  rw [Ask.cone, Event.frac_singleton (show a.test.s = {a.t.y} from rfl) pos]
  have bd : a.test.price.q x / price D U a.t.y x.1 ≤ 1 := by
    rw [div_le_one pos]
    change max (a.e - a.l * x.2) 0 ≤ _
    refine max_le ((sub_le_self _ (mul_nonneg ?_ hx.2.1.le)).trans ?_) pos.le
    · exact (Real.exp_pos _).le.trans ha.legal.slope
    rw [p]
    exact (ha.legal.fit_tail ((half_lt_self a₀).le.trans l) ((half_lt_self c₀).le.trans r')
      (Band.oc_subset_cc hx.1)).le

  rw [factor, min_eq_right bd, div_eq_mul_inv, p, cap_inv ap cp, Ask.wave, ← r.left, ← r.right]
  change _ = _ * (a.test.price.q x / Real.exp x.1)
  field_simp

theorem two_frac (ha : a.Live L.B D) (hb : b.Live L.B D) (hne : a.t ≠ b.t) (F x) :
    (two a b).frac F x = a.cone.frac F x * b.cone.frac F x := by
  have valid {a : Ask} (hx : a.Live L.B D) : a.cone.Valid L.B {a.t.y} := by
    rintro _ rfl
    exact Cones.Test.valid_const (Finset.Subset.refl _) hx.legal.slope
  exact (valid ha).frac_disjoint (valid hb) (Finset.disjoint_singleton_left.mpr
    (by simpa using mt (h.compat.y_inj ha.mem hb.mem) hne))

omit h

theorem mono_wave (g : k.Active L {a.t}) (ha : a.Live L.B {a.t}) (c : A ≤ L.B) :
    MonoWave A (L.fieldPt {a.t}) (k.scale L {a.t} (clip A a.cone) ∅) a := by
  intro y z hy hz
  refine g.diagonal (g.bump_shift g.shift_base ha.mem hy hz) (.cone ha) c ?_
  intro x hx
  rw [Finset.prod_singleton]
  exact g.wave ha (g.bump_read ha.mem hy hz) hx

theorem stereo (g : k.Active L {a.t,b.t}) (ha : a.Live L.B {a.t,b.t}) (hb : b.Live L.B {a.t,b.t})
    (hne : a.t ≠ b.t) (c : A ≤ L.B) :
    Stereo A (L.fieldPt {a.t,b.t}) (k.scale L {a.t,b.t} (clip A (two a b)) ∅) a b := by
  intro y z u v hy hz hu hv
  refine g.diagonal (g.bump_shift (g.bump_shift g.shift_base ha.mem hy hz) hb.mem hu hv)
    (show Small _ _ (two a b) from .inf (.cone ha) (.cone hb)) c ?_
  intro x hx
  rw [Finset.prod_pair hne, g.two_frac ha hb hne, mul_mul_mul_comm,
    g.wave ha (g.off_read (g.bump_read ha.mem hy hz) ha.mem hb.mem hne u v) hx,
    add_right_comm, g.wave hb
      (g.off_read (g.bump_read hb.mem hu hv) hb.mem ha.mem hne.symm y z) hx]

end Active
end Kit
end OAI.NumberTheory.BSD.RADCOM.Trials
