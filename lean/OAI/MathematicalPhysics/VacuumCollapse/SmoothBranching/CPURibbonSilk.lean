module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonFactory
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPU.CbLowPass
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CPURibbonHingeFactory
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Taylor.Taylor
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FilterAll

/-!
# Smoothing the face phase

We give the `Silk` operation used to pass from sharp raw faces to soft
ones. Take the finite-moment smoother (`low`, frozen clock), retaining
the prescribed jet exactly by a Taylor correction of the already
small error. This still comes from an internal operation on faces,
does not require choosing smoothing scales separately for each
derivative order, and needs no data about the arms besides the raw
phase and center. See the sharp/soft comparison in C.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

set_option autoImplicit false

noncomputable section

section
namespace CPU.Silk
open scoped Ultra.Grow
open Ultra Param Filter FacePatch
open scoped ContDiff FastInstances FastInstances.Normed

open SmoothBranching.Taylor

/-! Ordinary Taylor correction with uniform estimate on a small ball. -/

section
variable {n : ℕ} {p f : V 4 → ℝ} {x : V 4}

def correction (n : ℕ) (f : V 4 → ℝ) (x : V 4) : V 4 → ℝ :=
  fun y => cut n (fun z => f (x + z)) (-x + y)

theorem poly_correction : IsPoly n (correction n f x) := isPoly_cut.translate _

theorem correction_eq (hf : ContDiffAt ℝ n f x) : EqJet n (correction n f x) f x := by
  refine ⟨poly_correction.contDiffAt, hf, fun j hj => ?_⟩
  have hf' : ContDiffAt ℝ j (fun z => f (x + z)) 0 :=
    ContDiffAt.comp _ (by rw [add_zero]; exact hf.of_le (by exact_mod_cast hj))
      (contDiffAt_const.add contDiffAt_id)
  unfold correction
  rw [iteratedFDeriv_comp_add_left, neg_add_cancel, iterated_cut_zero hf' hj,
    iteratedFDeriv_comp_add_left, add_zero]

theorem bound (hp : IsPoly n p) (he : EqJet n p f x) (k : ℕ)
    {y : V 4} (hy : ‖y - x‖ ≤ 1/2) : jnorm k p y ≤ 2 * jnorm n f x := by
  have hc := jnorm_nonneg n f x
  apply jnorm_le_iff.mpr
  intro i _
  clear * - hp he hc hy
  by_cases hi : i ≤ n+1
  · induction hi using Nat.decreasingInduction generalizing y with
    | self =>
      rw [hp.iterated_zero (by simp), norm_zero]
      positivity
    | of_succ j hj ih =>
      let s := Metric.closedBall x (1/2)
      have hy' : y ∈ s := Metric.mem_closedBall.mpr (by rwa [dist_eq_norm])
      have hd := (convex_closedBall x (1/2)).norm_image_sub_le_of_norm_fderiv_le
        (𝕜 := ℝ) (f := iteratedFDeriv ℝ j p)
        (fun z _ => hp.contDiffAt.differentiableAt_iteratedFDeriv (WithTop.coe_lt_top _))
        (fun z hz => by
          rw [norm_fderiv_iteratedFDeriv]
          exact ih (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.mp hz))
        (Metric.mem_closedBall_self (by norm_num)) hy'
      have hj' := Nat.le_of_lt_succ hj
      refine (norm_le_norm_sub_add _ (iteratedFDeriv ℝ j p x)).trans ?_
      refine (add_le_add hd (d := jnorm n f x) ?_).trans ?_
      · rw [he.eq j hj']; exact iteratedFDeriv_le_jnorm hj'
      · have := mul_le_mul_of_nonneg_left hy hc
        linarith only [this]
  · rw [hp.iterated_zero (by omega), norm_zero]
    positivity

end

/-! Freeze the clock, which determines which low-pass operator to use.
Internally the operation in fact takes the scale as an ordinary real input. -/

local notation "yc" => Budget.level YY

abbrev still (h : Hy ℝ) : Clock := ⟨fun _ => Y, fun _ => h⟩

theorem still_ok (h : Hy ℝ) (ht : Huge TicketLvl h⁻¹) : @ClockOK (still h) := by
  let := still h
  have hp : Ev (0 < h) := ht.pos.mono fun hi => inv_pos.mp hi
  refine ⟨.of_forall (fun _ => le_rfl), .of_forall contDiff_const,
    hp.mono (fun hi _ => hi), fun _ => ht, ?_, ?_⟩
  · intro _ t u ha _
    exact ⟨ha, by change h / h - 1 ≺[powb] 1; ugrow [hp]⟩
  · intro _ t n _ _ hn
    have he : Ev (iteratedDeriv n hc t = 0) := by
      filter_upwards [hn] with i hn
      change iteratedDeriv n (fun _ => h) t = _
      simp [iteratedDeriv_const, hn.ne']
    ugrow [he]

local notation "p" => b0 / 40

def pre : Hy (ℝ → (V 4 → ℝ) → V 4 → ℝ) :=
  fun h f => letI := still h; low p f

theorem pre_eq (h : Hy ℝ) (f : Hy (V 4 → ℝ)) :
    letI := still h
    @Eq (Hy (V 4 → ℝ)) (pre h f) (low p f) := by
  unfold pre low full lowScale
  rfl

@[instance_reducible] def recipe : Silk :=
  ⟨fun h f x => pre h f - correction J (pre h f - f) x⟩

local notation "d" => ((400:ℝ) * A)

private theorem order : Ev (J ≤ 2*J) := .of_forall (by omega)

private theorem pos : 0 < p := by unfold b0; positivity

private theorem std : Std 1200 d := (std_giant (by decide)).map (fun n => (400:ℝ) * n)

private theorem margin : Ev (d ≤ J * p) :=
  ((std.map (· / p)).lt_giant_real (l := 1800) (by decide)).mono
    fun hi => (div_le_iff₀ pos).mp hi.le

private theorem hpos [Scale] (hok : Scale.Ok) : hh ^ d ≺[sub] 1 :=
  hok.strict_rpow (std.mono (by decide))
    (.of_forall (mul_pos (by norm_num) (Nat.cast_pos.mpr (giant_pos _))))

structure Delivered [Scale] (f g : Hy (V 4 → ℝ)) (x : Hy (V 4)) : Prop where
  typed : OnPatch YY x fun y : Hy (V 4) => Ev (ContDiffAt ℝ ∞ g y) ∧ Typed p 0 g y
  gap : OnPatch YY x fun y => JetAt sub J (hh ^ d) (g - f) y

section
open scoped FilterAll
variable [Scale]

private theorem toJet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Hy (E → F)} {x : Hy E} {n : Hy ℕ}
    (h : JetAt yc n 1 f x) : Jet n 0 0 f x :=
  Jet.zero_iff.mpr (by simpa only [Real.rpow_zero] using h.mono_budget level_le_sub)

variable {f g : Hy (V 4 → ℝ)} {x : Hy (V 4)}

private theorem low_deliver [Clock] [ClockOK] [CbLow]
    (ha : ∀ t : Hy ℝ, Alive t)
    (hf : OnPatch YY x (JetAt yc (2*J) 1 f)) :
    Delivered f (low p f) x := by
  have atY (y : Hy (V 4)) : LowAt p y ℝ :=
    low_at (.const p) (.of_forall pos) (ha _)
  constructor
  · refine hf.patch.mono fun y hy => ⟨(low_cd p f).mono (fun h => h.contDiffAt),
      (atY y).typed ?_ ?_⟩
    · exact fun z hz => (hy.halo hz.tiny).cd.mono fun h => h.continuousAt
    · exact fun z hz => (toJet (hy.halo hz.tiny)).val
  refine hf.patch.mono fun y hy => ?_
  have err := (atY y).jet_error (J_std.map (2 * ·)) (.const 0) (.of_forall pos.le)
    (fun z hz => toJet (hy.halo hz.tiny))
  have ok := (atY y).ok
  refine JetAt.of_iter (filter_all _ => ¡(err.1) |>.of_le (by exact_mod_cast ¡order)) ?_
  intro i hi
  apply (err.2 i (filter_all _ => ¡hi |>.trans ¡order)).trans
  apply ok.rpow_le
  filter_upwards [margin, hi] with _ m hi
  apply m.trans
  rw [le_sub_iff_add_le, zero_add, sub_zero, Nat.cast_mul, Nat.cast_ofNat, ← add_mul]
  exact mul_le_mul_of_nonneg_right (by rw [two_mul]; gcongr) pos.le

variable [Fact Scale.Ok]

theorem Delivered.correct (h : Delivered f g x) :
    Delivered f (g - correction J (g - f) x) x ∧
      Ev (EqJet J (g - correction J (g - f) x) f x) := by
  let c : Hy (V 4 → ℝ) := correction J (g - f) x
  have he : Ev (EqJet J c (g - f) x) := h.gap.center.cd.mono fun hg => correction_eq hg
  have patch : OnPatch YY x (fun y : Hy (V 4) =>
      ∀ k : Hy ℕ, JetAt sub k (hh ^ d) c y) := by
    refine (OnPatch.ball (.const (1/2)) (.of_forall (half_pos one_pos))).mono fun y hy k => ?_
    refine JetAt.of_bound (B := 2 * jnorm J (g - f) x) ?_ ?_
    · simpa only [one_mul] using (Budget.Bound.const 2).mul h.gap.center.bound
    · exact filter_all _ => ⟨poly_correction.contDiffAt, bound poly_correction ¡he k ¡hy⟩
  refine ⟨⟨(h.typed.and patch).mono ?_, (h.gap.and patch).mono ?_⟩, ?_⟩
  · rintro y ⟨⟨cd, ht⟩, hy⟩
    refine ⟨cd.mono (fun h => h.sub poly_correction.contDiffAt),
      ht.sub (fun k _ => Jet.mono_p (Jet.zero_iff.mpr ((hy k).mono ?_)) (.of_forall pos.le))⟩
    simp only [Real.rpow_zero]
    exact (hpos (Fact.out)).bound
  · rintro y ⟨hy, hc⟩
    exact (hy.sub (hc J)).congr (.of_forall (Eventually.of_forall fun _ => sub_right_comm ..))
  · filter_upwards [he, h.typed.center.1] with i he hg
    have hj : EqJet J g g x := .refl (hg.of_le (WithTop.coe_le_coe.mpr le_top))
    have he' : EqJet J (g - c) (g - (g - f)) x := hj.sub he
    rwa [sub_sub_cancel] at he'

/-! We retain both levels of control: sharp low jets, soft high jets.
Complete the face (including the inverse comparison via `NearFace`). -/

theorem Delivered.sharp (h : Delivered f g x) {y : Hy (V 4)} (hy : ‖y - x‖ ≺[yc] 1)
    (hf : JetAt yc J 1 f y) : JetAt yc J 1 g y := by
  have hg : JetAt yc J 1 (g - f) y := by
    have he := h.gap.halo hy
    refine ⟨he.cd, ?_⟩
    have hl : jnorm J (g - f) y ≺[yc] 1 :=
      fun high => (hpos Fact.out) ((high.mono level_le_sub).trans he.bound)
    exact hl.bound
  exact (hg.add hf).congr (.of_forall (Eventually.of_forall fun _ => (sub_add_cancel ..).symm))

private theorem Delivered.result {F : Hy Face}
    (hf : Face.Raw F J)
    (h : Delivered F.phase g F.center) (he : Ev (EqJet J g F.phase F.center))
    (side : OnPatch YY (sp F.center) fun x : Hy (V 3) =>
      Ev (ContDiffAt ℝ ∞ F.side x) ∧
      ∀ k : Hy ℕ, Std YY k → JetAt yc k 1 F.side x) :
    let G : Hy Face := fun [UIdx] => {(F : Face) with phase := g}
    SoftFace G.complete ∧ NearFace G.complete F.complete d ∧
      Ev (jnorm J (g - F.phase) F.center = 0) := by
  intro G
  have jac : Ev (jacmat G.chart G.center = jacmat F.chart F.center) :=
    filter_all _ => HingeJet.jacmat_eq (HingeJet.chart (f := G) (g := F) rfl ¡he
      (.refl ¡((hf.side _ (small_self _)).cd))) (giant_pos _)
  have hg : Face.Raw G J := {
    center := hf.center
    side_center := hf.side_center
    side := hf.side
    phase := fun x hx => h.sharp hx (hf.phase _ hx)
    phase_center := by
      have hp : Ev (G.phase G.center = F.phase F.center) := he.mono fun e => e.value
      ugrow [hp, hf.phase_center]
    det := by
      have ee : Ev ((jacmat G.chart G.center).det = (jacmat F.chart F.center).det) :=
        jac.mono (congrArg Matrix.det)
      ugrow [ee, hf.det]
  }
  have wn := show Ev (0 ≤ p) from .of_forall pos.le
  refine ⟨hg.soft wn ?_ h.typed ?_, ?_, he.mono HingeJet.jzero⟩
  · exact .of_forall (by norm_num [b0])
  · exact side.mono fun x hx => ⟨hx.1, fun k hk => (toJet (hx.2 k hk)).mono_p wn⟩
  · refine NearFace.mk_of_phase hg.sharp hf.sharp (hpos Fact.out) ?_
      (h.gap.mono fun _ j => j.of_le (gap_lt_J.mono le_of_lt)) ?_
    · change ‖F.center - F.center‖ ≲[sub] _
      simp only [sub_self, norm_zero]
      ugrow []
    · refine OnPatch.one.mono fun x _ => ?_
      change JetAt _ _ _ (F.side - F.side) _
      simp only [sub_self]
      exact JetAt.zero

end

attribute [local instance] recipe

private theorem OK_recipe [CbLow] : @Silk.OK recipe where
  success := by
    intro _ hok ht h hh' hp f hf side
    let := still h
    have hc : hh⁻¹ ≲[yc] h⁻¹ := by ugrow [hh']
    have tiny := ht.of_le_level (hc.mono (Budget.level_mono YY_le_TicketLvl))
      (hp.mono (fun hi => inv_pos.mpr hi))
    have : ClockOK := still_ok _ tiny
    have alive (t : Hy ℝ) : Alive t := ⟨hok, late_Y, hh'.2, hh'.1⟩
    have : Fact Scale.Ok := ⟨hok⟩
    have delivered : Delivered f.phase (pre h f.phase) f.center := by
      rw [pre_eq h f.phase]
      exact low_deliver alive (.of_jet hf.phase)
    obtain ⟨delivered', e⟩ := delivered.correct
    exact delivered'.result (hf.mono order) e side

end CPU.Silk
end

public section

namespace Assembly.Main

open CPU

@[instance_reducible]
def silk : Silk := Silk.recipe

scoped instance : Silk := silk

scoped instance [CbLow] : Silk.OK := Silk.OK_recipe

end Assembly.Main

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
