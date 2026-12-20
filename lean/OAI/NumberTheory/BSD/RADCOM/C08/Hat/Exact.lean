module
public import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Degree
public import OAI.NumberTheory.BSD.RADCOM.C08.Hat.Web
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.SectionTask
public import OAI.NumberTheory.BSD.RADCOM.C08.Diagonal.PhaseTask
public import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Defs
import OAI.NumberTheory.BSD.RADCOM.C03.Loc.Loss.Generic
import OAI.NumberTheory.BSD.RADCOM.C08.Renew.Slice
import OAI.NumberTheory.BSD.RADCOM.C04.Slot.Cost
import OAI.NumberTheory.BSD.RADCOM.C08.Core.ActionBundle
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.CohLaw
import OAI.NumberTheory.BSD.RADCOM.C03.Slope.Transform

/-!
# Exact degree of the hat

We combine:
* upper bound by balanced degree and integrating step increments;
* lower bound from section asymptotics and fullness;
* growth lemma (coarse bound again by balanced degree) to
  transport to all widths.

Thus the hat is rational, has exact degree, and the degree loss on
evaluating sections tends to zero.
-/

public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.PhaseRF.HatBase
open Sheet Arr OAI.NumberTheory.HeckeWeil.AR Coh Renew Filter Topology

set_option linter.unusedSectionVars false

variable [EvalTheory] [ST.UpgradeService]
  [KernelTheory] [PrSlotTheory] [InputThm] [C08.CoreTheory] [C08.SectionTheory]
  [C08.PhasePriceTheory] [C08.SectionDiagTheory] [TensorPressureTheory]
  {W : Coh} [W.Here] [W.Scaled] [W.TorComplete]
  {S : GoodSet} {G : QGroup}
  {R : Rotation (W.evalBase S) G} [R.rotor.Law] [R.rotor.HasTapes]
  {F : PhaseRF W S G} (h : F.HatBase R) {B : Box} {P : Profile G}
  (m : F.Mark B P) {A : W.C.Ob} {X : W.G.Cut} (c : R.rotor.action.Code A X)
include h m

local notation "Φ" => R.rotor.action
local notation "Dₚ" => F.PS B P
local notation "U" => F.hat R B P
local notation "T" => track F P
local notation "Y" => R.rotor.action.tr A X
local notation "r" => F.fam.ρ
open MeasureTheory

include c

theorem bound_hat (w) {D} (d : W.Bundle D) (e : W.η.ob D = W.η.ob A)
    (reg : W.Reg (Dₚ w * D) (U w A X))
    {g} (b : Bounds T D Y g) :
    W.deg (Dₚ w * D) (U w A X) ≤ len X * W.d (Dₚ w) + r * ∫ z, g z * P z ∂kappa G := by
  have s := h.web m c w
  rw [← e] at s
  exact s.degree (h.size_endpoint m w) (h.len_hat m c w) d reg (h.reg_endpoint m w) b

omit h m in
theorem bounds_nat (T' : Track G) :
    Bounds T' A Y (fun z => z.R * W.deg A X) where
  targets := c.core.continuous
  continuous := Z.continuous_R.mul continuous_const
  bound z _ := ⟨(c.tr z).reg,(c.deg_tr z).le⟩

theorem upper (w) (reg : W.Reg (Dₚ w * A) (U w A X)) :
    W.deg (Dₚ w * A) (U w A X) ≤ len X * W.d (Dₚ w) + W.deg A X * (r * P.comass) := by
  apply (h.bound_hat m c w c.bundle rfl reg (bounds_nat c T)).trans
  simp_rw [mul_comm _ (W.deg A X), mul_assoc, integral_const_mul, Profile.comass]
  exact le_of_eq (by ring)

omit c in
theorem gen :
    ∀ᶠ v : ℝ in atTop, (W.D (Dₚ v)).H 0 ≤ W.d (Dₚ v) := by
  filter_upwards [h.rf.eventually_epi_eval B] with v ev
  have vb := h.rf.valid
  have o := F.prExit_on B P v
  have e : (W.η.arr (F.prEval B P v)).Epi := by
    rwₒ [prEval, W.η.arr_compT]
    exact (W.η.epi_arrT (F.epi_prExit ..)).comp ev (by wt)
  have n := h.rf.neutral_T v
  refine (h.ps.bundle m.regular B v).good.feasible.H_le_iff.mpr ?_
  intro y hy
  change W.Reg (Dₚ v) y at hy
  simp only [Deg.score, D_deg, zero_mul, sub_zero]
  have p := PhaseRF.prEval_on vb B P v
  refine sub_nonneg.mp (le_trans ?_ (sub_nonneg.mp (qdeg_diff_mem p e n.bundle hy).1))
  rw [qdeg, n.eq, sub_nonneg]
  exact n.le (hy.comap n.bundle p)

local notation "reference" v:max => len X * W.d (Dₚ v) + W.deg A X * (r * P.comass)

theorem growth :
    Growth ((F.prSlot B P).right A) S B (fun v => U v A X)
      (fun v => reference v) where
  toFlowsIn := h.hat_flow m c
  invariant hp _ _ l := ((h.gather m c).invariant hp l).le
  rate := ⟨len X * (r * P.comass), fun u v => by
    have d := h.d_PS m u (v-u)
    rw [add_sub_cancel] at d
    dsimp only
    rw [d]
    ring⟩
  bounded := by
    refine ⟨-(W.deg A X * (r * P.comass)), ?_⟩
    filter_upwards [h.gen m] with v g
    intro a reg l
    have b := ((h.web m c v).balanced.mono l).coarse c.bundle reg
      (h.ps.bundle m.regular B v) c.neutral g
    dsimp only [Table.right]
    linear_combination b

omit c in
theorem intercept (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ v in atTop,
      ↑(v * P.comass + W.d (Dₚ 0) / r - ε : ℝ) ≤ R.rotor.price.cost v P := by
  have q := h.ps.recover h.isRF m.le 0
  rw [h.ps.charge m.regular, show F.intensity = _ from h.haar, Intensity.M_haar] at q
  filter_upwards [q.eventually (lt_mem_nhds (EReal.coe_lt_coe_iff.mpr
    (sub_lt_self _ he)))] with v hv
  change _ < F.h v P - ↑((v - 0) * P.comass : ℝ) at hv
  rw [sub_zero, h.h_eq_price _ m.lsc] at hv
  have l := (EReal.le_sub_iff_add_le (by simp [-EReal.coe_mul]) (by simp [-EReal.coe_mul])).mp hv.le
  rw [← EReal.coe_add, add_comm, ← add_sub_assoc] at l
  exact l

theorem asymp (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ v in atTop,
      (reference v) - ε ≤
        -W.deg (F.fam.T v * A) ((F.kernel v).masked R.rotor A X P) := by
  obtain ⟨w,l⟩ := R.rotor.section_diag.lower c (h.test_iff.mp m.toTest)
    (h.intercept m) (div_pos he h.ρ_pos)
  filter_upwards [eventually_ge_atTop w, eventually_ge_atTop 0] with v hv v0
  have b := l (h.input v) (hv.trans (le_max_left ..))
  rw [kernel_width, max_eq_left v0, kernel_ρ] at b
  have d := h.d_PS m 0 v
  rw [zero_add] at d
  rw [d]
  apply le_trans _ b
  apply le_of_eq
  have pos := h.ρ_pos
  field_simp
  ring

/-- Fundamental equality and vanishing loss. -/
theorem exact_hat (w) :
    W.Reg (Dₚ w * A) (U w A X) ∧
    W.deg (Dₚ w * A) (U w A X) = (reference w) ∧
    Tendsto (fun v => W.cutLoss (F.prEval B P v * A.id) (F.Γ R v A X) ⊥) atTop (𝓝 0) := by
  have s := h.gather m c
  have o v : F.prEval B P v * A.id :ₒ F.fam.T v * A ⟶ Dₚ v * A :=
    (PhaseRF.prEval_on h.rf.valid ..).mul (by wt)
  have vb v := (h.ps.bundle m.regular B v).mul c.bundle
  refine (h.growth m c).exact_of_approx s.hp (h.reg_evaluated m c)
    (fun _ l => s.inside l) (s.tendsto w)
    (fun v => W.cutLoss_nonneg (o v) (h.clear_gamma c v).reg (vb v).reg_bot)
    ?_ (h.upper m c w)
  intro ε he
  filter_upwards [h.asymp m c ε he] with v l
  dsimp only [Table.right, evaluated]
  rw [W.cutLoss_eq (o v), sup_bot_eq, ← Arr.ker, h.ker_eval_tensor m,
    (h.clear_gamma c v).eq, (vb v).deg_bot]
  unfold Kernel.masked at l
  rw [kernel_ker] at l
  linear_combination l

omit c in
theorem induces (w) : Induces Φ (Dₚ w) r P (U w) where
  bundle := h.ps.bundle m.regular B w
  pos := h.ρ_pos
  rank := h.rank_PS m w
  clear d := h.clear_hat m d w
  reg d := (h.exact_hat m d w).1
  length d := h.len_hat m d w
  deg d := (h.exact_hat m d w).2.1
  mono d e l := h.mono_hat m d e l w
  inf d e := h.inf_hat m d e w
  sup d e := h.sup_hat m d e w
  dist_eq d e := h.dist_hat m d e w
  map d e i := h.map_hat m d e i w
  right d e := h.right_hat m d e w
  bound d b e reg _ hg g := h.bound_hat m d w b e reg ⟨d.core.continuous,hg,g⟩

theorem stable :
    ((F.prSlot B P).right A).Stable S (fun w => U w A X) where
  reg w := (h.exact_hat m c w).1
  map_eq hp _ _ l := (h.gather m c).invariant hp l

omit m c in
theorem induces_box (B w) : Induces Φ (F.fam.S B w) r B.profile (F.boxHat R B w) := by
  rw [← h.ps.PS_box]; exact h.induces (h.mark_box B) w

omit m in
theorem stable_box (B) :
    ((F.fam.right A).slot B).Stable S (fun w => F.boxHat R B w A X) := by
  have s := h.stable (h.mark_box B) c
  rw [h.ps.slot_box] at s
  exact s

end OAI.NumberTheory.BSD.RADCOM.PhaseRF.HatBase
