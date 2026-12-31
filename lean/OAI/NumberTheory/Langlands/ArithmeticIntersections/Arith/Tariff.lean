module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Wires
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Degree
public import OAI.NumberTheory.Langlands.WireSys.Quoted
public import OAI.NumberTheory.Langlands.Degree.Win
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Exchange
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.WireSys.AttainedSub
import OAI.NumberTheory.Langlands.WireSys.TariffAttain
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.RankPP.RankLip

/-!
# The arithmetic tariff

On neutral wires, negative degree smoothed by metric penalty gives our
tariff. Here we assume density and cylindrical HN compatibility for
single-target tilts, and deduce monotonicity of degree under direct/inverse
images by integral arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac

variable (R : Arith) [R.Coherent] [R.NeutralTensor]

def levy (t : ℝ) {X : R.N} (x : R.wires.pred X) : ℝ :=
  (R.ofN X).degree.levy t x

def win (t : ℝ) {X : R.N} (x : R.wires.pred X) (r : ℝ) : R.wires.pred X :=
  (R.ofN X).degree.win t x r

omit [R.NeutralTensor] in
lemma wireDeg_nonpos' (X : R.N) : ∀ x, (R.ofN X).degree x ≤ 0 :=
  (R.neutral_ofN X).nonpos

omit [R.NeutralTensor] in
lemma wireDeg_top' (X : R.N) : (R.ofN X).degree ⊤ = 0 := by
  refine le_antisymm (R.wireDeg_nonpos' _ _) ?_
  have h := (R.ofN X).deg_le_d_top
  rw [(R.neutral_ofN X).deg, EReal.coe_zero] at h
  exact h

lemma levy_zero_iff (t : ℝ) {X : R.N} (x : R.wires.pred X) :
    R.levy t x = 0 ↔ R.wireDeg x = 0 :=
  (R.ofN X).degree.levy_zero_iff (R.wireDeg_nonpos' _) t x


structure Pricing : Prop where
  win (t : ℝ) (Y : R.N) {X : R.N} (x : R.wires.pred X) (r : ℝ) :
    R.win t (R.wires.ten.lcyl Y x) r = R.wires.ten.lcyl Y (R.win t x r)

lemma wireDeg_map {X Y : R.N} (g : Mor X Y) (x : R.wires.pred X) :
    R.wireDeg x ≤ R.wireDeg (R.wires.map g x) := by
  have h := ((R.ofN X).integral_map (R.ofN Y) (R.nObj.map g)).exchange x ⊥
  have hb : (R.ofN Y).d ⊥ = 0 := (R.ofN Y).degree.bot
  rw [hb, add_zero, sup_bot_eq] at h
  exact h.trans (add_le_of_nonpos_right (R.wireDeg_nonpos' _ _))

lemma wireDeg_pre {X Y : R.N} (g : Mor X Y) (y : R.wires.pred Y) :
    R.wireDeg y ≤ R.wireDeg (R.wires.pre g y) := by
  have h := ((R.ofN X).integral_map (R.ofN Y) (R.nObj.map g)).exchange ⊤ y
  have hb : (R.ofN X).d ⊤ = 0 := R.wireDeg_top' X
  rw [hb, zero_add, top_inf_eq] at h
  exact h.trans (add_le_of_nonpos_left (R.wireDeg_nonpos' _ _))

lemma levy_map {X Y : R.N} (g : Mor X Y) (x) (t) :
    R.levy t (R.wires.map g x) ≤ R.levy t x :=
  (R.ofN X).degree.levy_contract (R.ofN Y).degree (R.wires.map g) (R.wireDeg_map g)
    (R.wires.dist_map g) t x

lemma levy_pre {X Y : R.N} (g : Mor X Y) (y) (t) :
    R.levy t (R.wires.pre g y) ≤ R.levy t y :=
  (R.ofN Y).degree.levy_contract (R.ofN X).degree (R.wires.pre g) (R.wireDeg_pre g)
    (R.wires.dist_pre g) t y

lemma levy_iso {X Y : R.N} (e : IsoA X Y) (x) (t) :
    R.levy t (R.wires.map e.hom x) = R.levy t x := by
  apply le_antisymm (R.levy_map ..)
  simpa using R.levy_map e.inv (R.wires.map e.hom x) t

namespace Pricing
variable {R} (h : R.Pricing)
include h

lemma levy_lcyl (t : ℝ) (Y : R.N) {X : R.N} (x : R.wires.pred X) :
    R.levy t (R.wires.ten.lcyl Y x) = R.levy t x * R.wires.mass Y := by
  have hr (x : R.wires.pred X) :
      rk (R.wires.ten.lcyl Y x) = rk x * R.wires.mass Y :=
    (R.wires.rk_lcyl ..).trans (mul_comm ..)
  refine Degree.levy_eq_mul _ (R.wireDeg_nonpos' _) (R.wireDeg_top' _)
    _ (R.wireDeg_nonpos' _) (R.wireDeg_top' _)
    (R.wires.mass_nonneg _) (hr x) (fun t r _ ↦ ?_) t
  exact (congrArg rk (h.win t Y x r)).trans (hr _)

lemma levy_cyl (t : ℝ) (Y : R.N) {X : R.N} (x : R.wires.pred X) :
    R.levy t (R.wires.ten.cyl Y x) = R.levy t x * R.wires.mass Y :=
  (R.levy_iso (tBraid X Y) _ _).symm.trans (h.levy_lcyl ..)

def fees (t : ℝ) : R.wires.Fees where
  fee := (R.ofN _).degree.fee (R.wireDeg_nonpos' _) (R.wireDeg_top' _) t
  map_le f x := R.levy_map f x t
  pre_le f y := R.levy_pre f y t
  cyl := h.levy_cyl t


variable [R.IsDense]

/-- The arithmetic quoted tariff. -/
def quoted : R.wires.Quoted where
  fees := h.fees
  anti x := Degree.anti_levy _ (R.wireDeg_nonpos' _) x
  temper x := (R.ofN _).degree.temper_levy x
  decay {X} x := Degree.decay_levy _ (R.wireDeg_nonpos' _) x (by
    intro ε hε
    obtain ⟨y, ⟨U, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp ((R.ofN X).dense x) ε hε
    exact ⟨_, ((EReal.bot_lt_coe _).trans_le ((R.ofN X).deg_le_d_fiber U)).ne', hd⟩)
  win := R.win
  strategy t _ x := Degree.strategy _ (R.wireDeg_nonpos' _) (R.wireDeg_top' _) t x
  win_lcyl t Y _ x r _ := h.win t Y x r
  quote t _ x := Degree.quote _ (R.wireDeg_nonpos' _) (R.wireDeg_top' _) t x
  win_bound t s _ x := (R.ofN _).degree.levy_win_bound t s x

lemma quoted_win (t : ℝ) {X : R.N} (x : R.wires.pred X) (r : ℝ) :
    h.quoted.win t x r = R.win t x r := rfl

lemma quoted_fee (t : ℝ) {X : R.N} (x : R.wires.pred X) :
    (h.quoted.fees t).fee x = R.levy t x := rfl

omit [R.IsDense] in
/-- Descent on clear cuts follows from generic attainment and pricing. -/
lemma clear_descend [R.wires.Attained]
    {X Y : R.N} (hY : 0 < R.wires.mass Y) {x : R.wires.pred (X ⊗ₒ Y)} (hc : R.wireDeg x = 0) :
    ∃ y : R.wires.pred X, R.wireDeg y = 0 ∧
      dist (R.wires.ten.cyl Y y) x * R.wires.mass Y ≤ R.wires.replicaDist x x := by
  let W := (h.fees 0).clear
  have : W.sys.Attained := (h.fees 0).attainClosed_clear.attained
  let x' : W.sys.pred (X ⊗ₒ Y) := ⟨x, (R.levy_zero_iff 0 x).mpr hc⟩
  obtain ⟨y,hy⟩ := W.sys.descend (by rw [W.incl.mass_eq]; exact hY) x'
  rw [W.incl.mass_eq] at hy
  exact ⟨W.incl y, (R.levy_zero_iff 0 _).mp y.property, hy⟩

end Pricing

lemma wireDeg_win {X : R.N} (t : ℝ) (x : R.wires.pred X) (r : ℝ) :
    R.wireDeg (R.win t x r) ≠ ⊥ :=
  (R.ofN X).degree.win_ne_bot t x r

lemma wireDeg_scale {X : R.N} {x y : R.wires.pred X} {s : ℝ}
    (h : ∀ t, R.levy t x = R.levy (t+s) y) :
    R.wireDeg y = ↑(Real.exp s) * R.wireDeg x := by
  have he (t) : (R.ofN X).degree.levy (t-s) x = (R.ofN X).degree.levy t y := by
    simpa only [sub_add_cancel, levy] using h (t-s)
  have hl := (R.ofN X).degree.tendsto_neg_levy_shift x s
  simp_rw [he] at hl
  exact tendsto_nhds_unique ((R.ofN X).degree.tendsto_neg_levy _) hl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
