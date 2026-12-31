module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart.Wind
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.ChartExtension
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.RealArith

/-!
# Clock for the compact chamber, and Schwarzschild frame change

`capFrame` is the effective Jacobian of the clock on toric fields;
it remains bounded (on compact subintervals of the radial domain)
despite unbounded times, including derivatives in clock parameters.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart

set_option autoImplicit false

@[expose] public section
noncomputable section
open scoped VacuumCollapse.Extensions.Matrix RealArith

open Ax
open scoped Matrix ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise
sb_fix_matrix

variable (f : HarborClock)

def capFrame (p : V 4) : Mat 4 4 :=
  let d := 2 * f.mass / (srad p - 2 * f.mass)
  coframe (-f.a) (f.b * -f.a) p (-f.a * d) (f.b * -f.a * d)

lemma cap_eq :
    f.cap = wind (-f.a) (f.b * -f.a)
      (fun r => -f.a * efLog f.mass r)
      (fun r => f.b * -f.a * efLog f.mass r) := by
  funext p
  rw [HarborClock.cap, HarborClock.screw, HarborClock.past, tx_zero, sp_tx, wind]
  congr 2 <;> try rarith

variable {p : V 4}

private lemma good (h : 2 * f.mass < srad p) (A : ℝ) :
    ContDiffAt ℝ 1 (fun r => A * efLog f.mass r) (srad p) :=
  contDiffAt_const.mul (((efLog_cd h).of_le (by decide)).comp _
    (contDiffAt_const.prodMk contDiffAt_id))

lemma jac_cap (hp : 0 < srad p) (h : 2 * f.mass < srad p) :
    jacmat f.cap p = rotM (f.b * f.cap p 0) * capFrame f p := by
  rw [f.cap_time, cap_eq, jac_wind _ _ hp (good f h _) (good f h _),
    ((efLog_deriv h).const_mul _).deriv, ((efLog_deriv h).const_mul _).deriv]
  congr 2
  rarith

lemma capFrame_shift (p : V 4) (t : ℝ) :
    capFrame f (shiftT t p) = capFrame f p := by
  simp [capFrame, srad_shiftT, coframe_shift]

variable {g : FieldM}

lemma pull_cap (hp : 0 < srad p) (h : 2 * f.mass < srad p)
    (hg : ∀ q, srad q = srad p → ToricAt g q) :
    Coord.pullback f.cap g p = Rank.m.pull (capFrame f p) (g p) := by
  change Rank.m.pull (jacmat f.cap p) (g (f.cap p)) = _
  rw [cap_eq, pull_wind_m _ _ hp (good f h _) (good f h _) hg,
    ((efLog_deriv h).const_mul _).deriv, ((efLog_deriv h).const_mul _).deriv]
  rfl

lemma toric_cap (hp : 0 < srad p) (h : 2 * f.mass < srad p)
    (hg : ∀ q, srad q = srad p → ToricAt g q) :
    ToricAt (Coord.pullback f.cap g) p := by
  let d := 2 * f.mass / (srad p - 2 * f.mass)
  refine toric_coframe (-f.a) (f.b * -f.a) (T := -f.a * d) (Z := f.b * -f.a * d) (hg p rfl)
    fun q hq => ?_
  rw [pull_cap f (by rwa [hq]) (by rwa [hq]) (fun x hx => hg x (hx.trans hq)), capFrame, hq]

lemma cd_capFrame {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞ω}
    {f : E → HarborClock} {q : E → V 4} {x : E}
    (ha : ContDiffAt ℝ n (fun x => (f x).a) x)
    (hb : ContDiffAt ℝ n (fun x => (f x).b) x)
    (hm : ContDiffAt ℝ n (fun x => (f x).mass) x)
    (hq : ContDiffAt ℝ n q x)
    (hp : 0 < srad (q x)) (h : 2 * (f x).mass < srad (q x)) :
    ContDiffAt ℝ n (fun x => capFrame (f x) (q x)) x :=
  let c := (contDiffAt_const (c := 2)).mul hm
  let d := c.div (((contDiffAt_srad hp).comp x hq).sub c) (sub_pos.mpr h).ne'
  cd_coframe ha.neg (hb.mul ha.neg) hq hp (ha.neg.mul d) ((hb.mul ha.neg).mul d)

/-! ## Schwarzschild -/

open Kerr

private lemma change_quad (A k d v w x y P : ℝ) (ha : A^2 = 1) (hd : (1 - k)*d = k) :
    let t := A * v + A * d * x
    let s := A * w + A * d * y;
    -(t*s) + P + k * (t*s) + d * (x*y) =
      -(v*w) + P + k * ((v-x)*(w-y)) := by
  have e : (A * v + A * d * x) * (A * w + A * d * y) = (v+d*x)*(w+d*y) := by
    rarith [ha * ((v+d*x)*(w+d*y))]
  dsimp only
  rw [e]
  rarith [hd * (x*w + v*y + (d-1)*x*y)]

lemma capFrame_schw (A m : ℝ) (ha : A^2 = 1)
    (hp : 0 < srad p) (h : 2*m < srad p) :
    Rank.m.pull (capFrame ⟨A,0,m⟩ p)
      (eta 4 + (2*m / srad p) • square dt + (2*m / (srad p - 2*m)) • square (dr p)) =
      eta 4 + (2*m / srad p) • square (dt - dr p) := by
  simp only [capFrame, zero_mul]
  let d := 2*m / (srad p - 2*m)
  have e (v : V 4) : sp (coframe (-A) 0 p (-A * d) 0 *ᵥ v) = sp v := by
    have z : sp dt = 0 := by funext i; fin_cases i <;> rfl
    simp [coframe_mulVec, sp_add, sp_smul, z]
  refine bil_ext fun v w => (bil_pull _ _ _ _).trans ?_
  simp only [add_bil, smul_bil, square, bil_vecMulVec, sub_dotProduct,
    dt_dotProduct, coframe_radial, bil_eta, coframe_time]
  rw [e, e]
  refine change_quad (-A) (2*m / srad p) d _ _ _ _ _ (by rwa [neg_sq]) ?_
  rw [one_sub_div hp.ne', div_mul_eq_mul_div]
  unfold d
  rw [mul_div_cancel₀ _ (sub_pos.mpr h).ne']

lemma dt_sub_dr (p : V 4) : dt - dr p = tx 1 (-dir (sp p)) := by
  apply ext4
  · exact sub_zero _
  all_goals exact zero_sub _

lemma frame_unitClock [BLTheory] (h : 2 < srad p) :
    Rank.m.pull (capFrame unitClock p) (bl 0 p) = Align.schw p := by
  rw [bl_zero h]
  have hp : 0 < srad p := lt_trans (by norm_num) h
  have e := capFrame_schw 1 1 (by norm_num) hp (by rwa [mul_one])
  rw [mul_one, dt_sub_dr] at e
  exact e

lemma pull_unitClock [BLTheory] (h : 2 < srad p) :
    Coord.pullback unitClock.cap (bl 0) p = Align.schw p :=
  (pull_cap _ (lt_trans (by norm_num) h) (by simpa only [unitClock, mul_one])
    (fun _ _ => toric_bl ..)).trans (frame_unitClock h)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Chart
