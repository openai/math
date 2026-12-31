module

public import OAI.NumberTheory.Langlands.BlochKato.Spring.Transfer
import OAI.NumberTheory.Langlands.BlochKato.Spring.Paired.Center
import OAI.NumberTheory.Langlands.BlochKato.Joint.Sheet.Recovery
import OAI.NumberTheory.Langlands.BlochKato.Section.Ribbon

/-!
# Cone limits and uniform bounds under twisting

On a regular cell the residual converges as both widths grow at bounded
ratio. We will also need one side of the bound uniformly under all twists
of degrees bounded below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Spring

open Filter Topology
open scoped NNReal ENNReal

open Joint Section Section.Fam
variable {D : DivSys} {F : Fam D}

namespace Twist

variable [F.Sound] [AxisAPI]
  [Degree.EnergyAPI.{0}] [Degree.GridAPI.{0}]
  (stage : StageOK F) (M : F.Model) {x y : F.Generic}
  (k : F.Cell x y)
include stage k

abbrev page := (fixed stage M).page k.left k.right k.le

lemma mild : (page stage M k).mild := (fixed stage M).mild k.left k.right k.le

lemma diag : Tendsto (fun t => M.resid x y (fun _ => t)) atTop (𝓝 (M.chiOn x y)) :=
  ((fixed stage M).estimate k.left k.right k.le).limit

lemma limit (C) : Tendsto (M.resid x y) (growing C) (𝓝 (M.chiOn x y)) := by
  obtain ⟨W,e⟩ := stage (page stage M k)
  have m := mild stage M k
  have fin (i) : (W.A i).Finite :=
    ne_of_eq_of_ne (e.energy i) ((fixed stage M).axis_energy k.left k.right k.le i).ne
  have rise (i) : Tendsto (fun w : Width => w i) (growing C) atTop := by
    refine tendsto_atTop.mpr fun a => (eventually_ge_atTop (fun _ : Bool => a)
      |>.filter_mono inf_le_left).mono fun w h => h i
  refine ((e.mild m).limit_box fin
    ((diag stage M k).congr (e.diag m))
    false (rise false) (rise true) C ?_).congr (fun w => (e.residue m w).symm)
  exact mem_of_superset (mem_inf_of_right (mem_principal_self _))
    (fun _ h => ⟨h false,h true⟩)

omit stage k [Degree.EnergyAPI] [Degree.GridAPI] in
private lemma charge (d) {z} (g : F.Good z) (i) :
    ((twist d M).charge i z).toReal = (M.charge i z).toReal + D.deg d i * rk z := by
  rw [← EReal.coe_eq_coe_iff, F.ax.good_charge _ _ g, EReal.coe_add,
    F.ax.good_charge _ _ g]
  exact Model.charge_twist _ _ _ g.1

lemma charges (d : D) :
    (twist d M).chargesOn x y = M.chargesOn x y + (rk y - rk x) • D.deg d := by
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Model.chargesOn]
  rw [charge M d (page stage M k).left, charge M d (page stage M k).right]
  ring

omit stage k [AxisAPI] [Degree.EnergyAPI] [Degree.GridAPI] in
private lemma growing_add (v : Width) :
    Tendsto (fun t => (fun _ => t) + v) atTop (growing 2) := by
  refine tendsto_inf.mpr ⟨tendsto_atTop.mpr (fun w => ?_), tendsto_principal.mpr ?_⟩
  · exact eventually_all.mpr fun i => (eventually_ge_atTop (w i - v i)).mono
      fun t h => sub_le_iff_le_add.mp h
  · exact eventually_all.mpr fun i => (eventually_ge_atTop (v i - 2*v (!i))).mono
      fun t h => show t + v i ≤ 2 * (t + v (!i)) by linarith

lemma chi (p : D.pr) :
    (twist (p:D) M).chiOn x y = M.chiOn x y +
      ↑((rk y - rk x) * quad (D.deg p) + polar (D.deg p) (M.chargesOn x y)) := by
  refine tendsto_nhds_unique (diag stage _ k) ?_
  let c := (rk y - rk x) * quad (D.deg p) + polar (D.deg p) (M.chargesOn x y)
  have l := (EReal.continuousAt_add (p := (M.chiOn x y,c)) (by simp) (by simp)).tendsto.comp
    (((limit stage M k 2).comp (growing_add (D.deg p))).prodMk_nhds tendsto_const_nhds)
  apply l.congr
  intro t
  simp only [Function.comp_apply, Model.resid, F.ax.hilb_twist_pr,
    sub_eq_add_neg, add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
  congr 2
  simp [c, Model.poly, charges stage M k, polar, quad]
  ring

private abbrev tab (M : F.Model) := tablet M 1

private lemma loss {W} (e : (page stage M k).Stages W) (t) :
    W.G.L t = (tab M).call x y t - (tab M).ask x t y := by
  have echo : Echo (tab M) (W.D 1 one_pos) := e.combo (l := 1) one_pos
  unfold Call.L Sheet.G
  rw [echo.call, echo.total]
  rfl

private lemma shift {W} (e : (page stage M k).Stages W) (d)
    {Z} (f : (page stage (twist d M) k).Stages Z) (t) :
    Z.G.L t = W.G.L (t + (D.deg d false + D.deg d true)) := by
  rw [loss stage _ k e, loss stage _ k f]
  have eq (z) (g : F.Good z) :
      (tab (twist d M)).ask x t z =
        (tab M).ask x (t + (D.deg d false + D.deg d true)) z := by
    simp only [tab,Raw.Tablet.ask, bill, show (1:Weight).a = 1 from rfl,
      show (1:Weight).b = 1 from rfl]
    rw [charge M d g, charge M d g, charge M d (page stage M k).left,
      charge M d (page stage M k).left]
    ring
  rw [eq y (page stage M k).right]
  congr 1
  exact congrArg sSup (Set.image_congr (fun z g => eq z g.1))

lemma uniform (K : Width) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ d, K ≤ D.deg d →
      (twist d M).chiOn x y ≤ (twist d M).resid x y (fun _ => t) + ↑ε := by
  obtain ⟨W,e⟩ := stage (page stage M k)
  obtain ⟨p,_,l⟩ := Call.Finite.limit (e.mild (mild stage M k))
  obtain ⟨a,h⟩ := eventually_atTop.1 (l.eventually
    (Ioo_mem_nhds (sub_lt_self p he) (lt_add_of_pos_right p he)))
  filter_upwards [eventually_ge_atTop ((a - K false - K true)/2)] with t ht d hd
  obtain ⟨Z,f⟩ := stage (page stage (twist d M) k)
  refine le_of_tendsto (diag stage (twist d M) k) ?_
  filter_upwards [eventually_ge_atTop t] with u hu
  have m := mild stage (twist d M) k
  change (page stage (twist d M) k).resid _ ≤ (page stage (twist d M) k).resid _ + _
  rw [f.diag m,f.diag m,← EReal.coe_add,EReal.coe_le_coe_iff]
  have bound := (Z.crosses one_pos 0).anti (f.mild m) hu
  rw [Call.adj, Call.adj, Z.res_diag, mul_one] at bound
  suffices tail : Z.G.P (2*u) - Z.G.P (2*t) ≤ 2*ε by linarith only [tail,bound]
  rw [Call.P_slice, funext (shift stage M k e d f),
    intervalIntegral.integral_comp_add_right, ← Call.P_slice]
  have h' : a ≤ 2*t + (D.deg d false + D.deg d true) := by linarith [hd false,hd true]
  have h'' : a ≤ 2*u + (D.deg d false + D.deg d true) := by linarith
  linarith only [(h _ h').1,(h _ h'').2]

end Twist

end OAI.NumberTheory.Langlands.BlochKato.Spring
