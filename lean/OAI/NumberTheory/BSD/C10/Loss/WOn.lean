module
public import OAI.NumberTheory.BSD.C11.B.Box
public import OAI.NumberTheory.BSD.Prob.Degree.LawDefs
public import OAI.NumberTheory.BSD.Prob.Penalty.Endpoint
import OAI.NumberTheory.BSD.Prob.Degree.RegularUSC
import OAI.NumberTheory.BSD.C09.Quaternion.Basic
import OAI.NumberTheory.RankCircuits.Cash

set_option autoImplicit false

@[expose] public section
noncomputable section
open OAI.NumberTheory.HeckeWeil.AR Filter Topology
open scoped Matrix Matrix.Norms.Frobenius

namespace OAI.NumberTheory.BSD.C10
open Penalty

variable {ι : Type} {L : Type*} (W : QCol ι → ℝ → Penalty L → ℝ)
variable (x : QCol ι) (a b : L)

def WOn : ℝ → Penalty L → ℝ :=
  pairLimit (W x) a b

def spectrum : Law :=
  Classical.epsilon fun m : Law => m.call = (fun s => WOn W x a b (-s) 0)

variable {W x a b} [Fintype ι] [RankLat L] {D : QDegree ι L}

private theorem pairPen_reg (ha : D.reg a) (hb : D.reg b)
    {p : Penalty L} (hp : ∀ u ∈ p, D.reg u) (R : ℝ) :
    ∀ u ∈ pairPen p a b R, D.reg u := by
  intro u hu
  rcases (mem_pairPen ..).mp hu with h|rfl|rfl
  · exact hp u h
  · exact ha
  · exact hb

/-- Objective value at the bottom cut. -/
private def center (D : QDegree ι L) (x : QCol ι) (a : L) (t : ℝ) (p : Penalty L) :=
  (D.probe x).d a + t * len a - p.cost a

/-- The approximation to `WOn` with the exact bottom data. -/
private def app (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    (x : QCol ι) (a b : L) (t : ℝ) (p : Penalty L) (R : ℝ) :=
  W x (t + R) (pairPen p a b R) - R * len a - center D x a t p

private def err (D : QDegree ι L) (W : QCol ι → ℝ → Penalty L → ℝ)
    (x : QCol ι) (a : L) (r : ℝ) :=
  -capCost len (W x) a r r - (D.probe x).d a

namespace Horizontal

variable {M : Type*} [RankLat M] {i : L → M} {h : Degree M} (k : Horizontal D W x i h)
include k

theorem cost_push (p : Penalty L) (a : L) : (p.push i).cost (i a) = p.cost a := by
  rw [push_cost, cost]
  exact p.sum_congr fun _ _ => by rw [gap_eq, ← k.embed.inf, k.len_eq, k.len_eq]; rfl

private theorem err_eq (ha : D.reg a) :
    err D W x a = h.blur (i a) := by
  funext r
  unfold err Degree.blur capCost
  rw [k.len_eq, ← k.pressure _ _ (by simpa), one_push, (k.agree a ha).2]

private theorem app_eq (ha : D.reg a) (hb : D.reg b)
    (t) (p : Penalty L) (hp : ∀ u ∈ p, D.reg u) :
    app D W x a b t p = h.nudge (i a) (i b) t (p.push i) := by
  funext R
  unfold app center Degree.nudge
  rw [← k.pressure _ _ (pairPen_reg ha hb hp R), push_pairPen, k.len_eq,
    k.cost_push, (k.agree a ha).2]

theorem pairApprox_eq (ha : D.reg a) (hb : D.reg b)
    (t) (p : Penalty L) (hp : ∀ u ∈ p, D.reg u) :
    pairApprox (W x) a b t p = pairApprox h.pressure (i a) (i b) t (p.push i) := by
  funext R
  unfold pairApprox
  rw [← k.pressure _ _ (pairPen_reg ha hb hp R), ← k.pressure _ _ (pairPen_reg ha ha hp R),
    push_pairPen, push_pairPen]

variable (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
include ha hab hb

theorem tendsto_pairApprox (t) (p : Penalty L) (hp : ∀ u ∈ p, D.reg u) :
    Tendsto (pairApprox (W x) a b t p) atTop
      (𝓝 (h.pressureBetween (i a) (i b) t (p.push i))) := by
  have ra := (k.agree a ha).1
  have rb := (k.agree b hb).1
  rw [k.pairApprox_eq ha hb t p hp]
  exact h.tendsto_pairApprox ra (k.embed.mono hab) rb
    (k.closed.regularUSC _ ra) (k.closed.regularUSC _ rb) t _

theorem pressureBetween (t) (p : Penalty L) (hp : ∀ u ∈ p, D.reg u) :
    h.pressureBetween (i a) (i b) t (p.push i) = WOn W x a b t p :=
  (k.tendsto_pairApprox ha hab hb t p hp).limUnder_eq.symm

theorem callBetween (s) :
    h.callBetween (i a) (i b) s = WOn W x a b (-s) 0 := by
  simpa [Degree.pressureBetween_zero] using k.pressureBetween ha hab hb (-s) 0 (by simp)

theorem lawBetween :
    h.lawBetween (i a) (i b) = spectrum W x a b := by
  unfold Degree.lawBetween spectrum
  rw [funext (k.callBetween ha hab hb)]

end Horizontal

namespace BoxBase

variable (q : BoxBase D W)
include q

section pointwise
variable (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
include ha hab hb

theorem tendsto_pairApprox (x t) (p : Penalty L) (hp : ∀ u ∈ p, D.reg u) :
    Tendsto (pairApprox (W x) a b t p) atTop (𝓝 (WOn W x a b t p)) := by
  obtain ⟨_,_,_,_,k⟩ := q.horizontal x
  rw [← k.pressureBetween ha hab hb t p hp]
  exact k.tendsto_pairApprox ha hab hb t p hp

theorem scale_WOn (x t) (p : Penalty L) (hp : ∀ u ∈ p, D.reg u)
    (r : ℝ) (hr : 0 < r) :
    WOn W (r • x) a b (r^2 * t) (p.scale (r^2)) = r^2 * WOn W x a b t p := by
  have hr2 := pow_pos hr 2
  refine tendsto_nhds_unique ((q.tendsto_pairApprox ha hab hb _ _ _ (by simpa)).comp
    (tendsto_id.const_mul_atTop hr2)) ?_
  apply ((q.tendsto_pairApprox ha hab hb x t p hp).const_mul (r^2)).congr
  intro R
  simp only [pairApprox, Function.comp_apply, id_eq]
  rw [mul_sub, ← q.scale x _ _ (pairPen_reg ha hb hp R) r hr,
    ← q.scale x _ _ (pairPen_reg ha ha hp R) r hr]
  simp only [pairPen, add_scale, one_scale _ _ hr2.le, mul_add]

end pointwise

/-! ### Joint limits -/

private theorem err_lim (ha : D.reg a) (x) :
    Tendsto (err D W x a) atTop (𝓝 0) := by
  obtain ⟨_,_,_,_,k⟩ := q.horizontal x
  rw [k.err_eq ha]
  have ra := (k.agree a ha).1
  exact Degree.tendsto_blur _ ra (k.closed.regularUSC _ ra)

private theorem app_bounds (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
    (x t) (p : Penalty L) (hp : ∀ u ∈ p, D.reg u)
    {r R : ℝ} (hr : 0 ≤ r) (hR : r + |t| + p.mass ≤ R) :
    app D W x a b t p R - err D W x a r - err D W x b r ≤ WOn W x a b t p ∧
    WOn W x a b t p ≤ app D W x a b t p R ∧
    ∀ S, R ≤ S → app D W x a b t p S ≤ app D W x a b t p R := by
  obtain ⟨_,_,i,h,k⟩ := q.horizontal x
  rw [k.app_eq ha hb t p hp, k.err_eq ha, k.err_eq hb, ← k.pressureBetween ha hab hb t p hp]
  have h0 := (add_nonneg (add_nonneg hr (abs_nonneg _)) p.mass_nonneg).trans hR
  have ra := (k.agree a ha).1
  refine ⟨?_, h.pressureBetween_le_nudge ra (k.embed.mono hab) _ _ h0,
    fun _ => h.nudge_anti _ _ _ _ h0⟩
  rw [sub_le_iff_le_add, sub_le_iff_le_add, add_right_comm]
  exact h.nudge_le ra (k.embed.mono hab) (k.agree b hb).1 hr (by simpa)

variable {α : Type*} {l : Filter α} {X : α → QCol ι} {T : α → ℝ} {t : ℝ}

omit q in
private theorem d_lim (D : QDegree ι L) (a) (hx : Tendsto X l (𝓝 x)) :
    Tendsto (fun i => (D.probe (X i)).d a) l (𝓝 ((D.probe x).d a)) := by
  simp only [QDegree.d_probe]
  have H := (QHerm.continuous_eval.tendsto (D.d a, x)).comp
    ((tendsto_const_nhds (x := D.d a)).prodMk_nhds hx)
  simpa only [Function.comp_def] using H

private theorem err_cont (ha : D.reg a) (hx : Tendsto X l (𝓝 x)) (r) :
    Tendsto (fun i => err D W (X i) a r) l (𝓝 (err D W x a r)) := by
  unfold err capCost
  apply Tendsto.sub _ (d_lim D a hx)
  exact (tendsto_const_nhds.sub (((q.continuous _ (by simpa)).tendsto _).comp
    (hx.prodMk_nhds tendsto_const_nhds))).neg

omit q in
private theorem center_lim (D : QDegree ι L) (a p)
    (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => center D (X i) a (T i) p) l (𝓝 (center D x a t p)) :=
  ((d_lim D a hx).add (ht.mul_const _)).sub_const _

variable (ha : D.reg a) (hab : a ≤ b) (hb : D.reg b)
include ha hab hb

private theorem joint (p : Penalty L) (hp : ∀ u ∈ p, D.reg u)
    (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    (f : α → ℝ)
    (hf : ∀ r, 0 ≤ r → ∀ R, ∀ᶠ i in l, r + |T i| + p.mass ≤ R →
      WOn W (X i) a b (T i) p ≤ f i ∧ f i ≤ app D W (X i) a b (T i) p R) :
    Tendsto f l (𝓝 (WOn W x a b t p)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he := (q.err_lim ha x).add (q.err_lim hb x)
  rw [add_zero] at he
  obtain ⟨r,hr,hsmall⟩ :=
    ((eventually_ge_atTop 0).and (he.eventually (gt_mem_nhds (half_pos hε)))).exists
  obtain ⟨R,hR⟩ := exists_gt (r + |t| + p.mass)
  have ha' : Tendsto (fun i => app D W (X i) a b (T i) p R) l (𝓝 (app D W x a b t p R)) :=
    ((((q.continuous _ (pairPen_reg ha hb hp R)).tendsto _).comp
      (hx.prodMk_nhds (ht.add_const R))).sub_const _).sub (center_lim D a p hx ht)
  filter_upwards [((ht.abs.const_add r).add_const p.mass).eventually (ge_mem_nhds hR),
    hf r hr R,
    ((q.err_cont ha hx r).add (q.err_cont hb hx r)).eventually (gt_mem_nhds hsmall),
    (Metric.tendsto_nhds.mp ha') _ (half_pos hε)] with i hi hfi hi' hi''
  change err D W x a r + err D W x b r < ε / 2 at hsmall
  change err D W (X i) a r + err D W (X i) b r < ε / 2 at hi'
  obtain ⟨h1,h2,_⟩ := q.app_bounds ha hab hb x t p hp hr hR.le
  cash only [hsmall, hi', hi'', h1, h2, hfi hi, (q.app_bounds ha hab hb (X i) (T i) p hp hr hi).1]

theorem tendsto_WOn (p : Penalty L) (hp : ∀ u ∈ p, D.reg u)
    (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => WOn W (X i) a b (T i) p) l (𝓝 (WOn W x a b t p)) :=
  q.joint ha hab hb p hp hx ht _ fun _ hr _ => Eventually.of_forall fun _ hi =>
    ⟨le_rfl, (q.app_bounds ha hab hb _ _ p hp hr hi).2.1⟩

theorem continuous_WOn (p : Penalty L) (hp : ∀ u ∈ p, D.reg u) :
    Continuous (fun v : QCol ι × ℝ => WOn W v.1 a b v.2 p) :=
  continuous_iff_continuousAt.mpr fun _ =>
    q.tendsto_WOn ha hab hb p hp continuous_fst.continuousAt continuous_snd.continuousAt

theorem tendsto_WOn_pair (p : Penalty L) (hp : ∀ u ∈ p, D.reg u)
    (hx : Tendsto X l (𝓝 x)) (ht : Tendsto T l (𝓝 t))
    {S : α → ℝ} (hs : Tendsto S l atTop) :
    Tendsto (fun i => W (X i) (T i + S i) (pairPen p a b (S i)) - S i * len a) l
      (𝓝 ((D.probe x).d a + t * len a - p.cost a + WOn W x a b t p)) := by
  have e : Tendsto (fun i => app D W (X i) a b (T i) p (S i)) l
      (𝓝 (WOn W x a b t p)) := by
    apply q.joint ha hab hb p hp hx ht
    intro r hr R
    filter_upwards [hs.eventually (eventually_ge_atTop R)] with i hi hRi
    exact ⟨(q.app_bounds ha hab hb _ _ p hp hr (hRi.trans hi)).2.1,
      (q.app_bounds ha hab hb _ _ p hp hr hRi).2.2 _ hi⟩
  simpa only [app, center, add_sub_cancel, add_sub_cancel_right] using (center_lim D a p hx ht).add e

end BoxBase
end OAI.NumberTheory.BSD.C10
