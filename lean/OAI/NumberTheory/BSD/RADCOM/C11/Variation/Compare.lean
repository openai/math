module
public import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Plan
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Mesh
import OAI.NumberTheory.BSD.RADCOM.C11.Variation.Grid
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Closed
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.Perturb
import OAI.NumberTheory.BSD.RADCOM.C05.Energy.BoundOps
import OAI.NumberTheory.BSD.RADCOM.Pressure.Basic
import OAI.NumberTheory.BSD.RADCOM.C05.EI.FormPos
import OAI.NumberTheory.BSD.RADCOM.C05.Geom.ChainOrder
import OAI.NumberTheory.ShaFiniteness.Flags.SimpleDensity

/-! Horizontal-to-vertical comparison via competitor bids on a score grid. -/

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.Variation.Cell
open OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.ShaFiniteness Filter MeasureTheory
open scoped RealInnerProductSpace Topology

universe w
variable {L : Type w} [RankLat L] {D : Type}


variable {c : Cell L D} {β : Beta} {e : QEuler D} {T : F L}

/-- Competitor value, with scores restricted to `g`, charged by `T`. -/
def value (c : Cell L D) (T : F L) (t g : Levels) (a : ℝ) (p : Position D) : ℝ :=
  p.2 * (g.lo * total L) -
    a * (size T ^ 2 + total L * g.lo ^ 2 - 2 * (g.lo * len T)) +
  ∑ i, g.jump i * (c.h p.1).P ((charges t T).scale (2*a))
    (2*a*t.hi - (a * (g i.succ + g i.castSucc) - p.2))

section
variable (hb : c.Base) (hf : c.Fit β) (hr : c.d.FinReg T)
variable {a : ℝ} (ha : 0 ≤ a) {t : Levels} (ht : t.Supports T) (g : Levels)

include ht in
lemma score (d : Deg L ℝ) (a k : ℝ) (U) :
    (d.charge T (2*a)).score k U =
      d.pObj ((charges t T).scale (2*a)) (2*a*t.hi - k) U := by
  rw [Deg.score, Deg.deg_charge, smul_eq_mul, Deg.pObj, Pens.loss_scale, charge_loss ht]; ring

include ha in
lemma nn (T : F L) (t : Levels) : ((charges t T).scale (2*a)).Nonneg :=
  fun i => mul_nonneg (by positivity) (t.jump_pos i).le

include hb ha hr

lemma continuous_value (t : Levels) : Continuous (c.value T t g a) := by
  unfold value
  refine (by fun_prop : Continuous (fun p : Position D => p.2)).mul continuous_const
    |>.sub continuous_const |>.add (continuous_finsetSum _ fun i _ => ?_)
  exact continuous_const.mul (hb.pressure (nn ha _ _) (fun _ => hr.reg _) continuous_fst
    (by fun_prop))

include hf ht

lemma le_value {x H} (vh : c.Variant x H) {F} (hf' : H.FinReg F) (hg : g.Supports F) :
    H.fd F - a * dist T F ^ 2 ≤ c.value T t g a (x,0) := by
  rw [← add_zero (H.fd F), ← zero_mul (len F), grid_obj hg _ vh.full.deg_bot, vh.top,
    hb.htop hf, mul_zero, zero_add, zero_mul (len F), value]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [score ht, ← vh.pressure (nn ha T t) (fun _ => hr.reg _)]
  exact mul_le_mul_of_nonneg_left (vh.full.pObj_le_P _ _ (hf'.reg _)) (g.jump_pos i).le

omit hr in
lemma achieves (p : Position D) :
    ∃ F, (c.h p.1).FinReg F ∧ g.Supports F ∧
      c.value T t g a p ≤ (c.h p.1).fd F + p.2 * len F - a * dist T F ^ 2 := by
  let k (i : Fin g.n) := a * (g i.succ + g i.castSucc) - p.2
  let d := (c.h p.1).charge T (2*a)
  have hd : d.EGood := (hb.good_h hf p.1).charge T (by positivity)
  have hfull := hb.full p.1
  let f i := cut d.opt (k i)
  have anti : Antitone f := by
    intro i j hij
    apply antitone_cut
    exact sub_le_sub (mul_le_mul_of_nonneg_left (add_le_add
      (g.strictMono.monotone (Nat.succ_le_succ hij))
      (g.strictMono.monotone hij)) ha) le_rfl
  have hg : g.Supports (g.flag (X := F L) f) := g.supports_flag _
  have cutF := g.cut_flag (X := F L) anti
  refine ⟨_, ⟨hg.simple, hg.cases_cut hfull.top hfull.bot fun i => ?_⟩, hg, ?_⟩
  · rw [cutF]; exact (hd.opt_cut _).1
  rw [grid_obj hg _ hfull.deg_bot, hb.htop hf, mul_zero, zero_add, value]
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  rw [cutF]
  refine mul_le_mul_of_nonneg_left (hfull.P_le_iff.mpr ?_) (g.jump_pos i).le
  intro U hU
  rw [← score ht]
  exact (hd.score_le_H (k i) hU).trans (hd.opt_cut _).2.ge

end

variable {x : QCol D} {t : ℝ} {Y : HMat D} {H : Deg L ℝ} {F A : OAI.NumberTheory.ShaFiniteness.F L}

lemma Problem.from_horizontal [Finite D] (h : c.Problem β e Y T)
    (kb : KnotTheorem.{w}) (ht : 0 < t) (hy : t • x.cov ≤ Y)
    (vh : c.Variant x H) (hf : H.FinReg F) :
    e x.cov Y + (H.fd F - dist F T ^ 2 / (4 * β.val * t)) ≤
      (c.d.fd (c.winner Y T)).quad x := by
  obtain ⟨u,hu⟩ := h.solve ((2:ℝ)⁻¹ • x)
  let a := β.val⁻¹ * Y.quad u
  have ha : 0 ≤ a := mul_nonneg (inv_nonneg.mpr β.nonneg) (HMat.quad_nonneg h.pd.nonneg u)
  have le : a * dist F T ^ 2 ≤ dist F T ^ 2 / (4 * β.val * t) := by
    rw [div_eq_inv_mul]
    gcongr
    exact (mul_le_mul_of_nonneg_left (Problem.cost ht hy hu)
      (inv_nonneg.mpr β.nonneg)).trans (by rw [mul_inv, mul_inv]; apply le_of_eq; ring)
  obtain ⟨b,hb⟩ := h.charge.simple.levels
  obtain ⟨g,hg⟩ := hf.simple.levels
  let S := Set.range (fun p : Fin (b.n+1) × Fin (g.n+1) => g p.2 - b p.1)
  have hs : S.Finite := Set.finite_range _
  refine le_trans ?_ (h.mesh kb (p := .single L) (fun _ => Or.inl rfl)
    hu hs False (by simp) (fun _ => 0) (by simp)
    (continuous_value h.base h.charge ha g b) ?_)
  · simp [rebate]
    rw [← sub_le_iff_le_add]
    refine (sub_le_sub le_rfl le).trans ?_
    rw [dist_comm]
    exact le_value h.base h.fit h.charge ha hb g vh hf hg
  intro p
  obtain ⟨f,hf,hg,hv⟩ := achieves h.base h.fit ha hb g p
  refine ⟨f,hf,hv,?_, by simp⟩
  obtain ⟨N,hN,ht,hf⟩ := exists_maxFlat_pair T f
  obtain ⟨μ,hμ⟩ := hN.scores
  rw [← show μ.map (fun ω => ω f - ω T) = displ T f by simpa using hμ.map_diff ht hf,
    ae_map_iff (p := (· ∈ S)) (by fun_prop) hs.measurableSet]
  filter_upwards [hb.score_mem hμ ht, hg.score_mem hμ hf] with ω ht hf
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := hf
  exact ⟨(i,j), congrArg₂ _ hj hi⟩

lemma dist_loss (ht : 0 < t) (hlt : t < 1) (P A T : OAI.NumberTheory.ShaFiniteness.F L) :
    t * dist P A ^ 2 / 2 - dist P T ^ 2 / 2 + dist A T ^ 2 / 2 ≤
      dist A T ^ 2 / (2 * (1-t)) := by
  have d := dist_triangle P T A
  rw [dist_comm T A] at d
  refine le_trans (add_le_add (sub_le_sub
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ dist_nonneg d 2) ht.le) (by norm_num)) le_rfl) le_rfl) ?_
  have : 0 < 1-t := sub_pos.mpr hlt
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg ((1-t)*dist P T - t*dist A T)]

lemma objective {d : Deg L ℝ} {P : OAI.NumberTheory.ShaFiniteness.F L} (hp : d.Adm P) (A : OAI.NumberTheory.ShaFiniteness.F L) :
    (d.charge A 1).obj P = d.fd P - dist P A ^ 2/2 + size A ^ 2/2 := by
  rw [Deg.obj, hp.fd_charge, dist_sq_eq, smul_eq_mul, pair_comm]
  ring

lemma fin [Finite D] (h : c.Base) (hf : c.Fit β) (x) : (c.probe x).EFin := by
  rw [← test_cov]
  exact (h.test_bound hf (QMat.cov_nonneg x)).eFin

def height (L : Type*) [RankLat L] (β : Beta) (Y : HMat D) :=
  β.val⁻¹ * √(total L) * Y.tr

lemma Problem.perturb [Finite D] (h : c.Problem β e Y T)
    (kb : KnotTheorem.{w}) (ht : 0 < t) (hlt : t < 1) (hy : t • x.cov ≤ Y)
    (vh : c.Variant x H) (hf : H.FinReg F) (ha : c.d.Adm A) :
    ⟪c.d.fd A, Y⟫ + e x.cov Y + H.fd F -
      dist F T ^ 2 / (4*β.val*t) - dist A T ^ 2 / (2*(1-t)) ≤
    (1+t) * (((c.probe x).charge A 1).s - size A ^ 2/2) +
      height L β (Y-t • x.cov) * (height L β Y + size T) := by
  let P := c.winner Y T
  have h₁ := h.from_horizontal kb ht hy vh hf
  have h₂ := h.good.gap ((adm_test ha Y).charge T 1)
  rw [← h.good.isOpt.obj_eq,
    objective (adm_test h.adm Y), objective (adm_test ha Y),
    fd_test ha, fd_test h.adm] at h₂
  have h₃ : ⟪c.d.fd P, Y⟫ - t * (c.d.fd P).quad x ≤
      height L β (Y-t • x.cov) * (height L β Y + size T) := by
    have res := h.base.test_bound h.fit (sub_nonneg.mpr hy)
    rw [← HMat.inner_cov, ← real_inner_smul_right, ← inner_sub_right, ← fd_test h.adm]
    refine (res.fd_le (adm_test h.adm _)).trans ?_
    rw [smul_eq_mul, mul_one]
    refine mul_le_mul_of_nonneg_left ?_ res.nonneg
    rw [h.good.size_opt]
    have s := h.test.sigma_charge_le T (zero_le_one' ℝ)
    rw [one_mul] at s
    exact s.trans (add_le_add (h.base.test_bound h.fit h.pd.nonneg).sigma_le le_rfl)
  have h₄ := ((fin h.base h.fit x).charge A zero_le_one).obj_le
    ((adm_probe h.adm x).charge A 1)
  rw [objective (adm_probe h.adm x), fd_probe h.adm] at h₄
  linarith only [h₁,h₂,h₃,
    mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 1+t by positivity), dist_loss ht hlt P A T]

public theorem compare [Fintype D] [DecidableEq D]
    (kb : KnotTheorem.{w}) (hb : c.Base) (hf : c.Fit β)
    (hd : c.Dual β e) {vis : Set L} (vh : c.Variant x H)
    (hv : vis ⊆ closure {U | c.d.Reg U}) :
    (c.probe x).Compare H vis β.val (e x.cov x.cov) := by
  intro A T F hA hT hF t ε ht hlt he
  have ha : c.d.Adm A := hb.ebase.adm hA
  have cl : (0,T) ∈ closure (Set.Ioi (0:ℝ) ×ˢ {f | c.d.FinReg f}) := by
    have basis : IsBasisLattice {U | c.d.Reg U} :=
      ⟨hb.ebase.isSublattice, hb.ebase.bot, hb.ebase.top⟩
    rw [closure_prod_eq, closure_Ioi]
    exact ⟨Set.mem_Ici.mpr le_rfl, basis.mem_closure_simpleOn_iff.mpr (fun r => hv (hT.mem r))⟩
  let X₀ := t • β.sq (QMat.coord x)
  let Y (r : ℝ) := β.ease (X₀ + r • 1)
  have y₀ : β.ease X₀ = t • x.cov := by simp [X₀]
  have y : Y 0 = t • x.cov := by simp [Y, y₀]
  let d := (c.probe x).charge A 1
  let S := {p : ℝ × OAI.NumberTheory.ShaFiniteness.F L |
    ⟪c.d.fd A, Y p.1⟫ + e x.cov (Y p.1) + H.fd F -
      dist F p.2 ^ 2 / (4*β.val*t) - dist A p.2 ^ 2 / (2*(1-t)) ≤
    (1+t) * (d.s - size A ^ 2/2) +
      height L β (Y p.1-t • x.cov) * (height L β (Y p.1) + size p.2)}
  have hs : IsClosed S := by
    unfold S height Y
    apply isClosed_le <;> fun_prop
  have mem : (0,T) ∈ S := by
    refine closure_minimal ?_ hs cl
    intro p hp
    have hpos := Energy.Form.pd_one (v := β.dims (D × Fin 4)) |>.smul
      (show 0 < p.1 from hp.1)
    have prob := hb.problem hf hd hp.2 (hpos.add' (show 0 ≤ X₀ from
      smul_nonneg ht.le (β.sq_nonneg _)))
    exact prob.perturb kb ht hlt
      (y₀.ge.trans (β.ease_monotone (le_add_of_nonneg_right hpos.nonneg))) vh hF ha
  simp only [S, Set.mem_ofPred_eq, y, sub_self, real_inner_smul_right, HMat.inner_cov,
    map_smul, smul_eq_mul, height, HMat.tr_zero, mul_zero, zero_mul, add_zero,
    ← fd_probe ha] at mem
  have hfin := fin hb hf x
  have hd' : d.EFin := hfin.charge _ zero_le_one
  have ht' : 0 < 1+t := by positivity
  obtain ⟨P, hP, hp⟩ := hd'.exists_gt (sub_lt_self _ (div_pos he ht'))
  refine ⟨P, hP, ?_⟩
  rw [objective (hfin.adm hP), sub_lt_iff_lt_add, ← sub_lt_iff_lt_add',
    lt_div_iff₀ ht'] at hp
  linarith only [hp, mem]

end OAI.NumberTheory.BSD.RADCOM.Variation.Cell
