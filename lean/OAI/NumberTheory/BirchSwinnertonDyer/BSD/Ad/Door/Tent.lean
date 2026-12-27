module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door.Boot
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.RS.Kit
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Laurent.Laurent

/-!
# Tents

Kit of small disjoint disks about two limiting locations.
Chart formulas around converging locations by recentering.

Also jet bounds.
-/

public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
open RS Filter _root_.Topology Topology Common.TruncPath

variable {B : Latch} {t : Tip B.U} {f : ℂ → Univ t.base} {u v : Univ t.base} {r σ : ℝ}
  {ι : Type*} {l : Filter ι} {x y : ι → Univ t.base}

/-- The kit disk around the indicated center δ lands at location x,
with chart scale a in line coordinates. -/
@[expose] def Pitched (σ a : ℝ) (f : ℂ → Univ t.base) (x : Univ t.base) (δ : ℂ) : Prop :=
  (fun z => f (σ * (δ + z))) =ᶠ[𝓝 0] fun z => road x (a*z)

private lemma scale {z : ℂ} (hr : 0 < r) (hz : ‖z‖ < 1) : ‖(r:ℂ)*z‖ < r := by
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
  exact mul_lt_of_lt_one_right hr hz

private lemma tent_piece (hr : 0 < r) (hs : 0 < σ) (hu : Dock r u)
    (hx : Tendsto x l (𝓝 u)) :
    ∃ f : ℂ → Univ t.base, f 0 = u ∧ ÉtOn f (Metric.ball 0 1) ∧
      (∀ z, ‖z‖ < 1 → Line.z (f z) = Line.z u + r*z) ∧
      ∃ δ : ι → ℂ, Tendsto δ l (𝓝 0) ∧
        ∀ᶠ i in l, Pitched σ (σ*r) f (x i) (δ i) := by
  obtain ⟨p,hp⟩ := pads (by positivity) hu.clear
  have h {z : ℂ} (hz : ‖z‖ < 1) : ‖(r:ℂ)*z‖ < 4*r :=
    (scale hr hz).trans (by linarith)
  let a := ((σ*r:ℝ):ℂ)
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨fun z => p (r*z), by simp [hp.center], fun z hz => ?_,
    fun z hz => hp.coord _ (h hz), fun i => spanY u (x i) / a, ?_, ?_⟩
  · exact (hp.ét (h (mem_ball_zero_iff.mp hz))).comp (f:=((r:ℂ)*·))
      (étAt_complex.mpr ⟨by fun_prop, by simp [hr.ne']⟩)
  · simpa using ((tendsto_spanY u).comp hx).div_const a
  · filter_upwards [hx.eventually (hp.near (by positivity)),
      ((tendsto_spanY u).comp hx).eventually (small_disc_zero
        (show 0 < 4*r by positivity))] with i hi hd
    have ht : Tendsto (a * ·) (𝓝 0) (𝓝 0) := by
      simpa using (continuousAt_id (x:=(0:ℂ))).tendsto.const_mul a
    filter_upwards [ht.eventually (hp.road_shift hd hi)] with z hz
    refine (congrArg p ?_).trans hz
    dsimp [a]
    have hs' : (σ:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    push_cast; field_simp

lemma Gap.tent (h : Gap r u v) (hs : 0 < σ)
    (hx : Tendsto x l (𝓝 u)) (hy : Tendsto y l (𝓝 v)) :
    ∃ k : Kit (Univ t.base) (Loop t.base) Bool,
      k.map false 0 = u ∧ k.map true 0 = v ∧
      ∃ δ ε : ι → ℂ, Tendsto δ l (𝓝 0) ∧ Tendsto ε l (𝓝 0) ∧
        ∀ᶠ i in l,
          Pitched σ (σ*r) (k.map false) (x i) (δ i) ∧
          Pitched σ (σ*r) (k.map true) (y i) (ε i) := by
  obtain ⟨f,hu,hf,gf,δ,hδ,df⟩ := tent_piece h.pos hs h.src hx
  obtain ⟨g,hv,hg,gg,ε,hε,dg⟩ := tent_piece h.pos hs h.tgt hy
  refine ⟨⟨fun b => bif b then g else f, by rintro (_|_) <;> assumption, ?_⟩,
    hu,hv,δ,ε,hδ,hε,df.and dg⟩
  have sep {z w} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
      Line.z u + r*z ≠ Line.z v + r*w := by
    intro he
    have e : spanY u v = r*z - r*w := by unfold spanY; linear_combination -he
    have d := h.sep
    rw [e] at d
    linarith [d.trans (norm_sub_le ..), scale h.pos hz, scale h.pos hw, h.pos]
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
  intro i j z w hz hw γ he
  rw [mem_ball_zero_iff] at hz hw
  have e := congrArg Line.z he
  rw [Line.z_smul] at e
  cases i <;> cases j <;>
    simp only [Bool.cond_false, Bool.cond_true,gf _ hz,gf _ hw,gg _ hz,gg _ hw] at e
  · exact ⟨rfl,mul_left_cancel₀ hr (add_left_cancel e)⟩
  · exact (sep hz hw e).elim
  · exact (sep hw hz e.symm).elim
  · exact ⟨rfl,mul_left_cancel₀ hr (add_left_cancel e)⟩

/-- Control on closed disk. -/
structure Breath (r C : ℝ) (f : ℂ → ℂ) : Prop where
  analytic (z) : ‖z‖ ≤ r → AnalyticAt ℂ f z
  bound (z) : ‖z‖ ≤ r → ‖f z‖ ≤ C

open Laurent

lemma Breath.tighter {θ : ℂ → ℂ} {C r C' r' : ℝ} (hf : Breath r C θ)
    (hr : r' ≤ r) (hC : C ≤ C') : Breath r' C' θ :=
  ⟨fun _ h => hf.analytic _ (h.trans hr), fun _ h => (hf.bound _ (h.trans hr)).trans hC⟩

lemma Breath.cauchy {θ : ℂ → ℂ} {C} (hf : Breath r C θ) (hr : 0 < r)
    (n : ℕ) : ‖coeff n θ‖ ≤ C * r⁻¹ ^ n := by
  refine (norm_coeff_le _ hr (fun z _ => hf.analytic z) (fun z h => hf.bound z h.le)).trans ?_
  rw [zpow_neg,zpow_natCast,inv_pow,mul_comm]

lemma Breath.shift {θ : ℂ → ℂ} {C s} (hf : Breath r C θ) {w : ℂ} (hw : ‖w‖ + s ≤ r) :
    Breath s C (fun z => θ (w+z)) :=
  have hb {z} (hz : ‖z‖ ≤ s) : ‖w+z‖ ≤ r :=
    (norm_add_le ..).trans ((add_le_add le_rfl hz).trans hw)
  ⟨fun _ hz => (hf.analytic _ (hb hz)).comp (analyticAt_const.add analyticAt_id),
    fun _ hz => hf.bound _ (hb hz)⟩

namespace Stock
variable (S : Stock B t)

lemma analytic_road (u s) : AnalyticAt ℂ (fun z => S.eval (road u z) s) 0 :=
  (S.road_bud u).analytic s

lemma coeff_road (u s) (n : ℕ) :
    coeff n (fun z => S.eval (road u z) s) = S.jet u s n := by
  rw [coeff_nat _ (S.analytic_road u s), (S.road_bud u).iter,road_zero]
  rfl

lemma analytic_pad (hf : Pads f u r) {z} (hz : ‖z‖ < r) (s) :
    AnalyticAt ℂ (fun w => S.eval (f w) s) z := by
  apply (S.bud ((small_disc hz).mono fun w hw => hf.continuousAt hw) ?_).analytic
  filter_upwards [small_disc hz] with w hw
  rw [hf.coord _ hw,hf.coord _ hz]; abel

lemma breath_pad (hf : Pads f u r) {R : ℝ} (hR : R < r) {p : Set S.X.S} (hp : p.Finite) :
    ∀ᶠ C in atTop, ∀ s ∈ p, Breath R C (fun z => S.eval (f z) s) := by
  refine hp.eventually_all.mpr fun s _ => ?_
  obtain ⟨C,hC⟩ := (isCompact_closedBall 0 R).exists_bound_of_continuousOn
    (fun z hz => (S.analytic_pad hf
      ((mem_closedBall_zero_iff.mp hz).trans_lt hR) s).continuousAt.continuousWithinAt)
  filter_upwards [eventually_ge_atTop C] with D hd
  exact ⟨fun _ hz => S.analytic_pad hf (hz.trans_lt hR) _, fun _ hz =>
    (hC _ (mem_closedBall_zero_iff.mpr hz)).trans hd⟩

structure Fans (p : Set S.X.S) (r C : ℝ) (u : Univ t.base) : Prop where
  coord : ‖Line.z u‖ ≤ 2 * r⁻¹
  jet : ∀ s ∈ p, ∀ j, ‖S.jet u s j‖ ≤ C * r⁻¹ ^ j

lemma fans (hr : 0 < r) (hu : Dock r u) {p : Set S.X.S} (hp : p.Finite) :
    ∀ᶠ C in atTop, ∀ᶠ v in 𝓝 u, S.Fans p r C v := by
  have h : ‖Line.z u‖ < 2*r⁻¹ := hu.bound.trans_lt
    (by linarith [inv_pos.mpr hr])
  have hr' : 0 < 4*r := by positivity
  obtain ⟨f,hf⟩ := pads hr' hu.clear
  filter_upwards [S.breath_pad hf (by linarith : 2*r < _) hp] with C hC
  filter_upwards [Line.continuous_z.continuousAt.norm.tendsto.eventually
      (eventually_lt_nhds h), hf.near hr', (tendsto_spanY u).eventually (small_disc_zero hr)]
    with v hv he hd
  refine ⟨hv.le, fun s hs j => ?_⟩
  rw [← S.coeff_road]
  have heq := (hf.road_shift (hd.trans (by linarith)) he).symm
  have he' := coeff_congr j ((heq.fun_comp (fun w => S.eval w s)).filter_mono nhdsWithin_le_nhds)
  refine (congrArg norm he').trans_le ?_
  exact ((hC s hs).shift (by linarith)).cauchy hr j

end Stock

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.Ad.Door
