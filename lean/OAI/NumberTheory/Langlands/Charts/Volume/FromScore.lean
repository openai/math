module

public import OAI.NumberTheory.Langlands.Charts.Volume.Recovery
public import OAI.NumberTheory.Langlands.Charts.Volume.Realize
import OAI.NumberTheory.Langlands.LMS.Basic

@[expose] public section
noncomputable section

/-!
## Advisers from auxiliary scores

Given a bounded chart theory, an auxiliary score stays within a uniform additive error
of the initial volume on **all** terms. In total units the bound for a fork then scales
with the smaller rank.
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

namespace Polar

theorem bounded_term (h : V.W.Bounded) (x : V.Term A) :
    ∃ c : ℝ, x ≤ sh 0 c ∧ sh 0 (-c) ≤ x := by
  induction x using grade_induction with
  | base a =>
    obtain ⟨c,k,l⟩ := h a
    refine ⟨c, ?_⟩
    rw [← chart_origin, sh_chart, sh_chart]
    exact ⟨maps_aid.mp (Maps.chart .rfl k), maps_aid.mp (Maps.chart .rfl l)⟩
  | grade l x ih =>
    obtain ⟨c,k,m⟩ := ih
    constructor
    · refine ⟨c, ?_⟩
      simpa only [← sh_proj, proj_zero] using And.intro
        (proj_mono (.fst l) k) (proj_mono (.fst l) m)
    · refine ⟨c, ?_⟩
      simpa only [← sh_res, res_zero] using And.intro (res_mono l k) (res_mono l m)

theorem tails (h : V.W.Bounded) : V.Tails := by
  intro A a b
  obtain ⟨c, k, _⟩ := bounded_term h (V.chart a)
  obtain ⟨d, _, l⟩ := bounded_term h (V.chart b)
  refine ⟨V.gap a b * Real.exp (c+d), fun t ht => ?_⟩
  rw [← dg_first_chart, ← dg_first_chart, ← sh_chart, mul_assoc, ← Real.exp_add]
  rcases le_total t (c+d) with m | m
  · refine (V.safe_first.dg_anti _ ?_).trans (le_mul_of_one_le_right
      (V.safe_first.dg_nonneg ..) (Real.one_le_exp (by linarith)))
    exact (sh_zero _).ge.trans (sh_mono le_rfl ht)
  · have le : V.chart a ≤ sh (V.chart b) t := by
      apply le_trans k
      apply le_trans _ (sh_mono l (le_refl t))
      rw [sh_sh]
      exact sh_mono le_rfl (by linarith)
    rw [dg, sup_eq_right.mpr le, sub_self]
    exact mul_nonneg (V.safe_first.dg_nonneg ..) (Real.exp_pos _).le

variable {s : V.Score}

theorem control (h : V.W.Bounded) (hs : s ∈ V.catalysts) :
    ∃ c : ℝ, ∀ {A : Row C} (y : V.Term A), |s _ y - V.first _ y| ≤ c := by
  obtain ⟨D, x, rfl⟩ := hs
  obtain ⟨c,k,l⟩ := bounded_term h x
  refine ⟨2*c, ?_⟩
  intro A y
  have h₀ : V.first _ (tensor (0 : V.Term D) y) = V.first _ y := by
    have e := congrFun (congrFun (V.safe_first.inc_chart (H.origin D)) A) y
    rwa [inc, chart_origin, V.safe_first.on_zero, sub_zero] at e
  have k₁ := V.safe_first.mono (tensor_mono k (le_refl y))
  have l₁ := V.safe_first.mono (tensor_mono l (le_refl y))
  rw [sh_tensor_left, V.safe_first.on_sh, h₀] at k₁ l₁
  replace k := V.safe_first.mono k
  replace l := V.safe_first.mono l
  rw [V.safe_first.on_sh, V.safe_first.on_zero] at k l
  rw [inc, abs_le]
  constructor <;> linarith

def price (s : V.Score) (a : H A) (p : A.Proj B) : ℝ :=
  B.dim * s _ (proj p (V.chart a))

theorem fork_price (hs : Valid s) (a : H A) (p : A.Fork) :
    price s a p.proj + p.R.dim * s _ (res p.same (act p.iso (V.chart a))) =
      p.same.sum.dim * V.v a (.refl A) := by
  have e := (hs.grade p.same (act p.iso (V.chart a))).symm
  rwa [hs.on_act, hs.on_chart, act, ← proj_seq] at e

theorem close (h : V.W.Bounded) (hs : s ∈ V.catalysts) :
    ∃ c : ℝ, ∀ {A : Row C} (x : H A) (p : A.Fork),
      V.val x p.proj - price s x p.proj ≤ c * min p.L.dim p.R.dim := by
  obtain ⟨c, hc⟩ := control h hs
  refine ⟨c, ?_⟩
  intro A x p
  rw [← vol_proj_chart, ← dim_first]
  rcases le_total p.L.dim p.R.dim with k | k
  · rw [price, ← mul_sub, min_eq_left k, mul_comm c]
    gcongr
    · exact p.L.dim_pos.le
    · rw [← neg_sub]; exact (neg_le_abs _).trans (hc _)
  · change price V.first x p.proj - price s x p.proj ≤ _
    rw [min_eq_right k, mul_comm c]
    have z := hc (res p.same (act p.iso (V.chart x)))
    linarith [mul_le_mul_of_nonneg_left (abs_le.mp z).2 p.R.dim_pos.le,
      fork_price V.safe_first.toValid x p, fork_price (catalysts_safe hs).toValid x p]

theorem input_proj (p : A.Proj D) (a : H A) (b : H B) :
    proj (p.mul (.refl B)) (V.chart (H.mul a b)) =
      tensor (proj p (V.chart a)) (V.chart b) := by
  have e := proj_tensor_proj p (V.chart a) (.refl B) b
  rw [proj_refl, ← chart_mul] at e
  exact e.symm

theorem left (hs : Valid s) (a : H A) (b : H B) (p : A.Proj D) :
    price s (H.mul a b) (p.mul (.refl _)) =
      B.dim * price s a p + D.dim * V.val b (.refl _) := by
  rw [price, input_proj, hs.tensor_chart, price, v, Row.dim_mul]
  have := B.dim_pos
  field_simp

theorem right (hs : Valid s) (a : H A) (b : H B) (p : B.Proj D) :
    price s (H.mul a b) ((Row.Proj.refl _).mul p) =
      D.dim * V.val a (.refl _) + A.dim * price s b p := by
  rw [price, chart_mul, ← tensor_proj, ← hs.on_act (.mulComm ..), chart_central,
      hs.tensor_chart, price, v, Row.dim_mul]
  have := A.dim_pos
  field_simp
  ring

private theorem res_project (h : A.Same B) (k : A.Same D) (p : B.Proj D)
    (x : V.Term h.sum) :
    res k (proj ((Row.Proj.refl A).sum p h k) x) = proj p (res h x) := by
  simp only [rc_chase, pp_chase]
  intro M d
  constructor
  · rintro ⟨_, _, m, rfl, e⟩; exact ⟨_, m, e⟩
  · rintro ⟨_, m, e⟩; exact ⟨_, _, m, rfl, e⟩

private theorem price_grade (hs : Valid s)
    (h : A.Same B) (k : A.Same D) (p : B.Proj D)
    (x : H E) (r : E.Proj h.sum) :
    price s x (r.seq ((Row.Proj.refl A).sum p h k)) =
      price s x (r.seq (.fst h)) +
        D.dim * s _ (proj p (res h (proj r (V.chart x)))) := by
  rw [price, proj_seq, hs.grade, res_project, price, proj_seq, ← proj_seq _ (.fst k)]
  have e : ((Row.Proj.refl A).sum p h k).seq (.fst k) = .fst h :=
    Row.Proj.ext (by simp [rc_chase])
  rw [e]

theorem submod (hs : Valid s) (x : H E) : Row.Proj.Submodular (price s x) where
  post p e := by rw [price, proj_seq, ← act, hs.on_act, price, e.dim_eq]
  three h k p := by
    rw [Row.Proj.take₁₂, Row.Proj.take₁₃, price_grade hs, price_grade hs]
    unfold price
    rw [hs.grade (h.sumRight k), hs.grade k (res ..), proj_seq]
    have le (y : V.Term k.sum) : res k y ≤ proj (.snd k) y := by
      simp only [rc_chase, pp_chase]
      exact fun _ _ m => ⟨_, _, m, rfl⟩
    have l := hs.mono (le (res (h.sumRight k) (proj p (V.chart x))))
    rename_i _ _ D
    linarith [mul_le_mul_of_nonneg_left l D.dim_pos.le]

def adviser (h : V.W.Bounded) (hs : s ∈ V.catalysts) : V.Adviser where
  val := price s
  submod := submod (catalysts_safe hs).toValid
  mul_left := left (catalysts_safe hs).toValid
  mul_right := right (catalysts_safe hs).toValid
  close := close h hs

end Polar
end OAI.NumberTheory.Langlands.Charts.Volume

/-!
## Recovery for bounded charts
-/

namespace OAI.NumberTheory.Langlands.Charts.Volume
open scoped Ac

universe u
variable {C : Ac.{u}} [Tensor C] [Rows C] {H : Charts C} {V : H.Volume}
  {A B D E : Row C}

open Filter Set Topology

namespace Polar

private theorem shear_sup (p : A.Proj B) (x : V.Term A) (y : V.Term B) :
    act (.shear p.same p.hom) (block p.same x y) ⊔ block p.same x y =
      block p.same x (proj p x ⊔ y) := by
  simp only [rc_chase, pp_chase]
  intro M a b
  constructor
  · rintro ⟨u, v, u', v', ⟨hu, hv⟩, ⟨hu', hv'⟩, rfl, rfl⟩
    refine ⟨x.add_has hu hu', _, _, ⟨_, hu, rfl⟩, y.add_has hv hv', ?_⟩
    abel
  · rintro ⟨ha, _, v, ⟨u, hu, rfl⟩, hv, rfl⟩
    exact ⟨u, M.act p.hom u, a-u, v, ⟨hu, by simp⟩, ⟨x.sub_has ha hu, hv⟩,
      add_sub_cancel .., rfl⟩

variable (o : V.Output)

private theorem shear_sup_ev (p : A.Proj B) (x : V.Term A) (y : o.S B) :
    o.S.act (.shear p.same p.hom) (o.S.sum p.same (o.ev x) y) ⊔
      o.S.sum p.same (o.ev x) y =
      o.S.sum p.same (o.ev x) (o.ev (proj p x) ⊔ y) := by
  refine (o.dense B).induction_on y ?_ (fun z => ?_)
  · have := BTMetric.topologicalLattice (o.S B)
    have := BTMetric.topologicalLattice (o.S p.same.sum)
    have c : Continuous (o.S.sum p.same (o.ev x)) :=
      (o.S.continuous_sum _).comp (continuous_const.prodMk continuous_id')
    exact isClosed_eq (((o.S.continuous_act _).comp c).sup c)
      (c.comp (continuous_const.sup continuous_id'))
  · rw [← o.ev_block, ← o.ev_act, ← o.ev_sup, shear_sup, o.ev_block, o.ev_sup]

theorem carries {x : V.Term A} {y : V.Term B} {f} (h : A.Same B) (w : Maps x f y) :
    Carries o.S h (o.ev x) f (o.ev y) := by
  rw [Carries, ← o.ev_block, ← o.ev_act, act_shear_eq h w]

theorem unique (p : A.Proj B) (x : H A) (y : o.S B)
    (h : Pushed o.S p (o.pt x) y) :
    y = o.ev (proj p (V.chart x)) := by
  apply le_antisymm (h.2 _ (carries o _ (Maps.proj ..)))
  have e := shear_sup_ev o p (V.chart x) y
  have k : Carries o.S p.same (o.ev (V.chart x)) p.hom y := h.1
  rw [k, sup_idem, o.S.sum_inj] at e
  exact sup_eq_right.mp e.2.symm

variable {s : V.Score} [Quad.{u}]

theorem sq_antitone (hs : Good s) (x y : H A) (e : A.Iso A)
    (w : V.W.Iso x e y) (w' : V.W.Iso y e x) :
    Antitone fun n => cd s (H.sq x n) (H.sq y n) / Real.sqrt (2^n) := by
  have sym (k : ℕ) : ∃ f : (A.sq k).Iso (A.sq k),
      act f (V.chart (H.sq x k)) = V.chart (H.sq y k) ∧
      act f (V.chart (H.sq y k)) = V.chart (H.sq x k) := by
    induction k with
    | zero => exact ⟨e, act_chart_eq w, act_chart_eq w'⟩
    | succ k ih =>
      obtain ⟨f, a, b⟩ := ih
      simp only [Row.sq, Charts.sq]
      exact ⟨f.mul f, by rw [chart_mul, act_mul, a, ← chart_mul],
        by rw [chart_mul, act_mul, b, ← chart_mul]⟩
  apply antitone_nat_of_succ_le
  intro n
  simp only [Row.sq, Charts.sq]
  let X := H.sq x n
  let Y := H.sq y n
  obtain ⟨f, a, b⟩ := sym n
  have h := hs.quad X Y
  have same : cd s (H.mul X Y) (H.mul Y X) = cd s (H.mul X X) (H.mul Y Y) := by
    simp only [cd, chart_mul]
    rw [← hs.du_act ((Row.Iso.refl _).mul f), act_mul, act_mul, act_refl, act_refl, a, b]
  rw [same] at h
  rw [pow_succ', Real.sqrt_mul (by positivity), ← div_div,
    div_le_div_iff_of_pos_right (by positivity), div_le_iff₀ (by positivity)]
  have p : 0 ≤ cd s X Y := du_nonneg ..
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith

theorem sq_bound (hs : Good s) (x y : H A) (e : A.Iso A)
    (w : V.W.Iso x e y) (w' : V.W.Iso y e x) (n : ℕ) :
    cd s (H.sq x n) (H.sq y n) ≤ cd s x y * Real.sqrt (2^n) := by
  rw [← div_le_iff₀ (by positivity)]
  simpa only [Row.sq, Charts.sq, pow_zero, Real.sqrt_one, div_one] using
    sq_antitone hs x y e w w' (Nat.zero_le n)

theorem cube (hT : V.Tails) (x y : H A) (e : A.Iso A)
    (w : V.W.Iso x e y) (w' : V.W.Iso y e x) (c : ℝ)
    (hc : ∃ᶠ k : ℕ in atTop,
      c * Real.sqrt (2^k) ≤ V.gap (H.sq x k) (H.sq y k)) :
    c ≤ dist (o.pt x) (o.pt y) := by
  rw [o.dist_pt]
  obtain ⟨seq, mem, ht⟩ := exists_seq_du hT o.approx (V.chart x) (V.chart y)
  apply ge_of_tendsto ht
  filter_upwards with n
  change c ≤ cd (seq n) x y
  obtain ⟨d, _, hd⟩ := du_first_le hT (mem n)
  have h : Tendsto (fun n : ℕ => Real.sqrt (2^n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  by_contra! l
  obtain ⟨k, hk, kl⟩ := (hc.and_eventually
    (h.eventually (eventually_gt_atTop (d / (c - cd (seq n) x y))))).exists
  rw [← dg_first_chart] at hk
  have high := hk.trans (((good_first hT).dg_le_du ..).trans (hd ..))
  rw [div_lt_iff₀ (sub_pos.mpr l)] at kl
  have j : Good (seq n) := ⟨catalysts_safe (mem n), hT⟩
  have i := sq_bound j x y e w w' k
  unfold cd at i kl
  linarith

def realization (h : V.W.Bounded) (o : V.Output) : V.Realization where
  S := o.S
  point := o.pt
  origin := o.pt_origin
  shift := o.pt_shift
  act x e := o.pt_act e x
  sum := o.pt_sum
  mul := o.pt_mul
  witness k := fun w => carries o k (Maps.chart k w)
  value := o.rk_pt
  upper x p := by
    intro y push
    rw [unique o _ _ _ push, o.rk_ev]
    exact (le_div_iff₀' p.L.dim_pos).mp (o.safe.proj_le ..)
  approximate x p := by
    intro y push ε pos
    rw [unique o _ _ _ push, o.rk_ev]
    let f (s : V.Score) := price s x p.proj
    have c : Continuous f := by unfold f price; fun_prop
    obtain ⟨s, ls, m⟩ := mem_closure_iff.mp o.approx _
      (isOpen_lt c continuous_const) (lt_add_of_pos_right (f o.score) pos)
    exact ⟨adviser h m, le_of_lt ls⟩
  cube := cube o (tails h)

end Polar

theorem hasRealization_of_quad [LMS.CompletionTheory.{0}] [Quad.{0}] : HasRealization := by
  intro C _ _ H V h
  obtain ⟨o⟩ := exists_output (Polar.tails h)
  exact ⟨Polar.realization h o⟩

end OAI.NumberTheory.Langlands.Charts.Volume
