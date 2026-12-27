module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X.Germ
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular.Primitive

/-!
# Branches of the cubic parametrization

Along every cap inequivalent to ∞ the affine coordinates stay bounded,
because the ∞ cap image fills all the points with sufficiently large x,
and we have separation. So at such caps we have analytic germs
in the affine plane.

Also here the differential.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X

open Filter Lift _root_.OAI.NumberTheory.BirchSwinnertonDyer.BSD.Modular UpperHalfPlane Function.Periodic
open scoped MatrixGroups Manifold Topology

structure Pair (x y : ℂ) : Prop where
  eqn : y^2 = x^3 + 4*x

lemma pair (z : ℍ) : Pair (xx z) (yy z) := ⟨cubic z⟩

namespace Pair

variable {x y : ℂ}

lemma reciprocal (h : Pair x y) (hx : x ≠ 0) :
    (x / y)⁻¹ ^ 2 = x + 4 / x := by
  rw [inv_div, div_pow, h.eqn]
  field_simp

lemma ratio_big (h : Pair x y) (hx : 2 < ‖x‖) :
    ‖x‖ - 2 < ‖(x / y)⁻¹‖ ^ 2 := by
  rw [← norm_pow, h.reciprocal (norm_pos_iff.mp (by linarith))]
  rw [← sub_neg_eq_add]
  refine lt_of_lt_of_le ?_ (norm_sub_norm_le _ _)
  rw [sub_lt_sub_iff_left, norm_neg, norm_div]
  norm_num
  rw [div_lt_iff₀ (by linarith)]
  linarith

lemma large_unique (h : Pair x y) {x' y' : ℂ} (h' : Pair x' y')
    (hx : 2 < ‖x‖) (hx' : 2 < ‖x'‖) (e : x / y = x' / y') :
    x = x' ∧ y = y' := by
  have n : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have n' : x' ≠ 0 := norm_pos_iff.mp (by linarith)
  have l : x + 4/x = x' + 4/x' := by rw [← h.reciprocal n, ← h'.reciprocal n', e]
  have ne : x*x' ≠ 4 := by
    intro ee
    have := congrArg norm ee
    norm_num [norm_mul] at this
    nlinarith
  have eq : x = x' := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr ne)
    field_simp at l
    linear_combination l
  refine ⟨eq, ?_⟩
  rwa [← eq, div_eq_mul_inv, div_eq_mul_inv, mul_right_inj' n, inv_inj] at e

end Pair

lemma eventually_big :
    ∀ᶠ z in atImInfty, 2 < ‖xx z‖ := by
  filter_upwards [inv_xx_lim.norm.eventually (gt_mem_nhds (show ‖(0:ℂ)‖ < 2⁻¹ by simp))]
    with z hz
  rwa [norm_inv, inv_lt_inv₀ (norm_pos_iff.mpr (xx_not_zero _)) (by norm_num)] at hz

private lemma fill_large :
    ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ z : ℍ, 1 < z.im ∧ 2 < ‖xx z‖ ∧ xx z / yy z = t := by
  obtain ⟨v,a,v0,d,e⟩ := ratio_q
  have hd := a.hasStrictDerivAt
  rw [d.deriv] at hd
  have h := punct_image hd one_ne_zero (q_fill zero_lt_one (high.and eventually_big))
  rw [v0] at h
  filter_upwards [h]
  rintro t ⟨_,⟨z,⟨hz,hb⟩,rfl⟩,rfl⟩
  exact ⟨_,hz,hb,e z⟩

variable {γ : SL(2,ℤ)}

lemma bounded_cap {f : ℍ → ℂ} : IsBoundedAtImInfty f ↔
    ∃ C, ∀ᶠ z in atImInfty, ‖f z‖ ≤ C := by
  simp [IsBoundedAtImInfty, BoundedAtFilter, Asymptotics.isBigO_iff]

lemma finite_cap_x (h : γ ∉ grp) :
    IsBoundedAtImInfty (fun z => xx (γ • z)) := by
  obtain ⟨r,r0,hr⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp fill_large)
  refine bounded_cap.mpr ⟨2 + r⁻¹ ^ 2, ?_⟩
  filter_upwards [high] with z hz
  by_contra! hlarge
  let a := γ • z
  have hb : 2 < ‖xx a‖ := lt_of_le_of_lt (le_add_of_nonneg_right (sq_nonneg _)) hlarge
  let t := xx a / yy a
  have tn : t ≠ 0 := div_ne_zero (xx_not_zero _) (yy_ne _)
  have ht : dist t 0 < r := by
    rw [dist_zero_right, ← inv_lt_inv₀ r0 (norm_pos_iff.mpr tn), ← norm_inv]
    exact lt_of_pow_lt_pow_left₀ _ (norm_nonneg _)
      (lt_trans (by linarith) ((pair a).ratio_big hb))
  obtain ⟨w,hw,hbw,e⟩ := hr ht tn
  exact other_lands h hz hw
    (xy_lands.mp ((pair a).large_unique (pair w) hb hbw e.symm))

lemma finite_cap_y (h : γ ∉ grp) :
    IsBoundedAtImInfty (fun z => yy (γ • z)) := by
  obtain ⟨C,hC⟩ := bounded_cap.mp (finite_cap_x h)
  refine bounded_cap.mpr ⟨C ^3 + 4*C + 1, ?_⟩
  filter_upwards [hC] with z hz
  have : ‖yy (γ • z)‖^2 ≤ C ^3 + 4*C := by
    rw [← norm_pow, cubic]
    apply norm_add_le_of_le
    · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _
    · norm_num [norm_mul]; exact hz
  nlinarith

lemma ofComplex_an (z : ℍ) : AnalyticAt ℂ (fun w => (ofComplex w : ℂ)) z :=
  analyticAt_id.congr (eventuallyEq_coe_comp_ofComplex z.im_pos).symm

lemma smul_hol (γ : SL(2,ℤ)) : MDiff fun z : ℍ => γ • z :=
  mdifferentiable_smul (g := γ.mapGL ℝ) (by simp)

lemma xx_hol : MDiff xx :=
  fun z => mdifferentiableAt_iff.mpr (xx_an (ofComplex_an z)).differentiableAt

lemma yy_hol : MDiff yy :=
  fun z => mdifferentiableAt_iff.mpr (yy_an (ofComplex_an z)).differentiableAt

lemma xy_invar (hγ : γ ∈ grp) (z : ℍ) :
    xx (γ • z) = xx z ∧ yy (γ • z) = yy z :=
  xy_lands.mpr (Lands.symm ⟨γ, hγ, rfl⟩)

structure Branch (x y : ℂ → ℂ) (w : ℂ) : Prop where
  first : AnalyticAt ℂ x w
  second : AnalyticAt ℂ y w
  near : ∀ᶠ u in 𝓝 w, Pair (x u) (y u)
  inj : ∃ U ∈ 𝓝[≠] w, ∀ u ∈ U, ∀ v ∈ U, x u = x v → y u = y v → u = v

lemma branch (z : ℍ) : Branch (xx ∘ ofComplex) (yy ∘ ofComplex) z where
  first := xx_an (ofComplex_an z)
  second := yy_an (ofComplex_an z)
  near := Eventually.of_forall fun _ => pair _
  inj := by
    obtain ⟨U,hU,h⟩ := local_lands z
    have he : ∀ᶠ w in 𝓝 (z:ℂ), (ofComplex w : ℂ) = w :=
      eventuallyEq_coe_comp_ofComplex z.im_pos
    have t : Tendsto ofComplex (𝓝 (z:ℂ)) (𝓝 z) :=
      isEmbedding_coe.tendsto_nhds_iff.mpr (tendsto_id.congr' (he.mono fun _ e => e.symm))
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (inter_mem (t hU) he), ?_⟩
    rintro u ⟨hu, eu⟩ v ⟨hv, ev⟩ hx hy
    exact eu.symm.trans ((congrArg _ (h _ hu _ hv (xy_lands.mp ⟨hx,hy⟩))).trans ev)

lemma branch_cap (h : γ ∉ grp) :
    ∃ x y, Branch x y 0 ∧ ∀ z : ℍ,
      x (qParam (capWidth γ) z) = xx (γ • z) ∧ y (qParam (capWidth γ) z) = yy (γ • z) := by
  obtain ⟨δ,hδ,step⟩ := cap_step γ
  have hw := capWidth_pos γ
  obtain ⟨x,ax,ex⟩ := fill_in (f := fun z => xx (γ • z)) hw
    (xx_hol.comp (smul_hol γ)) (fun z => by dsimp only; rw [step,(xy_invar hδ _).1]) (finite_cap_x h)
  obtain ⟨y,ay,ey⟩ := fill_in (f := fun z => yy (γ • z)) hw
    (yy_hol.comp (smul_hol γ)) (fun z => by dsimp only; rw [step,(xy_invar hδ _).2]) (finite_cap_y h)
  have high' := q_fill hw high
  refine ⟨_, _, ⟨ax, ay, ?_, _, high', ?_⟩, fun z => ⟨ex z,ey z⟩⟩
  · have ax' := (ax.pow 3).add (analyticAt_const (v := (4:ℂ)) |>.mul ax)
    have e : y^2 =ᶠ[𝓝 (0:ℂ)] _ := (ay.pow 2).frequently_eq_iff_eventually_eq ax' |>.mp
      (high'.mono (by rintro _ ⟨z,hz,rfl⟩; simp [ey,ex,cubic])).frequently
    exact e.mono fun _ h => ⟨h⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hx hy
    rw [ex,ex] at hx
    rw [ey,ey] at hy
    exact q_eq hu hv (xy_lands.mp ⟨hx,hy⟩)

/-! ## Differential -/

def speed (z : ℍ) := deriv (xx ∘ ofComplex) z / (-2 * yy z)

lemma denom_ne (z) : -2 * yy z ≠ 0 := mul_ne_zero (by norm_num) (yy_ne z)

lemma speed_hol : MDiff speed := by
  intro z
  rw [mdifferentiableAt_iff]
  have hy := yy_an (ofComplex_an z)
  have hd := (xx_an (ofComplex_an z)).deriv
  refine ((hd.div ((analyticAt_const (v := (-2:ℂ))).mul hy) ?_).congr ?_).differentiableAt
  · simpa using denom_ne z
  · filter_upwards [eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
    simp only [Function.comp_apply, Pi.div_apply, Pi.mul_apply, speed]
    change (ofComplex w : ℂ) = w at hw
    rw [hw]

lemma speed_deriv (z : ℍ) :
    HasDerivAt (xx ∘ ofComplex) ((-2 * yy z) * speed z) z := by
  rw [speed, mul_div_cancel₀ _ (denom_ne z)]
  exact (xx_an (ofComplex_an z)).differentiableAt.hasDerivAt

open scoped ModularForm

lemma speed_smul (γ : SL(2,ℤ)) (z : ℍ) :
    HasDerivAt (fun u => xx (γ • ofComplex u))
      ((-2 * yy (γ • z)) * (speed ∣[(2:ℤ)] γ) z) z := by
  rw [slash_two, ← mul_assoc]
  simpa [Function.comp_def] using!
    (speed_deriv (γ • z)).comp_of_eq (z:ℂ) (smul_deriv γ z) (by simp)

lemma speed_invar : Invariant grp 2 speed := by
  intro γ hγ
  ext z
  have h := speed_smul γ z
  simp_rw [(xy_invar hγ _).1, (xy_invar hγ _).2] at h
  exact mul_left_cancel₀ (denom_ne z) (h.unique (speed_deriv z))

/-- A disk primitive represents a differential along a cap. -/
structure Tail (γ : SL(2,ℤ)) (a : ℝ) (g : ℍ → ℂ) (v : ℂ → ℂ) : Prop where
  an : AnalyticAt ℂ v 0
  agrees : ∀ᶠ z : ℍ in atImInfty, HasDerivAt (v ∘ qParam a) ((g ∣[(2:ℤ)] γ) z) z

namespace Tail

variable {v w : ℂ → ℂ} {a : ℝ} {f g : ℍ → ℂ}

lemma eq (hf : Tail γ a f v) (ha : 0 < a) :
    ∀ᶠ z : ℍ in atImInfty,
      (f ∣[(2:ℤ)] γ) z = deriv v (qParam a z) * deriv (qParam a) z := by
  filter_upwards [hf.agrees, (qParam_tendsto_atImInfty ha).eventually hf.an.eventually_analyticAt]
    with z hz h
  exact hz.unique (h.differentiableAt.hasDerivAt.comp _ (differentiable_qParam _).hasDerivAt)

lemma limit (hf : Tail γ a f v) (hg : Tail γ a g w) (ha : 0 < a)
    (hne : ∀ z, g z ≠ 0) (hd : deriv w 0 ≠ 0) :
    Tendsto (fun z => f (γ • z) / g (γ • z)) atImInfty
      (𝓝 (deriv v 0 / deriv w 0)) := by
  have h := hf.an.deriv.continuousAt.div hg.an.deriv.continuousAt hd
  refine (h.tendsto.comp (qParam_tendsto_atImInfty ha)).congr' ?_
  filter_upwards [hf.eq ha, hg.eq ha] with z hv hw
  have ne : jac γ z ≠ 0 := inv_ne_zero (pow_ne_zero _ (factor_ne _ _))
  rw [slash_two] at hv hw
  have neq : deriv (qParam a) z ≠ 0 := right_ne_zero_of_mul
    (hw ▸ mul_ne_zero (hne _) ne)
  rw [← mul_div_mul_right _ _ ne, hv, hw, mul_div_mul_right _ _ neq]
  rfl

lemma limit_bound {f : ℍ → ℂ} {b : ℂ} (h : Tendsto f atImInfty (𝓝 b)) :
    IsBoundedAtImInfty f :=
  bounded_cap.mpr ⟨‖b‖+1,h.norm.eventually (ge_mem_nhds (by linarith))⟩

lemma recognize {g : ℍ → ℂ} (hg : MDiff g) (gi : Invariant grp 2 g)
    (ne : ∀ z, speed z ≠ 0)
    (hinf : Tendsto (fun z => g z / speed z) atImInfty (𝓝 1))
    (hcap : ∀ γ : SL(2,ℤ), γ ∉ grp → ∃ b, Tendsto (fun z => g (γ • z) / speed (γ • z))
      atImInfty (𝓝 b)) :
    g = speed := by
  have hi : Invariant grp 0 (g / speed) := by
    apply (invariant_zero_iff ..).mpr
    intro γ h z
    have hne : jac γ z ≠ 0 := inv_ne_zero (pow_ne_zero _ (factor_ne _ _))
    rw [Pi.div_apply, ← mul_div_mul_right _ _ hne, ← slash_two, ← slash_two,
      speed_invar γ h, gi γ h]
    rfl
  have hb (γ : SL(2,ℤ)) : IsBoundedAtImInfty ((g / speed) ∣[(0:ℤ)] γ) := by
    by_cases hγ : γ ∈ grp
    · rw [hi γ hγ]; exact limit_bound hinf
    · obtain ⟨b,hb⟩ := hcap γ hγ
      exact limit_bound (hb.congr fun z => (slash_zero ..).symm)

  obtain ⟨c, e⟩ := (IsForm.of_bounded (hg.div speed_hol ne) hi hb).eq_const
  have hc : 1 = c := tendsto_nhds_unique (hinf.congr (congrFun e)) tendsto_const_nhds
  rw [← hc] at e
  exact funext fun z => (div_eq_one_iff_eq (ne z)).mp (congrFun e z)

end Tail

lemma cap_near {P : ℍ → ℂ → Prop} (h : ∀ᶠ z in atImInfty, P z z) :
    ∀ᶠ z : ℍ in atImInfty, ∀ᶠ w in 𝓝 (z : ℂ), P (ofComplex w) w := by
  obtain ⟨a,ha⟩ := (atImInfty_mem _).mp h
  filter_upwards [(show Tendsto _ atImInfty _ from tendsto_comap).eventually
      (eventually_gt_atTop a)] with z hz
  filter_upwards [eventuallyEq_coe_comp_ofComplex z.im_pos,
    (Complex.continuous_im.tendsto (z:ℂ)).eventually (lt_mem_nhds hz)] with w ew hw
  have e : (ofComplex w : ℂ) = w := ew
  have hp : P (ofComplex w) (ofComplex w) := ha _ (by rw [← coe_im,e]; exact hw.le)
  rwa [e] at hp

/-! ## Lifting analytic branches -/

section

variable {x y : ℂ → ℂ} {w : ℂ} {X Y : ℂ → ℂ} {t : ℂ}

lemma pull (ax : AnalyticAt ℂ x w) (aX : AnalyticAt ℂ X t)
    (d : deriv X t ≠ 0) (e : X t = x w) :
    ∃ v, AnalyticAt ℂ v w ∧ v w = t ∧ ∀ᶠ u in 𝓝 w, X (v u) = x u := by
  have h := aX.hasStrictDerivAt
  exact ⟨_, (aX.analyticAt_localInverse d).comp_of_eq ax e.symm,
    by simp [← e],
    ax.continuousAt.eventually (e ▸ h.eventually_right_inverse d)⟩

lemma Pair.smooth {x y : ℂ} (h : Pair x y) (e : y = 0) : 3*x^2 + 4 ≠ 0 := by
  have := h.eqn
  grind

private lemma Pair.fst {x y z : ℂ} (p : Pair x y) (q : Pair x z)
    (h : y + z ≠ 0) : y = z := by
  have := p.eqn
  have := q.eqn
  grind

private lemma Pair.snd {x y z : ℂ} (p : Pair x y) (q : Pair z y)
    (h : x^2 + x*z + z^2 + 4 ≠ 0) : x = z := by
  have := p.eqn
  have := q.eqn
  grind

lemma Branch.pull_pair (b : Branch x y w)
    (aX : AnalyticAt ℂ X t) (aY : AnalyticAt ℂ Y t)
    (p : ∀ᶠ u in 𝓝 t, Pair (X u) (Y u))
    (ex : X t = x w) (ey : Y t = y w)
    (dx : deriv X t = -2 * Y t) (dy : deriv Y t = -(3 * X t ^2 + 4)) :
    ∃ v, AnalyticAt ℂ v w ∧ v w = t ∧ ∀ᶠ u in 𝓝 w, X (v u) = x u ∧ Y (v u) = y u := by
  by_cases h : Y t ≠ 0
  · obtain ⟨v,a,e,l⟩ := pull b.first aX (by simp [dx,h]) ex
    refine ⟨v,a,e,?_⟩
    have tv : Tendsto v (𝓝 w) (𝓝 t) := e ▸ a.continuousAt
    have n : Y t + y w ≠ 0 := by simp [← ey,← two_mul,h]
    filter_upwards [l,tv.eventually p,b.near,
      ((aY.continuousAt.tendsto.comp tv).add b.second.continuousAt).eventually_ne n]
      with u eq p q n
    rw [eq] at p
    exact ⟨eq,p.fst q n⟩
  · have s := p.self_of_nhds.smooth (not_ne_iff.mp h)
    obtain ⟨v,a,e,l⟩ := pull b.second aY (by rwa [dy,neg_ne_zero]) ey
    refine ⟨v,a,e,?_⟩
    have tv : Tendsto v (𝓝 w) (𝓝 t) := e ▸ a.continuousAt
    have n : X t^2 + X t * x w + x w^2 + 4 ≠ 0 := by rw [← ex]; convert s using 2; ring
    have tX := aX.continuousAt.tendsto.comp tv
    have tx := b.first.continuousAt.tendsto
    filter_upwards [l,tv.eventually p,b.near,
      ((((tX.pow 2).add (tX.mul tx)).add (tx.pow 2)).add_const 4).eventually_ne n]
      with u eq p q n
    rw [eq] at p
    exact ⟨p.snd q n,eq⟩

lemma Branch.pull_ne (b : Branch x y w) {v : ℂ → ℂ} (av : AnalyticAt ℂ v w)
    (h : ∀ᶠ u in 𝓝 w, X (v u) = x u ∧ Y (v u) = y u) :
    deriv v w ≠ 0 := by
  obtain ⟨U,hU,i⟩ := b.inj
  refine punct_deriv av ⟨_, inter_mem hU (mem_nhdsWithin_of_mem_nhds h), ?_⟩
  rintro z ⟨hz,hx,hy⟩ z' ⟨hz',hx',hy'⟩ e
  exact i _ hz _ hz' (by rw [← hx,← hx',e]) (by rw [← hy,← hy',e])

end


/-! ## Primitive tails -/

open scoped Real

def diffForm (f : ℍ → ℂ) := (2 * π * Complex.I) • f

variable {f F : ℍ → ℂ}

lemma primitive_tail (h : IsPrimitive f F) {a : ℝ} {v : ℂ → ℂ}
    (av : AnalyticAt ℂ v 0)
    (e : ∀ᶠ z : ℍ in atImInfty, F (γ • z) = v (qParam a z)) :
    Tail γ a (diffForm f) v := by
  refine ⟨av, ?_⟩
  filter_upwards [cap_near (P := fun z u => F (γ • z) = v (qParam a u)) e] with z hz
  rw [slash_two]
  have d : HasDerivAt (fun u => F (γ • ofComplex u)) (diffForm f (γ • z) * jac γ z) z := by
    simpa [Function.comp_def,diffForm] using!
      (h (γ • z)).comp_of_eq (z:ℂ) (smul_deriv γ z) (by simp)
  exact d.congr_of_eventuallyEq (hz.mono fun _ e => e.symm)

lemma primitive_all (h : IsPrimitive f F) (hf : IsCuspForm grp 2 f) (γ : SL(2,ℤ)) :
    ∃ v, Tail γ (capWidth γ) (diffForm f) v := by
  obtain ⟨δ,hδ,step⟩ := cap_step γ
  obtain ⟨b,e⟩ := h.transform (hf.invariant δ hδ)
  have sub : CongruenceSubgroup.Gamma 32 ≤ grp := gamma_le_gamma0 32
  obtain ⟨c,t⟩ := h.limit_int (hf.mono sub) γ
  let a : ℝ := capWidth γ
  have add (z : ℍ) : F (γ • (a +ᵥ z)) = F (γ • z) + b := by rw [step,e]
  have tv : Tendsto (a +ᵥ ·) atImInfty atImInfty := by
    refine tendsto_comap_iff.mpr ?_
    simpa [Function.comp_def] using!
      (tendsto_comap : Tendsto im atImInfty atTop)
  have hb : c = c + b := tendsto_nhds_unique ((t.comp tv).congr add) (t.add_const b)
  have hp : Period a (fun z => F (γ • z)) :=
    fun z => (add _).trans (by simp [show b = 0 by simpa using hb.symm])
  obtain ⟨v,av,ev⟩ := fill_in (capWidth_pos _) (h.holo.comp (smul_hol γ)) hp (Tail.limit_bound t)
  exact ⟨_,primitive_tail h av (Eventually.of_forall fun z => (ev z).symm)⟩

lemma recognize (h : IsPrimitive f F) (hf : IsCuspForm grp 2 f)
    (ne : ∀ z, speed z ≠ 0)
    (cap : ∀ γ : SL(2,ℤ), γ ∉ grp →
      ∃ v, Tail γ (capWidth γ) speed v ∧ deriv v 0 ≠ 0)
    (inf : ∃ v, Tail 1 1 speed v ∧ deriv v 0 = 1)
    {w : ℂ → ℂ} (aw : AnalyticAt ℂ w 0) (dw : deriv w 0 = 1)
    (hw : ∀ᶠ z : ℍ in atImInfty, F z = w (qParam 1 z)) :
    diffForm f = speed := by
  have hf' : IsCuspForm grp 2 (diffForm f) := hf.smul _
  apply Tail.recognize hf'.controlled.holo hf'.invariant ne
  · obtain ⟨v,hv,dv⟩ := inf
    have tail : Tail 1 1 (diffForm f) w := primitive_tail h aw (by simpa)
    simpa [dw,dv] using tail.limit hv zero_lt_one ne (dv.symm ▸ one_ne_zero)
  · intro γ hγ
    obtain ⟨v,hv,dv⟩ := cap γ hγ
    obtain ⟨w,hw⟩ := primitive_all h hf γ
    exact ⟨_, hw.limit hv (capWidth_pos γ) ne dv⟩

/-- Local comparison of a lift with the primitive. -/
lemma compare (h : IsPrimitive f F) (e : diffForm f = speed) {z : ℍ} {v : ℂ → ℂ}
    (dv : ∀ᶠ w : ℍ in 𝓝 z, HasDerivAt v (speed w) w) :
    ∀ᶠ w : ℍ in 𝓝 z, v w - F w = v z - F z := by
  have t : Tendsto ofComplex (𝓝 (z:ℂ)) (𝓝 z) :=
    isEmbedding_coe.tendsto_nhds_iff.mpr
      (tendsto_id.congr' (eventuallyEq_coe_comp_ofComplex z.im_pos).symm)
  have d : ∀ᶠ u in 𝓝 (z:ℂ), HasDerivAt (v - F ∘ ofComplex) 0 u := by
    filter_upwards [t.eventually dv,eventuallyEq_coe_comp_ofComplex z.im_pos] with u du eu
    have dF : HasDerivAt (F ∘ ofComplex) (speed (ofComplex u)) (ofComplex u) :=
      by rw [← e]; exact h _
    simpa [show (ofComplex u : ℂ) = u from eu] using du.sub dF
  obtain ⟨r,hr,dr⟩ := Metric.eventually_nhds_iff.mp d
  filter_upwards [continuous_coe.tendsto z (Metric.ball_mem_nhds _ hr)] with w hw
  simpa using Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball ..).isPreconnected
    (fun _ hu => (dr hu).differentiableAt.differentiableWithinAt)
    (fun _ hu => (dr hu).deriv)
    (show (w:ℂ) ∈ Metric.ball (z:ℂ) r from hw) (Metric.mem_ball_self hr)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P6.CAL.X
