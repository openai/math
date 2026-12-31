module

public import OAI.MathematicalPhysics.NewtonianGravity.Phase
import OAI.MathematicalPhysics.NewtonianGravity.CConv.Partial
import OAI.MathematicalPhysics.NewtonianGravity.ImplicitConv

/-!
# Tuning

We now solve five equations. The passage length tends to infinity; we adjust
two parameters and three choices in the station coordinates. See `trial` for
the data to be tuned.

* Value of G at 0: adjusted by splitting parameter and stiff displacement.
* Derivative of G in soft direction: adjusted by soft displacement (fold!)
  and choice of axes.
* Soft-soft mixed derivative (after taking out small factor): adjusted by
  rotation phase.

More precisely, in the limit, the Jacobian at our base solution is triangular
in this ordering, with last diagonal entry nonzero by the phase calculation.
Hence we may tune with any smaller-order target effects as specified for
the model parameters A,B. Symmetry provides the remaining coefficient
information without further tuning.

This constructs the `Tuning` input of `Blowup` (so its gates and growth results
apply), now with the concrete coordinate maps to the soft system.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus

open Filter Set Fold Transmit
open scoped Topology ContDiff OAI.MathematicalPhysics.NewtonianGravity.FastNormed
    OAI.MathematicalPhysics.NewtonianGravity.FastBox

section

variable {E F G ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {l : Filter ι} {x : E}

theorem root_ready {f : ι → E → F} {g : E → F} (h : CConv ω l x f g)
    (he : g x = 0) (hd : (fderiv ℝ g x).IsInvertible) :
    Tendsto (fun i => rootNear (f i) x) l (𝓝 x) ∧
    ∀ᶠ i in l, f i (rootNear (f i) x) = 0 := by
  have hi := (cConv_id (x := ((0 : ℝ), x))).snd.post h
  have s := hi.implicit le_top he hd
  constructor
  · have hs := s.conv.tendsto_center
    rw [s.center] at hs
    exact hs
  · exact (tendsto_id.prodMk tendsto_const_nhds).eventually s.solves

omit [FiniteDimensional ℝ F] in
private theorem cv_partial {f : ι → E × F → G} {g : E × F → G}
    (h : CConv ω l (x, 0) f g) (v : F) :
    CConv ω l x (fun i u => fderiv ℝ (fun y => f i (u, y)) 0 v)
      (fun u => fderiv ℝ (fun y => g (u, y)) 0 v) := by
  have hi := (cConv_id.prodMk cConv_zero).post (h.fderiv_right (k' := ω) le_top)
  exact hi.clm_apply (cConv_const tendsto_const_nhds)

end

namespace Sheet
variable (D : Sheet)

def linkRaw (n : ℕ) (w : Vars) (z : P4) :=
  w.mom (D.momentum n (D.param n w) (w.pos z.1, w.pos z.2))

/-- Gap in the limit, for nearby tuning variables. -/
def gap (w : Vars) (x : Q) :=
  w.mom (D.toSlide.gap (D.limit w) (w.pos x))

theorem gap_mid (φ : ℝ) : D.gap (mid φ) = D.toSlide.gap D.S.p0 :=
  funext fun x => by rw [gap, pos_mid, mom_mid, limit_mid]

namespace Resonance
variable {D} (r : D.Resonance)

def radius (n : ℕ) (w : Vars) := r.c * D.power n (D.param n w)

def trial (A B : ℝ) (n : ℕ) (w : Vars) : Zoom where
  A := A
  B := B
  r := r.radius n w
  pos := mul_pos r.pos (D.power_pos _ _)
  T := D.raw n (D.param n w) w
  L := D.linkRaw n w

/-- Trial residual to be solved. -/
def test (A B : ℝ) (n : ℕ) (w : Vars) : Vars :=
  let Z := r.trial A B n w
  (Z.G 0 - pair (-A * Z.r ^ 4) 0,
    fderiv ℝ Z.G 0 e₀ - pair (-2 * Z.r ^ 2) 0,
    fderiv ℝ Z.I 0 (0, e₀) 0 - B * Z.r)

/-- Normalized interaction in the limit. -/
def interaction (w : Vars) (z : P4) :=
  let J (y : Q) := D.echo (D.limit w) w.2.2 (w.pos z.1, w.pos y)
  r.c⁻¹ • w.mom (J z.2 - J 0)

def limitTest (w : Vars) : Vars :=
  (D.gap w 0, fderiv ℝ (D.gap w) 0 e₀, fderiv ℝ (r.interaction w) 0 (0, e₀) 0)

/-! ## Convergence -/

lemma cv_radius :
    CConv ω atTop (mid r.φ) r.radius (fun _ => 0) := by
  have hp := D.cv_power
  rw [← D.limit_mid r.φ] at hp
  have h := (cConv_const (tendsto_const_nhds (x := r.c))).mul ((D.cv_param _).post hp)
  simp only [mul_zero] at h
  exact h

end Resonance

lemma cv_linkRaw (φ : ℝ) :
    CConv ω atTop (mid φ, 0)
      (fun n z => D.linkRaw n z.1 z.2)
      (fun z => z.1.mom (D.A.v (D.limit z.1) (z.1.pos z.2.1))) := by
  have hi : CConv ω (atTop (α := ℕ)) (mid φ, (0 : P4)) (fun _ z => z) (fun z => z) := cConv_id
  have h := (hi.fst.post (D.cv_param _)).prodMk
    ((cv_pos hi.fst hi.snd.fst).prodMk (cv_pos hi.fst hi.snd.snd))
  have hv : CConv ω atTop (D.limit (mid φ), (mid φ).pos 0, (mid φ).pos 0)
      (fun n z => D.momentum n z.1 z.2) (fun z => D.A.v z.1 z.2.1) := by
    rw [limit_mid, pos_mid]
    exact D.cv_momentum
  exact cv_mom hi.fst (h.post hv)

private lemma cv_normRaw (φ : ℝ) :
    CConv ω atTop (mid φ, (0 : P4))
      (fun n z => D.normalized n (D.param n z.1) (z.1.pos z.2.1, z.1.pos z.2.2))
      (fun z => D.echo (D.limit z.1) z.1.2.2 (z.1.pos z.2.1, z.1.pos z.2.2)) := by
  have hi : CConv ω (atTop (α := ℕ)) (mid φ, (0 : P4)) (fun _ z => z) (fun z => z) := cConv_id
  exact D.cv_normalized tendsto_id (hi.fst.post (D.cv_param _)) hi.fst.snd.snd
    ((cv_pos hi.fst hi.snd.fst).prodMk (cv_pos hi.fst hi.snd.snd))
    (D.limit_mid φ) (Prod.ext (pos_mid ..) (pos_mid ..))
    ((eventually_gt_atTop 0).mono fun _ hn _ => detune_eq _ hn _)

namespace Resonance
variable {D} (r : D.Resonance)

section

variable (a b : ℕ → ℝ) {n : ℕ → ℕ}

theorem cv_G (hn : Tendsto n atTop atTop) :
    CConv ω atTop (mid r.φ, 0)
      (fun i z => (r.trial (a i) (b i) (n i) z.1).G z.2)
      (fun z => D.gap z.1 z.2) := by
  have hi : CConv ω atTop (mid r.φ, (0 : Q)) (fun _ : ℕ => id) id := cConv_id
  have h := (hi.fst.prodMk (hi.snd.prodMk cConv_zero)).post ((D.cv_linkRaw _).reindex hn)
  refine ((cConv_const (tendsto_const_nhds (x := (2 : ℝ)))).smul h).congr
    (.of_forall fun _ => rfl) (.of_forall fun z => map_smul _ _ _)

theorem cv_I (hn : Tendsto n atTop atTop) :
    CConv ω atTop (mid r.φ, 0)
      (fun i z => (r.trial (a i) (b i) (n i) z.1).I z.2)
      (fun z => r.interaction z.1 z.2) := by
  have hi : CConv ω atTop (mid r.φ, (0 : P4)) (fun _ : ℕ => id) id := cConv_id
  have h := (D.cv_normRaw r.φ).reindex hn
  have h' := h.sub ((hi.fst.prodMk (hi.snd.fst.prodMk cConv_zero)).post h)
  refine ((cConv_const (tendsto_const_nhds (x := r.c⁻¹))).smul (cv_mom hi.fst h')).congr
    (.of_forall fun ⟨i, w, z⟩ => ?_) (.of_forall fun _ => rfl)
  dsimp only [id, Zoom.I, trial, linkRaw, radius, Vars.mom, normalized]
  rw [← smul_sub, sub_sub_sub_cancel_right, map_smul, map_sub, smul_smul, mul_inv]

variable {a b} {A B : ℝ}

theorem cv_test
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B)) (hn : Tendsto n atTop atTop) :
    CConv ω atTop (mid r.φ) (fun i => r.test (a i) (b i) (n i)) r.limitTest := by
  have hg := r.cv_G a b hn
  have hi := r.cv_I a b hn
  have hr := r.cv_radius.reindex hn
  have h₁ := ((cConv_id.prodMk cConv_zero).post hg).sub
    (cv_pair ((cConv_const ha).neg.mul (hr.pow 4)) cConv_zero)
  have h₂ := (cv_partial hg e₀).sub
    (cv_pair ((cConv_const (tendsto_const_nhds (x := (-2 : ℝ)))).mul (hr.pow 2)) cConv_zero)
  have h₃ := (cv_proj (cv_partial hi (0, e₀)) 0).sub ((cConv_const hb).mul hr)
  simp only [zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
    mul_zero, show pair 0 0 = 0 from eq_two rfl rfl, sub_zero] at h₁ h₂ h₃
  exact h₁.prodMk (h₂.prodMk h₃)

end

theorem test_smooth : ContDiffAt ℝ ω r.limitTest (mid r.φ) :=
  (r.cv_test (tendsto_const_nhds (x := 0)) (tendsto_const_nhds (x := 0)) tendsto_id).contDiffAt

/-! ## Triangularity at the limit -/

end Resonance

section

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem dx_right {f : E × F → G} {x y} (h : DifferentiableAt ℝ f (x, y)) (v : F) :
    Dx (x, y) (0, v) f (fderiv ℝ (fun t => f (x, t)) y v) := by
  rw [partial_right h]
  exact Dx.fderiv h _

private theorem dx_both {f : E × F → G} {x y} (h : DifferentiableAt ℝ f (x, y)) (u : E) (v : F) :
    Dx (x, y) (u, v) f
      (fderiv ℝ (fun t => f (t, y)) x u + fderiv ℝ (fun t => f (x, t)) y v) := by
  have h₁ := ((Dx.id x u).prodMk (Dx.const x u y)).nextMap (Dx.fderiv h _)
  refine (Dx.fderiv h _).congr ?_
  rw [h₁.eq, ← (dx_right h v).eq, ← map_add]
  simp

private theorem dx_rot (φ t : ℝ) (x : Q) :
    Dx φ t (fun y => rot y x) (t • J (rot φ x)) :=
  ((Dx.of_hasDerivAt (hasDerivAt_rot φ) t).clm_apply (Dx.const _ _ x)).congr
    (by rw [map_zero, add_zero]; rfl)

end

private theorem dx_angle (w v : Vars) : Dx w v Vars.angle v.angle :=
  dx_proj (Dx.id w v).snd.fst 1

private theorem dx_mom {φ : ℝ} {v : Vars} {f : Vars → Q} {x}
    (h : Dx (mid φ) v f x) (hf : f (mid φ) = 0) :
    Dx (mid φ) v (fun w => w.mom (f w)) x := by
  refine (((dx_angle _ _).neg.nextMap (Dx.of_hasDerivAt (hasDerivAt_rot _) _)).clm_apply h).congr ?_
  rw [hf, map_zero, zero_add, angle_mid, neg_zero, rot_zero]
  rfl

private def whereAt (w : Vars) := (D.limit w, w.1)

private theorem dx_where (φ : ℝ) (v : Vars) :
    Dx (mid φ) v D.whereAt ((v.split, 0), v.1) :=
  have hi := Dx.id (mid φ) v
  (((dx_proj hi.snd.fst 0).add_const _).prodMk (Dx.const ..)).prodMk hi.fst

private theorem where_mid (φ : ℝ) : D.whereAt (mid φ) = (D.S.p0, 0) :=
  Prod.ext (D.limit_mid _) rfl

theorem smooth_slide_gap : ContDiffAt ℝ ω (Function.uncurry D.toSlide.gap) (D.S.p0, 0) :=
  (contDiffAt_const (c := (2 : ℝ))).smul D.good.stable.smooth

private theorem dx_frozen (φ : ℝ) (v : Vars) :
    Dx (mid φ) v (fun w => D.gap w 0)
      (fderiv ℝ (fun p => D.toSlide.gap p 0) D.S.p0 (v.split, 0)
        + -(v.1 1) • e₁) := by
  have h := dx_both (D.smooth_slide_gap.differentiableAt (by simp)) (v.split, 0) v.1
  change Dx _ _ _ (_ + fderiv ℝ (D.toSlide.gap D.S.p0) 0 v.1) at h
  rw [D.good.jet.linear, ← D.where_mid φ] at h
  have h' := (D.dx_where φ v).nextMap h
  simp only [gap, Vars.pos_zero]
  refine dx_mom h' ?_
  rw [limit_mid]
  exact D.good.jet.value

private theorem kernel1 {φ : ℝ} {v : Vars}
    (h : Dx (mid φ) v (fun w => D.gap w 0) 0) :
    v.split = 0 ∧ v.1 1 = 0 := by
  have he := (D.dx_frozen φ v).eq.symm.trans h.eq
  have : (v.split, (0 : ℝ)) = v.split • ((1 : ℝ), (0 : ℝ)) :=
    Prod.ext (mul_one _).symm (mul_zero _).symm
  rw [this, map_smul] at he
  have h₀ := congrArg (fun x : Q => x 0) he
  simp only [add_apply, smul_apply, e₁, pair₀, mul_zero, add_zero] at h₀
  have hs := (mul_eq_zero.mp h₀).resolve_right D.good.jet.splitting
  rw [hs, zero_smul, zero_add] at he
  exact ⟨hs, neg_eq_zero.mp ((smul_eq_zero.mp he).resolve_right e₁_ne)⟩

private def matrix (z : Plane × Q) := fderiv ℝ (D.toSlide.gap z.1) z.2

private theorem matrix_smooth : ContDiffAt ℝ ω D.matrix (D.S.p0, 0) :=
  have h : ContDiffAt ℝ ω
      (Function.uncurry (fun z : Plane × Q => D.toSlide.gap z.1)) ((D.S.p0, 0), 0) :=
    ccomp (f := fun z : (Plane × Q) × Q => (z.1.1, z.2)) D.smooth_slide_gap
      (contDiffAt_id.fst.fst.prodMk contDiffAt_id.snd)
  h.fderiv (g := Prod.snd) contDiffAt_id.snd le_top

private theorem slope_eq (φ : ℝ) :
    ∀ᶠ w in 𝓝 (mid φ), fderiv ℝ (D.gap w) 0 e₀ =
      w.mom (D.matrix (D.whereAt w) (rot w.angle e₀)) := by
  have hc : Tendsto D.whereAt (𝓝 (mid φ)) (𝓝 (D.S.p0, 0)) :=
    D.where_mid φ ▸ (D.dx_where φ 0).diff.continuousAt
  refine (hc.eventually (D.smooth_slide_gap.eventually (by simp))).mono fun w h => ?_
  have hg : ContDiffAt ℝ ω (D.toSlide.gap (D.limit w)) (w.pos 0) := by
    rw [Vars.pos_zero]
    exact ccomp (f := fun x => (D.limit w, x)) h (contDiffAt_const.prodMk contDiffAt_id)
  have hp : Dx 0 e₀ w.pos (rot w.angle e₀) := (Dx.clm ..).add_const _
  have hv := ((hp.nextMap (Dx.fderiv (hg.differentiableAt (by simp)) _)).clm_comp
    (rot (-w.angle))).eq
  rw [Vars.pos_zero] at hv
  exact hv

theorem soft_zero : fderiv ℝ (D.toSlide.gap D.S.p0) 0 e₀ = 0 := by
  rw [D.good.jet.linear, e₀, pair₁, neg_zero, zero_smul]

private theorem dx_slope {v : Vars} (hs : v.split = 0) (φ : ℝ) :
    Dx (mid φ) v (fun w => fderiv ℝ (D.gap w) 0 e₀)
      (fderiv ℝ (fderiv ℝ (D.toSlide.gap D.S.p0)) 0 v.1 e₀ + (-v.angle) • e₁) := by
  have hw := D.dx_where φ v
  rw [hs] at hw
  have hm := dx_right (D.matrix_smooth.differentiableAt (by simp)) v.1
  rw [← D.where_mid φ] at hm
  have h := (hw.nextMap hm).clm_apply ((dx_angle _ _).nextMap (dx_rot _ _ e₀))
  have he : rot (mid φ).angle e₀ = e₀ := by rw [angle_mid, rot_zero]; rfl
  have hm' : D.matrix (D.whereAt (mid φ)) = fderiv ℝ (D.toSlide.gap D.S.p0) 0 := by
    rw [where_mid]
    rfl
  rw [he, hm', D.good.jet.linear, smul_apply, J_snd,
    show e₀ 0 = 1 from rfl, mul_one] at h
  refine (dx_mom h ?_).congr_of_eventuallyEq (D.slope_eq φ)
  rw [he, hm', D.soft_zero]

private theorem kernel2 {v : Vars} (hs : v.split = 0) (hy : v.1 1 = 0) {φ : ℝ}
    (h : Dx (mid φ) v (fun w => fderiv ℝ (D.gap w) 0 e₀) 0) :
    v = mid v.2.2 := by
  have he := (D.dx_slope hs φ).eq.symm.trans h.eq
  have hx : v.1 = v.1 0 • e₀ :=
    eq_two (mul_one _).symm (hy.trans (mul_zero _).symm)
  rw [hx, map_smul, _root_.smul_apply] at he
  have h₀ := congrArg (fun x : Q => x 0) he
  have hq : fderiv ℝ (fderiv ℝ (D.toSlide.gap D.S.p0)) 0 e₀ e₀ 0 = 2 :=
    D.good.jet.quadratic
  simp only [add_apply, smul_apply, e₁, pair₀, mul_zero, add_zero, hq] at h₀
  have hz := (mul_eq_zero.mp h₀).resolve_right (by norm_num)
  rw [hz, zero_smul, zero_add] at he
  have ha := neg_eq_zero.mp ((smul_eq_zero.mp he).resolve_right e₁_ne)
  exact Prod.ext (eq_two hz hy) (Prod.ext (eq_two hs ha) rfl)

namespace Resonance
variable {D} (r : D.Resonance)

/-- The normalized mixed coefficient along the phase axis. -/
theorem mix_mid (φ : ℝ) :
    fderiv ℝ (r.interaction (mid φ)) 0 (0, e₀) =
      r.c⁻¹ • D.column φ := by
  have hs : ContDiffAt ℝ ω (D.echo D.S.p0 φ) 0 :=
    ccomp (f := fun z => (D.S.p0, φ, z)) (D.echo_smooth φ)
      (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  have hu : ContDiffAt ℝ ω (D.send D.S.p0) 0 :=
    ccomp (f := fun x => (D.S.p0, x)) D.send_smooth (contDiffAt_const.prodMk contDiffAt_id)
  have hd := hs.differentiableAt (by simp)
  have hz := ((Dx.id (0 : P4) (0, e₀)).fst.prodMk (Dx.const _ _ (0 : Q))).nextMap
    (Dx.fderiv hd _)
  have he := (dx_right hd e₀).sub (hz.congr (map_zero (fderiv ℝ _ 0)))
  have h₁ : Dx 0 e₀ (fun x => D.echo D.S.p0 φ (0, x)) (D.column φ) :=
    ((Dx.fderiv (hu.differentiableAt (by simp)) _).clm_comp (rot φ)).clm_comp (D.recv D.S.p0 0)
  rw [sub_zero, h₁.eq] at he
  unfold interaction
  simp only [limit_mid, pos_mid, mom_mid]
  exact (he.const_smul _).eq

theorem center_zero : r.limitTest (mid r.φ) = 0 := by
  rw [limitTest, gap_mid, D.good.jet.value, D.soft_zero, r.mix_mid,
    smul_apply, r.soft, mul_zero]
  rfl

private theorem kernel3 {u : ℝ}
    (h : Dx (mid r.φ) (mid u) r.limitTest 0) :
    u = 0 := by
  -- Restrict to the phase axis.
  have hm : Dx r.φ u mid (mid u) :=
    (Dx.const ..).prodMk ((Dx.const ..).prodMk (Dx.id ..))
  have mh : Dx r.φ u (fun t => fderiv ℝ (r.interaction (mid t)) 0 (0, e₀) 0) 0 :=
    (hm.nextMap h).snd.snd
  simp only [r.mix_mid] at mh
  let x := fderiv ℝ (D.send D.S.p0) 0 e₀
  have mc : Dx r.φ u D.column (D.recv D.S.p0 0 (u • J (rot r.φ x))) :=
    (dx_rot _ _ x).clm_comp (D.recv D.S.p0 0)
  have he := (dx_proj (mc.const_smul r.c⁻¹) 0).eq.symm.trans mh.eq
  rw [smul_apply, map_smul, smul_apply] at he
  exact (mul_eq_zero.mp
    ((mul_eq_zero.mp he).resolve_left (inv_ne_zero r.pos.ne'))).resolve_right r.tangent

theorem invertible : (fderiv ℝ r.limitTest (mid r.φ)).IsInvertible := by
  refine Symp.isInvertible_of_injective ((injective_iff_map_eq_zero _).mpr fun v hv => ?_) rfl
  have h := Dx.mk (r.test_smooth.differentiableAt (by simp)) hv
  obtain ⟨hs, hy⟩ := D.kernel1 h.fst
  have he := D.kernel2 hs hy h.snd.fst
  rw [he] at h ⊢
  rw [r.kernel3 h]
  rfl

/-! ## Solving and obtaining the Zoom properties -/

def solution (A B : ℝ) (n : ℕ) :=
  rootNear (r.test A B n) (mid r.φ)

def zoom (A B : ℝ) (n : ℕ) :=
  r.trial A B n (r.solution A B n)

/-- A single root gives all the tuning identities once we have symmetry. -/
private theorem tuned {A B : ℝ} {n : ℕ} {w : Vars}
    (h : r.test A B n w = 0) (hs : (r.trial A B n w).Symmetric) :
    (r.trial A B n w).Tuned := by
  have h₁ := sub_eq_zero.mp (congrArg Prod.fst h)
  have h₂ := sub_eq_zero.mp (congrArg Prod.fst (congrArg Prod.snd h))
  have h₃ := sub_eq_zero.mp (congrArg Prod.snd (congrArg Prod.snd h))
  refine ⟨h₁, h₂, ?_, h₃⟩
  rw [← hs.1, h₂, pair₁]

private theorem trial_link (A B : ℝ) (n : ℕ) (w : Vars) (x y : Q)
    (h : let p := D.param n w
         D.back n p (w.pos x, D.momentum n p (w.pos x, w.pos y)) =
           (w.pos y, -D.momentum n p (w.pos y, w.pos x))) :
    (r.trial A B n w).Link x y := by
  apply w.frame.injective
  dsimp only [trial, linkRaw]
  rw [D.raw_frame, w.frame_point, show -w.mom _ = w.mom (-_) from (map_neg ..).symm,
    w.frame_point]
  exact h

section

variable {a b : ℕ → ℝ} {A B : ℝ} {n : ℕ → ℕ}

/-- Solve simultaneously along any sequence of parameters and lengths with limits. -/
theorem solutions (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hn : Tendsto n atTop atTop) :
    Tendsto (fun i => r.solution (a i) (b i) (n i)) atTop (𝓝 (mid r.φ)) ∧
    ∀ᶠ i in atTop, r.test (a i) (b i) (n i) (r.solution (a i) (b i) (n i)) = 0 :=
  root_ready (r.cv_test ha hb hn) r.center_zero r.invertible

variable {w : ℕ → Vars}

lemma param_tendsto (hn : Tendsto n atTop atTop) (hw : Tendsto w atTop (𝓝 (mid r.φ))) :
    Tendsto (fun i => D.param (n i) (w i)) atTop (𝓝 D.S.p0) := by
  have h := ((D.cv_param _).reindex hn).tendsto_apply hw
  rw [limit_mid] at h
  exact h

private lemma trial_links (a b : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (hw : Tendsto w atTop (𝓝 (mid r.φ))) :
    ∀ᶠ z : ℕ × P4 in atTop ×ˢ 𝓝 0,
      (r.trial (a z.1) (b z.1) (n z.1) (w z.1)).Link z.2.1 z.2.2 := by
  have hi : CConv ω (atTop (α := ℕ)) (0 : P4) (fun _ z => z) (fun z => z) := cConv_id
  have hz := ((cv_pos (cConv_const hw) hi.fst).prodMk
    (cv_pos (cConv_const hw) hi.snd)).tendsto
  simp only [pos_mid] at hz
  exact (((hn.comp tendsto_fst).prodMk
    (((r.param_tendsto hn hw).comp tendsto_fst).prodMk_nhds hz)).eventually D.spans).mono
      fun z h => r.trial_link _ _ _ _ _ _ h

lemma cv_trial_L (a b : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (hw : Tendsto w atTop (𝓝 (mid r.φ))) :
    CConv ω atTop 0 (fun i => (r.trial (a i) (b i) (n i) (w i)).L)
      (fun z => D.A.v D.S.p0 z.1) := by
  have h := ((cConv_const hw).prodMk cConv_id).post ((D.cv_linkRaw r.φ).reindex hn)
  simp only [limit_mid, pos_mid, mom_mid] at h
  exact h

private lemma trial_symmetry (a b : ℕ → ℝ) (hn : Tendsto n atTop atTop)
    (hw : Tendsto w atTop (𝓝 (mid r.φ))) :
    ∀ᶠ i in atTop, (r.trial (a i) (b i) (n i) (w i)).Symmetric := by
  filter_upwards [
    (r.param_tendsto hn hw).eventually D.raw_chart,
    (tendsto_id.prodMk tendsto_const_nhds).eventually
      (r.cv_trial_L a b hn hw).eventually_contDiffAt,
    (r.trial_links a b hn hw).curry
  ] with i hc hl hs
  specialize hc (n i) (w i)
  have hp := hc.preserves
  rw [one_smul] at hp
  exact Zoom.symmetric hc.differentiable hp (hl.differentiableAt (by simp)) hs

private lemma symmetric_limit {Z : ℕ → Zoom} {j}
    (hs : ∀ᶠ i in atTop, (Z i).Symmetric) (hj : CConv ω atTop 0 (fun i => (Z i).I) j) :
    fderiv ℝ j 0 (0, e₀) 1 = fderiv ℝ j 0 (0, e₁) 0 := by
  have h := hj.fderiv (k' := ω) le_top
  have lim (x : Q) (k : Fin 2) :=
    (cv_proj (h.clm_apply (cConv_const (tendsto_const_nhds (x := ((0 : Q), x))))) k).tendsto_center
  exact tendsto_nhds_unique_of_eventuallyEq (lim _ _) (lim _ _) (hs.mono fun _ z => z.2)

attribute [local irreducible] trial solution interaction

lemma limit_zoom (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 B))
    (hn : Tendsto n atTop atTop) :
    ZoomLimit atTop (fun i => r.zoom (a i) (b i) (n i)) A B := by
  unfold zoom
  obtain ⟨hw, h⟩ := r.solutions ha hb hn
  have hs := r.trial_symmetry a b hn hw
  refine ⟨by unfold trial; exact ha, by unfold trial; exact hb,
    by unfold trial; exact (r.cv_radius.reindex hn).tendsto_apply hw,
    (h.and hs).mono (fun _ z => r.tuned z.1 z.2), r.trial_links a b hn hw, ?_, ?_⟩
  · have hg := ((cConv_const hw).prodMk cConv_id).post (r.cv_G a b hn)
    simp only [gap_mid] at hg
    refine ⟨_, hg, ?_, D.good.jet.quadratic⟩
    rw [D.good.jet.linear, e₁, pair₁, smul_apply]
    exact mul_one _
  · have hi := ((cConv_const hw).prodMk cConv_id).post (r.cv_I a b hn)
    have he : fderiv ℝ (r.interaction (mid r.φ)) 0 (0, e₀) 1 = 1 := by
      rw [r.mix_mid, r.eqn, inv_smul_smul₀ r.pos.ne']
      rfl
    exact ⟨r.interaction (mid r.φ), hi, he, (symmetric_limit hs hi).symm.trans he⟩

end

/-! ## The tuning and its extra convergence data -/

def parameter (A B : ℝ) (n : ℕ) :=
  D.param n (r.solution A B n)

theorem solution_lim (A B : ℝ) :
    Tendsto (r.solution A B) atTop (𝓝 (mid r.φ)) :=
  (r.solutions tendsto_const_nhds tendsto_const_nhds tendsto_id).1

theorem parameter_lim (A B : ℝ) :
    Tendsto (r.parameter A B) atTop (𝓝 D.S.p0) :=
  r.param_tendsto tendsto_id (r.solution_lim A B)

theorem link_lim (A B : ℝ) :
    CConv ω atTop 0 (fun n => (r.zoom A B n).L) (fun z => D.A.v D.S.p0 z.1) :=
  r.cv_trial_L _ _ tendsto_id (r.solution_lim A B)

theorem zoom_T (A B : ℝ) (n : ℕ) :
    (r.zoom A B n).T = D.raw n (r.parameter A B n) (r.solution A B n) := rfl

theorem tuning : Tuning r.zoom where
  exact_A _ _ _ := rfl
  limit := r.limit_zoom
  rate A B := by
    refine ⟨Real.log D.S.r, Real.log_neg D.good.valid.pos D.good.valid.lt, ?_⟩
    have h := D.base_smooth.continuousAt.tendsto.comp (r.parameter_lim A B)
    rw [D.base₀] at h
    have h' := (tendsto_const_nhds (x := Real.log r.c)).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))
    have h'' := h'.add (h.log D.good.valid.pos.ne')
    rw [zero_add] at h''
    refine h''.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
    change Real.log r.c / n + Real.log (D.base (r.parameter A B n)) =
      Real.log (r.c * D.power n (r.parameter A B n)) / n
    rw [Real.log_mul r.pos.ne' (D.power_pos _ _).ne', power,
      Real.log_pow, add_div, mul_div_cancel_left₀ _ (by positivity)]

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus.Sheet.Resonance
