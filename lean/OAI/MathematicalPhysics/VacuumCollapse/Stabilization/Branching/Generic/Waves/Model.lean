module

public import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves.Certify
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Generic.Waves.Fades
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EAlg.GeometryAPI
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.UPar
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.Grow
meta import OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Names

namespace OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves

open scoped Names

open_stabilization_methods

/-!
# Superposition of certified probing models

Core lemmas on `Certify`, and provision of `Cut`, `CertifyAPI`
and `CutAPI`.
-/

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section
open scoped Extensions.Matrix
open SmoothBranching SmoothBranching.Generic SmoothBranching.Generic.Waves

open Set Filter SmoothBranching.Ultra Branching.EAlg SmoothBranching.EAlg Branching.Stab SmoothBranching.Stab Branching.WJ SmoothBranching.WJ Branching.Wedge SmoothBranching.Wedge
open scoped ContDiff Topology Matrix.Norms.Elementwise
open scoped SmoothBranching.FastInstances SmoothBranching.FastInstances.Normed SmoothBranching.FastInstances.Elementwise
open scoped SmoothBranching.Weyl.Fast

sb_fix_matrix
open scoped WaveFast

namespace Test
open scoped SmoothBranching.Ultra.Grow SmoothBranching.Ultra.UPar

variable {θ : Turf} {τ : Take θ} {s : Show θ} {M : Mold}

/-! ## Region -/

lemma coord_tip (hm : M.Built s.ref) (t : ℝ) :
    s.view.coord (s.tip.tip t) = 0 := by
  let X := (s.ref.s t).X 0
  change (s.ref.s (tx t X 0)).inv (sp (tx t X)) = 0
  simpa using (hm.ok.aligned.good t).ok.inv_X 0

lemma tip_inside (hm : M.Built s.ref) (t : ℝ) :
    M.f (s.tip.tip t) < -2 := by
  refine (hm.box_fits _ ?_).2
  change s.view.coord _ ∈ M.box s.view
  rw [coord_tip hm]
  have r : 0 < M.R := hm.core_valid.R.1
  have z : 0 ≤ M.Z := by unfold Mold.Z; linarith only [hm.hi, hm.lo]
  exact ⟨(abs_zero).trans_le (mul_nonneg r.le z), (Frame.Rates.rho_zero _).trans_le r.le⟩

lemma tip_here (hm : M.Built s.ref) {t : Hy ℝ} (ht : t ≲ 1) :
    Here M (s.tip.tip t) :=
  ⟨.of_forall (lt_trans (tip_inside hm _) (by norm_num)), ht⟩

lemma good_here [Cusp.Engine] [Gear.Climate] (h : Vocal s s.toTake M)
    {x : V 4} (hx : x ∈ M.cap 2) :
    Reduced.Good (s.u.uncurry x) :=
  h.base_on.studio.good _ _ (h.built.inside _ (show M.f x < 2 from hx).le).le

lemma largeS (hθ : θ.Valid) : 100000000000 ≤ θ.S := by upar at hθ.tower

variable {f g f' g' : Hy Field} {c : Hy ℝ}

lemma precision_le (θ : Turf) : precision θ ≤ θ.S * 98 / 100 := by
  unfold precision; omega

lemma two_le (hθ : θ.Valid) : 2 ≤ θ.S * 98 / 100 := by
  have := largeS hθ
  omega

/-! ## Basic energy -/

lemma modest_real {c : Hy ℝ} (hc : Modest c) : c ≲[poly] 1 := by
  unfold Modest at hc; ugrow [hc]

namespace Energy

lemma cd (hf : Energy τ M f) {n : ℕ} (hn : n ≤ θ.S * 98 / 100) {x : Hy (V 4)}
    (hx : Here M x) : Ev (ContDiffAt ℝ n f.uncurry x) :=
  ((hf.jet hx).of_le (.of_forall hn)).cd

lemma cd2 (hf : Energy τ M f) (hθ : θ.Valid) {x : Hy (V 4)} (hx : Here M x) :
    Ev (ContDiffAt ℝ 2 f.uncurry x) := hf.cd (two_le hθ) hx

lemma add (hf : Energy s.toTake M f) (hg : Energy s.toTake M g) (hm : M.Built s.ref) :
    Energy s.toTake M (f + g) where
  jet h := (hf.jet h).add (hg.jet h)
  fades h := (hf.fades h).add (hg.fades h)
  red {t} ht := by
    have h := tip_here hm ht
    filter_upwards [hf.red ht, hg.red ht, hf.cd (precision_le θ) h, hg.cd (precision_le θ) h]
      with i f0 g0 cf cg
    exact le_antisymm ((jnorm_add cf cg).trans (by rw [f0, g0, zero_add])) (jnorm_nonneg ..)

lemma smul (hf : Energy s.toTake M f) (hc : Modest c) (hm : M.Built s.ref) :
    Energy s.toTake M (c • f) where
  jet h := ((hf.jet h).const_smul (modest_real hc)).mono (.of_ev_eq (.of_forall (one_mul _)))
  fades h := (hf.fades h).smul hc
  red {t} ht := by
    filter_upwards [hf.red ht, hf.cd (precision_le θ) (tip_here hm ht)] with i f0 cf
    exact (jnorm_const_smul c cf).trans (by rw [f0, mul_zero])

lemma cd_on (hf : Energy τ M f) {n : ℕ} (hn : n ≤ θ.S * 98 / 100) (R : ℝ) :
    Ev (∀ x ∈ M.cap 1, |x 0| ≤ R → ContDiffAt ℝ n f.uncurry x) := by
  rw [ev_forall]
  intro x
  rw [ev_imp]
  intro hx
  rw [ev_imp]
  exact fun ht => hf.cd hn ⟨hx, by ugrow [ht]⟩

lemma cd1_nhds (hf : Energy s.toTake M f) (hθ : θ.Valid) (hm : M.Built s.ref)
    {x : V 4} (hx : Bright s.toTake M x) :
    ∃ U ∈ 𝓝 x, Ev (∀ y ∈ U, ContDiffAt ℝ 1 f.uncurry y) := by
  obtain ⟨R, hR⟩ := exists_gt |x 0|
  have h : M.f x < 1 := hx.1
  refine ⟨_ ∩ _, inter_mem (hm.smooth.continuous.continuousAt (gt_mem_nhds h))
    ((continuous_apply 0).abs.continuousAt (ge_mem_nhds hR)), ?_⟩
  filter_upwards [hf.cd_on (le_trans (by decide : 1 ≤ 2) (two_le hθ)) R] with i hi y hy
  exact hi y hy.1 hy.2

lemma fades1 (hf : Energy s.toTake M f) (hθ : θ.Valid) (hm : M.Built s.ref)
    {x : V 4} (hx : Bright s.toTake M x) : Fades (j1 f.uncurry) x := by
  obtain ⟨U, hu, hc⟩ := hf.cd1_nhds hθ hm hx
  exact (hf.fades hx).j1 hu hc

end Energy

namespace CrossWeak

lemma swap (h : CrossWeak τ M f g) : CrossWeak τ M g f := fun b x => h b.flip x

lemma add_left (h : CrossWeak s.toTake M f g) (h' : CrossWeak s.toTake M f' g)
    (hθ : θ.Valid) (hm : M.Built s.ref)
    (hf : Energy s.toTake M f) (hf' : Energy s.toTake M f') :
    CrossWeak s.toTake M (f + f') g := by
  intro b x hx
  obtain ⟨U, hu, cu⟩ := hf.cd1_nhds hθ hm hx
  obtain ⟨V, hv, cv⟩ := hf'.cd1_nhds hθ hm hx
  refine ((h b x hx).add (h' b x hx)).congr (inter_mem hu hv) ?_
  filter_upwards [cu, cv] with i cu cv y hy
  change b (j1 (f.uncurry + f'.uncurry) y) _ = _
  rw [j1_add ((cu y hy.1).differentiableAt one_ne_zero)
    ((cv y hy.2).differentiableAt one_ne_zero), map_add]
  rfl

lemma smul_left (h : CrossWeak τ M f g) (hc : Modest c) :
    CrossWeak τ M (c • f) g := by
  intro b x hx
  refine ((h b x hx).smul hc).congr univ_mem (.of_forall ?_)
  intro i y _
  change b (j1 (c • f.uncurry) y) _ = _
  rw [j1_smul, map_smul]
  rfl

end CrossWeak

lemma Echo.add (hf : Echo τ M f) (hg : Echo τ M g) : Echo τ M (f + g) := by
  filter_upwards [hf, hg] with i h k x hx
  exact congrArg₂ (· + ·) (h x hx) (k x hx)

lemma Echo.smul (hf : Echo τ M f) (c : Hy ℝ) : Echo τ M (c • f) := by
  filter_upwards [hf] with i h x hx
  exact congrArg (c • ·) (h x hx)

section
variable {E : Type*} [SeminormedAddCommGroup E] {x y z : Hy E}

lemma close_smul [NormedSpace ℝ E] (hc : Modest c) (h : Generic.Close x y) :
    Generic.Close (c • x) (c • y) := by
  unfold Generic.Close at *
  unfold Modest at hc
  simp only [← smul_sub, norm_smul]
  ugrow [hc, h]

private lemma close_comb_add (hy : Generic.Close y 0) (hz : Generic.Close z 0) (h : Ev (x = y + z)) :
    Generic.Close x 0 := by
  refine (Close.of_ev h).trans ?_
  simpa only [zero_add] using hy.add hz

private lemma close_comb_smul [NormedSpace ℝ E] (hc : Modest c)
    (hy : Generic.Close y 0) (h : Ev (x = c • y)) : Generic.Close x 0 := by
  refine (Close.of_ev h).trans ?_
  simpa only [smul_zero] using close_smul hc hy
end

lemma Silk.add (hf : Silk θ M f) (hg : Silk θ M g) : Silk θ M (f + g) := by
  obtain ⟨u, hu⟩ := hf
  obtain ⟨v, hv⟩ := hg
  exact ⟨u + v, fun x hx =>
    ⟨(hu x hx).1.add (hv x hx).1, (hu x hx).2.add (hv x hx).2⟩⟩

lemma Silk.smul (hf : Silk θ M f) (hc : Modest c) : Silk θ M (c • f) := by
  obtain ⟨u, hu⟩ := hf
  exact ⟨c • u, fun x hx =>
    ⟨((hu x hx).1.const_smul (modest_real hc)).mono (.of_ev_eq (.of_forall (one_mul _))),
      close_smul hc (hu x hx).2⟩⟩

/-! ## Wave residuals -/

section ordinary
variable {p q r : Field} {x : V 4}

lemma residual_add (hp : ContDiffAt ℝ 2 p.uncurry x) (hq : ContDiffAt ℝ 2 q.uncurry x) :
    residual τ (p + q) x = residual τ p x + residual τ q x := by
  change (l τ x).resid (j2 (p.uncurry + q.uncurry) x) = _
  rw [j2_add hp hq, LC.resid_add]
  rfl

lemma residual_smul (a : ℝ) :
    residual τ (a • p) x = a • residual τ p x := by
  change (l τ x).resid (j2 (a • p.uncurry) x) = _
  rw [j2_smul, LC.resid_smul]
  rfl

lemma bill_add (hp : ContDiffAt ℝ 2 p.uncurry x) (hq : ContDiffAt ℝ 2 q.uncurry x) :
    bill τ (p + q) r x = bill τ p r x + bill τ q r x := by
  change H (state τ x) (j2 (p.uncurry + q.uncurry) x) _ = _
  rw [j2_add hp hq, map_add]
  rfl

lemma bill_smul (a : ℝ) :
    bill τ (a • p) r x = a • bill τ p r x := by
  change H (state τ x) (j2 (a • p.uncurry) x) _ = _
  rw [j2_smul, map_smul]
  rfl

lemma state_eq (τ : Take θ) (x : V 4) :
    state τ x = ((τ.scene.env τ.u).uncurry x, j2 τ.u.uncurry x) :=
  Prod.ext rfl (congrArg (j2 τ.u.uncurry) (tx_sp _))

lemma smooth_resid {z : State} (hz : Reduced.Good z.2.1.1) :
    ContDiffAt ℝ ∞ Reduced.form.resid z :=
  Reduced.form_resid_cd contDiffAt_id hz

lemma H_symm {z : State} (hz : Reduced.Good z.2.1.1) (a b : Jet2 (Ten ℝ)) :
    H z a b = H z b a :=
  (smooth_resid hz).isSymmSndFDerivAt (by simp) _ _

lemma bill_swap (hx : Reduced.Good (τ.u.uncurry x)) : bill τ p q x = bill τ q p x := by
  have h : Reduced.Good (state τ x).2.1.1 := by rw [state_eq]; exact hx
  exact H_symm h _ _

end ordinary

section pullback
open ContinuousLinearMap
variable {A B E F G : Type*}
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

def pull (i : A →L[ℝ] E) (j : B →L[ℝ] F) :
    (E →L[ℝ] F →L[ℝ] G) →L[ℝ] A →L[ℝ] B →L[ℝ] G :=
  (compL ℝ A _ _ ((compL ℝ B F G).flip j)).comp ((compL ℝ A E _).flip i)

lemma pull_apply (i : A →L[ℝ] E) (j : B →L[ℝ] F) (b : E →L[ℝ] F →L[ℝ] G) (x y) :
    pull i j b x y = b (i x) (j y) := rfl
end pullback

abbrev input : Jet2 (Ten ℝ) →L[ℝ] State :=
  ContinuousLinearMap.inr ℝ _ _

lemma H_eq : H = (pull input input) ∘ (fderiv ℝ (fderiv ℝ Reduced.form.resid)) := rfl

lemma smooth_H {z : State} (hz : Reduced.Good z.2.1.1) :
    ContDiffAt ℝ ∞ H z := by
  rw [H_eq]
  exact (pull input input).contDiff.comp_contDiffAt z
    (((smooth_resid hz).fderiv_right (m := ∞) (by simp)).fderiv_right (by simp))

/-! ## Blend closure -/

namespace Blend

variable {k : Hy Field}

lemma swap [Cusp.Engine] [Gear.Climate] (h : Blend s.toTake M f g k)
    (hv : Vocal s s.toTake M) :
    Blend s.toTake M g f k where
  energy := h.energy
  echo := h.echo
  silk := h.silk
  cross := h.cross.swap
  tiny {x} hx := by
    refine (Close.of_ev ?_).trans (h.tiny hx)
    filter_upwards [hx.1] with i hi
    rw [bill_swap (good_here hv (lt_trans hi (by norm_num : (1:ℝ) < 2)))]

lemma add_left (h : Blend s.toTake M f k g) (h' : Blend s.toTake M f' k g')
    (hθ : θ.Valid) (hm : M.Built s.ref)
    (hf : Energy s.toTake M f) (hf' : Energy s.toTake M f') :
    Blend s.toTake M (f + f') k (g + g') where
  energy := h.energy.add h'.energy hm
  echo := h.echo.add h'.echo
  silk := h.silk.add h'.silk
  cross := h.cross.add_left h'.cross hθ hm hf hf'
  tiny hx := by
    refine close_comb_add (h.tiny hx) (h'.tiny hx) ?_
    filter_upwards [h.energy.cd2 hθ hx, h'.energy.cd2 hθ hx, hf.cd2 hθ hx, hf'.cd2 hθ hx]
      with i hg hg' hf hf'
    rw [residual_add hg hg', bill_add hf hf', add_add_add_comm]

lemma smul_left (h : Blend s.toTake M f k g) (hc : Modest c) (hm : M.Built s.ref) :
    Blend s.toTake M (c • f) k (c • g) where
  energy := h.energy.smul hc hm
  echo := h.echo.smul c
  silk := h.silk.smul hc
  cross := h.cross.smul_left hc
  tiny hx := by
    refine close_comb_smul hc (h.tiny hx) (.of_forall ?_)
    intro i
    rw [residual_smul, bill_smul, smul_add]

end Blend

/-! ## Clear closure -/

private lemma sum_bound {x y z : Hy ℝ} (hy : y ≲[poly] 1) (hz : z ≲[poly] 1)
    (hx : Ev (0 ≤ x)) (he : Ev (x ≤ y + z)) : x ≲[poly] 1 := by
  ugrow [hx, he, hy, hz]

private lemma smul_bound {x y : Hy ℝ} (hc : Modest c) (hy : y ≲[poly] 1)
    (he : Ev (x = ‖c‖ * y)) : x ≲[poly] 1 := by
  unfold Modest at hc
  ugrow [he, hc, hy]

variable [Cusp.Engine]

def playLinear (τ : Take θ) : Page →ₗ[ℝ] Field :=
  (τ.tip.play τ.cut τ.P).comp (LinearMap.pi (fun _ => (Page.long θ).toLinearMap))

lemma play_eq (τ : Take θ) (q : Page) : play τ q = playLinear τ q := rfl

namespace Clear

variable {a a' : Hy Single}

lemma add (h : Clear s.toTake M a) (h' : Clear s.toTake M a')
    (hθ : θ.Valid) (hm : M.Built s.ref) :
    Clear s.toTake M (a + a') where
  size k := sum_bound (h.size k) (h'.size k)
    (.of_forall (Weyl.size_nonneg ..)) (.of_forall (map_add_le_add ..))
  page := by
    obtain ⟨R, r, p⟩ := h.page
    obtain ⟨S, s, q⟩ := h'.page
    refine ⟨max R S, r.trans_le (le_max_left ..), ?_⟩
    filter_upwards [p, q] with i p q
    exact (Page.supported _).add_mem (p.trans (Page.box_mono r (le_max_left ..)))
      (q.trans (Page.box_mono s (le_max_right ..)))
  energy := h.energy.add h'.energy hm
  echo := h.echo.add h'.echo
  silk := by
    simp only [Prod.fst_add, Prod.snd_add, play_eq, map_add, add_sub_add_comm]
    exact h.silk.add h'.silk
  tiny hx := by
    refine close_comb_add (h.tiny hx) (h'.tiny hx) ?_
    filter_upwards [h.energy.cd2 hθ hx, h'.energy.cd2 hθ hx] with i ha ha' using
      residual_add ha ha'

lemma smul (h : Clear s.toTake M a) (hc : Modest c) (hm : M.Built s.ref) :
    Clear s.toTake M (c • a) where
  size k := smul_bound hc (h.size k) (.of_forall (map_smul_eq_mul ..))
  page := by
    obtain ⟨R, r, p⟩ := h.page
    exact ⟨R, r, p.mono fun hi => (Page.supported _).smul_mem c hi⟩
  energy := h.energy.smul hc hm
  echo := h.echo.smul c
  silk := by
    simp only [Prod.smul_fst, Prod.smul_snd, play_eq, map_smul, ← smul_sub]
    exact h.silk.smul hc
  tiny hx := close_comb_smul hc (h.tiny hx) (.of_forall (residual_smul _))

end Clear

/-! ## Model -/

structure Pair [Gear.Climate] (s : Show θ) (M : Mold) (a b : Hy Single)
    (f : Hy Field) : Prop where
  vocal : Vocal s s.toTake M
  left : Clear s.toTake M a
  right : Clear s.toTake M b
  both : Blend s.toTake M a.2 b.2 f

structure Tagging [Tracks] (τ : Take θ) (M : Mold) (a b : Hy Single) (f : Hy Field)
    (v : Voice) (da db df : Hy (Cx Field)) : Prop where
  song (w : ℂ) : WInput .base τ M.lo (v.song τ w) (fun t => Real.exp (v.ν * τ.rates.κ * t))
  left : Shade τ M a v da
  right : Shade τ M b v db
  both : ShadeBlend τ M a.2 b.2 f v da db df

namespace Pair

variable [Gear.Climate] {a b a' : Hy Single}

lemma swap (h : Pair s M a b f) : Pair s M b a f :=
  ⟨h.vocal, h.right, h.left, h.both.swap h.vocal⟩

lemma add_left (h : Pair s M a b f) (h' : Pair s M a' b f') :
    Pair s M (a + a') b (f + f') :=
  ⟨h.vocal, h.left.add h'.left h.vocal.valid h.vocal.built, h.right,
    h.both.add_left h'.both h.vocal.valid h.vocal.built h.left.energy h'.left.energy⟩

lemma smul_left (h : Pair s M a b f) (hc : Modest c) :
    Pair s M (c • a) b (c • f) :=
  ⟨h.vocal, h.left.smul hc h.vocal.built, h.right, h.both.smul_left hc h.vocal.built⟩
end Pair
end Test

open Test
variable [Cusp.Engine] [Gear.Climate] [Tracks]

@[instance_reducible]
def makeCut : Cut where
  Joined s := Pair s
  Linked s := Tagging s.toTake

attribute [local instance] makeCut

theorem makeCertifyAPI : @CertifyAPI _ _ _ makeCut where
  pair := Pair.mk
  shade := Tagging.mk

theorem makeCutAPI : @CutAPI makeCut where
  swap := Pair.swap
  add_left := Pair.add_left
  smul_left := Pair.smul_left

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance]
  Stabilization.Branching.Generic.Waves.makeCut Stabilization.Branching.Generic.Waves.makeCertifyAPI Stabilization.Branching.Generic.Waves.makeCutAPI

end
end

end OAI.MathematicalPhysics.VacuumCollapse.Stabilization.Branching.Generic.Waves
