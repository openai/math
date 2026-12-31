module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.LayerRig
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.UltraNearJet
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.JetAt

/-!
# Jet estimates through a Cartesian boost

In ADh–i the metric components, PEC fields etc are in Cartesian
coordinates, in an annulus with radius of order `α⁻¹`. We estimate
jets of those functions in **tags**, i.e., using angular derivatives
not scaled down. Taking a Cartesian derivative is applying a vector
field on tags, with coefficients smooth through `α=0`.

* `Rig.Here`: the regime of positive infinitesimal `α` and near a
  standard valid tag.
* `h.near_parts`, `h.near_pd`, `h.near_fderiv`: if a function f
  converges in tag jets to g, its Cartesian derivative converges in
  tag jets. Limit given by the degenerate operator `edgeParts` etc.
* `h.jet_parts` etc: same for bounds (`JetAt`, any budget).
* `h.jet_screen`: spacetime derivative along a spatial screen
  direction, with extra gain `α`.
* `h.jet`: also pass bounds to plain Cartesian jets.
* Real formulas for directional derivatives (outgoing, screen).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rig

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix
open Set Filter Ultra
open scoped Matrix ContDiff Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

variable {A : Rig} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## Linear map of boost vector fields -/

lemma screen_add (θ : V 3) (u v : V 4) : screen θ (u + v) = screen θ u + screen θ v := by
  rw [screen, sp_add, dotProduct_add, add_smul, add_sub_add_comm]
  rfl

lemma screen_smul (θ : V 3) (c : ℝ) (v : V 4) : screen θ (c • v) = c • screen θ v := by
  rw [screen, sp_smul, dotProduct_smul, smul_eq_mul, mul_smul, ← smul_sub]
  rfl

def pushCLM (A : Rig) (a : ℝ) (p : V 4) : V 4 →L[ℝ] V 4 :=
  LinearMap.toContinuousLinearMap {
    toFun := A.push a p
    map_add' u v := by
      rw [push, push, push, ← tx_add,
        dotProduct_add, dotProduct_add, screen_add, smul_add, smul_add, add_smul,
        add_add_add_comm]
    map_smul' c v := by
      rw [push, push, RingHom.id_apply, ← tx_smul,
        dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        screen_smul, smul_add, mul_smul, smul_comm c (radius p), smul_comm c (a / _)]
  }

lemma pushCLM_apply (A : Rig) (a : ℝ) (p v : V 4) :
    A.pushCLM a p v = A.push a p v := rfl

lemma cd_pushCLM (A : Rig) {p : V 4} (hp : 0 < radius p) (k : ℕ∞ω) :
    ContDiffAt ℝ k (fun y : ℝ × V 4 => A.pushCLM y.1 y.2) (0, p) := by
  have h : ContDiffAt ℝ (k+1)
      (Function.uncurry (fun y : ℝ × V 4 => ⇑(A.pushCLM y.1 y.2))) ((0,p), 0) :=
    A.cd_push contDiffAt_fst.fst contDiffAt_fst.snd contDiffAt_snd rfl hp
  simpa only [ContinuousLinearMap.fderiv] using h.fderiv contDiffAt_const le_rfl

/-! ## Through cast -/

section
variable {p : V 4} {a : ℝ} {f : V 4 → E} {k : ℕ∞ω}

lemma Source.cd_iff (h : A.Source a p) :
    ContDiffAt ℝ k (f ∘ A.cast a) p ↔ ContDiffAt ℝ k f (A.cast a p) := by
  refine ⟨fun hf => ?_, fun hf => hf.comp p (A.cd_cast h.pos)⟩
  have c : ContDiffAt ℝ k ((f ∘ A.cast a) ∘ A.tag a) (A.cast a p) :=
    ContDiffAt.comp _ (by rw [h.tag_cast]; exact hf) (A.cd_tag h.target.pos)
  exact c.congr_of_eventuallyEq (h.target.eventually.mono (fun _ hy => congrArg f hy.cast_tag.symm))

lemma Source.fderiv_near (h : A.Source a p) (ha : a ≠ 0)
    (hf : ContDiffAt ℝ 1 (f ∘ A.cast a) p) :
    fderiv ℝ f ∘ A.cast a =ᶠ[𝓝 p]
      fun y => (fderiv ℝ (f ∘ A.cast a) y).comp (A.pushCLM a y) := by
  filter_upwards [h.eventually, hf.eventually (by simp)] with y hy hc
  exact ContinuousLinearMap.ext (fun v =>
    hy.fderiv_of_cast ha (hc.differentiableAt one_ne_zero) v)

end

/-! ## The edge operator -/

/-- Directional derivatives in the limiting Cartesian frame, on tags. -/
def edgeFDeriv (A : Rig) (g : V 4 → E) (p : V 4) : V 4 →L[ℝ] E :=
  (fderiv ℝ g p).comp (A.pushCLM 0 p)

def edgeParts (A : Rig) (g : V 4 → E) (p : V 4) (i : Fin 4) : E :=
  A.edgeFDeriv g p (Pi.single i 1)

lemma edgeFDeriv_apply (A : Rig) (g : V 4 → E) (p v : V 4) :
    A.edgeFDeriv g p v = fderiv ℝ g p (A.push 0 p v) := rfl

lemma edgeFDeriv_split (A : Rig) (g : V 4 → E) (p v : V 4) :
    A.edgeFDeriv g p v =
      (A.dU (angle p) ⬝ᵥ v) • fderiv ℝ g p (tx 1 0) +
      (A.dD (angle p) ⬝ᵥ v) • fderiv ℝ g p (tx 0 (angle p)) := by
  rw [edgeFDeriv_apply, push_zero, ← map_smul, ← map_smul, ← map_add,
      ← tx_smul, ← tx_smul, ← tx_add]; simp

lemma edgeParts_split (A : Rig) (g : V 4 → E) (p : V 4) (i : Fin 4) :
    A.edgeParts g p i =
      A.dU (angle p) i • fderiv ℝ g p (tx 1 0) +
      A.dD (angle p) i • fderiv ℝ g p (tx 0 (angle p)) := by
  rw [edgeParts, edgeFDeriv_split]; simp

/-! ## Radial and screen directions -/

section
variable {a : ℝ} {p : V 4} {θ s : V 3} {f : V 4 → E}

lemma push_vU (hC : A.C ≠ 0) (hp : 0 < radius p) :
    A.push a p (A.vU (angle p)) = tx 1 0 := by
  have h := rad_angle hp
  rw [push, dU_vU hC h, dD_vU h, screen_vU h, zero_smul, smul_zero, smul_zero, add_zero]

lemma push_vD (hC : A.C ≠ 0) (hp : 0 < radius p) :
    A.push a p (A.vD (angle p)) = tx 0 (angle p) := by
  have h := rad_angle hp
  rw [push, dU_vD h, dD_vD hC h, screen_vD h, one_smul, smul_zero, smul_zero, add_zero]

lemma dU_screen (h : θ ⬝ᵥ s = 0) : A.dU θ ⬝ᵥ tx 0 s = 0 := by
  rw [dU_dot, tx_zero, sp_tx, h, sub_self, mul_zero]

lemma dD_screen (h : θ ⬝ᵥ s = 0) : A.dD θ ⬝ᵥ tx 0 s = 0 := by
  rw [dD_dot, tx_zero, sp_tx, h, sub_self, mul_zero, mul_zero, sub_self]

lemma push_tx_screen (h : angle p ⬝ᵥ s = 0) :
    A.push a p (tx 0 s) =
      a • (radius p / (1 + a * A.L p)) • tx 0 s := by
  rw [push, dU_screen h, dD_screen h, zero_smul, zero_add, screen, sp_tx,
    h, zero_smul, sub_zero, ← tx_smul, ← tx_smul, mul_zero, mul_zero,
    smul_smul, smul_smul, mul_div_assoc', mul_div_assoc', mul_comm (radius p)]

lemma Source.diff_vU (h : A.Source a p) (ha : a ≠ 0)
    (hf : DifferentiableAt ℝ (f ∘ A.cast a) p) :
    fderiv ℝ f (A.cast a p) (A.vU (angle p)) = fderiv ℝ (f ∘ A.cast a) p (tx 1 0) := by
  rw [h.fderiv_of_cast ha hf, push_vU h.C h.pos]

lemma Source.diff_vD (h : A.Source a p) (ha : a ≠ 0)
    (hf : DifferentiableAt ℝ (f ∘ A.cast a) p) :
    fderiv ℝ f (A.cast a p) (A.vD (angle p)) =
      fderiv ℝ (f ∘ A.cast a) p (tx 0 (angle p)) := by
  rw [h.fderiv_of_cast ha hf, push_vD h.C h.pos]

lemma Source.diff_screen (h : A.Source a p) (ha : a ≠ 0)
    (hf : DifferentiableAt ℝ (f ∘ A.cast a) p)
    (hs : angle p ⬝ᵥ s = 0) :
    fderiv ℝ f (A.cast a p) (tx 0 s) =
      a • (radius p / (1 + a * A.L p)) • fderiv ℝ (f ∘ A.cast a) p (tx 0 s) := by
  rw [h.fderiv_of_cast ha hf, push_tx_screen hs, map_smul, map_smul]

end

/-! ## Regime -/

/-- A tag infinitesimally near a standard valid tag, positive
infinitesimal boost scale. -/
structure Here (A : Rig) (a : Hy ℝ) (p : Hy (V 4)) (x : V 4) : Prop where
  C : A.C ≠ 0
  small : Near (𝓝 0) a
  pos : Ev (0 < a)
  near : Near (𝓝 x) p
  radius_pos : 0 < radius x

variable {a : Hy ℝ} {p : Hy (V 4)} {x : V 4}
variable {f : Hy (V 4 → E)} {g : V 4 → E} {n k : ℕ}

namespace Here
variable (h : Here A a p x)
include h

lemma source : Ev (A.Source a p) :=
  source_near h.C h.small h.pos h.near h.radius_pos

lemma cd_iff {k : ℕ∞ω} :
    Ev (ContDiffAt ℝ k (f ∘ A.cast a) p) ↔ Ev (ContDiffAt ℝ k f (A.cast a p)) :=
  (ev_iff.mp (h.source.mono (fun s => s.cd_iff)))

lemma near_push :
    NearJet n (A.pushCLM a) (A.pushCLM 0) p x :=
  ((NearJet.const h.small h.near).prodMk (.id h.near)).post
    (A.cd_pushCLM h.radius_pos _)

lemma derivative (hf : Ev (ContDiffAt ℝ 1 (f ∘ A.cast a) p)) :
    Ev (fderiv ℝ f ∘ A.cast a =ᶠ[𝓝 p]
      fun y => (fderiv ℝ (f ∘ A.cast a) y).comp (A.pushCLM a y)) := by
  filter_upwards [h.source, h.pos, hf] with _ s ha hf using s.fderiv_near ha.ne' hf

/-! ## Convergence -/

lemma near_fderiv (hf : NearJet n (f ∘ A.cast a) g p x) (hk : k+1 ≤ n) :
    NearJet k (fderiv ℝ f ∘ A.cast a) (A.edgeFDeriv g) p x := by
  refine ((hf.fderiv_right hk).clm_comp h.near_push).congr ?_ EventuallyEq.rfl
  have c : Ev (ContDiffAt ℝ 1 (f ∘ A.cast a) p) :=
    hf.cd.mono (fun c => c.of_le (by exact_mod_cast (show 1 ≤ n by omega)))
  exact (h.derivative c).mono (fun he => he.symm)

lemma near_pd (hf : NearJet n (f ∘ A.cast a) g p x) (i : Fin 4) (hk : k+1 ≤ n) :
    NearJet k (pd i f ∘ A.cast a) (fun y => A.edgeParts g y i) p x :=
  (h.near_fderiv hf hk).clm_apply (.fixed h.near)

/-- `grad` is the tuple of partial derivatives (also
`CEFE.parts` when using that module). -/
lemma near_parts (hf : NearJet n (f ∘ A.cast a) g p x) (hk : k+1 ≤ n) :
    NearJet k (grad f ∘ A.cast a) (A.edgeParts g) p x :=
  NearJet.pi h.near (fun i => h.near_pd hf i hk)

end Here

/-! ## Estimates -/

lemma jet_near {b : Budget} (hf : NearJet n f g p x) : JetAt b n 1 f p := by
  obtain ⟨C, _, he⟩ := hf.jnorm.bounded
  exact ⟨hf.cd, b.of_bound (bound_one_iff.mpr ⟨C, he.mono (fun h => h.le)⟩)⟩

variable {b : Budget} {σ : Hy ℝ}

namespace Here
open Ultra.NearJet.Extensions
variable (h : Here A a p x)
include h

lemma jet_fderiv (hf : JetAt b n σ (f ∘ A.cast a) p) (hk : k+1 ≤ n) :
    JetAt b k σ (fderiv ℝ f ∘ A.cast a) p := by
  have j := ((hf.of_le (.of_forall hk)).fderiv.bilinear
    (ContinuousLinearMap.compL ..) (jet_near h.near_push) (.const _))
  simp only [mul_one] at j
  exact j.congr (h.derivative (hf.cd.mono (fun hc =>
    hc.of_le (by exact_mod_cast (show 1 ≤ n by omega)))))

lemma jet_pd (hf : JetAt b n σ (f ∘ A.cast a) p) (i : Fin 4) (hk : k+1 ≤ n) :
    JetAt b k σ (pd i f ∘ A.cast a) p :=
  (h.jet_fderiv hf hk).map (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

lemma jet_parts (hf : JetAt b n σ (f ∘ A.cast a) p) (hk : k+1 ≤ n) :
    JetAt b k σ (grad f ∘ A.cast a) p :=
  JetAt.pi (fun i => h.jet_pd hf i hk)

lemma jet (hf : JetAt b n σ (f ∘ A.cast a) p) :
    JetAt b n σ f (A.cast a p) := by
  -- induct on n; codomain changes
  induction n generalizing E with
  | zero =>
    exact JetAt.of_order_zero (by simpa using h.cd_iff.mp hf.cd) hf.val
  | succ n ih =>
    refine JetAt.of_hasFDerivAt (ih (h.jet_fderiv hf le_rfl)) hf.val ?_
    refine (h.cd_iff.mp hf.cd).mono (fun hc => ?_)
    exact (hc.eventually (by simp)).mono (fun _ hc => (hc.differentiableAt (by simp)).hasFDerivAt)

/-! ## Extra gain in screen derivatives -/

lemma near_screen_factor :
    NearJet k (fun y => radius y / (1 + a * A.L y)) radius p x := by
  refine ((cd_radius h.radius_pos).nearJet h.near |>.div
    ((NearJet.fixed (c := (1:ℝ)) h.near).add
      ((NearJet.const h.small h.near).mul ((A.cd_L h.radius_pos).nearJet h.near)))
    (by simp)).congr (.of_forall EventuallyEq.rfl) ?_
  exact Eventually.of_forall (fun _ => by simp)

lemma jet_screen {s : Hy (V 4 → V 3)}
    (hf : JetAt b n σ (f ∘ A.cast a) p) (hk : k+1 ≤ n)
    (hs : JetAt b k 1 s p) (he : Ev (∀ᶠ y in 𝓝 p, angle y ⬝ᵥ s y = 0)) :
    JetAt b k (a * σ) (fun y => fderiv ℝ f (A.cast a y) (tx 0 (s y))) p := by
  have v : JetAt b k 1 (fun y => tx 0 (s y)) p :=
    (JetAt.zero.prodMk hs).map (txCLE 3).toContinuousLinearMap
  have j := ((jet_near h.near_screen_factor).smul
    ((hf.of_le (.of_forall hk)).fderiv.clm_apply v (.const _)) (.const _)).const_smul
      (Budget.Bound.refl a)
  simp only [mul_one, one_mul] at j
  refine j.congr ?_
  filter_upwards [hf.cd, h.source, h.pos, he] with _ hc hr ha he
  have hk' : (1 : ℕ∞ω) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  filter_upwards [hr.eventually, hc.eventually (by simp), he] with y hyr hy hey
  exact hyr.diff_screen ha.ne' ((hy.of_le hk').differentiableAt one_ne_zero) hey

/-! ## Differences -/

variable {f' : Hy (V 4 → E)}

lemma diff_sub_near
    (hf : Ev (ContDiffAt ℝ 1 f (A.cast a p))) (hf' : Ev (ContDiffAt ℝ 1 f' (A.cast a p))) :
    Ev ((fderiv ℝ f - fderiv ℝ f') ∘ A.cast a =ᶠ[𝓝 p] fderiv ℝ (f - f') ∘ A.cast a) := by
  filter_upwards [h.source, hf, hf'] with _ s hf hf'
  have t := (A.cd_cast (k := 0) (α := a) s.pos).continuousAt
  filter_upwards [t.eventually (hf.eventually (by simp)), t.eventually (hf'.eventually (by simp))]
    with _ c c'
  exact (fderiv_sub (c.differentiableAt one_ne_zero) (c'.differentiableAt one_ne_zero)).symm

lemma jet_sub_fderiv
    (hf : Ev (ContDiffAt ℝ 1 f (A.cast a p))) (hf' : Ev (ContDiffAt ℝ 1 f' (A.cast a p)))
    (hd : JetAt b n σ ((f - f') ∘ A.cast a) p) (hk : k+1 ≤ n) :
    JetAt b k σ ((fderiv ℝ f - fderiv ℝ f') ∘ A.cast a) p :=
  (h.jet_fderiv hd hk).congr (h.diff_sub_near hf hf')

lemma jet_sub_pd
    (hf : Ev (ContDiffAt ℝ 1 f (A.cast a p))) (hf' : Ev (ContDiffAt ℝ 1 f' (A.cast a p)))
    (hd : JetAt b n σ ((f - f') ∘ A.cast a) p) (i : Fin 4) (hk : k+1 ≤ n) :
    JetAt b k σ ((pd i f - pd i f') ∘ A.cast a) p :=
  (h.jet_sub_fderiv hf hf' hd hk).map (ContinuousLinearMap.apply ℝ E (Pi.single i 1))

lemma jet_sub_parts
    (hf : Ev (ContDiffAt ℝ 1 f (A.cast a p))) (hf' : Ev (ContDiffAt ℝ 1 f' (A.cast a p)))
    (hd : JetAt b n σ ((f - f') ∘ A.cast a) p) (hk : k+1 ≤ n) :
    JetAt b k σ ((grad f - grad f') ∘ A.cast a) p :=
  JetAt.pi (fun i => h.jet_sub_pd hf hf' hd i hk)

end Here

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Layer.Rig
