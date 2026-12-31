module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin.Dynamics
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Cyc.Cyc
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalMetric
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Coord.ManKillingDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCoordsMatrix
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.LorSliced
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Variation of the pin reading

Measuring how far the pin is from splitting, in rank and accessibility tests.
At a tangency a derivative of the reading is essentially just the action
of the variation along the pin, even if the reading itself is computed
using a local choice of shooting parameters.

Applications include invariance under gauge adjustment and changes of
device when repeating a station to a longer period.
Cf. Xa, Xf, Xm.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin

set_option autoImplicit false

@[expose] public section
noncomputable section

open scoped VacuumCollapse.Extensions.Matrix
open Bichar Cyl Filter
open scoped Topology FastInstances FastInstances.Elementwise
sb_fix_matrix
open scoped Matrix.Norms.Elementwise

structure Step (g v : Met) (U : Set (V 4)) : Prop where
  sliced : ∀ x ∈ interior U, Sliced (g x)
  symm : ∀ x ∈ interior U, (v x).IsSymm
  cd : ∀ x ∈ interior U, ContDiffAt ℝ 3 g x
  cd_var : ∀ x ∈ interior U, ContDiffAt ℝ 3 v x

namespace Device
open SmoothBranching.Extensions

def dRead (D : Device) (g : Met) (P : ℝ) (v : Met) :=
  deriv (fun t : ℝ => D.read (g + t • v) P) 0

def dScale (D : Device) (g : Met) (P : ℝ) (v : Met) :=
  deriv (fun t : ℝ => D.scale (g + t • v) P) 0

variable {D D' : Device} {g g' v v' : Met} {P : ℝ} {U : Set (V 4)} {e : Phase}

private theorem pencil_cd (hv : Step g v U) (x) (hx : x ∈ interior U) :
    ContDiffAt ℝ 3 (Function.uncurry fun t : ℝ => g + t • v) (0, x) :=
  ((hv.cd x hx).comp _ contDiffAt_snd).add
    (contDiffAt_fst.smul ((hv.cd_var x hx).comp _ contDiffAt_snd))

private theorem pencil_sliced (hv : Step g v U) (x) (hx : x ∈ interior U) :
    ∀ᶠ z in 𝓝 ((0 : ℝ), x), Sliced ((g + z.1 • v) z.2) := by
  refine (pencil_cd hv x hx).continuousAt.tendsto.eventually_sliced ?_ ?_
  · simpa using hv.sliced x hx
  filter_upwards [continuousAt_snd (isOpen_interior.mem_nhds hx)] with z hz
  exact (hv.sliced _ hz).isSymm.add ((hv.symm _ hz).smul z.1)

variable [DeviceAPI]

namespace Centered

theorem dScale_eq (h : D.Centered g P U e)
    (hne : D.shape g P ≠ 0) (hv : Step g v U) :
    D.dScale g P v = D.dRead g P v / (2 * D.shape g P) := by
  have ha : D.Armed (g + (0 : ℝ) • v) P 1 U := by simpa using h.toArmed
  have hr := ha.cd_read (g := fun t : ℝ => g + t • v) (P := fun _ => P)
    (le_refl 1) (pencil_sliced hv)
    (fun x hx => (pencil_cd hv x hx).of_le (by norm_num)) contDiffAt_const
  have hs := ha.cd_shape (g := fun t : ℝ => g + t • v) (P := fun _ => P)
    (n := 1) (pencil_sliced hv)
    (fun x hx => (pencil_cd hv x hx).of_le (by norm_num)) contDiffAt_const
  have hn : 2 * D.shape g P ≠ 0 := mul_ne_zero two_ne_zero hne
  unfold dScale scale dRead
  rw [deriv_fun_div (hr.differentiableAt (by simp))
    ((hs.differentiableAt (by simp)).const_mul 2) (by simpa using hn)]
  simp only [zero_smul, add_zero, h.read_zero, zero_mul, sub_zero]
  field_simp

end Centered

local notation "C" p:arg k:arg => Cyc p k (EAlg.Ten ℝ)

namespace Armed

variable {p k : ℕ} {f : C p k}

omit [DeviceAPI] in
private theorem cd_back (x : C p k × V 4) :
    ContDiffAt ℝ k (fun y => ge y.1.val y.2) x := by
  have hk : (k : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have he : ContDiffAt ℝ k (fun y : C p k × V 4 => y.1.val (place .e y.2)) x :=
    (x.1.joint (place_ne .e x.2)).comp (f := fun y => (y.1, place .e y.2)) x (contDiffAt_fst.prodMk
      (((contDiff_place .e).of_le hk).contDiffAt.comp x contDiffAt_snd))
  have hm := EAlg.mat.contDiff.contDiffAt.comp x he
  have hf : ContDiff ℝ k (fun y : C p k × V 4 => frame .e y.2) :=
    ((contDiff_frame .e).of_le hk).comp contDiff_snd
  have h : ContDiff ℝ k (fun z : Mat 4 4 × Mat 4 4 => pull z.1 z.2) :=
    (contDiff_snd.matrix_transpose.matrix_mul contDiff_fst).matrix_mul contDiff_snd
  have hh := h.contDiffAt.comp x (hm.prodMk hf.contDiffAt)
  simp only [Function.comp_def] at hh
  exact hh

theorem cyc_cd_shot (h : D.Armed (ge f.val) P 1 U) (hk : 2 ≤ k)
    (hs : ∀ x ∈ interior U, Sliced (ge f.val x)) :
    ContDiffAt ℝ 1 (fun x => D.shot (ge x.val) P 1) f := by
  refine h.cd_shot (g := fun x : C p k => ge x.val) (P := fun _ => P) (k := fun _ => 1)
    (n := 1) le_rfl ?_ ?_ contDiffAt_const contDiffAt_const
  · exact fun x hx => (cd_back (f, x)).continuousAt.tendsto.eventually_sliced (hs x hx)
      (.of_forall fun z => back_symm .e _ _)
  · exact fun x _ => (cd_back (f, x)).of_le (by norm_num; exact_mod_cast hk)

theorem dRead_cyc (h : D.Armed (ge f.val) P 1 U) (hk : 2 ≤ k)
    (hs : ∀ x ∈ interior U, Sliced (ge f.val x))
    {ℓ : ℝ → C p k} (he : ℓ 0 = f)
    {v : C p k} (hv : HasDerivAt ℓ v 0) :
    HasDerivAt (fun t => D.read (ge (ℓ t).val) P) (D.dRead (ge f.val) P (ge v.val)) 0 := by
  subst f
  let read (x : C p k) := D.read (ge x.val) P
  have hd : DifferentiableAt ℝ read (ℓ 0) :=
    (h.cyc_cd_shot hk hs).snd.differentiableAt one_ne_zero
  have line : HasDerivAt (fun t : ℝ => ℓ 0 + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add (ℓ 0)
  have h₀ := hd.hasFDerivAt
  have hl := h₀.comp_hasDerivAt_of_eq 0 line (by simp)
  have eq : (fun t : ℝ => D.read (ge (ℓ 0).val + t • ge v.val) P) =
      read ∘ (fun t => ℓ 0 + t • v) := by
    funext t
    rw [← back_smul, ← back_add]
    simp only [Function.comp_apply, read, ge, Cyc.val_add, Cyc.val_smul]
  rw [dRead, eq, hl.deriv]
  exact h₀.comp_hasDerivAt _ hv

end Armed

/-! ## First variation -/
namespace Centered

omit [DeviceAPI] in
private lemma taut_var {G : ℝ → Met}
    (hl : Lives (G 0) 0 e P)
    (hc : Along (G 0) 0 e P (fun z => FamilyAt 2 G (0, z))) :
    taut (ray (G 0) 0 e P) (deriv (fun t => ray (G t) 0 e P) 0)
      = action (G 0) (varMet G 0 1) 0 e P := by
  have hd : DifferentiableAt ℝ (fun t => ray (G t) 0 e P) 0 :=
    ((hl.cd_param (le_refl 1) (by simp) hc).comp (f := fun t => (t, (0 : ℝ), e, P))
      0 (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
  have hv := hl.variation_curve hc (hasDerivAt_id' 0) (hasDerivAt_const _ _)
    (hasDerivAt_const _ _) (hasDerivAt_const _ _)
    ((hasDerivAt_const 0 P).tx hd.hasDerivAt.fst)
  simpa only [taut, cov, dot_tx_zero, sp_wav, Prod.fst_zero, dotProduct_zero, zero_add] using hv

omit [DeviceAPI] in
private lemma path_through (h : D.Centered g P U e) : Through g (interior U) 0 e P :=
  h.state_eq ▸ h.path_state

omit [DeviceAPI] in
private lemma returns (h : D.Centered g P U e) : ray g 0 e P = e := by
  rw [← h.state_eq, h.endpoint_state, h.read_zero, zero_smul, add_zero]

omit [DeviceAPI] in
private lemma negative (h : D.Centered g P U e) : e.2 ⬝ᵥ D.dir < 0 :=
  h.state_eq ▸ h.sign_state

private lemma dRead_action (h : D.Centered g P U e) (hv : Step g v U) :
    (e.2 ⬝ᵥ D.dir) * D.dRead g P v = action g v 0 e P := by
  let G (t : ℝ) := g + t • v
  have hg : G 0 = g := by simp [G]
  have hc : ∀ x ∈ interior U, ContDiffAt ℝ 2 (Function.uncurry G) (0, x) :=
    fun x hx => (pencil_cd hv x hx).of_le (by norm_num)
  have h₀ : D.Centered (G 0) P U e := hg.symm ▸ h
  have ht := h₀.toArmed.fderiv_read (g := G) (P := fun _ => P)
    (pencil_sliced hv) hc contDiffAt_const 1
  dsimp only at ht
  rw [h₀.state_eq] at ht
  refine ht.trans ?_
  have hp := h₀.path_through
  have hf := taut_var hp.lives fun t ht =>
    ⟨hc _ (hp.mem _ ht), pencil_sliced hv _ (hp.mem _ ht)⟩
  have he : varMet G 0 1 = v := by
    funext x
    apply HasDerivAt.deriv
    simpa only [G, Pi.add_apply, Pi.smul_apply, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (v x)).const_add (g x)
  rw [h₀.returns, he, hg] at hf
  exact hf

theorem dRead_congr (h : D.Centered g P U e) (h' : D.Centered g' P U e)
    (hv : Step g v U) (hv' : Step g' v' U)
    (hg : Set.EqOn g g' (interior U)) (he : Set.EqOn v v' (interior U)) :
    D.dRead g P v = D.dRead g' P v' := by
  apply mul_left_cancel₀ (ne_of_lt h.negative)
  rw [h.dRead_action hv, h'.dRead_action hv']
  have hp := h.path_through
  apply intervalIntegral.integral_congr
  intro t ht
  have hr := ((hp.sub ht).congr (g' := g') fun _ hx =>
    (eventually_mem_set.mpr (isOpen_interior.mem_nhds hx)).mono fun _ hy => (hg hy).symm).2
  dsimp only
  rw [hr]
  unfold actionRate
  rw [hg (hp.mem _ ht), he (hp.mem _ ht)]

omit [DeviceAPI] in
private lemma action_shift (g v : Met) (a s t : ℝ) (e : Phase) :
    action (Bichar.shift a g) (Bichar.shift a v) s e t =
      action g v (s + a) e (t + a) := by
  unfold action
  rw [← intervalIntegral.integral_comp_add_right]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [ray_shift]
  unfold actionRate Bichar.shift
  rw [← tx_add, add_zero]

omit [DeviceAPI] in
private lemma shorter (n : ℕ) (P : ℝ) : n * P ∈ Set.uIcc 0 (n.succ * P) := by
  rw [Set.mem_uIcc, Nat.cast_succ, add_mul, one_mul]
  obtain hp | hp := le_total 0 P
  · exact .inl ⟨by positivity, le_add_of_nonneg_right hp⟩
  · exact .inr ⟨add_le_of_nonpos_right hp, mul_nonpos_of_nonneg_of_nonpos (by positivity) hp⟩

theorem dRead_repeat (h : D.Centered g P U e) {n : ℕ}
    (h' : D'.Centered g (n * P) U e) (hv : Step g v U)
    (hg : Function.Periodic g (tx P 0)) (hp : Function.Periodic v (tx P 0)) :
    (e.2 ⬝ᵥ D'.dir) * D'.dRead g (n * P) v = n * ((e.2 ⬝ᵥ D.dir) * D.dRead g P v) := by
  rw [h.dRead_action hv, h'.dRead_action hv]
  have hm {t} (ht : Through g (interior U) 0 e t) :
      Along g 0 e t (fun z => ContinuousAt v z) :=
    fun _ hx => (hv.cd_var _ (ht.mem _ hx)).continuousAt
  have ht := h'.path_through
  clear h'
  induction n with
  | zero => simp [action]
  | succ n ih =>
    rw [← h.path_through.lives.action_comp ht.lives (hm h.path_through) (hm ht),
      h.returns]
    have hs := action_shift g v P 0 (n * P) e
    rw [zero_add, show Bichar.shift P g = g from funext hg,
      show Bichar.shift P v = v from funext hp] at hs
    rw [Nat.cast_succ, add_mul, one_mul, ← hs, ih (ht.sub (shorter n P))]
    ring

/-! ## Gauge invariance -/

open scoped _root_.Matrix

omit [DeviceAPI] in
private lemma bil_both {G : Mat 4 4} (h : G.IsSymm) (J : Mat 4 4) (v : V 4) :
    bil (Jᵀ * G + G * J) v v = 2 * bil G v (J *ᵥ v) := by
  rw [bil, Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, two_mul]
  exact congrArg (· + _) (bil_comm h (J *ᵥ v) v)

omit [DeviceAPI] in
private lemma rate_change {X : V 4 → V 4} {x : V 4} {p : V 3}
    (hx : Regular g x) (hp : p ≠ 0)
    (he : ∃ a : ℝ, v' x = v x + Coord.lieDeriv X g x + a • g x) :
    hamVar (g x) p (v x) - hamVar (g x) p (v' x) =
      pushCov g x p ⬝ᵥ X x + wav (g x) p ⬝ᵥ fderiv ℝ X x (tang (g x) p) := by
  obtain ⟨a, he⟩ := he
  rw [he, Coord.lieDeriv, hamVar_add, hamVar_add, hamVar_add, hamVar_smul,
    pushCov_dot hx hp, wav_dot hx.sliced hp]
  simp only [hamVar, bil_both hx.sliced.isSymm, jacmat_mulVec, tang_null hx.sliced hp]
  ring

theorem dRead_gauge (h : D.Centered g P U e)
    (hv : Step g v U) (hv' : Step g v' U)
    (hg : Function.Periodic g (tx P 0))
    (X : V 4 → V 4) (hp : Function.Periodic X (tx P 0))
    (hX : ∀ x ∈ interior U, DifferentiableAt ℝ X x)
    (he : ∀ x ∈ interior U, ∃ a : ℝ, v' x = v x + Coord.lieDeriv X g x + a • g x) :
    D.dRead g P v' = D.dRead g P v := by
  let F (t : ℝ) := cov g t (ray g 0 e t) ⬝ᵥ X (event g 0 e t)
  have hF : F P = F 0 := by
    have hx : tx P e.1 = tx 0 e.1 + tx P 0 := by rw [← tx_add, add_zero, zero_add]
    unfold F cov event
    rw [h.returns, ray_self, hx, hg, hp]
  have hr := h.path_through
  have hd (t) (ht : t ∈ Set.uIcc 0 P) : HasDerivAt F
      (actionRate g v t (ray g 0 e t) - actionRate g v' t (ray g 0 e t)) t := by
    have hl := hr.lives.sub ht
    have hx := hr.mem _ ht
    rw [actionRate, actionRate, rate_change hl.finish.1 hl.finish.2 (he _ hx)]
    exact hl.deriv_cov.dotProduct ((hX _ hx).hasFDerivAt.comp_hasDerivAt _
      ((hasDerivAt_id' t).tx hl.deriv.fst))
  have hi := hr.lives.integrable_actionRate fun t ht =>
    (hv.cd_var _ (hr.mem _ ht)).continuousAt
  have hi' := hr.lives.integrable_actionRate fun t ht =>
    (hv'.cd_var _ (hr.mem _ ht)).continuousAt
  symm
  apply mul_left_cancel₀ (ne_of_lt h.negative)
  apply sub_eq_zero.mp
  rw [h.dRead_action hv, h.dRead_action hv', action, action,
    ← intervalIntegral.integral_sub hi hi',
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.sub hi'), hF, sub_self]

end Centered
end Device

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Pin
