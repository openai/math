module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Bichar.Contact
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonBasic
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet.HorizonComparison

/-!
# Normal quotient decay for a radial sheet

The two diagonal blocks are governed by the contact multiplier and the
same times backward angular Jacobian, respectively. This follows from
contact form and pairing by its exterior derivative. Then use a triangular
decay lemma.
-/

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet

set_option autoImplicit false

open Bichar Set Filter
open scoped ContDiff Topology FastInstances FastInstances.Normed

variable {h : Sheet} {g : Met} {s t P σ : ℝ} {x : V 3}

namespace Contact

abbrev State := ℝ × V 3

def insert (x : V 3) : State →L[ℝ] Phase :=
  ((ContinuousLinearMap.fst ℝ _ _).smulRight (angle x)).prod
    (ContinuousLinearMap.snd ℝ _ _)

def plane (h : Sheet) (s : ℝ) (x : V 3) : V 3 →L[ℝ] Phase :=
  fderiv ℝ (h.phase s) x

def turn (h : Sheet) (s : ℝ) (x : V 3) : V 3 →L[ℝ] V 3 :=
  fderiv ℝ angle (h.phase s x).1

lemma insert_apply (x : V 3) (v : State) : insert x v = (v.1 • angle x, v.2) := rfl

variable (hv : h.Valid g)
include hv

lemma cd_phase (s : ℝ) (hx : rad x = 1) :
    ContDiffAt ℝ 1 (h.phase s) x :=
  (hv.raw.reg_one.phase s hx).comp x (f := fun y => (s, y))
    (contDiffAt_const.prodMk contDiffAt_id)

lemma d_plane (s : ℝ) (hx : rad x = 1) :
    HasFDerivAt (h.phase s) (plane h s x) x :=
  ((cd_phase hv s hx).differentiableAt one_ne_zero).hasFDerivAt

lemma taut_plane (s : ℝ) (x y : V 3) :
    taut (h.phase s x) (plane h s x y) = 0 := by
  by_cases hd : DifferentiableAt ℝ (h.phase s) x
  swap
  · rw [plane, fderiv_zero_of_not_differentiableAt hd]
    simp [taut]
  have he := (txCLE 3).hasFDerivAt.comp x
    ((hasFDerivAt_const s x).prodMk hd.hasFDerivAt.fst)
  have hn : sp (h.pt s x) ≠ 0 := by rw [sp_pt]; exact hv.phase_ne s x
  have hg := ((hv.radGraph_reg.cd_gap trivial hn).differentiableAt
    (by decide)).hasFDerivAt.comp x he
  have hz := (hg.congr_of_eventuallyEq (f₁ := fun _ => (0 : ℝ))
    (Eventually.of_forall fun z => (hv.gap_pt s z).symm)).unique (hasFDerivAt_const 0 x)
  have hz' : fderiv ℝ h.gap (h.pt s x) (tx 0 (plane h s x y).1) = 0 :=
    DFunLike.congr_fun hz y
  have hm := hv.conormal s x (tx 0 (plane h s x y).1)
  rw [hz', mul_zero, cov, Bichar.cov, dot_tx_zero, sp_wav] at hm
  exact hm

lemma iso (s : ℝ) (hx : rad x = 1) (y z : V 3) :
    dtaut (plane h s x y) (plane h s x z) = 0 :=
  dtaut_of_legendrian (cd_phase hv s hx) (Eventually.of_forall (taut_plane hv s)) y z

lemma unit_plane (s : ℝ) (hx : rad x = 1) (y : V 3) :
    (h.phase s x).2 ⬝ᵥ (plane h s x y).2 = 0 := by
  have hn : (h.phase s x).2 ≠ 0 := hv.p_ne s x
  have hg := (differentiableAt_rad hn).hasFDerivAt.comp x (d_plane hv s hx).snd
  have hz := (hg.congr_of_eventuallyEq (f₁ := fun _ => (1 : ℝ))
    (Eventually.of_forall fun z => (hv.unit s z).symm)).unique (hasFDerivAt_const 1 x)
  have hz' : fderiv ℝ rad (h.phase s x).2 (plane h s x y).2 = 0 := DFunLike.congr_fun hz y
  rwa [fderiv_rad hn, phase_snd, dir_eq (hv.unit s x)] at hz'

def vertical (h : Sheet) (s : ℝ) (x : V 3) : Phase →L[ℝ] State :=
  fderiv ℝ (h.defect s) (h.phase s x)

lemma d_vertical (s : ℝ) (x : V 3) :
    HasFDerivAt (h.defect s) (vertical h s x) (h.phase s x) :=
  (((hv.raw.reg_one.cd_defect s (hv.phase_ne s x)).differentiableAt one_ne_zero).comp _
    (f := fun e => (s, e)) ((differentiableAt_const s).prodMk differentiableAt_id)).hasFDerivAt

omit hv in
lemma add_defect (s : ℝ) (e : Phase) :
    h.phase s (angle e.1) + ((h.defect s e).1 • angle e.1, (h.defect s e).2) = e := by
  apply Prod.ext
  · simp only [phase, toPhase, Prod.fst_add, angle_angle, defect, Prod.fst_sub,
      toState, sub_smul, rad_smul_angle, add_sub_cancel]
  · simp only [phase, toPhase, Prod.snd_add, defect, Prod.snd_sub, toState, add_sub_cancel]

lemma split (s : ℝ) (hx : rad x = 1) (w : Phase) :
    plane h s x (turn h s x w.1) + insert x (vertical h s x w) = w := by
  have hd := d_vertical hv s x
  have ha := ((contDiffAt_angle (hv.phase_ne s x)).differentiableAt one_ne_zero).hasFDerivAt.comp
    (h.phase s x) hasFDerivAt_fst
  have hp : HasFDerivAt (h.phase s) (plane h s x) (angle (h.phase s x).1) := by
    rw [hv.angle_phase, angle_eq hx]; exact d_plane hv s hx
  have hj := (hp.comp (h.phase s x) ha).add ((hd.fst.smul ha).prodMk hd.snd)
  have hz := (hj.congr_of_eventuallyEq (f₁ := id)
    (Eventually.of_forall fun e => (add_defect s e).symm)).unique (hasFDerivAt_id _)
  have hz' := DFunLike.congr_fun hz w
  change plane h s x (turn h s x w.1) +
    ((h.defect s (h.phase s x)).1 • turn h s x w.1 +
      (vertical h s x w).1 • angle (h.phase s x).1, (vertical h s x w).2) = w at hz'
  rw [hv.defect_phase, Prod.fst_zero, zero_smul, zero_add, hv.angle_phase] at hz'
  exact hz'

omit hv in
lemma taut_insert (h : Sheet) (s : ℝ) (x : V 3) (v : State) :
    taut (h.phase s x) (insert x v) = v.1 * h.facing s x :=
  dotProduct_smul _ _ _

omit hv in
lemma taut_add (e w u : Phase) : taut e (w + u) = taut e w + taut e u :=
  dotProduct_add _ _ _

lemma taut_vertical (s : ℝ) (hx : rad x = 1) (w : Phase) :
    taut (h.phase s x) w = (vertical h s x w).1 * h.facing s x := by
  conv => lhs; rw [← split hv s hx w]
  rw [taut_add, taut_plane hv, zero_add, taut_insert]

lemma plane_reach (s : ℝ) (hx : rad x = 1) {y : V 3}
    (hy : (h.phase s x).2 ⬝ᵥ y = 0) :
    (plane h s x (turn h s x y)).1 = y := by
  have hz : (vertical h s x (y, 0)).1 = 0 :=
    (mul_eq_zero.mp ((taut_vertical hv s hx (y, 0)).symm.trans hy)).resolve_right
      (hv.facing_ne s x)
  have he := congrArg Prod.fst (split hv s hx (y, 0))
  rwa [Prod.fst_add, insert_apply, hz, zero_smul, add_zero] at he

lemma unit_vertical (s : ℝ) (hx : rad x = 1) (w : Phase) :
    (h.phase s x).2 ⬝ᵥ (vertical h s x w).2 = (h.phase s x).2 ⬝ᵥ w.2 := by
  conv => rhs; rw [← split hv s hx w]
  rw [Prod.snd_add, dotProduct_add, unit_plane hv s hx, zero_add]
  rfl

lemma pair_vertical (s : ℝ) (hx : rad x = 1) (w : Phase) (y : V 3) :
    dtaut w (plane h s x y) = dtaut (insert x (vertical h s x w)) (plane h s x y) := by
  have add (a b c : Phase) : dtaut (a+b) c = dtaut a c + dtaut b c :=
    by simp only [dtaut, taut, Prod.snd_add, Prod.fst_add, dotProduct_add,
      add_dotProduct]; abel
  conv => lhs; rw [← split hv s hx w]
  rw [add, iso hv s hx, zero_add]

variable [RayAPI]

def prop (h : Sheet) (g : Met) (s : ℝ) (x : V 3) (t : ℝ) :=
  phaseD (pRay g) s (h.phase s x) t

lemma d_prop (s : ℝ) (x : V 3) (t : ℝ) :
    HasFDerivAt (fun y => pRay g s y t) (prop h g s x t) (h.phase s x) :=
  phaseD_deriv (RayAPI.cd (hv.lives s x t)).1

lemma prop_plane (s : ℝ) (hx : rad x = 1) (t : ℝ) (y : V 3) :
    prop h g s x t (plane h s x (h.jac g t (h.step g s x t) s y)) =
      plane h t (h.step g s x t) y := by
  let x' := h.step g s x t
  have hx' := h.rad_step g s x t
  have he : h.step g t x' s = x := hv.raw.step_inv s hx t
  have d₁ := (hv.raw.diff_step t hx' s).hasFDerivAt
  have d₂ := (d_prop hv s x t).comp x (d_plane hv s hx)
  have d₃ : HasFDerivAt ((fun y => pRay g s y t) ∘ h.phase s)
      ((prop h g s x t).comp (plane h s x)) (h.step g t x' s) := by rwa [he]
  have d := (d₃.comp x' d₁).congr_of_eventuallyEq (f₁ := h.phase t) (Eventually.of_forall
    fun z => by simp only [Function.comp_apply, hv.invariant, hv.raw.step_comp,
      hv.raw.step_self, hv.canonical.phase])
  exact DFunLike.congr_fun (d.unique (d_plane hv t hx')) y

lemma normal_eq (s : ℝ) (x : V 3) (t : ℝ) (v : State) :
    h.normal g s x t v =
      vertical h t (h.step g s x t) (prop h g s x t (insert x v)) := by
  have i : HasFDerivAt (toPhase x) (insert x) (h.state (s,x)) := (insert x).hasFDerivAt
  have d : HasFDerivAt (h.defect t) (vertical h t (h.step g s x t))
      (pRay g s (h.phase s x) t) := by rw [hv.invariant]; exact d_vertical hv _ _
  exact DFunLike.congr_fun ((d.comp (f := fun y => pRay g s y t) _ (d_prop hv s x t)).comp
    (f := toPhase x) (h.state (s,x)) i).fderiv v

lemma height (s : ℝ) (x : V 3) (t : ℝ) (v : State) :
    (h.normal g s x t v).1 * h.facing t (h.step g s x t) =
      h.m g s x t * (v.1 * h.facing s x) := by
  rw [normal_eq hv, ← taut_vertical hv t (h.rad_step ..), ← taut_insert]
  have hm := (hv.lives s x t).taut_pRay_unit (hv.unit s x) (insert x v)
  rw [hv.invariant] at hm
  exact hm

lemma flat (s : ℝ) (x : V 3) (t : ℝ) {v : State} (hz : v.1 = 0) :
    (h.normal g s x t v).1 = 0 := by
  have he := height hv s x t v
  rw [hz, zero_mul, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right (hv.facing_ne _ _)

lemma unit_normal (s : ℝ) (x : V 3) (t : ℝ) (v : State) :
    (h.phase t (h.step g s x t)).2 ⬝ᵥ (h.normal g s x t v).2 = 0 := by
  rw [normal_eq hv, unit_vertical hv t (h.rad_step ..)]
  have he := (hv.lives s x t).p_phaseD_dot (insert x v)
  rw [hv.invariant] at he
  exact he

lemma pairing (s : ℝ) (hx : rad x = 1) (t : ℝ) {v : State} (hz : v.1 = 0) (y : V 3) :
    (h.normal g s x t v).2 ⬝ᵥ (plane h t (h.step g s x t) y).1 =
      h.m g s x t * (v.2 ⬝ᵥ (plane h s x (h.jac g t (h.step g s x t) s y)).1) := by
  have ins (x : V 3) (w : Phase) {a : State} (hz : a.1 = 0) :
      dtaut (insert x a) w = a.2 ⬝ᵥ w.1 := by simp [insert_apply, dtaut, taut, hz]
  have he : taut (h.phase s x) (insert x v) = 0 := by rw [taut_insert, hz, zero_mul]
  rw [← ins (h.step g s x t) _ (flat hv s x t hz), ← ins x _ hz, normal_eq hv,
    ← pair_vertical hv t (h.rad_step ..), ← prop_plane hv s hx t]
  exact (hv.lives s x t).dtaut_pRay_unit (hv.unit s x) he (taut_plane hv s x _)

end Contact

/-! ## Estimates -/

namespace Contact
open SmoothBranching.Extensions

structure Bound (h : Sheet) (M : ℝ) : Prop where
  pos : 0 < M
  face (s : ℝ) (x : V 3) : rad x = 1 → |h.facing s x| ≤ M
  inv (s : ℝ) (x : V 3) : rad x = 1 → |h.facing s x|⁻¹ ≤ M
  plane' (s : ℝ) (x : V 3) : rad x = 1 → ‖plane h s x‖ ≤ M
  turn' (s : ℝ) (x : V 3) : rad x = 1 → ‖turn h s x‖ ≤ M

def cost (h : Sheet) (s : ℝ) (x : V 3) : ℝ :=
  max (max |h.facing s x| |h.facing s x|⁻¹) (max ‖plane h s x‖ ‖turn h s x‖)

lemma cost_period (hp : h.Periodic g P) (s : ℝ) (x : V 3) : cost h (s+P) x = cost h s x := by
  unfold cost facing p plane turn
  rw [hp.state_period, funext (hp.phase_period s)]

variable (hv : h.Valid g)
include hv

lemma cost_cont (s : ℝ) (hx : rad x = 1) :
    ContinuousAt (fun y => cost h y.1 y.2) (s, x) := by
  have hn : x ≠ 0 := rad_pos_iff.mp (by rw [hx]; exact zero_lt_one)
  have hp := hv.raw.reg_one.phase s hx
  have hf : ContinuousAt (fun y => h.facing y.1 y.2) (s, x) :=
    hp.continuousAt.snd.dotProduct
      ((contDiffAt_angle (k := 1) hn).continuousAt.comp (x := (s, x))
        (f := Prod.snd) continuousAt_snd)

  have hd : ContinuousAt (fun y => plane h y.1 y.2) (s, x) :=
    (ContDiffAt.fderiv (f := fun y => h.phase y.1) (g := Prod.snd) (x₀ := (s,x)) (m := 0)
      (hp.comp ((s, x), x) (f := fun y => (y.1.1, y.2)) (contDiffAt_fst.fst.prodMk contDiffAt_snd))
      contDiffAt_snd (zero_add _).le).continuousAt
  have ht : ContinuousAt (fun y => turn h y.1 y.2) (s, x) :=
    ((contDiffAt_angle (hv.phase_ne s x)).continuousAt_fderiv one_ne_zero).comp
      (x := (s, x)) (g := fderiv ℝ angle) (f := fun y : ℝ × V 3 => (h.phase y.1 y.2).1) hp.continuousAt.fst
  exact (hf.abs.max (hf.abs.inv₀ (abs_ne_zero.mpr (hv.facing_ne s x)))).max (hd.norm.max ht.norm)

lemma bound (hp : h.Periodic g P) : ∃ M, Bound h M := by
  have hs : Steady P (fun s x _ => cost h s x) := by
    refine ⟨fun s x _ => cost_period hp s x, matches_zero_of_cont ?_⟩
    intro s x t hx
    exact (cost_cont hv s hx).comp (x := (s, x, t)) (f := fun y => (y.1, y.2.1))
      (continuousAt_fst.prodMk continuousAt_snd.fst)
  obtain ⟨M, hM, hd⟩ := (hs.short hp.pos).pos 0
  simp only [cost, max_le_iff] at hd
  have f s x hx := hd s x s hx (by simp)
  exact ⟨M, hM, fun s x hx => (f s x hx).1.1, fun s x hx => (f s x hx).1.2,
    fun s x hx => (f s x hx).2.1, fun s x hx => (f s x hx).2.2⟩

variable [RayAPI] {M : ℝ} (hb : Bound h M)
include hb

lemma height_bound (s : ℝ) (hx : rad x = 1) (t : ℝ) (v : State) :
    ‖(h.normal g s x t v).1‖ ≤ M ^ 2 * h.m g s x t * ‖v.1‖ := by
  have hm := hv.raw.m_pos s x t
  have hM := hb.pos
  have hy := h.rad_step g s x t
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    ← mul_inv_cancel_right₀ (abs_ne_zero.mpr (hv.facing_ne t (h.step g s x t)))
      |(h.normal g s x t v).1|,
    ← abs_mul, height hv, abs_mul, abs_of_pos hm, abs_mul]
  calc
    _ ≤ h.m g s x t * (|v.1| * M) * M := by
        gcongr
        · exact hb.face _ _ hx
        · exact hb.inv _ _ hy
    _ = _ := by ring

def k : ℝ := √(3 : ℕ)

lemma flat_bound (s : ℝ) (hx : rad x = 1) (t : ℝ) {v : State} (hz : v.1 = 0) :
    ‖h.normal g s x t v‖ ≤
      (k * M)^2 * (h.m g s x t * h.a g s x t) * ‖v‖ := by
  rw [Prod.norm_def, flat hv s x t hz, norm_zero, max_eq_right (norm_nonneg _)]
  let w := (h.normal g s x t v).2
  let x' := h.step g s x t
  let y := turn h t x' w
  have hx' := h.rad_step g s x t
  have hw := unit_normal hv s x t v
  have hp := pairing hv s hx t hz y
  rw [show (plane h t x' y).1 = w from plane_reach hv t hx' hw] at hp
  have hm := hv.raw.m_pos s x t
  have ha := h.a_nonneg g s x t
  have hM := hb.pos
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  change ‖w‖ ≤ _
  rcases (norm_nonneg w).eq_or_lt with he | he
  · rw [← he]
    positivity
  let J := h.jac g t x' s
  let u := (plane h s x (J y)).1
  have hy := (turn h t x').le_of_opNorm_le (hb.turn' _ _ hx') w
  have hu : ‖u‖ ≤ M * (h.a g s x t * (M * ‖w‖)) :=
    (le_max_left _ _).trans (((plane h s x).le_of_opNorm_le (hb.plane' _ _ hx) (J y)).trans
      (mul_le_mul_of_nonneg_left ((J.le_opNorm y).trans
        (mul_le_mul_of_nonneg_left hy ha)) hM.le))
  apply le_of_mul_le_mul_right _ he
  have hv' : rad v.2 ≤ k * ‖v‖ :=
    (rad_le _).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hk)
  calc
    _ ≤ rad w ^ 2 := by rw [← pow_two]; gcongr; exact norm_le_rad _
    _ = h.m g s x t * (v.2 ⬝ᵥ u) := (rad_sq w).trans hp
    _ ≤ h.m g s x t * ((k * ‖v‖) * (k * (M * (h.a g s x t * (M * ‖w‖))))) :=
      mul_le_mul_of_nonneg_left ((dotProduct_le v.2 u).trans
        (mul_le_mul hv' ((rad_le u).trans (mul_le_mul_of_nonneg_left hu hk))
          (rad_nonneg _) (by positivity))) hm.le
    _ = _ := by ring

end Contact

/-! ## Triangular decay -/

variable {f q r w : Score} {M N : ℝ}

/-- Block estimate, with intermediate angle y here given by step. -/
def Tri (h : Sheet) (g : Met) (f q r : Score) (M N : ℝ) : Prop :=
  ∀ s x, rad x = 1 → ∀ u t, f s x t ≤
    M * q s x u * f u (h.step g s x u) t +
    N * r u (h.step g s x u) t * f s x u

lemma Tri.mul (ht : Tri h g f q r M N) (hf : h.Factor g f) (hw : h.Factor g w) :
    Tri h g (f*w) (q*w) (r*w) M N := by
  intro s x hx u t
  simp only [Pi.mul_apply]
  refine (mul_le_mul_of_nonneg_left (hw.submul s x t hx u) (hf.nonneg s x t hx)).trans ?_
  exact (mul_le_mul_of_nonneg_right (ht s x hx u t) (mul_nonneg (hw.nonneg _ _ _ hx)
    (hw.nonneg _ _ _ (h.rad_step ..)))).trans_eq (by ring)

private lemma short_diag (hq : Decay σ q) (hM : 0 ≤ M) :
    ∃ T, ∀ s x t, rad x = 1 → T ≤ σ * (t-s) → M * q s x t ≤ 1/4 := by
  rcases hM.eq_or_lt with e|hp
  · exact ⟨0, fun _ _ _ _ _ => by rw [← e, zero_mul]; norm_num⟩
  obtain ⟨T, h⟩ := hq ((1/4)/M) (by positivity)
  exact ⟨T, fun s x t hx he => (le_div_iff₀' hp).mp (h s x t hx he)⟩

lemma Tri.decay (ht : Tri h g f q r M N) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hσ : |σ| = 1) (hf : h.Tame g f) (hq : Decay σ q) (hr : Decay σ r) :
    Decay σ f := by
  obtain ⟨L₁, h₁⟩ := short_diag hq hM
  obtain ⟨L₂, h₂⟩ := short_diag hr hN
  let L := max 1 (max L₁ L₂)
  have hL : 1 ≤ L := le_max_left _ _
  obtain ⟨C, hC⟩ := hf.short L
  have hsmall (n : ℕ) : ∃ T, L ≤ T ∧ ∀ s x t, rad x = 1 →
      σ * (t-s) = T → f s x t ≤ (1/2)^n * C := by
    induction n with
    | zero =>
      refine ⟨L, le_rfl, fun s x t hx he => ?_⟩
      rw [pow_zero, one_mul]
      apply hC _ _ _ hx
      rw [← span_abs hσ, he, abs_of_pos (zero_lt_one.trans_le hL)]
    | succ n ih =>
      obtain ⟨T, hT, hi⟩ := ih
      have hp := zero_le_one.trans (hL.trans hT)
      refine ⟨T+T, hT.trans (le_add_of_nonneg_right hp), fun s x t hx he => ?_⟩
      have hT₁ : L₁ ≤ T := le_trans (le_max_left ..) ((le_max_right ..).trans hT)
      have hT₂ : L₂ ≤ T := le_trans (le_max_right ..) ((le_max_right ..).trans hT)
      let u := s + σ * T
      have hu : σ * (u-s) = T := span_mv hσ s T
      have hu' : σ * (t-u) = T := by linear_combination he - hu
      have hy := h.rad_step g s x u
      refine (ht s x hx u t).trans ((add_le_add
        (mul_le_mul (h₁ _ _ _ hx (hT₁.trans_eq hu.symm)) (hi _ _ _ hy hu')
          (hf.nonneg _ _ _ hy) (by norm_num))
        (mul_le_mul (h₂ _ _ _ hy (hT₂.trans_eq hu'.symm)) (hi _ _ _ hx hu)
          (hf.nonneg _ _ _ hx) (by norm_num))).trans_eq (by ring))
  have hl : Tendsto (fun n : ℕ => (1/2)^n * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
        (by norm_num)).mul_const C
  obtain ⟨n, hn⟩ := (hl.eventually (ge_mem_nhds (half_pos zero_lt_one))).exists
  obtain ⟨T, hT, hi⟩ := hsmall n
  refine decay_of_block hσ hf (zero_lt_one.trans_le (hL.trans hT)) fun s x hx => ?_
  have he := span_mv hσ s T
  exact ⟨s + σ * T, ⟨hL.trans (hT.trans_eq he.symm), he.le⟩, (hi _ _ _ hx he).trans hn⟩

lemma triangular_norm {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F]
    (A B : E × F →L[ℝ] E × F) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha : ∀ v, ‖(A v).1‖ ≤ M * ‖v.1‖) (hb : ∀ w, w.1 = 0 → ‖B w‖ ≤ N * ‖w‖) :
    ‖B.comp A‖ ≤ M * ‖B‖ + N * ‖A‖ := by
  refine (B.comp A).opNorm_le_bound (by positivity) fun v => ?_
  have h₁ := B.le_opNorm ((A v).1, 0)
  have h₂ := hb (0, (A v).2) rfl
  rw [Prod.norm_def ((A v).1, 0), norm_zero, max_eq_left (norm_nonneg _)] at h₁
  rw [Prod.norm_def (0, (A v).2), norm_zero, max_eq_right (norm_nonneg _)] at h₂
  rw [ContinuousLinearMap.comp_apply,
    show A v = ((A v).1, 0) + (0, (A v).2) by simp, map_add]
  refine (norm_add_le _ _).trans ((add_le_add
    (h₁.trans (mul_le_mul_of_nonneg_left ((ha v).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ ‖v.2‖) hM)) (norm_nonneg B)))
    (h₂.trans (mul_le_mul_of_nonneg_left ((le_max_right ..).trans (A.le_opNorm v)) hN))).trans_eq ?_)

  change ‖B‖ * (M * ‖v‖) + _ = _
  ring

namespace Contact

variable [RayAPI] (hv : h.Valid g)
include hv

lemma tri (hb : Bound h M) :
    Tri h g (fun s x t => ‖h.normal g s x t‖)
      (h.m g) (h.m g * h.a g) (M^2) ((k*M)^2) := by
  intro s x hx u t
  simp only [Pi.mul_apply]
  rw [hv.raw.normal_comp s hx u t]
  exact triangular_norm _ _
    (mul_nonneg (sq_nonneg _) (hv.raw.m_pos _ _ _).le)
    (mul_nonneg (sq_nonneg _) (mul_nonneg (hv.raw.m_pos _ _ _).le (h.a_nonneg _ _ _ _)))
    (height_bound hv hb s hx u) (fun _ hz => flat_bound hv hb u (h.rad_step ..) t hz)

lemma decay (hp : h.Periodic g P) (hσ : |σ| = 1) (hf : h.Tame g f)
    (hd : Decay σ (h.m g * f)) (hd' : Decay σ (h.m g * h.a g * f)) :
    Decay σ ((fun s x t => ‖h.normal g s x t‖) * f) := by
  obtain ⟨M, hb⟩ := bound hv hp
  have hn := hv.raw.tame_normal hp
  exact ((tri hv hb).mul hn.toFactor hf.toFactor).decay (sq_nonneg _) (sq_nonneg _)
    hσ (hn.mul hf) hd hd'

end Contact

theorem provideQuotientAPI [RayAPI] : QuotientAPI where
  decay_normal hv hp hσ hf hs := Contact.decay hv hp hσ ⟨hf, hs⟩

scoped[OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Assembly.Main] attribute [instance] SmoothBranching.Geometry.Sheet.provideQuotientAPI

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Geometry.Sheet
