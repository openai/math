module

public import OAI.MathematicalPhysics.NewtonianGravity.FastBox
public import OAI.MathematicalPhysics.NewtonianGravity.Two.Transfer
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.MathematicalPhysics.NewtonianGravity.Directional
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Spec
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Stage.Model

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
open scoped FastNormed FastBox
open Symp Stage Filter Set Metric
open scoped ContDiff Topology

/-! ## Plane coordinates -/

def pair (x y : ℝ) : Q := !₂[x, y]

@[simp] theorem pair₀ (x y : ℝ) : pair x y 0 = x := rfl
@[simp] theorem pair₁ (x y : ℝ) : pair x y 1 = y := rfl

theorem pair_eta (x : Q) : pair (x 0) (x 1) = x := ext₂ rfl rfl

def pairL : ℝ × ℝ →L[ℝ] Q :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => pair z.1 z.2
      map_add' := fun _ _ => ext₂ rfl rfl
      map_smul' := fun _ _ => ext₂ rfl rfl }

def proj (i : Fin 2) : Q →L[ℝ] ℝ := EuclideanSpace.proj i

theorem pairL_apply (z : ℝ × ℝ) : pairL z = pair z.1 z.2 := rfl
theorem proj_apply (i : Fin 2) (x : Q) : proj i x = x i := rfl

theorem add_apply (x y : Q) (i : Fin 2) : (x + y) i = x i + y i := rfl
theorem sub_apply (x y : Q) (i : Fin 2) : (x - y) i = x i - y i := rfl
theorem neg_apply (x : Q) (i : Fin 2) : (-x) i = -x i := rfl
theorem smul_apply (c : ℝ) (x : Q) (i : Fin 2) : (c • x) i = c * x i := rfl
theorem zero_apply (i : Fin 2) : (0 : Q) i = 0 := rfl

section
variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter ι}
  {x : E} {k : ℕ∞ω} {f g : ι → E → ℝ} {p q : E → ℝ}

theorem cd_pair {a b : E → ℝ} (ha : ContDiff ℝ k a) (hb : ContDiff ℝ k b) :
    ContDiff ℝ k (fun y => pair (a y) (b y)) :=
  pairL.contDiff.comp (ha.prodMk hb)

theorem cd_proj {a : E → Q} (ha : ContDiff ℝ k a) (i : Fin 2) :
    ContDiff ℝ k (fun y => a y i) :=
  (proj i).contDiff.comp ha

theorem dx_pair {a b : E → ℝ} {a' b' : ℝ} {v : E}
    (ha : Dx x v a a') (hb : Dx x v b b') :
    Dx x v (fun y => pair (a y) (b y)) (pair a' b') :=
  (ha.prodMk hb).clm_comp pairL

theorem dx_proj {a : E → Q} {a' : Q} {v : E} (ha : Dx x v a a') (i : Fin 2) :
    Dx x v (fun y => a y i) (a' i) :=
  ha.clm_comp (proj i)

theorem cv_pair (hf : CConv k l x f p) (hg : CConv k l x g q) :
    CConv k l x (fun i y => pair (f i y) (g i y)) (fun y => pair (p y) (q y)) :=
  (hf.prodMk hg).clm pairL

theorem cv_proj {f : ι → E → Q} {p : E → Q} (hf : CConv k l x f p) (j : Fin 2) :
    CConv k l x (fun i y => f i y j) (fun y => p y j) :=
  hf.clm (proj j)

end

/-! ## Model -/

variable (A B : ℝ)

/-- Site gradient of (U:two). -/
def site (q : Q) : Q := pair (q 0 ^ 2 - A - 2 * q 0) (-q 1)

/-- Interaction matrix of (U:two). -/
def mixed : Q ≃L[ℝ] Q :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => pair (B * q 0 + q 1) (q 0)
      invFun := fun q => pair (q 1) (q 0 - B * q 1)
      left_inv := fun _ => ext₂ rfl (add_sub_cancel_left _ _)
      right_inv := fun _ => ext₂ (add_sub_cancel _ _) rfl
      map_add' := fun x y => ext₂ ((congrArg (· + (x 1 + y 1)) (mul_add B (x 0) (y 0))).trans
        (add_add_add_comm _ _ _ _)) rfl
      map_smul' := fun c x => ext₂ ((congrArg (· + c * x 1) (mul_left_comm B c (x 0))).trans
        (mul_add _ _ _).symm) rfl }

theorem mixed_apply (q : Q) : mixed B q = pair (B * q 0 + q 1) (q 0) := rfl

/-- Reversal in arrival coordinates. -/
def rev (z : P4) : P4 := (z.1, site A z.1 - z.2)

def bounce (z : P4) : P4 := ((mixed B).symm (-z.2), -mixed B z.1)

/-- One step of the model, in arrival coordinates. -/
irreducible_def H : P4 → P4 := bounce B ∘ rev A

theorem rev_rev (z : P4) : rev A (rev A z) = z :=
  Prod.ext rfl (sub_sub_cancel _ _)

theorem bounce_bounce (z : P4) : bounce B (bounce B z) = z := by
  simp only [bounce, neg_neg, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply]

theorem H_apply (z : P4) :
    H A B z = ((mixed B).symm (z.2 - site A z.1), -mixed B z.1) := by
  rw [H_def, Function.comp_apply, rev, bounce, neg_sub]

theorem H_link (x y : Q) :
    H A B (x, site A x + mixed B y) = (y, -mixed B x) := by
  rw [H_apply, add_sub_cancel_left, ContinuousLinearEquiv.symm_apply_apply]

theorem H_rev (z : P4) : H A B (rev A z) = bounce B z := by
  rw [H_def, Function.comp_apply, rev_rev]

theorem H_rev_H (z : P4) : H A B (rev A (H A B z)) = rev A z := by
  rw [H_rev, H_def, Function.comp_apply, bounce_bounce]

private theorem iter_rev_iter (n : ℕ) (z : P4) :
    (H A B)^[n] (rev A ((H A B)^[n] z)) = rev A z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply', H_rev_H]
    exact ih

/-! ## Conjugacy -/

/-- Identification in arrival coordinates: staggered to (U:two). -/
def shear : P4 ≃ P4 where
  toFun z := (pair (z.1 0) (z.1 1 - z.2 1), pair (z.2 0 - z.1 0) (z.2 1))
  invFun z := (pair (z.1 0) (z.1 1 + z.2 1), pair (z.2 0 + z.1 0) (z.2 1))
  left_inv _ := Prod.ext (ext₂ rfl (sub_add_cancel _ _)) (ext₂ (sub_add_cancel _ _) rfl)
  right_inv _ := Prod.ext (ext₂ rfl (add_sub_cancel_right _ _))
    (ext₂ (add_sub_cancel_right _ _) rfl)

theorem shear_apply (z : P4) :
    shear z = (pair (z.1 0) (z.1 1 - z.2 1), pair (z.2 0 - z.1 0) (z.2 1)) := rfl

theorem shear_chart : Canonical shear := by
  refine isChart_of_pairs (isSymp_canon Q) one_ne_zero fun z w => ?_
  simp only [canon_apply, innerQ, shear_apply, pair₀, pair₁, one_mul]
  ring

local notation "D" => stagger A B

-- From staggered coordinates (symmetric gauge), arrive in one direction,
-- swap factors if backward, then switch to (U:two) coordinates.
private def Cp : P4 ≃ P4 := ((D).arrive false 0).trans shear
private def Cm : P4 → P4 := shear ∘ swapPhase ∘ (D).arrive true 0

private theorem Cp_chart : Canonical (Cp A B) :=
  ((D).arrive_isChart false 0).trans_one shear_chart

private theorem grad_eq (x : Q) :
    (D).grad 0 x = pair (x 0 ^ 2 - A + B * x 1) (x 1 ^ 2 - A + B * x 0) := by
  rw [Dyn.grad, show (D).c = 0 from rfl, zero_smul, add_zero]
  exact ext₂ rfl rfl

private theorem wt_one : (D).wt 0 = 1 := by
  rw [Dyn.wt, show (D).t 0 = 1 from rfl, ite_eq_right one_ne_zero]

private theorem mix_eq (x : Q) : (D).mix 0 x = pair (x 0) (x 1 + B * x 0) := by
  change pair ((D).wt 0 * x 0) ((D).wt 0 * x 1 + B * x 0) = _
  rw [wt_one, one_mul, one_mul]

private theorem mixT_eq (x : Q) : (D).mixT 0 x = pair (x 0 + B * x 1) (x 1) := by
  rw [Dyn.mixT_apply, mix_eq]
  rfl

private theorem H_eq (z w : P4) (h₁ : z.2 - site A z.1 = mixed B w.1)
    (h₂ : -mixed B z.1 = w.2) : H A B z = w := by
  rw [H_apply, h₁, ContinuousLinearEquiv.symm_apply_apply, h₂]

/-- Advancing one step interchanges the two pairings after reversal. -/
private theorem H_Cp (z : P4) : H A B (Cp A B z) = rev A (Cm A B z) := by
  simp only [Cp, Cm, Equiv.trans_apply, Function.comp_apply, Dyn.arrive_apply,
    side_false, side_true, Dyn.half, grad_eq]
  apply H_eq
  all_goals
    refine ext₂ ?_ ?_
    all_goals
      simp only [site, rev, shear_apply, swapPhase_apply, swap_zero_idx, swap_one_idx,
        mixed_apply, pair₀, pair₁, add_apply, neg_apply, smul_apply, sub_apply]
      ring

private theorem bounce_eq (z w : P4) (h₁ : -z.2 = mixed B w.1)
    (h₂ : -mixed B z.1 = w.2) : bounce B z = w := by
  rw [bounce, h₁, ContinuousLinearEquiv.symm_apply_apply, h₂]

private theorem bounce_Cm (z w : P4) (h : (D).step 0 z = w) :
    bounce B (Cm A B z) = Cp A B w := by
  obtain ⟨h₁, h₂⟩ := ((D).step_eq_iff 0 z w).mp h
  rw [show (0 : ZMod 1) + 1 = 0 from Subsingleton.elim ..] at h₂
  simp only [Cp, Cm, Equiv.trans_apply, Function.comp_apply, Dyn.arrive_apply,
    side_false, side_true, h₁, neg_eq_iff_eq_neg.mp h₂, neg_add_rev, neg_add_cancel_right,
    mix_eq, mixT_eq]
  apply bounce_eq
  all_goals
    refine ext₂ ?_ ?_
    all_goals
      simp only [shear_apply, swapPhase_apply, swap_zero_idx, swap_one_idx,
        mixed_apply, pair₀, pair₁, neg_apply] <;> ring

private theorem conjugacy : Function.Semiconj (Cp A B) (D).full (H A B)^[2] := by
  intro z
  change _ = H A B (H A B (Cp A B z))
  rw [H_Cp, H_rev]
  exact (bounce_Cm A B z _ (by rw [Dyn.full, Dyn.walk_one, Dyn.hop_false])).symm

private theorem forward (n : ℕ) (z : P4) :
    (H A B)^[2 * n] (Cp A B z) =
      shear ((D).arrive false 0 ((D).walk false 0 n z)) := by
  change _ = Cp A B ((D).walk false 0 n z)
  have he := (D).walk_mul false 0 n
  rw [one_mul] at he
  rw [Function.iterate_mul, ← (conjugacy A B).iterate_right n z, he]
  rfl

private theorem backward (n : ℕ) (hn : 0 < n) (z : P4) :
    (H A B)^[2 * n - 1] (rev A (Cp A B z)) =
      shear (swapPhase ((D).arrive true 0 ((D).walk true 0 n z))) := by
  let w := (D).walk true 0 n z
  have he := (D).walk_mul true 0 n
  rw [one_mul, ← (D).full_rev] at he
  have h : (D).full^[n] w = z := by
    unfold w
    rw [he]
    exact (Function.LeftInverse.iterate (D).full.right_inv n) z
  have h' := (conjugacy A B).iterate_right n w
  rw [h, ← Function.iterate_mul] at h'
  have hl : 2 * n - 1 + 1 = 2 * n := by omega
  rw [← hl, Function.iterate_succ_apply] at h'
  rw [h', iter_rev_iter, H_Cp, rev_rev]
  rfl

/-! ## Growth rectangles -/

/-- Positions in units `W,V`, centered at `(-W,-V)`. Momenta in units `W²,V`.
A factor √2 on second position for a better contraction bound in the
normalization of `Incoming`.
-/
def rect (W V : ℝ) (z : P4) : P4 :=
  (pair (z.1 0 / W + 1) ((z.1 1 / V + 1) / Real.sqrt 2),
    pair (z.2 0 / W ^ 2) (z.2 1 / V))

/-- Coordinate change, from staggered rectangle to model rectangle
with `W=u², V=u³`. Here `t=u^(-1/2)`. -/
private def shift (t : ℝ) (z : P4) : P4 :=
  (pair (z.1 0) (z.1 1 - t * z.2 1 / Real.sqrt 2),
    pair (t ^ 3 * z.2 0 - t ^ 4 * (z.1 0 - 1)) (t * z.2 1))

private theorem rect_shear {u : ℝ} (hu : 0 < u) (z : P4) :
    rect (u ^ 2) (u ^ 3) (shear z) = shift (Real.sqrt u)⁻¹ (rectangle u z) := by
  obtain ⟨s, hs, rfl⟩ : ∃ s > 0, u = s ^ 2 :=
    ⟨_, Real.sqrt_pos_of_pos hu, (Real.sq_sqrt hu.le).symm⟩
  rw [rectangle, show !₂[_, _] = pair _ _ from rfl, Real.sqrt_sq hs.le]
  simp only [rect, shear_apply, shift, smul_apply, pair₀, pair₁]
  refine Prod.ext (ext₂ rfl ?_) (ext₂ ?_ ?_)
  all_goals
    simp only [pair₀, pair₁]
    field_simp <;> ring

private theorem shift_zero : shift 0 = fun z => (z.1, 0) := by
  funext z
  simp only [shift, zero_mul, zero_div, sub_zero, zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0), pair_eta]
  exact Prod.ext rfl (ext₂ rfl rfl)

private theorem shift_cd : ContDiff ℝ 1 (Function.uncurry shift) :=
  let h : ContDiff ℝ 1 (id : ℝ × P4 → ℝ × P4) := contDiff_id
  let x := cd_proj h.snd.fst
  let p := cd_proj h.snd.snd
  let g := h.fst.mul (p 1)
  (cd_pair (x 0) ((x 1).sub (g.div_const _))).prodMk
    (cd_pair (((h.fst.pow 3).mul (p 0)).sub ((h.fst.pow 4).mul ((x 0).sub contDiff_const))) g)

private theorem hits_post {K : Set (Rn 2)} {ε : ℝ} {F : PC 2 → P4} {S : P4 → P4}
    (hf : Hits K ε (hitTol / 4) F)
    (hs : Small 1 (closedBall 0 1) (hitTol / 4) (S - fun z => (z.1, 0))) :
    Hits K ε hitTol (S ∘ F) := by
  obtain ⟨a, ha, he⟩ := hf
  let b (z : Rn 2 × Q) := F (z.1, a z)
  let p (z : Rn 2 × Q) : P4 := (z.2, 0)
  refine ⟨a, ha, small_of_bound (δ := hitTol / 4 * 2 + hitTol / 4)
    (by norm_num [hitTol]) fun z hz => ?_⟩
  have herr : CBound 1 (b - p) z (hitTol / 4) := he.bound hz
  have dp : DOne p z 1 :=
    (DOne.id z).snd.prod (DOne.of (CBound.zero.mono zero_le_one))
  have db : DOne b z 2 := by
    rw [← sub_add_cancel b p]
    exact ((DOne.of herr).add dp).mono (by norm_num [hitTol])
  have pv : ‖p z‖ ≤ 1 / 100 :=
    max_le (mem_target.mp hz.2) (by rw [norm_zero]; positivity)
  have bv : b z ∈ closedBall 0 1 := by
    rw [mem_closedBall_zero_iff, ← sub_add_cancel b p]
    exact (norm_add_le _ _).trans ((add_le_add herr.norm_le pv).trans (by norm_num [hitTol]))
  have h1 := db.pullCB (hs.bound bv) (by norm_num)
  have h2 := (herr.fst.prodMk (CBound.zero (F := Q))).mono (max_le le_rfl herr.nonneg)
  refine (h1.add h2).congr (.of_forall fun y => ?_)
  change S (b y) - (y.2, 0) = S (b y) - ((b y).1, 0) + ((b y).1 - y.2, 0)
  rw [show ((b y).1 - y.2, (0 : Q)) = ((b y).1, 0) - (y.2, 0) from Prod.ext rfl (sub_zero _).symm,
    sub_add_sub_cancel]

private theorem shift_small :
    ∀ᶠ u in atTop, Small 1 (closedBall 0 1) (hitTol / 4)
      (shift (Real.sqrt u)⁻¹ - fun z => (z.1, 0)) := by
  rw [← shift_zero]
  exact eventually_small_sub
    (fun _ _ => cConv_param (g := Function.uncurry shift)
      (.of_forall fun _ => shift_cd.contDiffAt)
      (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop))
    (isCompact_closedBall _ _) (by norm_num [hitTol])

/-- Preprocessing before the access iterate, reversing for entry. -/
def prepare : Bool → P4 → P4
  | false => id
  | true => rev A

/-- Access by an iterate to the rectangle of the specified sizes. -/
def Access (G : GateTest 2) (ε A : ℝ) (C : PC 2 ≃ P4) (T : P4 → P4) (W V : ℝ) : Prop :=
  ∀ b, ∃ n : ℕ, Hits G.D ε hitTol
    (rect W V ∘ T^[n] ∘ prepare A b ∘ C ∘ G.box b)

structure ModelGood (G : GateTest 2) (k : ℕ) (ε A₀ u A B : ℝ) (C : PC 2 ≃ P4) : Prop where
  close : |A - A₀| + |B| < 1 / u
  return' : G.Return k ε (canon Q) (H A B) C
  hits : Access G ε A C (H A B) (u ^ 2) (u ^ 3)

theorem model_gates (hs : StaggeredSpec) (G : GateTest 2) (k : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hA : closedBall 0 ε ⊆ G.A) :
    ∃ A₀, ∀ᶠ u in atTop, ∃ A B C, ModelGood G k ε A₀ u A B C := by
  obtain ⟨A₀, hs⟩ := hs G k ε hε hA (hitTol / 4) (by norm_num [hitTol])
  refine ⟨A₀, ?_⟩
  filter_upwards [eventually_gt_atTop 0, shift_small, hs] with u hu hm hs'
  obtain ⟨A, B, C, hc, hr, hb⟩ := hs'
  refine ⟨A, B, C.trans (Cp A B), hc,
    hr.conj zero_lt_one (Cp_chart A B) (by decide : 0 < 2) (conjugacy A B), fun b => ?_⟩
  obtain ⟨n, hn, h⟩ := hb b
  have h' := hits_post h hm
  cases b with
  | false =>
    refine ⟨2 * n, Eq.mpr (congrArg (Hits _ _ _) (funext fun x => ?_)) h'⟩
    let z := C (G.box false x)
    change rect _ _ ((H A B)^[2 * n] (Cp A B z)) = _
    rw [forward, rect_shear hu]
    rfl
  | true =>
    refine ⟨2 * n - 1, Eq.mpr (congrArg (Hits _ _ _) (funext fun x => ?_)) h'⟩
    let z := C (G.box true x)
    change rect _ _ ((H A B)^[2 * n - 1] (rev A (Cp A B z))) = _
    rw [backward A B n hn, rect_shear hu]
    rfl

theorem cd_site {k : ℕ∞ω} : ContDiff ℝ k (site A) :=
  let x : ∀ i, ContDiff ℝ k (fun q : Q => q i) := cd_proj contDiff_id
  cd_pair ((((x 0).pow 2).sub contDiff_const).sub (contDiff_const.mul (x 0))) (x 1).neg

theorem cd_prepare {k : ℕ∞ω} (b : Bool) : ContDiff ℝ k (prepare A b) := by
  cases b with
  | false => exact contDiff_id
  | true => exact contDiff_fst.prodMk (((cd_site A).comp contDiff_fst).sub contDiff_snd)

variable {ι : Type*} {l : Filter ι} {w v : ι → ℝ}

theorem cv_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {k : ℕ∞ω} {f : ι → E → ℝ} {g : E → ℝ} {x : E} {W : ℝ}
    (h : CConv k l x f g) (hw : Tendsto w l (𝓝 W)) (hne : W ≠ 0) :
    CConv k l x (fun i y => f i y / w i) (fun y => g y / W) := by
  simp only [div_eq_mul_inv]
  exact h.smul (cConv_const (hw.inv₀ hne))

theorem cv_rect {W V : ℝ} {k : ℕ∞ω}
    (hw : Tendsto w l (𝓝 W)) (hv : Tendsto v l (𝓝 V)) (hw' : W ≠ 0) (hv' : V ≠ 0) (z : P4) :
    CConv k l z (fun i => rect (w i) (v i)) (rect W V) :=
  let h : CConv k l z (fun _ y => y) (fun y => y) := cConv_id
  let h1 : CConv k l z (fun _ _ => (1 : ℝ)) (fun _ => 1) := cConv_const tendsto_const_nhds
  let hc := cv_div ((cv_div (cv_proj h.fst 1) hv hv').add h1)
    (tendsto_const_nhds (x := Real.sqrt 2)) (by positivity)
  (cv_pair ((cv_div (cv_proj h.fst 0) hw hw').add h1) hc).prodMk
    (cv_pair (cv_div (cv_proj h.snd 0) (hw.pow 2) (pow_ne_zero _ hw'))
      (cv_div (cv_proj h.snd 1) hv hv'))

variable {A B} {G : GateTest 2} {k : ℕ} {ε A₀ u : ℝ} {C : PC 2 ≃ P4}

/-- Perturbation, with varying weights. -/
theorem ModelGood.eventually {T : ι → P4 → P4}
    (h : ModelGood G k ε A₀ u A B C)
    (hε : closedBall 0 ε ⊆ G.A) (hu : u ≠ 0)
    (hw : Tendsto w l (𝓝 (u ^ 2))) (hv : Tendsto v l (𝓝 (u ^ 3)))
    (hc : ∀ z, CConv ω l z T (H A B)) :
    ∀ᶠ i in l, G.Return k ε (canon Q) (T i) C ∧ Access G ε A C (T i) (w i) (v i) := by
  have hr := h.return'.eventually (fun z _ => (hc z).of_le le_top)
  refine hr.and (eventually_all.mpr fun b => ?_)
  obtain ⟨_, _, hC⟩ := h.return'.1
  obtain ⟨n, hn⟩ := h.hits b
  have ht : CConvOn 1 l (G.D ×ˢ closedBall 0 ε)
      (fun i => rect (w i) (v i) ∘ (T i)^[n] ∘ prepare A b ∘ C ∘ G.box b)
      (rect (u ^ 2) (u ^ 3) ∘ (H A B)^[n] ∘ prepare A b ∘ C ∘ G.box b) := by
    intro x hx
    have c := ((G.cConv_box b (l := l)) x ⟨hx.1, hε hx.2⟩).of_le (by simp : 1 ≤ (∞ : ℕ∞ω))
    have c := chainConv c (fixed_cConv ((cd_prepare A b).comp hC.contDiff) _)
    have c := chainConv c ((cConv_iterate hc n _).of_le le_top)
    exact (chainConv c (cv_rect hw hv (pow_ne_zero _ hu) (pow_ne_zero _ hu) _) : _)
  exact (hn.eventually G.D_compact ht).mono fun i hi => ⟨n, hi⟩

/-! ## Canonical gauge -/

/-- Half kick to arrival gauge. -/
def gauge (A : ℝ) := kick (fun q => (1 / 2 : ℝ) • site A q)

theorem gauge_chart (A : ℝ) : Canonical (gauge A) := by
  have d (q v : Q) : Dx q v (site A) (pair (2 * q 0 * v 0 - 2 * v 0) (-v 1)) := by
    have h := dx_proj (Dx.id q v)
    have h0 := (h 0).pow 2
    have h0' : Dx q v (fun q => q 0 ^ 2) (2 * q 0 * v 0) := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using h0
    exact dx_pair ((h0'.sub_const A).sub ((h 0).const_mul 2)) (h 1).neg
  refine kick_isChart (contDiff_const.fun_smul (cd_site A)) fun q u v => ?_
  have d' x := ((d q x).const_smul (1 / 2 : ℝ)).eq
  simp only [d', innerQ, smul_apply, pair₀, pair₁]
  ring

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Focus
