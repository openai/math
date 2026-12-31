module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Engine.Kernel
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Engine
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Ultra.VGrow
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TacticTangent
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.TensorLinear

/-!
# Tools for the phase-shift estimate

* `mgrow`: like `vgrow`, with a few more norm rules.
* `Mint`: functions bounded with two derivatives on an intermediate scale.
* `Live` and `Optic`: construct normalized optics where r < 5.
  Bounds on derivatives, exact propagation identities. In particular
  `Live.flex`: the angular derivative hypothesis controls the ray
  deformation tangentially.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Engine

set_option autoImplicit false

@[expose] public section

noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix FilterAll SmoothAt TensorLinear Ultra.Grow

open scoped _root_.ContDiff Topology _root_.Matrix Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
open _root_.Filter _root_.Set WJ Ultra

sb_fix_matrix

abbrev M := Mat 4 4
abbrev Vt := V 4
abbrev Vs := V 3

def cross (A B : M) : ℝ := ∑ i, ∑ j, A i j * B i j

/-- Product on matrix entries. -/
scoped infixl:72 " ⋈ " => cross

namespace MGrow
variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

lemma dots (a b : ι → ℝ) : |a ⬝ᵥ b| ≤ Fintype.card ι * ‖a‖ * ‖b‖ := by
  rw [mul_assoc]
  exact (Finset.abs_sum_le_sum_abs ..).trans <|
    (Finset.sum_le_sum (fun i _ => show |a i * b i| ≤ ‖a‖ * ‖b‖ from by
      rw [abs_mul]; exact mul_le_mul (norm_le_pi_norm a i) (norm_le_pi_norm b i)
        (abs_nonneg _) (norm_nonneg _))).trans (by simp)

lemma sq_vec (a : ι → ℝ) : ‖a‖^2 ≤ a ⬝ᵥ a := by
  have e : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg (fun i _ => mul_self_nonneg _)
  rw [← Real.le_sqrt (norm_nonneg _) e, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) e, Real.norm_eq_abs, sq_abs, pow_two]
  exact Finset.single_le_sum (f := fun i => a i * a i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ i)

lemma pdot (a : ι → ℝ) :
    ‖a‖^2 ≤ a ⬝ᵥ a ∧ a ⬝ᵥ a ≤ Fintype.card ι * ‖a‖ * ‖a‖ :=
  ⟨sq_vec a,(le_abs_self _).trans (dots ..)⟩

lemma irow (A : Matrix ι κ ℝ) (i : ι) : ‖A i‖ ≤ ‖A‖ := norm_le_pi_norm A i
lemma row (A : Matrix ι κ ℝ) (i : ι) : ‖A.row i‖ ≤ ‖A‖ := irow A i
lemma col (A : Matrix ι κ ℝ) (j : κ) : ‖A.col j‖ ≤ ‖A‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ =>
    Matrix.norm_entry_le_entrywise_sup_norm A

lemma mv (A : Matrix ι κ ℝ) (b : κ → ℝ) :
    ‖A *ᵥ b‖ ≤ Fintype.card κ * ‖A‖ * ‖b‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  apply (dots (A i) b).trans
  gcongr; exact irow A i

lemma mm (A : Matrix ι κ ℝ) (B : Matrix κ ρ ℝ) :
    ‖A * B‖ ≤ Fintype.card κ * ‖A‖ * ‖B‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  apply (dots (A i) (B.col j)).trans
  gcongr
  · exact irow A i
  · exact col B j

lemma dyad (a : ι → ℝ) (b : κ → ℝ) :
    ‖Matrix.vecMulVec a b‖ ≤ ‖a‖ * ‖b‖ := by
  rw [Matrix.norm_le_iff (by positivity)]
  intro i j
  change ‖a i * b j‖ ≤ _
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm ..) (norm_le_pi_norm ..) (norm_nonneg _) (norm_nonneg _)

lemma mat (f : ι → κ → ℝ) : ‖Matrix.of f‖ = ‖f‖ := rfl

lemma box {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : M) (b : Hess E) :
    ‖boxJet A b‖ ≤ 16 * ‖A‖ * ‖b‖ := by
  have h (i j) : ‖A i j • b i j‖ ≤ ‖A‖ * ‖b‖ := by
    rw [norm_smul]
    gcongr
    · exact Matrix.norm_entry_le_entrywise_sup_norm A
    · exact (norm_le_pi_norm ..).trans (norm_le_pi_norm ..)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => h i j)))).trans
  simp; exact le_of_eq (by ring)

lemma ax (A B : M) : |A ⋈ B| ≤ 16 * ‖A‖ * ‖B‖ := box A B

lemma px (A : M) : ‖A‖^2 ≤ A ⋈ A ∧ A ⋈ A ≤ 16 * ‖A‖ * ‖A‖ := by
  refine ⟨?_,(le_abs_self _).trans (ax ..)⟩
  have d (i : Fin 4) := sq_vec (A i)
  have p i := (sq_nonneg _).trans (d i)
  have e : 0 ≤ A ⋈ A := Finset.sum_nonneg (fun _ _ => p _)
  rw [← Real.le_sqrt (norm_nonneg _) e, Matrix.norm_def,
    pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  intro i
  rw [Real.le_sqrt (norm_nonneg _) e]
  exact (d i).trans (Finset.single_le_sum (f := fun i => A i ⬝ᵥ A i)
    (fun _ _ => p _) (Finset.mem_univ i))

lemma radius {n : ℕ} (x : V n) : ‖x‖ ≤ rad x ∧ rad x ≤ √n * ‖x‖ :=
  ⟨norm_le_rad _, rad_le _⟩

lemma xt {n : ℕ} (t : ℝ) (x : V n) :
    ‖t‖ ≤ ‖tx t x‖ ∧ ‖x‖ ≤ ‖tx t x‖ ∧ ‖tx t x‖ ≤ ‖t‖ + ‖x‖ := by
  rw [norm_tx]
  exact ⟨le_max_left ..,le_max_right ..,max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))⟩

meta section

open Lean Meta Ultra.Grow

def rule (x : Expr) : MetaM (Option Expr) := do
  let hb (x : Expr) := x.consumeMData.headBeta.consumeMData
  let x := hb x
  let x := if x.isAppOfArity ``Norm.norm 3 then hb x.appArg! else x
  let r := Grow.V.tryLemma
  match_expr x with
  | dotProduct _ _ _ _ _ a b =>
    if ← withImplicit (isDefEqGuarded a b) then r ``pdot #[a] else r ``dots #[a,b]
  | cross a b =>
    if ← withImplicit (isDefEqGuarded a b) then r ``px #[a] else r ``ax #[a,b]
  | HMul.hMul _ _ _ _ a b => r ``mm #[a,b]
  | Matrix.mulVec _ _ _ _ _ a b => r ``mv #[a,b]
  | Matrix.vecMulVec _ _ _ _ a b => r ``dyad #[a,b]
  | Matrix.transpose _ _ _ a => r ``Matrix.norm_transpose #[a]
  | DFunLike.coe _ _ _ _ e a =>
    if (hb e).isAppOf ``Matrix.of then r ``mat #[a] else return none
  | Matrix.row _ _ _ a i => r ``row #[a,i]
  | Matrix.col _ _ _ a i => r ``col #[a,i]
  | rad _ a => r ``radius #[a]
  | tx _ t a => r ``xt #[t,a]
  | sp _ a => r ``norm_sp_le #[a]
  | boxJet _ _ _ a b => r ``box #[a,b]
  | _ =>
    let .app f i := x | return none
    if (← inferType i).isAppOf ``Fin then r ``irow #[f,i] else return none

def hook (rev : Bool) : Hook := fun x => do
  if let some p ← rule x then return #[p]
  vecHookWith rev x

end

end MGrow

meta section
open Lean Elab Tactic

scoped elab &"mgrow" "[" hs:term,* "]" : tactic =>
  Grow.evalVec (MGrow.hook false) hs.getElems

scoped elab &"mgrow!" "[" hs:term,* "]" : tactic =>
  Grow.evalVec (MGrow.hook true) hs.getElems
end

/-! ## Costing two derivatives -/

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : Scale} {f : Hy (Vt → E)} {x : Hy Vt}

/-- The regularity and crude bounds for normalized geometric quantities. -/
structure Mint (s : Scale) (f : Hy (Vt → E)) (x : Hy Vt) : Prop where
  cd : Ev (ContDiffAt ℝ 3 f x)
  zoom : JetAt .base 2 1 (fun y => f (x + (H s^4)⁻¹ • y)) 0

namespace Mint

lemma press {r : ℝ} (h : r ≠ 0) (f : Vt → E) (x : Vt) :
    j2 (fun y => f (x + r • y)) 0 =
      ((f x, r • grad f x), r^2 • hess f x) := by
  let := invertibleOfNonzero h
  have d (f : Vt → E) i :
      pd i (fun y => f (x + r • y)) = fun y => r • pd i f (x + r • y) := by
    funext y
    rw [pd, fderiv_comp_smul r (f := fun z => f (x + z)), fderiv_comp_add_left]
    rfl
  refine Prod.ext (Prod.ext (by simp [j2,j1]) ?_) ?_
  · funext i
    change pd i _ 0 = r • pd i f x
    rw [d]
    simp only [smul_zero,add_zero]
  · funext i j
    change pd i (pd j _) 0 = r^2 • pd i (pd j f) x
    rw [d]
    let u := fun y => pd j f (x + r • y)
    change fderiv ℝ (r • u) 0 _ = _
    rw [fderiv_const_smul_of_invertible, pow_two, mul_smul]
    change r • pd i u 0 = _
    rw [show pd i u = _ from d (pd j f) i]
    simp only [smul_zero,add_zero]

lemma press_ev (s : Scale) (f : Hy (Vt → E)) (x : Hy Vt) :
    Ev (j2 (fun y => f (x + (H s^4)⁻¹ • y)) 0 =
      ((f x, (H s^4)⁻¹ • grad f x), ((H s^4)⁻¹)^2 • hess f x)) :=
  (hFacts s).2.mono fun e => press (by have := e.1; positivity) ..

lemma of_raw (c : Ev (ContDiffAt ℝ 3 f x)) (v : ‖f x‖ ≲ 1)
    (h : ‖j2 f x‖ ≲ H s^4) : Mint s f x := by
  refine ⟨c,jet_of_j2 (c.mono fun c => ?_) ?_⟩
  · exact (show ContDiffAt ℝ 2 f (x + (H s^4)⁻¹ • (0 : Vt)) from by
      simpa using c.of_le (show 2 ≤ _ from by decide)).comp 0
        (contDiffAt_const.add ((contDiffAt_const (c := (H s^4)⁻¹)).smul contDiffAt_id))
  · unfold j2 j1 at h
    vgrow [press_ev s f x,v,h,hLarge s]

lemma val (h : Mint s f x) : ‖f x‖ ≲ 1 := by
  simpa using Budget.bound_base.mp h.zoom.val

lemma raw (h : Mint s f x) : ‖j2 f x‖ ≲ H s^8 := by
  unfold j2 j1
  vgrow [press_ev s f x,j2_of_jet h.zoom,hLarge s]

lemma cd₂ (h : Mint s f x) : Ev (ContDiffAt ℝ 2 f x) :=
  h.cd.mono fun c => c.of_le (by decide)

lemma jet (h : Mint s f x) : JetAt .base 2 (H s^8) f x :=
  jet_of_j2 h.cd₂ h.raw

lemma grad_le (h : Mint s f x) : ‖grad f x‖ ≲ H s^8 :=
  grad_of_jet (jet1 1 h.jet)

lemma fd (h : Mint s f x) : ‖fderiv ℝ f x‖ ≲ H s^8 :=
  Budget.bound_base.mp (JetAt.fderiv (k := 1) h.jet).val

lemma diff (h : Mint s f x) : Ev (DifferentiableAt ℝ f x) :=
  h.cd.mono fun c => c.differentiableAt (by decide)

lemma congr {g : Hy (Vt → E)} (h : Mint s f x) (e : Ev (g =ᶠ[𝓝 x] f)) :
    Mint s g x :=
  ⟨(filter_all _ => (¡h.cd).congr_of_eventuallyEq ¡e),
    h.zoom.congr (e.mono fun e => e.comp_tendsto (show
      Tendsto (fun y => x + (H s^4)⁻¹ • y) (𝓝 0) (𝓝 x) from by
      simpa using (show ContinuousAt (fun y : Vt => x + (H s^4)⁻¹ • y) 0 from
        by fun_prop).tendsto))⟩

lemma const {a : Hy E} (b : ‖a‖ ≲ 1) : Mint s (fun _ => a) x :=
  ⟨.of_forall contDiffAt_const,JetAt.const (Budget.bound_base.mpr b)⟩

lemma C (a : E) : Mint s (fun _ => a) x := const (.const _)

lemma add {g : Hy (Vt → E)} (h : Mint s f x) (j : Mint s g x) :
    Mint s (fun y => f y + g y) x :=
  ⟨(filter_all _ => (¡h.cd).add ¡j.cd), h.zoom.add j.zoom⟩

lemma sub {g : Hy (Vt → E)} (h : Mint s f x) (j : Mint s g x) :
    Mint s (fun y => f y - g y) x :=
  ⟨(filter_all _ => (¡h.cd).sub ¡j.cd), h.zoom.sub j.zoom⟩

lemma smul {a : Hy (Vt → ℝ)} (h : Mint s a x) (j : Mint s f x) :
    Mint s (fun y => a y • f y) x :=
  ⟨(filter_all _ => (¡h.cd).smul ¡j.cd), jetS h.zoom j.zoom⟩

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma pair {g : Hy (Vt → F)} (h : Mint s f x) (j : Mint s g x) :
    Mint s (fun y => (f y, g y)) x :=
  ⟨(filter_all _ => (¡h.cd).prodMk ¡j.cd), h.zoom.prodMk j.zoom⟩

lemma post [FiniteDimensional ℝ E] (h : Mint s f x) (g : E → F)
    (c : ∀ y, ContDiffAt ℝ 3 g y) : Mint s (fun y => g (f y)) x :=
  ⟨h.cd.mono fun d => (c _).comp x d,
    jet_post h.zoom (contDiff_iff_contDiffAt.mpr fun y =>
      (c y).of_le (by decide))⟩

variable {a b : Hy (Vt → ℝ)}

lemma mul (h : Mint s a x) (j : Mint s b x) : Mint s (fun y => a y * b y) x := h.smul j

lemma inv (h : Mint s a x) (l : 1 ≲ a x) : Mint s (fun y => (a y)⁻¹) x := by
  have n : Ev (a x ≠ 0) := by ugrow [l]
  obtain ⟨r,p⟩ := has_limit h.val
  have q : r ≠ 0 := by rintro rfl; exact near_zero_iff.mp p l
  exact ⟨(filter_all _ => (contDiffAt_inv ℝ ¡n).comp x ¡h.cd),
    h.zoom.comp_left (.of_near (contDiffAt_inv ℝ q) (by simpa)) (.const _)⟩

variable {u v : Hy (Vt → Vt)} {w : Hy (Vt → Vs)}
  {A B : Hy (Vt → M)}

lemma dots (h : Mint s u x) (j : Mint s v x) :
    Mint s (fun y => u y ⬝ᵥ v y) x :=
  (h.pair j).post (fun p => p.1 ⬝ᵥ p.2) (fun _ => by smooth_at)

lemma dyad (h : Mint s u x) (j : Mint s v x) :
    Mint s (fun y => Matrix.vecMulVec (u y) (v y)) x :=
  (h.pair j).post (fun p => Matrix.vecMulVec p.1 p.2) (fun _ =>
    contDiffAt_matrix.mpr fun i j => by
      change ContDiffAt ℝ 3 (fun p : Vt × Vt => p.1 i * p.2 j) _
      smooth_at)

lemma coord (h : Mint s u x) (i : Fin 4) :
    Mint s (fun y => u y i) x :=
  h.post (fun p => p i) (fun _ => by smooth_at)

lemma space (h : Mint s u x) : Mint s (fun y => sp (u y)) x :=
  h.post sp (fun _ => by smooth_at)

lemma cons (h : Mint s a x) (j : Mint s w x) :
    Mint s (fun y => tx (a y) (w y)) x :=
  (h.pair j).post (fun p => tx p.1 p.2) (fun _ => by smooth_at)

lemma tr (h : Mint s A x) : Mint s (fun y => (A y)ᵀ) x :=
  h.post (·ᵀ) (fun _ => by smooth_at)

lemma mv (h : Mint s A x) (j : Mint s u x) :
    Mint s (fun y => (A y) *ᵥ u y) x :=
  (h.pair j).post (fun p => p.1 *ᵥ p.2) (fun _ => by smooth_at)

lemma mm (h : Mint s A x) (j : Mint s B x) :
    Mint s (fun y => (A y) * (B y)) x :=
  (h.pair j).post (fun p => p.1 * p.2) (fun _ => by smooth_at)

end Mint
end

/-! ## Uniform Lorentz facts -/

def clock (G : M) (u : Vt) : ℝ := (G *ᵥ u) 0
def fly (G : M) (u : Vt) : Vt := (clock G u)⁻¹ • (G *ᵥ u)

section

variable {G : M} {u m : Vt}

lemma clock_eq (G : M) (u : Vt) : clock G u = bil G dt u := (bil_single_left ..).symm

lemma dt_neg (g : GoodA G) : bil G dt dt < 0 :=
  ((bil_single ..).trans g.2).trans_lt (by norm_num)

lemma fly_step (h : clock G u ≠ 0) : fly G u 0 = 1 := inv_mul_cancel₀ h

lemma dot_dt (X : Vt) : dt ⬝ᵥ X = X 0 := by simp [dt]

lemma with_fly (g : GoodA G) (n : bil G u u ≤ 0) (c : clock G u ≠ 0)
    (t : bil G m m < 0) (l : clock G m ≤ 0) : 0 < m ⬝ᵥ fly G u := by
  let w := (-(clock G u)⁻¹) • u
  have j : bil G dt w = -1 := by
    rw [bil_smul_right, ← clock_eq, neg_mul, inv_mul_cancel₀ c]
  have r := j.trans_lt (show (-1 : ℝ) < 0 by norm_num)
  have b : w ≠ 0 := by intro e; rw [e] at r; simp [bil] at r
  have a : bil G w w ≤ 0 := bil_smul_nonpos n _
  have q := g.1.aligned (dt_neg g) t.le a (by rwa [← clock_eq]) r.le
  have p := lt_of_le_of_ne q (g.1.bil_ne t a b)
  rw [bil_smul_right, neg_mul] at p
  rw [fly,dotProduct_smul]
  exact neg_lt_zero.mp p

end

/-- Positivity with a margin. -/
def High (a : Hy ℝ) := Ev (0 < a) ∧ (1 ≲ a)

lemma near_check {a : Hy ℝ} {a₀ : ℝ} (l : Near (𝓝 a₀) a) : a₀ ≠ 0 ↔ 1 ≲ a := by
  constructor
  · intro h
    by_contra e
    exact h (l.unique (near_zero_iff.mpr e))
  · rintro b rfl
    exact near_zero_iff.mp l b

lemma near_high {a : Hy ℝ} {a₀ : ℝ} (l : Near (𝓝 a₀) a) (p : 0 < a₀) :
    High a := ⟨l.ev_pos p, (near_check l).mp p.ne'⟩

lemma High.congr {a b : Hy ℝ} (h : High a) (e : Ev (b = a)) : High b := by
  unfold High at *
  ugrow [h,e]

lemma High.sub {a b : Hy ℝ} (h : High a) (e : b - a ≺ 1) : High b := by
  unfold High at *
  ugrow [h,e]

lemma High.mix {a b t : Hy ℝ} (ha : High a) (hb : High b) (ht : Ev (t ∈ Icc 0 1)) :
    High (t * a + (1-t)*b) := by
  change Ev (0 ≤ t ∧ t ≤ 1) at ht
  unfold High at *
  ugrow [ha,hb,ht]

section
variable {A G : Hy M} {q n : Hy Vt}

def Elliptic (G : Hy M) (q : Hy Vt) : Prop :=
  ∀ v : Hy Vt, Ev (q ⬝ᵥ v = 0 ∧ v ⬝ᵥ (G *ᵥ q) = 0) →
    Ev (0 ≤ v ⬝ᵥ (G *ᵥ v)) ∧ (‖v‖^2 ≲ v ⬝ᵥ (G *ᵥ v))

variable {G₀ : M} {q₀ : Vt} (L : Near (𝓝 G₀) G) (Q : Near (𝓝 q₀) q)

lemma ndot {v w : Hy Vt} {v₀ w₀ : Vt} (hv : Near (𝓝 v₀) v) (hw : Near (𝓝 w₀) w) :
    Near (𝓝 (v₀ ⬝ᵥ w₀)) (v ⬝ᵥ w) := hv.tendsto.dotProduct hw.tendsto

lemma nmv (L : Near (𝓝 G₀) G) (Q : Near (𝓝 q₀) q) :
    Near (𝓝 (G₀ *ᵥ q₀)) (G *ᵥ q) := L.tendsto.matrix_mulVec Q.tendsto

include L Q

lemma elliptic_rat (good : GoodA G₀) (ne : q₀ ≠ 0) (null : bil G₀ q₀ q₀ ≤ 0) :
    Elliptic G q := by
  intro v hv
  by_cases z : Ev (v = (0 : Vt))
  · mgrow [z]
  have nz : Ev (v ≠ 0) := ev_not.mpr z
  let w : Hy Vt := ‖v‖⁻¹ • v
  have unit : ‖w‖ ≐ 1 := by unfold w; vgrow [nz]
  obtain ⟨w₀,W⟩ := has_limit unit.1
  have d := norm_ne_zero_iff.mp ((near_check W.norm).mpr unit.2)
  have ort : q₀ ⬝ᵥ w₀ = 0 := (ndot Q W).eq_of_const (hv.mono fun h => by
    rw [dotProduct_smul,h.1,smul_zero])
  have pair : bil G₀ q₀ w₀ = 0 := (good.1.bil_comm ..).trans <|
    (ndot W (nmv L Q)).eq_of_const (hv.mono fun h => by
      rw [smul_dotProduct,h.2,smul_zero])
  have pos : 0 < bil G₀ w₀ w₀ := by
    by_contra! h
    obtain ⟨r,e⟩ := good.1.collinear null ne h pair
    rw [e,dotProduct_smul,smul_eq_mul] at ort
    have a := (mul_eq_zero.mp ort).resolve_right (dotProduct_self_eq_zero.not.mpr ne)
    exact d (by rw [e,a,zero_smul])
  have high := near_high (ndot W (nmv L W)) pos
  have e : Ev (w ⬝ᵥ (G *ᵥ w) = ‖v‖⁻¹ * (‖v‖⁻¹ * (v ⬝ᵥ (G *ᵥ v)))) :=
    .of_forall (by intro; unfold w; rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]; rfl)
  ugrow [high.1,high.2,e]

lemma clock_near : Near (𝓝 (clock G₀ q₀)) (clock G q) := (nmv L Q).apply 0

lemma fly_near (c : clock G₀ q₀ ≠ 0) :
    Near (𝓝 (fly G₀ q₀)) (fly G q) :=
  ((clock_near L Q).inv c).smul (nmv L Q)

omit L Q

lemma margins {g : Hy M} (a : Sound A) (gn : ‖A - g‖ ≺ 1) (e : ‖A - G‖ ≺ 1)
    (b : Blend n A) (unit : ‖q‖ ≐ 1) (null : Ev (q ⬝ᵥ (G *ᵥ q) = 0)) :
    (1 ≲ clock G q) ∧ (‖fly G q - fly g q‖ ≺ 1) ∧ Elliptic G q ∧ High (n ⬝ᵥ fly G q) := by
  obtain ⟨F,h,N⟩ := a.limit
  have L := N.trans_dist (near_zero_iff.mpr (show dist A G ≺ 1 by vgrow [e]))
  have l := N.trans_dist (near_zero_iff.mpr (show dist A g ≺ 1 by vgrow [gn]))
  obtain ⟨v,Q⟩ := has_limit unit.1
  have nv : v ≠ 0 := norm_ne_zero_iff.mp ((near_check Q.norm).mpr unit.2)
  have u : bil F v v ≤ 0 := ((ndot Q (nmv L Q)).eq_of_const null).le
  have c : clock F v ≠ 0 := by rw [clock_eq]; exact h.1.bil_ne (dt_neg h) u nv
  have X := fly_near L Q c
  refine ⟨(near_check (clock_near L Q)).mp c,
    near_zero_iff.mp (by simpa using (X.sub (fly_near l Q c)).norm),
    elliptic_rat L Q h nv u,?_⟩
  have D := near_high (ndot (.const dt) X) (by rw [dot_dt,fly_step c]; norm_num)
  rcases b with d|⟨m,t,o,b,B⟩
  · exact D.congr (d.mono fun e => by change (n : Vt) = _ at e; rw [e])
  obtain ⟨w,W⟩ := has_limit b
  have T := ndot W (nmv N W)
  have f : bil F w w < 0 := lt_of_le_of_ne
    (T.le (.const _) (o.timelike.mono fun p => p.le))
    ((near_check T).mpr o.margin)
  have k := near_high (ndot W X) (with_fly h u c f
    ((clock_near N W).le (.const _) (o.sign.mono fun p => p.le)))
  exact (k.mix D B.left).congr (B.right.mono fun b => by
    change (n : Vt) = _ at b
    rw [b,add_dotProduct,smul_dotProduct,smul_dotProduct]; rfl)

end

/-! ## Normalizing the optics

Project onto the Euclidean complement to the rapid oscillation.
Also adjust the background slightly so the phase is *exactly* eikonal.
This allows exact cancellations even after commuting.
-/

def screen (p : Vt) : M := 1 - (p ⬝ᵥ p)⁻¹ • Matrix.vecMulVec p p

def avg (g : M) : M := (2:ℝ)⁻¹ • (g + gᵀ)
def stain (g : M) (p : Vt) := (p ⬝ᵥ (g *ᵥ p)) * (p ⬝ᵥ p)⁻¹
def tune (g : M) (p : Vt) : M := avg g - stain g p • 1

structure Screen (P : M) (q : Vt) : Prop where
  symm : Pᵀ = P
  kill : P *ᵥ q = 0
  form : P = screen q
  proj : P * P = P

section

variable (g : M) (p : Vt) {c : ℝ}

lemma avg_symm : (avg g)ᵀ = avg g := by
  simp [avg,add_comm]

lemma avg_fixed (h : gᵀ = g) : avg g = g := by
  rw [avg,h, ← two_smul ℝ, inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

lemma tune_symm : (tune g p)ᵀ = tune g p := by
  simp [tune,avg_symm]

lemma tune_null : p ⬝ᵥ (tune g p *ᵥ p) = 0 := by
  by_cases z : p = 0
  · simp [z]
  have b : stain g p * (p ⬝ᵥ p) = p ⬝ᵥ (g *ᵥ p) :=
    inv_mul_cancel_right₀ (dotProduct_self_eq_zero.not.mpr z) _
  tensor_linear unfolding [tune,avg] [b]

lemma screen_kill : screen p *ᵥ p = 0 := by
  by_cases z : p = 0
  · simp [z]
  tensor_linear unfolding [screen]
    [inv_mul_cancel₀ (dotProduct_self_eq_zero.not.mpr z)]

lemma screen_proj {P : M} {q : Vt}
    (e : P = screen q) (k : P *ᵥ q = 0) : P * P = P := by
  conv => lhs; rhs; rw [e,screen]
  tensor_linear [k]

lemma screen_screen : Screen (screen p) p :=
  ⟨by tensor_linear unfolding [screen], screen_kill _, rfl, screen_proj rfl (screen_kill _)⟩

lemma stain_scale (h : c ≠ 0) : stain g (c • p) = stain g p := by
  simp only [stain, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
    mul_inv_rev]
  field_simp

lemma tune_scale (h : c ≠ 0) : tune g (c • p) = tune g p := by
  simp [tune,stain_scale g p h]

lemma fly_scale (h : c ≠ 0) : fly g (c • p) = fly g p := by
  simp only [fly,clock, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_inv_rev,
    mul_smul, inv_smul_smul₀ h]

lemma screen_scale (h : c ≠ 0) : screen (c • p) = screen p := by
  ext i j
  simp only [screen, Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.smul_apply, dotProduct_smul, smul_dotProduct, smul_eq_mul, mul_inv_rev]
  congr 1
  field_simp

end

variable {ι : Type} [Fintype ι]

abbrev Fn (E : Type) := Vt → E
abbrev Rf := Fn ℝ
abbrev Vf := Fn Vt
abbrev Mf := Fn M

section
variable (d : Engine ι)

def p : Vf := grad d.g.φ
def G (y : Vt) : M := tune (d.g.g y) (d.p y)
def L (y : Vt) : M := screen (d.p y)
def X (y : Vt) : Vt := fly (d.G y) (d.p y)
def mass (y : Vt) := clock (d.G y) (d.p y)

/-- Locally rescaled phase fiber. -/
def c (x : Vt) := ‖d.p x‖⁻¹
def q (x y : Vt) := d.c x • d.p y
def m (x y : Vt) := clock (d.G y) (d.q x y)

end

structure Live (s : Scale) (z : Zone) (δ : ℝ) (d : Hy (Engine ι)) (x : Hy Vt) : Prop
    extends Site s z δ d x where
  active : Ev (d.g.r x < 5)

variable {s : Scale} {z : Zone} {δ : ℝ} {d : Hy (Engine ι)} {x : Hy Vt}

namespace Live
variable (h : Live s z δ d x)
include h

lemma beam : Beam s (d.A x) d.g x := h.geo.beam h.active

lemma p_cd : Ev (ContDiffAt ℝ 3 d.p x) :=
  h.beam.cdφ.mono fun _c => _c.grad (by decide)

lemma p_jet : JetAt .base 2 (H s) d.p x :=
  jet_of_j2 (h.p_cd.mono fun _c => _c.of_le (by decide)) h.beam.gradφ

lemma p_bound : ‖d.p x‖ ≲ H s := Budget.bound_base.mp h.p_jet.val

lemma p_low : 1 ≲ H s * ‖d.p x‖ := by
  have l : 1 ≲ H s * ‖sp (d.p x)‖ := h.beam.nonzero
  mgrow [l]

lemma c_bound : d.c x ≲ H s := by unfold c; ugrow [h.p_low]

lemma c_ne : Ev (d.c x ≠ 0) := by unfold c; ugrow [h.p_low]

lemma unit : ‖d.q x x‖ ≐ 1 := by unfold q c; vgrow [h.p_low]

lemma fiber : Mint s (d.q x) x :=
  Mint.of_raw (h.p_cd.mono fun _c => (contDiffAt_const (c := d.c x)).smul _c) h.unit.1
    (j2_of_jet ((h.p_jet.const_smul (Budget.bound_base.mpr h.c_bound)).mono
      (by ugrow [hLarge s])))

lemma inverse : Mint s (fun y => (d.q x y ⬝ᵥ d.q x y)⁻¹) x :=
  (h.fiber.dots h.fiber).inv (by mgrow [h.unit])

lemma L_eq : Ev (∀ y, d.L y = screen (d.q x y)) :=
  h.c_ne.mono fun n _ => (screen_scale _ n).symm

lemma G_eq : Ev (∀ y, d.G y = tune (d.g.g y) (d.q x y)) :=
  h.c_ne.mono fun n _ => (tune_scale _ _ n).symm

lemma X_eq : Ev (∀ y, d.X y = fly (d.G y) (d.q x y)) :=
  h.c_ne.mono fun n _ => (fly_scale _ _ n).symm

lemma screen_mint : Mint s d.L x :=
  ((Mint.C 1).sub (h.inverse.smul (h.fiber.dyad h.fiber))).congr
    (h.L_eq.mono fun e => .of_forall e)

lemma rough : ‖d.g.g x‖ ≲ 1 := by
  vgrow! [h.beam.close,h.lip.val,hFacts s]

lemma g_mint : Mint s d.g.g x :=
  Mint.of_raw (h.beam.cdg.mono fun c => c.of_le (by decide)) h.rough
    (h.beam.g.trans (by ugrow [hLarge s]))

lemma metric : Mint s d.G x :=
  (((Mint.C (2:ℝ)⁻¹).smul (h.g_mint.add h.g_mint.tr)).sub
    (((h.fiber.dots (h.g_mint.mv h.fiber)).mul h.inverse).smul (Mint.C 1))).congr
    (h.G_eq.mono fun e => .of_forall e)

lemma base_lip : JetAt .base 1 1 d.g.g x :=
  jet_of_j1 (h.g_mint.cd.mono fun c => c.of_le (by decide)) (by
    unfold j1; vgrow [h.rough,h.beam.lowg])

lemma error : JetAt .base 1 (H s^11 / s.K) (fun y => avg (d.g.g y) - d.G y) x := by
  have cd : Ev (ContDiffAt ℝ 1 d.g.eik x) := by
    filter_upwards [h.p_cd,h.g_mint.cd] with _ hp hg
    change ContDiffAt ℝ 1 (fun y => d.p y ⬝ᵥ (d.g.g y *ᵥ d.p y)) x
    smooth_at; decide
  have small := ((jet_of_j1 cd h.beam.eik).const_smul
    (show d.c x^2 ≲[Budget.base] (H s)^2 from by ugrow [h.c_bound])).mul
      (jet1 1 h.inverse.jet) (.const 1)
  refine ((small.smul (jetK (1:M)) (.const 1)).mono (by ugrow [])).congr
    (h.G_eq.mono fun e => .of_forall fun y => ?_)
  change avg _ - d.G y = ((d.c x^2 • (d.p y ⬝ᵥ (d.g.g y *ᵥ d.p y))) *
    (d.q x y ⬝ᵥ d.q x y)⁻¹) • 1
  rw [e,tune,stain,sub_sub_cancel]
  suffices a : d.q x y ⬝ᵥ (d.g.g y *ᵥ d.q x y) =
      d.c x^2 • (d.p y ⬝ᵥ (d.g.g y *ᵥ d.p y)) by rw [a]
  rw [q,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,pow_two,mul_smul]

lemma smooth : JetAt .base 1 1 d.G x :=
  ((jetS (jetK (2:ℝ)⁻¹) (h.base_lip.add (h.base_lip.map transposeL))).sub
    (h.error.mono (by ugrow [hFacts s]))).congr (.of_forall (by
      intro; exact .of_forall fun _ => (sub_sub_cancel _ _).symm))

lemma close : ‖d.A x - d.G x‖ ≲ H s^11 / s.K := by
  have e : Ev (d.A x - d.G x =
      -(d.g.g x - d.A x) + (avg (d.g.g x) - d.G x)) :=
    h.beam.good.mono fun g => by rw [avg_fixed _ g.1.isSymm]; abel
  vgrow [e,h.beam.close,h.error.val,hLarge s]

lemma null : Ev (∀ y, d.q x y ⬝ᵥ (d.G y *ᵥ d.q x y) = 0) :=
  h.G_eq.mono fun e y => by rw [e,tune_null]

lemma optical :
    (1 ≲ d.m x x) ∧ (‖d.X x - ray d.g x‖ ≺ 1) ∧
    Elliptic (d.G x) (d.q x x) ∧ High (d.n x ⬝ᵥ d.X x) := by
  have e : Ev (‖d.A x - d.g.g x‖ = ‖d.g.g x - d.A x‖) :=
    .of_forall (norm_sub_rev ..)
  obtain ⟨a,b⟩ := h.blend h.active
  obtain ⟨m,u,l,i⟩ := margins (g := d.g.g x) a
    (by ugrow [e,h.beam.close,hFacts s]) (by ugrow [h.close,hFacts s])
    b h.unit (h.null.mono fun k => k x)
  refine ⟨m,?_,l,i.congr (h.X_eq.mono fun e => by rw [e])⟩
  have e : Ev (d.X x - ray d.g x =
      fly (d.G x) (d.q x x) - fly (d.g.g x) (d.q x x)) :=
    h.c_ne.mono fun n => by rw [q,fly_scale _ _ n,fly_scale _ _ n]; rfl
  vgrow [u,e]

lemma m_low : 1 ≲ d.m x x := h.optical.1

lemma elliptic : Elliptic (d.G x) (d.q x x) := h.optical.2.2.1

lemma outward : High (d.n x ⬝ᵥ d.X x) := h.optical.2.2.2

lemma rises (ne : z ≠ .torus) : High (grad d.age x ⬝ᵥ d.X x) := by
  have i := ((h.rise ne).and h.active).mono fun b => b.1 b.2
  have e : Ev (grad d.age x ⬝ᵥ d.X x - grad d.age x ⬝ᵥ ray d.g x =
      grad d.age x ⬝ᵥ (d.X x - ray d.g x)) := .of_forall (dotProduct_sub ..).symm
  unfold High
  mgrow [e,i,h.optical.2.1,grad_of_jet (jet1 1 h.clock)]

lemma m_mint : Mint s (d.m x) x := (h.metric.mv h.fiber).coord 0

lemma im : Mint s (fun y => (d.m x y)⁻¹) x := h.m_mint.inv h.m_low

lemma ray_mint : Mint s d.X x := (h.im.smul (h.metric.mv h.fiber)).congr
  (h.X_eq.mono fun e => .of_forall e)

lemma in_mass : Mint s (fun y => (H s)⁻¹ * (d.mass y)⁻¹) x :=
  ((Mint.const (show ‖(H s)⁻¹ * d.c x‖ ≲ 1 by ugrow [h.c_bound])).mul h.im).congr
    (h.c_ne.mono fun n => .of_forall fun y => by
      change _ = ((H s)⁻¹ * d.c x) * (d.m x y)⁻¹
      rw [m,q,Engine.clock,Matrix.mulVec_smul, Pi.smul_apply,smul_eq_mul,
        mul_inv,mul_assoc,← mul_assoc (d.c x),mul_inv_cancel₀ n,one_mul]; rfl)

lemma mass_ne : Ev (d.mass x ≠ 0) := by
  have n : Ev (d.m x x ≠ 0) := by ugrow [h.m_low]
  refine n.mono fun n => ?_
  rw [m,q,Engine.clock,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul] at n
  exact right_ne_zero_of_mul n

lemma p_mass : Ev (d.G x *ᵥ d.p x = d.mass x • d.X x) :=
  h.mass_ne.mono fun n => (smul_inv_smul₀ n _).symm

end Live

/-- Exact null data. -/
structure Characteristic (G : M) (q : Vt) (m : ℝ) (X : Vt) (P : M) : Prop where
  raise : G *ᵥ q = m • X
  ne : m ≠ 0
  step : X 0 = 1
  tangent : q ⬝ᵥ X = 0
  symm : Gᵀ = G
  screen : Screen P q

lemma Live.germ (h : Live s z δ d x) :
    Ev (∀ᶠ y in 𝓝 x, Characteristic (d.G y) (d.q x y) (d.m x y) (d.X y) (d.L y)) := by
  have n : Ev (d.m x x ≠ 0) := by ugrow [h.m_low]
  filter_upwards [n,h.m_mint.diff,h.X_eq,h.L_eq,h.null] with _ n c X L k
  refine (c.continuousAt.eventually_ne n).mono fun y n => ?_
  rw [X,L]
  exact ⟨(smul_inv_smul₀ n _).symm,n,fly_step n,
    by rw [fly,dotProduct_smul,k,smul_zero],
    tune_symm ..,screen_screen _⟩

/-! ## Differentiating the optics -/

def adv (X : Vf) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fn E) (x : Vt) := fderiv ℝ f x (X x)

lemma derr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Fn E} {x : Vt} (e : f =ᶠ[𝓝 x] g) (v : Vt) :
    fderiv ℝ f x v = fderiv ℝ g x v := by rw [e.fderiv_eq]

def shear (X : Vf) (x : Vt) : M := -(jacmat X x)ᵀ

lemma shear_action (X : Vf) (x v : Vt) :
    fderiv ℝ X x v = -((shear X x)ᵀ *ᵥ v) := by
  rw [shear,Matrix.transpose_neg,Matrix.transpose_transpose,Matrix.neg_mulVec,
    neg_neg,jacmat_mulVec]

lemma shear_norm (X : Vf) (x : Vt) : ‖shear X x‖ = ‖grad X x‖ :=
  norm_neg ((jacmat X x)ᵀ)

def drag (G : Mf) (X : Vf) (x : Vt) :=
  adv X G x + (shear X x)ᵀ * G x + G x * shear X x

lemma selfadj {f : Rf} {x : Vt} (c : ContDiffAt ℝ 2 f x) (a : ℝ) (v w : Vt) :
    fderiv ℝ (a • grad f) x v ⬝ᵥ w = fderiv ℝ (a • grad f) x w ⬝ᵥ v := by
  have h := (show ContDiffAt ℝ 1 (grad f) x from c.grad le_rfl).differentiableAt (by decide)
  have e : (jacmat (grad f) x)ᵀ = jacmat (grad f) x := by
    ext i j
    change pd i (grad f) x j = pd j (grad f) x i
    rw [← pd_apply h, ← pd_apply h]
    exact pd_comm c _ _
  rw [fderiv_const_smul h a, smul_apply,smul_apply,
    ← jacmat_mulVec, ← jacmat_mulVec]
  tensor_linear [e]

structure Optic (G : Mf) (q : Vf) (m : Rf) (X : Vf) (P : Mf) (x : Vt) : Prop where
  germ : ∀ᶠ y in 𝓝 x, Characteristic (G y) (q y) (m y) (X y) (P y)
  dg : DifferentiableAt ℝ G x
  dq : DifferentiableAt ℝ q x
  dm : DifferentiableAt ℝ m x
  dx : DifferentiableAt ℝ X x
  dp : DifferentiableAt ℝ P x
  closed (v w : Vt) : fderiv ℝ q x v ⬝ᵥ w = fderiv ℝ q x w ⬝ᵥ v

lemma Live.optic (h : Live s z δ d x) : Ev (Optic d.G (d.q x) (d.m x) d.X d.L x) :=
  filter_all _ => ⟨¡h.germ, ¡h.metric.diff, ¡h.fiber.diff, ¡h.m_mint.diff,
    ¡h.ray_mint.diff, ¡h.screen_mint.diff, selfadj ((¡h.beam.cdφ).of_le (by decide)) (d.c x)⟩

namespace Optic
open scoped TangentTactic
variable {G : Mf} {q : Vf} {m : Rf} {X : Vf} {P : Mf} {x : Vt}
  (o : Optic G q m X P x)
include o

lemma char : Characteristic (G x) (q x) (m x) (X x) (P x) := o.germ.self_of_nhds

lemma tang (v : Vt) :
    fderiv ℝ q x v ⬝ᵥ X x + q x ⬝ᵥ fderiv ℝ X x v = 0 := by
  have e : (fun y => q y ⬝ᵥ X y) =ᶠ[𝓝 x] (fun _ => 0) := o.germ.mono fun _ c => c.tangent
  have l := derr e v
  tangent_deriv at l
  · exact l
  · exact o.dq
  · exact o.dx

lemma lift (v : Vt) :
    fderiv ℝ G x v *ᵥ q x + G x *ᵥ fderiv ℝ q x v =
      fderiv ℝ m x v • X x + m x • fderiv ℝ X x v := by
  have e : (fun y => G y *ᵥ q y) =ᶠ[𝓝 x] (fun y => m y • X y) :=
    o.germ.mono fun _ c => c.raise
  have l := derr e v
  tangent_deriv at l
  · exact l
  · exact o.dg
  · exact o.dq
  · exact o.dm
  · exact o.dx

lemma step (v : Vt) : fderiv ℝ X x v 0 = 0 := by
  have e : (fun y => X y 0) =ᶠ[𝓝 x] (fun _ => 1) := o.germ.mono fun _ c => c.step
  have l := derr e v
  tangent_deriv at l
  · exact l
  · exact o.dx

lemma push : adv X q x = shear X x *ᵥ q x := by
  have h (v : Vt) : adv X q x ⬝ᵥ v = (shear X x *ᵥ q x) ⬝ᵥ v := by
    have e := o.tang v
    rw [o.closed,shear_action X] at e
    tensor_linear unfolding [adv] [e]
  funext i
  simpa using h (Pi.single i 1)

lemma speed (v : Vt) :
    2 * m x * (adv X q x ⬝ᵥ v) = -(q x ⬝ᵥ (fderiv ℝ G x v *ᵥ q x)) := by
  rw [adv,o.closed]
  tensor_linear [o.lift v,o.tang v,o.char.symm,o.char.raise,o.char.tangent]

lemma lie : drag G X x *ᵥ q x = adv X m x • X x := by
  have e := o.lift (X x)
  rw [shear_action X,show fderiv ℝ q x (X x) = _ from o.push] at e
  tensor_linear unfolding [drag,adv] [e,o.char.raise]

lemma drag_symm : (drag G X x)ᵀ = drag G X x := by
  have e : (adv X G x)ᵀ = adv X G x :=
    fderiv_symm (o.germ.mono fun _ c => c.symm) (X x)
  tensor_linear unfolding [drag] [e,o.char.symm]

lemma adv_kill :
    adv X P x *ᵥ q x + P x *ᵥ adv X q x = 0 := by
  have e : (fun y => P y *ᵥ q y) =ᶠ[𝓝 x] (fun _ => 0) :=
    o.germ.mono fun _ c => c.screen.kill
  have l := derr e (X x)
  tangent_deriv at l
  · exact l
  · exact o.dp
  · exact o.dq

lemma follows : (adv X P x + P x * shear X x) *ᵥ q x = 0 := by
  rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← o.push]
  exact o.adv_kill

lemma adv_proj :
    adv X P x = adv X P x * P x + P x * adv X P x := by
  have e : P =ᶠ[𝓝 x] (fun y => P y * P y) := o.germ.mono fun _ c => c.screen.proj.symm
  have l := derr e (X x)
  tangent_deriv at l
  · exact l
  · exact o.dp

lemma adv_screen :
    adv X P x = (-(q x ⬝ᵥ q x)⁻¹) •
      (Matrix.vecMulVec (q x) (P x *ᵥ adv X q x) +
       Matrix.vecMulVec (P x *ᵥ adv X q x) (q x)) := by
  have e : (adv X P x)ᵀ = adv X P x :=
    fderiv_symm (o.germ.mono fun _ c => c.screen.symm) (X x)
  have a : adv X P x = adv X P x * (1 - P x) + (1 - P x) * adv X P x := by
    tensor_linear [o.adv_proj => [1]]
  rw [a, show 1 - P x = _ from
    (congrArg ((1:M) - ·) o.char.screen.form).trans (sub_sub_cancel _ _)]
  tensor_linear [o.adv_kill,e]

lemma bend (v : Vt) :
    let r := fderiv ℝ G x v *ᵥ q x + G x *ᵥ (P x *ᵥ fderiv ℝ q x v)
    r - (r 0) • X x = m x • fderiv ℝ X x v := by
  dsimp
  rw [o.char.screen.form]
  tensor_linear unfolding [screen] [o.lift v,o.char.raise,o.char.step,o.step v]

end Optic

def divergence (X : Vf) (x : Vt) : ℝ := 1 ⋈ Matrix.of (grad X x)

lemma div_shear (X : Vf) (x : Vt) : divergence X x = -(1 ⋈ shear X x) := by
  change 1 ⋈ (Matrix.of (grad X x)) = -(1 ⋈ -Matrix.of (grad X x))
  tensor_linear unfolding [cross]

lemma div_sum (X : Vf) (x : Vt) : divergence X x = ∑ i, pd i X x i := by
  change _ = ∑ i, grad X x i i
  tensor_linear unfolding [divergence,cross]

lemma div_gate {X : Vf} {x : Vt} (h : DifferentiableAt ℝ X x) :
    Gate.currentDiv X x = divergence X x :=
  (Finset.sum_congr rfl (fun i _ => pd_apply h i)).trans (div_sum X x).symm

lemma Optic.div {G : Mf} {q : Vf} {m : Rf} {X : Vf} {P : Mf} {x : Vt}
    (o : Optic G q m X P x) :
    divergence X x = -(1 ⋈ (P x * shear X x))
      - (q x ⬝ᵥ q x)⁻¹ * (q x ⬝ᵥ adv X q x) := by
  rw [div_shear,o.char.screen.form,o.push]
  tensor_linear unfolding [cross,screen]

lemma Screen.dot {q : Vt} {P : M} (s : Screen P q) (v : Vt) : q ⬝ᵥ (P *ᵥ v) = 0 := by
  tensor_linear [s.kill,s.symm]

lemma Screen.square {q : Vt} {P : M} (s : Screen P q) (v : Vt) :
    v ⬝ᵥ (P *ᵥ v) = (P *ᵥ v) ⬝ᵥ (P *ᵥ v) := by
  tensor_linear [s.proj,s.symm]

namespace Live

variable (h : Live s z δ d x)
include h

lemma dG : ‖fderiv ℝ d.G x‖ ≲ 1 := Budget.bound_base.mp (JetAt.fderiv (k := 0) h.smooth).val

lemma adv_speed : ‖adv d.X (d.q x) x‖ ≲ 1 := by
  have e := h.optic.mono fun o => o.speed (adv d.X (d.q x) x)
  mgrow [e,h.dG,h.unit,h.m_low]

lemma adv_proj : ‖adv d.X d.L x‖ ≲ 1 := by
  have e := h.optic.mono fun o => o.adv_screen
  mgrow [e,h.adv_speed,h.screen_mint.val,h.unit]

local notation "B" => fderiv ℝ (d.q x) x
local notation "p₀" => d.q x x
local notation "P" => d.L x

variable {v w : Hy Vt}

lemma sp_angle (a : Ev (p₀ ⬝ᵥ v = 0)) (t : Ev (v 0 = 0)) :
    Ev (sp v ⬝ᵥ d.g.k x = 0) := by
  filter_upwards [a,t,h.c_ne] with _ a t n
  rw [q,smul_dotProduct,smul_eq_mul,dot_split,t,mul_zero,zero_add] at a
  rw [dotProduct_comm]
  exact (mul_eq_zero.mp a).resolve_left n

lemma angle₀ (a : Ev (p₀ ⬝ᵥ v = 0)) (b : Ev (p₀ ⬝ᵥ w = 0))
    (t : Ev (v 0 = 0)) (u : Ev (w 0 = 0)) :
    B v ⬝ᵥ w ≲ ‖v‖ * ‖w‖ := by
  have i := h.beam.angular _ _ (h.sp_angle a t) (h.sp_angle b u)
  have e : Ev (B v ⬝ᵥ w =
      d.c x * (sp w ⬝ᵥ fderiv ℝ d.g.k x (tx 0 (sp v)))) := by
    filter_upwards [h.p_cd,t,u] with _ c t u
    have j := c.differentiableAt (by decide)
    change fderiv ℝ (d.c x • d.p) x v ⬝ᵥ w =
      d.c x * (sp w ⬝ᵥ fderiv ℝ ((spCLM 3) ∘ d.p) x (tx 0 (sp v)))
    rw [fderiv_const_smul j, smul_apply, smul_dotProduct, dot_split, u, mul_zero, zero_add,
      ← t, tx_sp, fderiv_comp x (spCLM 3).differentiableAt j,
      ContinuousLinearMap.fderiv, dotProduct_comm]
    rfl
  have l : d.c x * ‖d.g.k x‖ ≲ 1 := by
    change ‖d.p x‖⁻¹ * ‖sp (d.p x)‖ ≲ 1
    mgrow []
  mgrow [i,e,l]

lemma angle_step (a : Ev (p₀ ⬝ᵥ v = 0))
    (i : ∀ z : Hy Vt, Ev (p₀ ⬝ᵥ z = 0) → Ev (z 0 = 0) → B z ⬝ᵥ w ≲ ‖z‖ * ‖w‖) :
    B v ⬝ᵥ w ≲ ‖v‖ * ‖w‖ := by
  let z : Hy Vt := v - v 0 • d.X x
  have l : Ev (p₀ ⬝ᵥ z = 0 ∧ z 0 = 0) := by
    filter_upwards [a,h.optic] with _ a o
    simp [z,dotProduct_sub,dotProduct_smul,o.char.tangent,o.char.step,a]
  have j := i z l.left l.right
  have e : Ev (B z ⬝ᵥ w = B v ⬝ᵥ w - v 0 * (adv d.X (d.q x) x ⬝ᵥ w)) :=
    .of_forall (by intro; unfold z; rw [map_sub,map_smul,sub_dotProduct,smul_dotProduct]; rfl)
  have k : ‖z‖ ≲ ‖v‖ := by unfold z; vgrow [h.ray_mint.val]
  mgrow [e,j,k,h.adv_speed]

lemma angle (a : Ev (p₀ ⬝ᵥ v = 0)) (b : Ev (p₀ ⬝ᵥ w = 0)) :
    B v ⬝ᵥ w ≲ ‖v‖ * ‖w‖ := by
  refine h.angle_step a fun z c t => ?_
  have e := h.optic.mono fun o => o.closed z w
  have j := h.angle_step b fun _ r u => h.angle₀ r c u t
  ugrow [e,j]

lemma transverse (a : Ev (p₀ ⬝ᵥ v = 0)) : ‖fderiv ℝ d.X x v‖ ≲ ‖v‖ := by
  have j : ‖P *ᵥ B v‖ ≲ ‖v‖ := by
    have i := h.angle a (h.optic.mono fun o => o.char.screen.dot (B v))
    have e := h.optic.mono fun o => o.char.screen.square (B v)
    mgrow [e,i]
  let r : Hy Vt := fderiv ℝ d.G x v *ᵥ p₀ + d.G x *ᵥ (P *ᵥ B v)
  have k : ‖r‖ ≲ ‖v‖ := by unfold r; mgrow [j,h.dG,h.unit,h.metric.val]
  have e : Ev (r - (r 0) • d.X x = d.m x x • fderiv ℝ d.X x v) :=
    h.optic.mono fun o => o.bend v
  mgrow [e,k,h.m_low,h.ray_mint.val]

lemma flex : ‖P * shear d.X x‖ ≲ 1 := by
  refine pi_bound (w := P * shear d.X x) fun i => ?_
  let v : Hy Vt := P *ᵥ Pi.single i 1
  have t : ‖fderiv ℝ d.X x v‖ ≲ ‖v‖ :=
    h.transverse (h.optic.mono fun o => o.char.screen.dot _)
  have l : ‖v‖ ≲ 1 := by unfold v; mgrow [h.screen_mint.val]
  have e : Ev ((P * shear d.X x) i = -(fderiv ℝ d.X x v)) := by
    filter_upwards [h.optic] with _ o
    unfold v
    rw [shear_action, neg_neg, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]
    change _ = ((shear d.X x)ᵀ * P)ᵀ i
    rw [Matrix.transpose_mul,Matrix.transpose_transpose,o.char.screen.symm]
  vgrow [e,t,l]

lemma div : divergence d.X x ≲ 1 := by
  have e := h.optic.mono fun o => o.div
  mgrow [e,h.flex,h.unit,h.adv_speed]

end Live

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Stab.Laser.Phase.Engine
