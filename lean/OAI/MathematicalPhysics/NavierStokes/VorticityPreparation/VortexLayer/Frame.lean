module

public import OAI.MathematicalPhysics.NavierStokes.VorticityPreparation.VortexLayer.ChartDefs


open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

open Set
open scoped FastVector

namespace VorticityPreparation.VortexLayer

/--
The state takes values in `GS`. Components in the unwinding regime (`ascgraph:state`):
* m: pulled back impulse, horizontal part multiplied by R³
* w: pulled back curl, vertical component multiplied by R³
* s: R^.05 Δ
* j: R^.05 (∂₁Δ,∂₂Δ,R⁻³ ∂₃Δ)

Here Δ = R³(Z−z) and derivatives refer to flat coordinates. These fields
are evaluated on the graph (in independent variables x,y,Z).
-/
abbrev GS := V 10

namespace GS

def pack (m w : R3) (s : ℝ) (j : R3) : GS :=
  !₂[m 0, m 1, m 2, w 0, w 1, w 2, s, j 0, j 1, j 2]

def packL : R3 × R3 × ℝ × R3 →L[ℝ] GS :=
  LinearMap.toContinuousLinearMap {
    toFun := fun (m, w, s, j) => pack m w s j
    map_add' := by intros; ext i; fin_cases i <;> rfl
    map_smul' := by intros; ext i; fin_cases i <;> rfl
  }

@[simp]
lemma packL_apply (a : R3 × R3 × ℝ × R3) :
    packL a = pack a.1 a.2.1 a.2.2.1 a.2.2.2 := rfl

def pick (a b c : Fin 10) : GS →L[ℝ] R3 :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => !₂[x a, x b, x c]
    map_add' := by intros; ext i; fin_cases i <;> rfl
    map_smul' := by intros; ext i; fin_cases i <;> rfl
  }

def m : GS →L[ℝ] R3 := pick 0 1 2
def w : GS →L[ℝ] R3 := pick 3 4 5
def s : GS →L[ℝ] ℝ := EuclideanSpace.proj 6
def j : GS →L[ℝ] R3 := pick 7 8 9

@[simp] lemma m_pack (a b c d) : m (pack a b c d) = a := by
  ext i; fin_cases i <;> rfl

@[simp] lemma w_pack (a b c d) : w (pack a b c d) = b := by
  ext i; fin_cases i <;> rfl

@[simp] lemma s_pack (a b c d) : s (pack a b c d) = c := rfl

@[simp] lemma j_pack (a b c d) : j (pack a b c d) = d := by
  ext i; fin_cases i <;> rfl

lemma pack_eta (x : GS) : pack (m x) (w x) (s x) (j x) = x := by
  ext i; fin_cases i <;> rfl

lemma block_ext {u v : GS} (hm : m u = m v) (hw : w u = w v)
    (hs : s u = s v) (hj : j u = j v) : u = v := by
  rw [← pack_eta u, hm, hw, hs, hj, pack_eta]

lemma add_pack (a b c d a' b' c' d') :
    pack a b c d + pack a' b' c' d' = pack (a + a') (b + b') (c + c') (d + d') :=
  (packL.map_add (a, b, c, d) (a', b', c', d')).symm

lemma smul_pack (r : ℝ) (a b c d) :
    r • pack a b c d = pack (r • a) (r • b) (r • c) (r • d) :=
  (packL.map_smul r (a, b, c, d)).symm

private lemma pack_norm_sq (a b c d) :
    ‖pack a b c d‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ, add_assoc, Finset.univ_eq_empty,
    Finset.sum_empty, add_zero]
  rfl

/-- The packing cost, from product (max) norm to Euclidean norm. -/
lemma norm_packL_le : ‖packL‖ ≤ 2 := by
  refine packL.opNorm_le_bound zero_le_two fun x =>
    le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (norm_nonneg _))
  rw [packL_apply, pack_norm_sq, mul_pow, sq (2 : ℝ), mul_assoc,
    two_mul (2 * _), two_mul, ← add_assoc]
  obtain ⟨a, b, c, d⟩ :
      ‖x.1‖ ≤ ‖x‖ ∧ ‖x.2.1‖ ≤ ‖x‖ ∧ ‖x.2.2.1‖ ≤ ‖x‖ ∧ ‖x.2.2.2‖ ≤ ‖x‖ := by
    simp only [← max_le_iff]; exact le_rfl
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  all_goals exact pow_le_pow_left₀ (norm_nonneg _) (by assumption) _

lemma norm_slots (u : GS) :
    ‖m u‖ ≤ ‖u‖ ∧ ‖w u‖ ≤ ‖u‖ ∧ ‖s u‖ ≤ ‖u‖ ∧ ‖j u‖ ≤ ‖u‖ := by
  have e := pack_norm_sq (m u) (w u) (s u) (j u)
  rw [pack_eta] at e
  have peel {a b : ℝ} (ha : 0 ≤ a) (h : a + b ^ 2 ≤ ‖u‖ ^ 2) :
      a ≤ ‖u‖ ^ 2 ∧ b ≤ ‖u‖ :=
    ⟨(le_add_of_nonneg_right (sq_nonneg b)).trans h,
     le_of_sq_le_sq ((le_add_of_nonneg_left ha).trans h) (norm_nonneg _)⟩
  obtain ⟨h, hj⟩ := peel (by positivity) e.ge
  obtain ⟨h, hs⟩ := peel (by positivity) h
  obtain ⟨h, hw⟩ := peel (sq_nonneg _) h
  exact ⟨le_of_sq_le_sq h (norm_nonneg _), hw, hs, hj⟩

private lemma slot_bounds : ‖m‖ ≤ 1 ∧ ‖w‖ ≤ 1 ∧ ‖s‖ ≤ 1 ∧ ‖j‖ ≤ 1 := by
  simp only [ContinuousLinearMap.opNorm_le_iff zero_le_one, one_mul, ← forall_and]
  exact norm_slots

lemma norm_m_le : ‖m‖ ≤ 1 := slot_bounds.1
lemma norm_w_le : ‖w‖ ≤ 1 := slot_bounds.2.1
lemma norm_s_le : ‖s‖ ≤ 1 := slot_bounds.2.2.1
lemma norm_j_le : ‖j‖ ≤ 1 := slot_bounds.2.2.2

/-- Scaling power when not `fast`. The damping term on the left of the equation
is −(log R)' times this multiplier. -/
def power : Fin 10 → ℝ := ![3, 3, 0, 0, 0, 3, 3.05, 3.05, 3.05, 0.05]

end GS

/-! ### The frame -/

structure Frame extends Chart where
  /-- Viscosity scale. -/
  V : ℝ
  /-- As in §42, fixed frame and no longitude correction? -/
  fast : Bool
  /-- Vertical frame unit, when fast. -/
  q0 : ℝ
  /-- Impulse unit, when fast. -/
  m0 : ℝ
  /-- −(log R)', used only when not fast. -/
  γ : ℝ → ℝ

namespace Frame

variable (f : Frame)

/-- Frame vertical unit in flat labels. -/
def k (t : ℝ) : ℝ := if f.fast then f.q0 else (f.R t ^ 3)⁻¹

/-- Frame impulse unit. -/
def m (t : ℝ) : ℝ := if f.fast then f.m0 else (f.R t ^ 3)⁻¹

/-- Weight on longitude entries. -/
def c (t : ℝ) : ℝ := if f.fast then 1 else f.R t ^ (0.05 : ℝ)

/-- Physical velocity scale allowed for perturbations (must still be undershot). -/
def b (t : ℝ) : ℝ := if f.fast then f.V⁻¹ else (f.R t)⁻¹

/-- Vertical diffusion length in labels for a unit of time. -/
def d (t : ℝ) : ℝ := (f.V * f.R t ^ 2)⁻¹

/-- Largest inverse physical frame unit (up to geometry factors). -/
def unit (t : ℝ) : ℝ := max (f.R t) ((f.R t ^ 2 * f.k t)⁻¹)

/-- Matrix of frame columns in physical space. -/
def col (t : ℝ) (x : R3) : Mat 3 3 := (fderiv ℝ (f.F t) x).comp (vertScale (f.k t))

/-- True flat label, as a function of the graph point and state value. -/
def flat (t : ℝ) (x : R3) (u : GS) : R3 :=
  if f.fast then x else x - (f.k t / f.c t * GS.s u) • ez

/-- Frame components of physical impulse at a chart point (given by its flat label). -/
def pullM (t : ℝ) (x : R3) (m : R3) : R3 :=
  (f.m t)⁻¹ • transp (f.col t x) m

/-- Likewise for vorticity. -/
def pullW (t : ℝ) (x : R3) (ω : R3) : R3 :=
  (f.k t / f.m t) • (f.col t x).inverse ω

/-- State pulled to flat labels. `δ` is longitude displacement in flat units,
`j` its gradient in physical space (both zero when fast). -/
def state (t : ℝ) (x : R3) (m ω : R3) (δ : ℝ) (j : R3) : GS :=
  GS.pack (f.pullM t x m) (f.pullW t x ω) (f.c t / f.k t * δ)
    ((f.c t / f.k t) • transp (f.col t x) j)

/-- Reading the state in flat labels from physical fields. -/
def readState (t : ℝ) (m w : R3 → R3) (δ : R3 → ℝ) (x : R3) : GS :=
  let y := f.F t x
  f.state t x (m y) (w y) (δ y) (grad δ y)

/-- Scaled physical velocity perturbation and its frame derivative at a flat label. -/
def beta (t : ℝ) (x : R3) (v : R3 → R3) : R3 × Mat 3 3 :=
  let y := f.F t x
  (f.b t)⁻¹ • (v y, (fderiv ℝ v y).comp (f.col t x))

/-- Forward differential of graph longitude change (in frame units). -/
def J (t : ℝ) (u : GS) : Mat 3 3 :=
  if f.fast then 1 else 1 + (f.c t)⁻¹ • outer ez (GS.j u)

/-- Componentwise damping on left side of equation. -/
def damping (t : ℝ) (i : Fin 10) : ℝ :=
  if f.fast then 0 else f.γ t * GS.power i

end Frame

/-- A patch for propagation of horizontal bands. Its longitude width is measured in
units `B`, not to be confused with derivative units `k` or diffusive units `d`. -/
structure Window extends Frame where
  w : R3
  B : ℝ

/-! ### Scale separation -/

namespace Frame

/-- Length used for vertical derivatives. In an inviscid estimate we may choose
`V` suitably (unrelated to viscosity). -/
def vert (f : Frame) (vis : Bool) (t : ℝ) : ℝ := if vis then f.d t else f.V⁻¹

end Frame

/--
Universal frame scale inequalities used for graph estimates. The unit frame
has physical lengths `R⁻¹`, `R²k`, at most one before losses.
Diffusion in these units is small (`unit` $\ll V$).
The contribution of the velocity kernel in frame units is of order
`m * unit / b`.

`M` is an auxiliary margin. In applications it separates basic losses
(frequencies, time, geometry) from small factors like the gain from the
kernel. It may be as small as a tiny fixed power of `T` through
the deepest winding; during unwinding one can use a tiny power of the
shallowest `R` in a given estimate.
-/
structure FrameScales (f : Frame) (t M : ℝ) : Prop where
  M_one : 1 ≤ M
  V_one : 1 ≤ f.V
  R_large : M ^ 100 ≤ f.R t
  k_pos : 0 < f.k t
  m_pos : 0 < f.m t
  k_small : f.R t ^ 2 * f.k t ≤ 1
  c_large : f.fast = false → M ^ 100 ≤ f.c t
  viscosity : f.c t ^ 4 * M ^ 100 * f.unit t ≤ f.V
  kernel : f.c t ^ 4 * M ^ 200 * f.m t * f.unit t ≤ f.b t

/-- Assumptions particular to the inviscid case. -/
def EulerScales (f : Frame) (vis : Bool) (t M : ℝ) : Prop :=
  vis = false → f.fast = false ∧ M ^ 100 * f.R t ^ 3 ≤ f.V

/-- Geometric and frame assumptions on one window, over time interval `I`. -/
structure WinBounds (p : Window) (I : Set ℝ) (G M : ℝ) : Prop
    extends ChartBound p.toChart I G where
  scales : ∀ t ∈ I, FrameScales p.toFrame t M
  B_large : ∀ t ∈ I, (p.R t ^ 3)⁻¹ ≤ p.B
  sub : box p.w p.B 8 ⊆ p.dom
  ratio : ∀ t ∈ I, ∀ s ∈ I, |t - s| ≤ G⁻¹ → p.R t ≤ G * p.R s
  R_anti : p.fast = false → AntitoneOn p.R I
  gamma_nn : p.fast = false → ∀ t ∈ I, 0 ≤ p.γ t
  R_deriv : p.fast = false → ∀ t ∈ I,
    HasDerivWithinAt p.R (-p.γ t * p.R t) (I ∩ Ici t) t
  duration : ∀ t ∈ I, ∀ s ∈ I, t - s ≤ G

namespace FrameScales

variable {f : Frame} {t M : ℝ} (h : FrameScales f t M)

include h

lemma V_pos : 0 < f.V := zero_lt_one.trans_le h.V_one

lemma M_pos : 0 < M := zero_lt_one.trans_le h.M_one

lemma R_one : 1 ≤ f.R t := (one_le_pow₀ h.M_one).trans h.R_large

lemma R_pos : 0 < f.R t := zero_lt_one.trans_le h.R_one

lemma c_one : 1 ≤ f.c t := by
  unfold Frame.c
  split
  · exact le_rfl
  · exact Real.one_le_rpow h.R_one (by norm_num)

lemma c_pos : 0 < f.c t := zero_lt_one.trans_le h.c_one

lemma b_pos : 0 < f.b t := by
  unfold Frame.b
  split
  · exact inv_pos.mpr h.V_pos
  · exact inv_pos.mpr h.R_pos

lemma d_pos : 0 < f.d t :=
  inv_pos.mpr (mul_pos h.V_pos (pow_pos h.R_pos _))

lemma vert_pos (vis : Bool) : 0 < f.vert vis t := by
  unfold Frame.vert
  split
  · exact h.d_pos
  · exact inv_pos.mpr h.V_pos

lemma unit_one : 1 ≤ f.unit t := h.R_one.trans (le_max_left _ _)

lemma unit_pos : 0 < f.unit t := zero_lt_one.trans_le h.unit_one

lemma unit_le : f.unit t ≤ f.V :=
  (le_mul_of_one_le_left h.unit_pos.le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.c_one) (one_le_pow₀ h.M_one))).trans
    h.viscosity

lemma R_le : f.R t ≤ f.V := (le_max_left _ _).trans h.unit_le

lemma M_le : M ≤ f.V := calc
  M ≤ M ^ 100 := le_self_pow₀ h.M_one (by decide)
  _ ≤ f.R t := h.R_large
  _ ≤ f.V := h.R_le

variable {vis : Bool}

lemma vert_cube (euler : EulerScales f vis t M) :
    M ^ 100 * f.vert vis t ≤ (f.R t ^ 3)⁻¹ := by
  cases vis
  · change _ * f.V⁻¹ ≤ _
    rw [← div_eq_mul_inv, ← one_div (f.R t ^ 3),
      div_le_div_iff₀ h.V_pos (pow_pos h.R_pos _), one_mul]
    exact (euler rfl).2
  · change _ * (f.V * f.R t ^ 2)⁻¹ ≤ _
    have hr : f.R t ≤ f.unit t := le_max_left _ _
    rw [← div_eq_mul_inv, ← one_div (f.R t ^ 3),
      div_le_div_iff₀ (mul_pos h.V_pos (pow_pos h.R_pos _)) (pow_pos h.R_pos _), one_mul,
      pow_succ' _ 2, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    refine (mul_le_mul ?_ hr h.R_pos.le ?_).trans h.viscosity
    · exact le_mul_of_one_le_left (pow_nonneg h.M_pos.le _) (one_le_pow₀ h.c_one)
    · exact mul_nonneg (pow_nonneg h.c_pos.le _) (pow_nonneg h.M_pos.le _)

lemma vert_le (euler : EulerScales f vis t M) :
    f.vert vis t ≤ (f.R t ^ 3)⁻¹ :=
  (le_mul_of_one_le_left (h.vert_pos _).le (one_le_pow₀ h.M_one)).trans (h.vert_cube euler)

end FrameScales

/-! ### Pairs (to track secants of perturbed data) -/

namespace Graph

open scoped Analysis.NormEstimates.FastNormed

/-- Gauge domain for two pairings. -/
abbrev Twice := Bool × Bool × R3

/-- A bound for two runs and another bound for the magnified difference. -/
def Both {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (s : ℝ)
    (f : Bool → F) (A A' : ℝ) : Prop :=
  (∀ i, ‖f i‖ ≤ A) ∧ ‖s • (f true - f false)‖ ≤ A'

namespace Both

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s A B A' B' : ℝ} {f g : Bool → E}

lemma mono (h : Both s f A A') (h₁ : A ≤ B) (h₂ : A' ≤ B') : Both s f B B' :=
  ⟨fun i => (h.1 i).trans h₁, h.2.trans h₂⟩

lemma const {u : E} (hu : ‖u‖ ≤ A) : Both s (fun _ => u) A A :=
  ⟨fun _ => hu, by simpa using (norm_nonneg u).trans hu⟩

lemma congr (h : Both s f A A') (he : ∀ i, f i = g i) : Both s g A A' :=
  funext he ▸ h

lemma add (h : Both s f A A') (h' : Both s g B B') :
    Both s (fun i => f i + g i) (A + B) (A' + B') :=
  ⟨fun i => (norm_add_le ..).trans (add_le_add (h.1 i) (h'.1 i)), by
    rw [add_sub_add_comm, smul_add]
    exact (norm_add_le ..).trans (add_le_add h.2 h'.2)⟩

lemma neg (h : Both s f A A') : Both s (fun i => -f i) A A' :=
  ⟨fun i => by rw [norm_neg]; exact h.1 i, by rw [← neg_sub', smul_neg, norm_neg]; exact h.2⟩

lemma sub (hf : Both s f A A') (hg : Both s g B B') :
    Both s (fun i => f i - g i) (A + B) (A' + B') := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

lemma clm_sub (r : ℝ) (L M : E →L[ℝ] F) (x y : E) :
    r • (L x - M y) = L (r • (x - y)) + (r • (L - M)) y := by
  rw [map_smul, map_sub, smul_apply, sub_apply, ← smul_add, sub_add_sub_cancel]

lemma clm_apply {L : Bool → E →L[ℝ] F} (hL : Both s L A A') (hf : Both s f B B') :
    Both s (fun i => L i (f i)) (A * B) (A * B' + A' * B) := by
  refine ⟨fun i => (L i).le_of_opNorm_le_of_le (hL.1 i) (hf.1 i), ?_⟩
  rw [clm_sub]
  exact (norm_add_le ..).trans (add_le_add ((L true).le_of_opNorm_le_of_le (hL.1 true) hf.2)
    (ContinuousLinearMap.le_of_opNorm_le_of_le _ hL.2 (hf.1 false)))

end Both

end Graph
end VorticityPreparation.VortexLayer

end

end OAI.MathematicalPhysics.NavierStokes
