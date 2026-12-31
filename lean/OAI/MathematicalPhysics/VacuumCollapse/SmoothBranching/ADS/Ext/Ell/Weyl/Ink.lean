module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl.Season

/-!
# Ernst equations

We work throughout on the meridian plane of Weyl coordinates (p,z).
The positive half-plane is enough to use the vacuum conservation and
constraint equations. Through the axis we make use of parity and
smoothness in the *signed* coordinates.

* From the conserved current we get a twist potential χ, and
  equations

      F Δ₃ F = (∇F)² − (∇χ)²,    F Δ₃ χ = 2 ∇F · ∇χ

  where Δ₃ is the axial Laplacian.
* We also get the reconstruction laws

      ∇A = p/F² (χ_z, −χ_p),

      ∇k = p/(4 F²) (F_p² − F_z² + χ_p² − χ_z²,
                     2 F_p F_z + 2 χ_p χ_z).

* We show that χ has the same conormal decay as F−1.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open scoped Extensions.Matrix

open Ultra
open scoped ContDiff
open scoped Matrix.Norms.Elementwise FastInstances FastInstances.Elementwise
sb_fix_matrix

open Filter Topology
open scoped FastInstances.Normed

open Mer Cal Drum Pap
open scoped Matrix

def Pin.axle : Pin P := ⟨ContinuousLinearMap.proj 0, Pi.single 0 1, by rfl⟩

lemma Pin.through {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace Y] [T2Space Y]
    (p : Pin E) {x : E} {f g : E → Y}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (h : ∀ᶠ z in 𝓝 x, p.q z ≠ 0 → f z = g z) :
    f x = g x := by
  by_cases hz : p.q x = 0
  · have ht : Tendsto (fun t : ℝ => x + t • p.d) (𝓝[>] 0) (𝓝 x) := by
      simpa using tendsto_const_nhds (x := x) |>.add
        ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Set.Ioi 0))).smul
          (tendsto_const_nhds (x := p.d)))
    refine tendsto_nhds_unique ((hf.tendsto.comp ht).congr' ?_) (hg.tendsto.comp ht)
    filter_upwards [ht.eventually h, self_mem_nhdsWithin] with t h (hp : 0 < t)
    exact h (by simp [hz, p.qd, hp.ne'])
  · exact h.self_of_nhds hz

namespace Ink

open Orbit

def F (v : Dye) (x : P) : ℝ := (v x).1
def B (v : Dye) (x : P) : ℝ := (v x).2.1
def k (v : Dye) (x : P) : ℝ := (v x).2.2

def A (v : Dye) (x : P) := x 0 * B v x

/-- (1/p)∇A as a regular field. -/
def trail (b : P → ℝ) (x : P) : P :=
  gradient b x + Pin.axle.div b x • Pi.single 0 1

def T (v : Dye) (x : P) := (F v x)^2 • trail (B v) x

def brush (v : Dye) (x : P) := J (T v x)

def χ (v : Dye) := arch (brush v)

/-- The cylindrical form of the metric. -/
def book (v : Dye) := column (cloak ∘ v)

def scale (v : Dye) (x : P) := (F v x)⁻¹ * Real.exp (2*k v x)

structure Paper (v : Dye) (x : P) : Prop where
  pos : 0 < F v x
  zero : x 0 = 0 → B v x = 0
  nice_F : nice (F v) x
  nice_B : nice (B v) x
  nice_k : nice (k v) x
  nice_T : niceV (T v) x
  air : Air (cloak ∘ v) x

variable {v : Dye} {x : P}

namespace Paper

variable (h : Paper v x)
include h

lemma ne : F v x ≠ 0 := h.pos.ne'

lemma nice_A : nice (A v) x :=
  (nice_proj 0).mul h.nice_B

lemma nice_brush : niceV (brush v) x :=
  niceV_real.mpr ((SmoothNear.of_contDiff J.contDiff).comp (niceV_real.mp h.nice_T))

lemma d_A (i) : D i (A v) x = x 0 * T v x i / (F v x)^2 := by
  unfold A
  rw [D_mul (nice_proj 0) h.nice_B, D_proj, T, Pi.smul_apply, smul_eq_mul,
    mul_left_comm, mul_div_cancel_left₀ _ (pow_ne_zero _ h.ne), trail,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, ← mul_assoc]
  have e : x 0 * Pin.axle.div (B v) x = B v x := Pin.axle.cancel h.zero
  rw [e, add_comm, Pi.single_apply, mul_comm (B v x)]
  rfl

lemma scale_pos : 0 < scale v x := mul_pos (inv_pos.mpr h.pos) (Real.exp_pos _)

omit h in
private lemma nice_exp {f : P → ℝ} (hf : nice f x) : nice (fun z => Real.exp (f z)) x :=
  (SmoothNear.of_contDiff Real.contDiff_exp).comp hf

omit h in
private lemma D_exp {f : P → ℝ} (hf : nice f x) (i) :
    D i (fun z => Real.exp (f z)) x = Real.exp (f x) * D i f x := by
  rw [D_real, fderiv_exp hf.smoothNear.differentiableAt]
  rfl

lemma nice_scale : nice (scale v) x :=
  (h.nice_F.inv h.ne).mul (nice_exp ((nice_const _).mul h.nice_k))

lemma d_scale (i) :
    D i (scale v) x / (2 * scale v x) = D i (k v) x - D i (F v) x / (2*F v x) := by
  have hx := (nice_const (2:ℝ)).mul h.nice_k
  unfold scale
  rw [D_mul (h.nice_F.inv h.ne) (nice_exp hx), D_exp hx, D_const_mul _ h.nice_k,
    D_inv h.nice_F h.ne]
  have hn := h.ne
  field_simp
  ring

end Paper

/-! ### Current calculation -/

lemma base_book (v y) :
    base (book v y) = scale v (project y) • (1 : Block) := by
  rw [book, column, Function.comp_apply, cloak, stone, notch, double_pull, pull_one, base_double]
  rfl

lemma base_tt (v y) : base (book v y) 0 0 = scale v (project y) := by
  rw [base_book, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

lemma gram_book (v y) :
    gram (book v y) =
      let x := project y
      !![-F v x, F v x*A v x;
         F v x*A v x, (x 0)^2/F v x - F v x*(A v x)^2] := by
  rw [book, column, notch, double_gram, Function.comp_apply, cloak, gram_stone]
  change EE.pull (angular ((project y) 0)) (fiber (F v _) (B v _)) = _
  ext i j
  rw [angular, pull_diag]
  fin_cases i <;> fin_cases j <;> simp [fiber, A] <;> ring

lemma gram_tt (v y) : gram (book v y) 0 0 = -F v (project y) := by rw [gram_book]; rfl
lemma gram_ft (v y) :
    gram (book v y) 1 0 = F v (project y) * A v (project y) := by rw [gram_book]; rfl
lemma gram_tf (v y) :
    gram (book v y) 0 1 = F v (project y) * A v (project y) := by rw [gram_book]; rfl
lemma gram_ff (v y) :
    gram (book v y) 1 1 =
      (project y 0)^2/F v (project y) - F v (project y)*(A v (project y))^2 := by
  rw [gram_book]; rfl

lemma coords {y} (hp : 0 < y 2) (hn : F v (project y) ≠ 0) : WeylCoords (book v y) y := by
  refine ⟨?_, by rw [base_tt,base_book]⟩
  unfold F at hn
  rw [book, Smoke.area_column, area, Function.comp_apply, cloak, gram_stone, fiber_det hn]
  change |_| * √|-1| = _
  simp [abs_of_pos hp]

/-- Algebra of the Gram current. Here
u = ∂F/F, r = ∂p/p, b = T/p and e=p²/F².
The derivative ∂A is e·b. -/
structure Cell (M : Block) (a e u r b : ℝ) : Prop where
  tt : M 0 0 = u + a*b
  tf : M 0 1 = a*(2*r-2*u-a*b) - e*b
  ft : M 1 0 = b
  ff : M 1 1 = 2*r-u-a*b

lemma make_cell (M : Block) (a : ℝ) {e u r b : ℝ} (he : e ≠ 0)
    (trace : r = M.trace / 2)
    (tt : -u = -M 0 0 + a * M 1 0)
    (ft : a*u + e*b = a * M 0 0 + (e-a^2) * M 1 0)
    (tf : a*u + e*b = -M 0 1 + a * M 1 1) :
    Cell M a e u r b := by
  have h : M 1 0 = b := by
    apply mul_left_cancel₀ he
    linear_combination -ft - a * tt
  rw [Matrix.trace_fin_two] at trace
  rw [h] at tt
  have hf : M 1 1 = 2*r-u-a*b := by linarith
  refine ⟨by linarith, ?_,h,hf⟩
  rw [hf] at tf
  linear_combination tf

lemma Cell.trace {M N : Block} {a e u r b u' r' b' : ℝ}
    (h : Cell M a e u r b) (h' : Cell N a e u' r' b') :
    (M*N).trace - 2*r*r' = 2*((u-r)*(u'-r') - e*b*b') := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    h.tt, h.tf, h.ft, h.ff, h'.tt, h'.tf, h'.ft, h'.ff]
  ring

structure East (v : Dye) (y : Z) : Prop where
  sheet : Paper v (project y)
  positive : 0 < project y 0
  weyl : InWeyl (book v) y
  reduced : Reduced (book v) y

lemma Paper.east [EE.Theory] {y} (h : Paper v (project y)) (hp : 0 < project y 0) :
    East v y := by
  have hr : Reduced (book v) y :=
    column_reduced hp.ne' (firm h.pos _ _) (h.air hp.ne' _ rfl) (.of_forall fun _ => split _)
  refine ⟨h,hp,⟨hr.toPlaced,?_⟩,hr⟩
  filter_upwards [(nice_proj 2).eventually_pos (show 0 < y 2 from hp),
    (h.nice_F.comp (nice_project _)).eventually_ne h.ne] with z hp hn
  exact coords hp hn

def spike (x : P) (i : Fin 2) := (if i = 0 then 1 else 0) / x 0

def ratio (v : Dye) (x : P) (i : Fin 2) := D i (F v) x / F v x

def debt (v : Dye) (x : P) := (x 0)^2 / (F v x)^2

namespace East

variable {y : Z} (h : East v y)
include h

lemma rate_spike (i) : rate (book v) y i = spike (project y) i := by
  rw [rate, Pi.smul_apply, h.weyl.coords.1, h.weyl.area_diff, smul_eq_mul,
    spike, div_eq_inv_mul]
  rfl

lemma col (i) :
    diff (gram ∘ book v) y i = gram (book v y) * current (book v) y i := by
  rw [current, ← mul_assoc,
    Matrix.mul_nonsing_inv _ h.weyl.toPlaced.gram_ne.isUnit, one_mul]

lemma cell (i) : Cell (current (book v) y i) (A v (project y)) (debt v (project y))
    (ratio v (project y) i) (spike (project y) i) (T v (project y) i / project y 0) := by
  let M := current (book v) y i
  let x := project y
  have hn : F v x ≠ 0 := h.sheet.ne
  have hp : x 0 ≠ 0 := h.positive.ne'
  have val a b := congrFun (congrFun (h.col i) a) b
  simp only [diff, Matrix.of_apply, Function.comp_apply, Matrix.mul_apply, Fin.sum_univ_two] at val
  have du : -D i (F v) x = -F v x * M 0 0 + F v x * A v x * M 1 0 := by
    have e := val 0 0
    simp only [gram_tt,gram_tf] at e
    rw [D_neg (h.sheet.nice_F.comp (nice_project y)), D_project_bas h.sheet.nice_F] at e
    exact e
  have da : D (bas i) (fun z => F v (project z) * A v (project z)) y =
      F v x * (A v x * ratio v x i + debt v x * (T v x i / x 0)) := by
    rw [D_project_bas (h.sheet.nice_F.mul h.sheet.nice_A), D_mul h.sheet.nice_F h.sheet.nice_A,
      h.sheet.d_A, show project y = x from rfl]
    unfold ratio debt
    field_simp
  change Cell M (A v x) (debt v x) (ratio v x i) (spike x i) (T v x i / x 0)
  apply make_cell _ _ (e := debt v x) (div_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hn))
    ((h.rate_spike i).symm.trans (h.weyl.toPlaced.rate_eq i))
  · rw [ratio, ← neg_div, div_eq_iff hn, du]; ring
  · have e := val 1 0
    simp only [gram_ft, gram_ff] at e
    apply mul_left_cancel₀ hn
    rw [← da, e, show project y = x from rfl, debt]
    field_simp
  · have e := val 0 1
    simp only [gram_tt, gram_tf] at e
    apply mul_left_cancel₀ hn
    rw [← da, e, show project y = x from rfl]
    ring

lemma stress (i j) :
    shapeStress (book v) y i j =
      let x := project y
      2*((ratio v x i - spike x i) * (ratio v x j - spike x j) -
        T v x i * T v x j / (F v x)^2) := by
  dsimp only
  rw [h.weyl.toPlaced.stress_eq, h.rate_spike, h.rate_spike, (h.cell i).trace (h.cell j), debt]
  congr 2
  have hp := h.positive.ne'
  field_simp

lemma conformal (i) :
    D (bas i) (fun y => base (book v y) 0 0) y / (2 * base (book v y) 0 0) =
      D i (k v) (project y) - D i (F v) (project y)/(2*F v (project y)) := by
  simp only [base_tt]
  rw [D_project_bas h.sheet.nice_scale, h.sheet.d_scale]

end East

lemma vec_ext {u v : P} (a : u 0 = v 0) (b : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact a
  · exact b

def ink (u : P) : P := ![(u 0)^2 - (u 1)^2, 2*u 0*u 1]

def strokes (v : Dye) (x : P) : P :=
  (x 0 / (4*(F v x)^2)) • (ink (gradient (F v) x) + ink (brush v x))

lemma East.strokes_eq {y} (h : East v y) :
    gradient (k v) (project y) = strokes v (project y) := by
  have d i : gradient (k v) (project y) i =
      D (bas i) (fun y => base (book v y) 0 0) y / (2 * base (book v y) 0 0) +
        D i (F v) (project y)/(2*F v (project y)) := by
    rw [h.conformal, sub_add_cancel]; rfl
  have e : y 2 = project y 0 := rfl
  have hp := h.positive.ne'
  have hn := h.sheet.ne
  have dg (i) : gradient (F v) (project y) i = D i (F v) (project y) := rfl
  apply vec_ext
  · rw [d, show bas 0 = 2 from rfl, h.weyl.conformal₂ h.reduced]
    simp [e, h.stress, spike, ratio, strokes, ink, brush, J_eq, dg]
    field_simp
    ring
  · rw [d, show bas 1 = 3 from rfl, h.weyl.conformal₃ h.reduced]
    simp [e, h.stress, spike, ratio, strokes, ink, brush, J_eq, dg]
    field_simp
    ring

/-! ### Conservation -/

def second (v : Dye) (x : P) : P := A v x • T v x +
    (x 0 / F v x) • gradient (F v) x

def sink (u : P → P) (x : P) :=
  D 0 (fun z => u z 0) x + D 1 (fun z => u z 1) x

lemma Paper.nice_second (h : Paper v x) : niceV (second v) x :=
  fun i => (h.nice_A.mul (h.nice_T i)).add
    (((nice_proj 0).div h.nice_F h.ne).mul (h.nice_F.diff i))

namespace East

variable {y : Z} (h : East v y)
include h

lemma ft (i) : flow (book v) y i 1 0 = T v (project y) i := by
  rw [h.weyl.flow_eq, h.weyl.coords.1, Matrix.smul_apply, (h.cell i).ft, smul_eq_mul]
  exact mul_div_cancel₀ _ h.positive.ne'

lemma tt (i) : flow (book v) y i 0 0 = second v (project y) i := by
  rw [h.weyl.flow_eq, h.weyl.coords.1, Matrix.smul_apply, (h.cell i).tt, smul_eq_mul,
    mul_add, mul_left_comm _ (A _ _), show y 2 = project y 0 from rfl,
    mul_div_cancel₀ _ h.positive.ne', ratio, mul_div_left_comm, second,
    Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, add_comm]
  congr 1; exact mul_comm _ _

lemma sink_zero (a b) {u : P → P} (hn : niceV u (project y))
    (he : ∀ᶠ z in hood y, ∀ i, flow (book v) z i a b = u (project z) i) :
    sink u (project y) = 0 := by
  have c := congrFun (congrFun h.reduced.conservation a) b
  simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.zero_apply] at c
  have d (i) : D i (fun z => u z i) (project y) =
      diff (fun z => flow (book v) z i) y i a b := by
    rw [← D_project_bas (hn i)]
    exact D_congr ((hn i).comp (nice_project y)) (he.mono fun _ hz => (hz i).symm) (bas i)
  rwa [sink, d, d]

end East

lemma sink_add {u w : P → P} (hu : niceV u x) (hw : niceV w x) :
    sink (fun z => u z + w z) x = sink u x + sink w x := by
  simp only [sink, Pi.add_apply, D_add (hu _) (hw _)]
  abel

lemma sink_smul {f : P → ℝ} {u : P → P} (hf : nice f x) (hu : niceV u x) :
    sink (fun z => f z • u z) x = f x * sink u x + gradient f x ⬝ᵥ u x := by
  have e i : gradient f x i = D i f x := rfl
  simp only [sink, Pi.smul_apply, smul_eq_mul, D_mul hf (hu _),
    dotProduct, Fin.sum_univ_two, e]
  ring

lemma nice_grad {f : P → ℝ} (hf : nice f x) : niceV (gradient f) x := fun i => hf.diff i

lemma nice_scaleV {f : P → ℝ} {u : P → P} (hf : nice f x) (hu : niceV u x) :
    niceV (fun z => f z • u z) x := fun i => hf.mul (hu i)

def axial (f : P → ℝ) (x : P) := D 0 (D 0 f) x + D 1 (D 1 f) x + D 0 f x / x 0

lemma metric_sink {f g : P → ℝ} (hf : nice f x) (hn : f x ≠ 0) (hg : nice g x)
    (hp : x 0 ≠ 0) :
    sink (fun z => (z 0 / f z) • gradient g z) x =
      x 0 / f x * axial g x -
        x 0 / (f x)^2 * (gradient f x ⬝ᵥ gradient g x) := by
  have e {q : P → ℝ} (i) : gradient q x i = D i q x := rfl
  rw [sink_smul ((nice_proj 0).div hf hn) (nice_grad hg), axial]
  change x 0 / f x * (D 0 (D 0 g) x + D 1 (D 1 g) x) + _ = _
  simp [dotProduct, Fin.sum_univ_two, e, D_div (nice_proj 0) hf hn, D_proj]
  field_simp
  ring

lemma Paper.dA (h : Paper v x) :
    gradient (A v) x = (x 0 / (F v x)^2) • T v x := by
  ext i; rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  exact h.d_A i

structure Flourish (v : Dye) (x : P) : Prop where
  dry : sink (T v) x = 0
  line : gradient (k v) x = strokes v x

def Frost (v : Dye) (x : P) : Prop :=
  F v x * axial (F v) x =
    gradient (F v) x ⬝ᵥ gradient (F v) x - T v x ⬝ᵥ T v x

lemma Paper.frost (h : Paper v x) (hp : x 0 ≠ 0)
    (ht : sink (T v) x = 0) (hs : sink (second v) x = 0) : Frost v x := by
  unfold second at hs
  rw [sink_add (nice_scaleV h.nice_A h.nice_T)
      (nice_scaleV ((nice_proj 0).div h.nice_F h.ne) (nice_grad h.nice_F)),
    sink_smul h.nice_A h.nice_T, ht, mul_zero, zero_add, h.dA, smul_dotProduct, smul_eq_mul,
    metric_sink h.nice_F h.ne h.nice_F hp] at hs
  have hn := h.ne
  field_simp at hs
  unfold Frost
  apply mul_left_cancel₀ hp
  linear_combination hs

lemma east_law [EE.Theory] (h : ∀ᶠ z in 𝓝 x, Paper v z) (hp : 0 < x 0) :
    Flourish v x ∧ Frost v x := by
  obtain ⟨y,rfl⟩ : ∃ y : Z, project y = x := ⟨_, dock_project x⟩
  have he : ∀ᶠ z in 𝓝 y, East v z :=
    (tendsto_hood (nice_project y)).eventually
      (show ∀ᶠ z in 𝓝 (project y), Paper v z ∧ 0 < z 0 from
        h.and ((nice_proj 0).eventually_pos hp)) |>.mono fun _ hz => hz.1.east hz.2
  have hc := he.self_of_nhds
  have ht := hc.sink_zero 1 0 hc.sheet.nice_T (he.mono fun _ he => he.ft)
  have hs := hc.sink_zero 0 0 hc.sheet.nice_second (he.mono fun _ he => he.tt)
  exact ⟨⟨ht, hc.strokes_eq⟩, hc.sheet.frost hp.ne' ht hs⟩

/-! ### Through the axis

Kinematics (dA) relates to T applied on both sides,
so we get its parity off-axis and then by continuity everywhere.
The central symmetry is then particularly convenient to use
for the conservation and constraint laws.
-/

structure Leaf (f : Flip ℝ) (v : Dye) (x : P) : Prop where
  here : ∀ᶠ z in 𝓝 x, Paper v z
  there : ∀ᶠ z in 𝓝 (f.run x), Paper v z
  parity : ∀ᶠ z in 𝓝 x, v (f.run z) = sign f (v z)

lemma Paper.cont_T (h : Paper v x) : ContinuousAt (T v) x :=
  (niceV_real.mp h.nice_T).continuousAt

lemma grad_even {q : P → ℝ} {f : Flip ℝ} (hn : nice q (f.run x))
    (he : ∀ᶠ z in 𝓝 x, q (f.run z) = q z) :
    gradient q (f.run x) = f.run (gradient q x) := by
  rw [f.gradient_run (c := 1) hn.smoothNear.differentiableAt, one_smul]
  rw [one_smul]; exact he

namespace Leaf

variable {f : Flip ℝ} (h : Leaf f v x)
include h

lemma eventually : ∀ᶠ z in 𝓝 x, Leaf f v z := by
  filter_upwards [eventually_eventually_nhds.mpr h.here, eventually_eventually_nhds.mpr h.parity,
    (f.cd.continuous.continuousAt (x := x)).eventually (eventually_eventually_nhds.mpr h.there)]
    with z h₁ h₂ h₃
  exact ⟨h₁,h₃,h₂⟩

lemma hereAt : Paper v x := h.here.self_of_nhds
lemma thereAt : Paper v (f.run x) := h.there.self_of_nhds

lemma F_eq : F v (f.run x) = F v x := by rw [F, h.parity.self_of_nhds]; rfl
lemma k_eq : k v (f.run x) = k v x := by rw [k, h.parity.self_of_nhds]; rfl

lemma A_eq : A v (f.run x) = A v x := by
  have e : B v (f.run x) = f.p * B v x :=
    congrArg Prod.fst (congrArg Prod.snd h.parity.self_of_nhds)
  rw [A, e, Flip.run_p, mul_mul_mul_comm, f.p2, one_mul, A]

lemma raw (hp : x 0 ≠ 0) : T v (f.run x) = f.p • f.run (T v x) := by
  have e := grad_even h.thereAt.nice_A (h.eventually.mono fun _ hz => hz.A_eq)
  rw [h.thereAt.dA, h.hereAt.dA, h.F_eq, Flip.run_p, Flip.run_smul, mul_div_assoc,
    mul_comm f.p, ← smul_smul] at e
  have he := smul_right_injective _ (div_ne_zero hp (pow_ne_zero _ h.hereAt.ne)) e
  rw [← he, smul_smul, f.p2, one_smul]

lemma T_run : T v (f.run x) = f.p • f.run (T v x) :=
  Pin.axle.through (h.thereAt.cont_T.comp f.cd.continuous.continuousAt)
    ((continuousAt_const (y := f.p)).smul (f.cd.continuous.continuousAt.comp h.hereAt.cont_T))
    (h.eventually.mono fun _ hz => hz.raw)

lemma brush_run : brush v (f.run x) = f.z • f.run (brush v x) := by
  rw [brush, brush, h.T_run]
  ext i; fin_cases i <;> simp [J_eq]
  · ring
  · rw [← mul_assoc, f.p2, ← mul_assoc, f.z2]

end Leaf

lemma ink_neg (u) : ink (-u) = ink u := by simp [ink]

lemma cd_ink : ContDiff ℝ ω ink := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have h (i) : ContDiffAt ℝ ω (fun u : P => u i) x := contDiffAt_pi.mp contDiffAt_id i
  exact cd_pair (((h _).pow _).sub ((h _).pow _)) ((contDiffAt_const.mul (h _)).mul (h _))

lemma cont_grad {q : P → ℝ} (h : nice q x) : ContinuousAt (gradient q) x :=
  (niceV_real.mp (nice_grad h)).continuousAt

lemma Paper.cont_strokes (h : Paper v x) : ContinuousAt (strokes v) x :=
  ((continuous_apply 0).continuousAt.div
    (continuousAt_const.mul (h.nice_F.smoothNear.continuousAt.pow _))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ h.ne))).smul
    ((cd_ink.continuous.continuousAt.comp (cont_grad h.nice_F)).add
      (cd_ink.continuous.continuousAt.comp (niceV_real.mp h.nice_brush).continuousAt))

namespace Leaf

open Drum.Flip (opposite antipode)
variable (h : Leaf opposite v x)
include h

lemma T_even : T v (opposite.run x) = T v x := by
  rw [h.T_run, antipode]
  exact (neg_one_smul ℝ _).trans (neg_neg _)

lemma sink_odd : sink (T v) (opposite.run x) = -sink (T v) x := by
  have e (i) : D i (fun z => T v z i) (opposite.run x) = -D i (fun z => T v z i) x := by
    have he := grad_even (h.thereAt.nice_T i)
      (h.eventually.mono fun _ hz => congrFun hz.T_even i)
    exact congrFun (he.trans (antipode _)) i
  rw [sink, e,e, ← neg_add, sink]

lemma strokes_odd : strokes v (opposite.run x) = -strokes v x := by
  have e : brush v (opposite.run x) = brush v x := by rw [brush, h.T_even, brush]
  rw [strokes, grad_even h.thereAt.nice_F (h.eventually.mono fun _ hz => hz.F_eq),
    h.F_eq, e, antipode, antipode, ink_neg, Pi.neg_apply, neg_div, neg_smul, strokes]

variable [EE.Theory]

lemma flourish_off (hp : x 0 ≠ 0) : Flourish v x := by
  rcases hp.lt_or_gt with hp|hp
  · have w := (east_law h.there (by rw [antipode]; exact neg_pos.mpr hp)).1
    have he := grad_even h.thereAt.nice_k (h.eventually.mono fun _ hz => hz.k_eq)
    rw [w.line, h.strokes_odd, antipode] at he
    exact ⟨neg_eq_zero.mp (h.sink_odd.symm.trans w.dry), neg_injective he.symm⟩
  · exact (east_law h.here hp).1

lemma flourish : Flourish v x where
  dry := zero_through (((h.hereAt.nice_T 0).diff 0).add ((h.hereAt.nice_T 1).diff 1))
    0 (h.eventually.mono fun _ hz hp => (hz.flourish_off hp).dry)
  line := Pin.axle.through (cont_grad h.hereAt.nice_k) h.hereAt.cont_strokes
    (h.eventually.mono fun _ hz hp => (hz.flourish_off hp).line)

end Leaf

lemma poised [EE.Theory] (h : ∀ f, Leaf f v x) : Poised (brush v) x := by
  have hc := h Flip.opposite
  have hs := niceV_real.mp hc.hereAt.nice_brush
  refine ⟨hs, ?_, fun f => (h f).brush_run⟩
  apply closed_of
  rw [D_real, D_real, hs.fderiv_pi, hs.fderiv_pi]
  change D 0 (fun z => T v z 0) x = D 1 (fun z => -T v z 1) x
  rw [D_neg (hc.hereAt.nice_T 1)]
  exact eq_neg_of_add_eq_zero_left hc.flourish.dry

/-! ### Twist potential and equations -/

lemma sink_congr {u w : P → P} (h : u =ᶠ[𝓝 x] w) : sink u x = sink w x := by
  have e i : (fun z => u z i) =ᶠ[𝓝 x] fun z => w z i := h.mono fun _ hz => congrFun hz i
  simp only [sink, D_real, (e _).fderiv_eq]

lemma sink_rotate_grad {f : P → ℝ} (hf : nice f x) :
    sink (fun z => J (gradient f z)) x = 0 := by
  change D 0 (fun z => -D 1 f z) x + D 1 (D 0 f) x = 0
  rw [D_neg (hf.diff 1), D_comm hf, neg_add_cancel]

lemma gradient_sq {f : P → ℝ} (hf : nice f x) :
    gradient (fun z => f z ^ 2) x = (2*f x) • gradient f x := by
  ext i
  change D i (fun z => f z ^ 2) x = 2*f x*D i f x
  rw [D_pow hf]; norm_num

lemma dot_J (u : P) : J u ⬝ᵥ J u = u ⬝ᵥ u := by
  simp [J_eq, dotProduct, Fin.sum_univ_two, add_comm]

structure Equations (f g : P → ℝ) (x : P) : Prop where
  real : f x * axial f x =
    gradient f x ⬝ᵥ gradient f x - gradient g x ⬝ᵥ gradient g x
  imag : f x * axial g x = 2 * (gradient f x ⬝ᵥ gradient g x)

structure Script (v : Dye) (x : P) : Prop extends Paper v x where
  nice_χ : nice (χ v) x
  dχ : gradient (χ v) x = brush v x
  dA : gradient (A v) x = -(x 0 / (F v x)^2) • J (gradient (χ v) x)
  dk : gradient (k v) x = (x 0 / (4*(F v x)^2)) •
    (ink (gradient (F v) x) + ink (gradient (χ v) x))
  parity (f : Flip ℝ) : v (f.run x) = sign f (v x) ∧ χ v (f.run x) = f.z * χ v x
  equations : 0 < x 0 → Equations (F v) (χ v) x

lemma script [EE.Theory] (h : ∀ f, Leaf f v x) (hn : nice (χ v) x)
    (ha : ∀ᶠ z in 𝓝 x, ArchSpec (brush v) z) : Script v x := by
  have hc := h Flip.opposite
  have hp := hc.hereAt
  have hd : gradient (χ v) x = _ := ha.self_of_nhds.der
  refine ⟨hp, hn, hd, ?_, ?_, ?_, fun hz => ⟨?_,?_⟩⟩
  · rw [hd, brush, JJ, neg_smul, smul_neg, neg_neg, hp.dA]
  · rw [hd]; exact hc.flourish.line
  · exact fun f => ⟨(h f).parity.self_of_nhds, ha.self_of_nhds.parity f⟩
  · rw [hd, brush, dot_J]
    exact (east_law hc.here hz).2
  · have he : (fun z => (z 0 / F v z ^ 2) • gradient (χ v) z) =ᶠ[𝓝 x]
        fun z => J (gradient (A v) z) := by
      filter_upwards [ha, hc.here] with z ha hp
      rw [χ, ha.der, hp.dA, map_smul, brush]
    have e := sink_congr he
    have hf := hp.ne
    rw [sink_rotate_grad hp.nice_A, metric_sink (hp.nice_F.pow _) (pow_ne_zero _ hf) hn hz.ne',
      gradient_sq hp.nice_F, smul_dotProduct, smul_eq_mul] at e
    field_simp at e
    apply mul_left_cancel₀ hz.ne'
    linear_combination e

end Ink

/-! ### Decay -/

variable {c : Warp} {R : ℝ} {n : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma Scope.pay {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] {Q : Prop}
    (S : Scope) {g : Hy (Run → E → G)} {a} (h : Weave Q c g a) :
    Weave Q (S.warp c) (fun i z => S.fee • g i z) a :=
  h.rescale (((Weave.const S.fee_blur.bounded).smul h).leg 0) (fun _ => .rfl)

namespace Fade

variable {f : Hy (Run → V n → E)} {b : E} (h : Fade R c f b)
include h

lemma static [FiniteDimensional ℝ E] : Static R c f := by
  intro S a ha
  refine ((S.pay (h S a ha)).add (.const (Blur.self (a := b)).bounded)).congr ?_
  intro i z _
  exact S.fee_ne.mono fun hp => by rw [smul_inv_smul₀ hp, sub_add_cancel]

lemma zoom [FiniteDimensional ℝ E] {S : Scope} {a} (ha : S.zone R a) :
    Weave False c (fun i z => f i (S.s⁻¹ • z)) a :=
  S.unwarp (h.static _ _ ha)

end Fade

lemma derivative_scaled (b : E → ℝ) (t s : ℝ) (x) :
    fderiv ℝ (fun z => t • b (s • z)) x = (t*s) • fderiv ℝ b (s • x) := by
  change fderiv ℝ (t • fun z => b (s • z)) x = _
  rw [fderiv_const_smul_field, Pi.smul_apply, fderiv_comp_smul, smul_smul]

lemma gradient_scaled (b : P → ℝ) (t s : ℝ) (x) :
    gradient (fun z => t • b (s • z)) x = (t*s) • gradient b (s • x) := by
  ext i
  rw [gradient, pd, derivative_scaled]; rfl

lemma Pin.div_scaled (p : Pin E) (b : E → ℝ) (t) {s : ℝ} (hs : s ≠ 0) (x) :
    p.div (fun z => t • b (s • z)) x = (t*s) • p.div b (s • x) := by
  by_cases hz : p.q x = 0
  · rw [p.div_of_zero hz, p.div_of_zero (by rw [map_smul,hz,smul_zero]), derivative_scaled]
    rfl
  · rw [p.div_of_ne hz, p.div_of_ne (by rw [map_smul]; exact mul_ne_zero hs hz), map_smul]
    simp only [smul_eq_mul]
    field_simp

lemma Ink.trail_scaled (b : P → ℝ) (t) {s : ℝ} (hs : s ≠ 0) (x) :
    trail (fun z => t • b (s • z)) x = (t*s) • trail b (s • x) := by
  rw [trail, trail, gradient_scaled, Pin.axle.div_scaled _ _ hs, smul_add]
  simp only [smul_smul, smul_eq_mul]

open Ink

lemma Weave.trail {Q : Prop} {b : Hy (Run → P → ℝ)} {a}
    (hb : Weave Q c b a) (hz : ∀ i, ∀ z : Hy P, z ≈ₛ a → Ev (z 0 = 0 → b i z = 0)) :
    Weave Q c (fun i => trail (b i)) a :=
  (hb.fderiv.map gradientCL gradientCL.contDiff).add
    ((hb.div_pin (p := Pin.axle) hz).smul (.const Blur.self.bounded))

namespace Prism

variable {v : Hy (Run → Dye)} {x : Hy P} (h : Prism c v)
include h

lemma zero (i) (hx : Far 2.9 x) : Ev (x 0 = 0 → B (v i) x = 0) :=
  (h.parity i hx).mono fun he hz => by
    have hw : Flip.west.run x = x := vec_ext (by rw [Flip.run_p,hz,mul_zero]) (one_mul _)
    have ee := he Flip.west; rw [hw] at ee
    have en : B (v i) x = -1 * B (v i) x := congrArg (fun p => p.2.1) ee
    linarith

lemma zoom_T {S : Scope} {a} (ha : S.zone 2.9 a) :
    Weave False c (fun i z => (S.fee⁻¹ * S.s⁻¹) • T (v i) (S.s⁻¹ • z)) a := by
  have hb : Weave False c (fun i z => S.fee⁻¹ • B (v i) (S.s⁻¹ • z)) a :=
    (h.fade _ _ ha).snd.fst.congr fun _ _ _ => .of_forall (by simp [snow,B])
  have ht := hb.trail fun i _ hz =>
    (h.zero i (ha.unscale hz)).mono fun h hz => by
      rw [h (by rw [Pi.smul_apply,hz,smul_zero]), smul_zero]
  have hf : Weave False c (fun i z => F (v i) (S.s⁻¹ • z)) a := (h.fade.zoom ha).fst
  refine ((hf.mul hf).smul ht).congr fun _ _ _ => S.ne.mono fun ne => ?_
  rw [trail_scaled _ _ (inv_ne_zero ne), T, sq, smul_comm]

lemma static_T : Static 2.9 c (fun i => T (v i)) := by
  intro S a ha
  refine ((Weave.const S.focus.bounded).smul (S.pay (h.zoom_T ha))).congr fun i z _ => ?_
  filter_upwards [S.ne,S.fee_ne] with _ ns nf
  rw [← smul_smul S.fee⁻¹, smul_inv_smul₀ nf, smul_inv_smul₀ ns]

lemma fade_χ : Fade 2.9 c (fun i => χ (v i)) 0 := by
  intro S a ha
  have hw (y) (hy : rad y = rad a) :
      Weave False c (fun i z => (S.fee⁻¹ * S.s⁻¹) • brush (v i) (S.s⁻¹ • z)) y :=
    ((h.zoom_T (show S.zone 2.9 y by unfold Scope.zone; rwa [hy])).map J J.contDiff).congr
      fun _ _ _ => .of_forall (map_smul ..)
  refine (Weave.arch hw).congr fun _ _ _ => .of_forall ?_
  intro
  dsimp only
  rw [arch_smul, χ, arch_scale, sub_zero, smul_eq_mul, mul_assoc]

lemma paper (i) (hx : Far 2.9 x) : Ev (Paper (v i) x) := by
  obtain ⟨_,hp,hb⟩ := h.rich i hx
  filter_upwards [hb.pos hp, h.zero i hx, h.fade.static.smooth (by norm_num) i hx,
    h.static_T.smooth (by norm_num) i hx, h.air i hx] with _ hf hz hv ht ha
  exact ⟨hf, hz, (SmoothNear.of_contDiff contDiff_fst).comp hv,
    (SmoothNear.of_contDiff contDiff_snd.fst).comp hv,
    (SmoothNear.of_contDiff contDiff_snd.snd).comp hv,
    niceV_real.mpr ht, ha⟩

lemma leaf (i) (hx : Far 2.9 x) : Ev (∀ f, Leaf f (v i) x) := by
  have hc := hx.circle (fun y => ∀ᶠ z in 𝓝 y, Paper (v i) z)
    (fun _ hy => hy.germ _ (fun _ => h.paper i))
  filter_upwards [hc, hx.germ (fun z => ∀ f : Flip ℝ, v i (f.run z) = sign f (v i z))
    (fun _ => h.parity i)] with _ hc hp f
  exact ⟨hc _ rfl,hc _ (f.rad_run _),hp.mono fun _ hz => hz f⟩

lemma script [EE.Theory] (i) (hx : Far 2.9 x) : Ev (Script (v i) x) := by
  have ha := hx.germ (ArchSpec (brush (v i)))
    (fun _ hy => hy.arch fun _ hz => (h.leaf i hz).mono fun h => poised h)
  filter_upwards [h.leaf i hx, h.fade_χ.static.smooth (by norm_num) i hx, ha]
    with _ hl hn ha using Ink.script hl hn ha

end Prism

/-! ### Axial ascent

We rewrite the axial equations on ordinary 3-space. Some Laplacian
chain rules later used for inversion as well.
-/

def lap (f : V n → E) (x : V n) : E := ∑ i, D i (D i f) x

namespace Lac

variable {m : ℕ} {x : V n} {K : Type} [NormedField K] [NormedAlgebra ℝ K]

def hit (f g : V n → K) (x : V n) := ∑ i, D i f x * D i g x

variable [Laws ℝ K] {f g : V n → K}

lemma nice_lap (hf : nice f x) : nice (lap f) x :=
  nice_sum fun i => (hf.diff i).diff i

lemma nice_hit (hf : nice f x) (hg : nice g x) : nice (hit f g) x :=
  nice_sum fun i => (hf.diff i).mul (hg.diff i)

lemma lap_mul (hf : nice f x) (hg : nice g x) :
    lap (fun y => f y * g y) x =
      lap f x * g x + f x * lap g x + 2 * hit f g x := by
  unfold lap hit
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : D i (fun y => f y * g y) =ᶠ[hood x]
      fun y => D i f y * g y + f y * D i g y :=
    (hf.eventually.and hg.eventually).mono fun _ h => D_mul h.1 h.2 i
  rw [D_congr ((hf.mul hg).diff _) e, D_add ((hf.diff _).mul hg) (hf.mul (hg.diff _)),
    D_mul (hf.diff _) hg, D_mul hf (hg.diff _)]
  ring

/-- Horizontally conformal derivative. -/
def Round (u : V n → V m) (x : V n) (c : ℝ) : Prop :=
  ∀ j k, hit (fun y => u y j) (fun y => u y k) x = if j = k then c else 0

variable {u : V n → V m} {c' : ℝ} {a b : V m → K}

omit [Laws ℝ K] in
private lemma Round.contract (hr : Round u x c') (w : Fin m → Fin m → K) :
    ∑ i, ∑ j, ∑ k, (D i (fun y => u y j) x * D i (fun y => u y k) x) • w j k =
      c' • ∑ j, w j j := by
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  unfold Round hit at hr
  simp only [← Finset.sum_smul, hr, ite_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

lemma Round.hit_comp (hr : Round u x c') (hu : niceV u x)
    (ha : nice a (u x)) (hb : nice b (u x)) :
    hit (fun y => a (u y)) (fun y => b (u y)) x = c' • hit a b (u x) := by
  simp only [hit, D_comp ha hu, D_comp hb hu, Finset.sum_mul]
  simp only [Finset.mul_sum, smul_mul_smul_comm]
  exact hr.contract (fun j k => D j a (u x) * D k b (u x))

lemma Round.lap_comp (hr : Round u x c') (hu : niceV u x)
    (ha : nice a (u x)) :
    lap (fun y => a (u y)) x =
      (∑ j, lap (fun y => u y j) x • D j a (u x)) + c' • lap a (u x) := by
  simp only [lap, Finset.sum_smul]
  rw [Finset.sum_comm, ← hr.contract (fun j k => D k (D j a) (u x)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : D i (fun y => a (u y)) =ᶠ[hood x] fun y =>
      ∑ j, D i (fun z => u z j) y • D j a (u y) := by
    filter_upwards [hu.eventually, (tendsto_hood hu).eventually ha.eventually]
      with _ hu ha using D_comp ha hu i
  rw [D_congr ((ha.comp hu).diff _) e, D_sum, ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [D_smul ((hu j).diff _) ((ha.diff j).comp hu), D_comp (ha.diff j) hu]
    simp only [Finset.smul_sum, smul_smul]
  · exact fun j => ((hu j).diff _).smul ((ha.diff j).comp hu)

lemma lap_proj (i) : lap (fun y => y i) x = 0 := by
  unfold lap
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [show D j (fun y : V n => y i) = _ from funext fun _ => D_proj j i, D_const]

lemma hit_proj (q : V n → ℝ) (i) : hit q (fun y => y i) x = D i q x := by
  simp [hit, D_proj]

omit [Laws ℝ K] in
lemma hit_comm : hit f g x = hit g f x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma nice_rad (hx : x ≠ 0) : nice rad x :=
  (eventually_ne_nhds hx).mono fun _ => contDiffAt_rad

lemma D_rad (hx : x ≠ 0) (i) : D i rad x = dir x i := by
  rw [D_real, fderiv_rad hx, dotProduct_single, mul_one]

lemma hit_rad (hx : x ≠ 0) : hit rad rad x = 1 := by
  simp only [hit, D_rad hx]; exact rad_eq_one.mp (rad_dir hx)

lemma lap_rad (hx : x ≠ 0) : lap rad x = (n-1:ℝ) / rad x := by
  suffices rad x * lap rad x + hit rad rad x = n by
    rw [hit_rad hx] at this
    exact (eq_div_iff (rad_eq_zero.not.mpr hx)).mpr (by linarith)
  rw [lap, hit, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (g := fun _ => 1) fun i _ => ?_).trans (by simp)
  have e : (fun y => rad y * D i rad y) =ᶠ[𝓝 x] fun y => y i :=
    (eventually_ne_nhds hx).mono fun y hy => by
      dsimp only
      rw [D_rad hy]
      exact congrFun (rad_smul_dir y) i
  have hr := nice_rad hx
  rw [add_comm, ← D_mul hr (hr.diff i), D_congr (hr.mul (hr.diff i)) e, D_proj, ite_eq_left rfl]

end Lac

open Lac

namespace Post

def horizontal (x : X) : P := ![x 0, x 1]

def rho (x : X) := rad (horizontal x)

/-- Projection to the positive half of the meridian. -/
def post (x : X) : P := ![rho x, x 2]

def wire (x : P) : X := ![x 0, 0, x 1]

def pin : Pin X := ⟨ContinuousLinearMap.proj 0, Pi.single 0 1, by rfl⟩

variable {x : X}

lemma rho_eq (x) : rho x = √(x 0^2 + x 1^2) := by
  rw [rho, rad, ← rad_sq, rad_sq']; rfl

lemma rad_post (x) : rad (post x) = rad x := by
  apply (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp
  rw [rad_sq', rad_sq]
  change rad (horizontal x) ^ 2 + x 2 ^ 2 = _
  rw [rad_sq', dotProduct, Fin.sum_univ_three, sq, sq, sq]
  rfl

lemma post_wire (y) : post (wire y) = ![|y 0|, y 1] := by
  simp [post,wire,rho_eq, Real.sqrt_sq_eq_abs]

lemma rad_wire (y) : rad (wire y) = rad y := by
  apply (sq_eq_sq₀ (rad_nonneg _) (rad_nonneg _)).mp
  rw [← rad_post, post_wire, rad_sq', rad_sq' y]
  simp

lemma post_smul {s : ℝ} (hs : 0 ≤ s) (x) : post (s • x) = s • post x := by
  have e : horizontal (s • x) = s • horizontal x := vec_ext rfl rfl
  refine vec_ext ?_ rfl
  change rad (horizontal _) = _
  rw [e, rad_smul, abs_of_nonneg hs]; rfl

lemma cont_rho : Continuous rho := by
  simp_rw [show rho = _ from funext rho_eq]
  exact (((continuous_apply 0).pow _).add ((continuous_apply 1).pow _)).sqrt

lemma ne_of_pin (h : pin.q x ≠ 0) : horizontal x ≠ 0 := fun e => h (congrFun e 0)

lemma nice_h : niceV horizontal x := by
  intro i; fin_cases i
  · exact nice_proj 0
  · exact nice_proj 1

lemma round_h : Round horizontal x 1 := by
  intro j k
  fin_cases j <;> fin_cases k <;>
    simp [horizontal, hit_proj, D_proj]

lemma lap_h (i) : lap (fun z => horizontal z i) x = 0 := by
  fin_cases i
  · exact lap_proj 0
  · exact lap_proj 1

variable (hx : horizontal x ≠ 0)
include hx

lemma nice_rho : nice rho x := (nice_rad hx).comp nice_h

lemma nice_post : niceV post x := by
  intro i; fin_cases i
  · exact nice_rho hx
  · exact nice_proj 2

lemma lap_rho : lap rho x = 1 / rho x := by
  unfold rho
  rw [round_h.lap_comp nice_h (nice_rad hx), lap_rad hx]
  simp only [lap_h, zero_smul, Finset.sum_const_zero, one_smul, zero_add]
  norm_num

lemma hit_rho : hit rho rho x = 1 := by
  unfold rho
  rw [round_h.hit_comp nice_h (nice_rad hx) (nice_rad hx), hit_rad hx, one_smul]

lemma D2_rho : D 2 rho x = 0 := by
  unfold rho
  rw [D_comp (nice_rad hx) nice_h, Fin.sum_univ_two]
  simp [horizontal,D_proj]

lemma round_post : Round post x 1 := by
  intro j k
  fin_cases j <;> fin_cases k
  · exact hit_rho hx
  · exact (hit_proj rho 2).trans (D2_rho hx)
  · exact hit_comm.trans ((hit_proj rho 2).trans (D2_rho hx))
  · exact (hit_proj (fun z => z 2) 2).trans (D_proj 2 2)

lemma hit_post {f g : P → ℝ} (hf : nice f (post x)) (hg : nice g (post x)) :
    hit (f ∘ post) (g ∘ post) x = gradient f (post x) ⬝ᵥ gradient g (post x) :=
  ((round_post hx).hit_comp (nice_post hx) hf hg).trans (one_smul _ _)

lemma lap_post {f : P → ℝ} (hf : nice f (post x)) :
    lap (f ∘ post) x = axial f (post x) := by
  refine ((round_post hx).lap_comp (nice_post hx) hf).trans ?_
  rw [one_smul, lap.eq_def f, Fin.sum_univ_two, Fin.sum_univ_two]
  rw [show (fun z => post z 0) = rho from rfl, lap_rho hx,
    show (fun z => post z 1) = fun z => z 2 from rfl, lap_proj, zero_smul, add_zero,
    add_comm, smul_eq_mul, one_div, ← div_eq_inv_mul, axial]
  rfl

omit hx

private def diag (p : ℝ × X) : P := ![p.1, p.2 2]

private lemma diag_cd : ContDiff ℝ ω diag :=
  contDiff_iff_contDiffAt.mpr fun _ =>
    cd_pair contDiffAt_fst (contDiffAt_pi.mp contDiffAt_snd 2)

private lemma diag_neg (t x) : diag (-t,x) = Flip.west.run (diag (t,x)) :=
  vec_ext (neg_one_mul _).symm (one_mul _).symm

lemma fade [FiniteDimensional ℝ E] {f : Hy (Run → P → E)} {b}
    (hf : Fade R c f b)
    (he : ∀ i, ∀ y : Hy P, Far R y → Ev (f i (Flip.west.run y) = f i y)) :
    Fade R c (fun i => f i ∘ post) b := by
  intro S a ha
  have hp : S.zone R (post a) := by rwa [Scope.zone, rad_post]
  have hd := (hf _ _ hp).comp
    (.analytic (diag_cd.contDiffAt (x := (rho a,a)))) .self
  rw [rho_eq] at hd
  refine (hd.even (contDiff_apply ℝ ℝ (0 : Fin 3)).contDiffAt
    (contDiff_apply ℝ ℝ (1 : Fin 3)).contDiffAt ?_).congr ?_
  · intro h₁ h₂ i t z ht hz
    have hy : diag (t,z) ≈ₛ post a :=
      (((show rho a = 0 by simp [rho_eq,h₁,h₂]).symm ▸ ht).pair hz).map
        diag_cd.continuous.continuousAt
    exact (he i _ (hp.unscale hy)).mono fun h => by
      dsimp only
      rw [diag_neg, ← Flip.run_smul, h]
  · intro i z _
    exact S.pos.mono fun hs => by
      dsimp only [id_eq, Function.comp_apply]
      rw [post_smul (inv_pos.mpr hs).le, ← rho_eq]
      rfl

def F₃ (v : Dye) := F v ∘ post
def χ₃ (v : Dye) := χ v ∘ post

structure Equations3 (a b : X → ℝ) (x : X) : Prop where
  pos : 0 < a x
  nice_a : nice a x
  nice_b : nice b x
  real : a x * lap a x = hit a a x - hit b b x
  imag : a x * lap b x = 2 * hit a b x

lemma up {v} (h : ∀ᶠ z in 𝓝 x, Script v (post z))
    (hf : nice (F₃ v) x) (hb : nice (χ₃ v) x) :
    Equations3 (F₃ v) (χ₃ v) x := by
  refine ⟨h.self_of_nhds.pos,hf,hb,?_,?_⟩
  · refine pin.through (hf.mul (nice_lap hf)).smoothNear.continuousAt
      ((nice_hit hf hf).sub (nice_hit hb hb)).smoothNear.continuousAt ?_
    filter_upwards [h] with z hs hz
    have hh := ne_of_pin hz
    unfold F₃ χ₃
    rw [lap_post hh hs.nice_F, hit_post hh hs.nice_F hs.nice_F, hit_post hh hs.nice_χ hs.nice_χ]
    exact (hs.equations (rad_pos_iff.mpr hh)).real
  · refine pin.through (hf.mul (nice_lap hb)).smoothNear.continuousAt
      ((nice_const _).mul (nice_hit hf hb)).smoothNear.continuousAt ?_
    filter_upwards [h] with z hs hz
    have hh := ne_of_pin hz
    unfold F₃ χ₃
    rw [lap_post hh hs.nice_χ, hit_post hh hs.nice_F hs.nice_χ]
    exact (hs.equations (rad_pos_iff.mpr hh)).imag

end Post

open Post

lemma Ink.Script.F_run {v x} (h : Script v x) (f : Flip ℝ) :
    F v (f.run x) = F v x := by rw [F,(h.parity f).1]; rfl

lemma Ink.Script.χ_west {v x} (h : Script v x) :
    χ v (Flip.west.run x) = χ v x :=
  (h.parity _).2.trans (one_mul _)

lemma Ink.Script.restrict {v x} (h : Script v x) :
    F₃ v (wire x) = F v x ∧ χ₃ v (wire x) = χ v x := by
  rw [F₃, χ₃, Function.comp_apply, Function.comp_apply, post_wire]
  rcases le_total 0 (x 0) with hp|hp
  · rw [abs_of_nonneg hp, show ![x 0,x 1] = x from vec_ext rfl rfl]
    exact ⟨rfl,rfl⟩
  · rw [abs_of_nonpos hp, show ![-x 0,x 1] = Flip.west.run x from
      vec_ext (neg_one_mul _).symm (one_mul _).symm]
    exact ⟨h.F_run _,h.χ_west⟩

lemma Far.post {x : Hy X} (hx : Far R x) : Far R (post x) :=
  let ⟨_,hr,h⟩ := hx
  ⟨_, hr,h.mono fun h => by rwa [rad_post]⟩

lemma Far.wire {x : Hy P} (hx : Far R x) : Far R (wire x) :=
  let ⟨_,hr,h⟩ := hx
  ⟨_, hr,h.mono fun h => by rwa [rad_wire]⟩

namespace Prism

variable {v : Hy (Run → Dye)} {x : Hy X} (h : Prism c v)
include h

lemma fade_F : Fade 2.9 c (fun i => F (v i)) 1 :=
  fun _ _ ha => (h.fade _ _ ha).fst

variable [EE.Theory]

lemma fade_F₃ : Fade 2.9 c (fun i => F₃ (v i)) 1 :=
  Post.fade h.fade_F fun i _ hz => (h.script i hz).mono fun h => h.F_run _

lemma fade_χ₃ : Fade 2.9 c (fun i => χ₃ (v i)) 0 :=
  Post.fade h.fade_χ fun i _ hz => (h.script i hz).mono fun h => h.χ_west

lemma post_eq (i) (hx : Far 2.9 x) :
    Ev (Equations3 (F₃ (v i)) (χ₃ (v i)) x) := by
  filter_upwards [h.fade_F₃.static.smooth (by norm_num) i hx,
    h.fade_χ₃.static.smooth (by norm_num) i hx,
    hx.germ (fun z => Script (v i) (post z)) (fun _ hz => h.script i hz.post)]
    with _ hf hb hs using up hs hf hb

end Prism

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.Ell.Weyl
