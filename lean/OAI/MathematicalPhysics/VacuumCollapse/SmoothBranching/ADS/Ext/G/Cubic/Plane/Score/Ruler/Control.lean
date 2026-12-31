module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Normalize

/-!
# Plane kernel: rank and feedback

Right inverse for the synthesis by kernel columns (`Solver`). This file is mostly non-quantitative, at fixed parameter;
we isolate the rank and the linear ODE to be solved.

* Rank of the width-derivative coefficient `Kernel.b`. This is
  the four-wave rank in an adapted frame. Here
  we already have the explicit formula for `Kernel.b`.
  The key case is three pure plusses at a point, realizable by the
  span of the launch triples; see `plus_sum`. Three tilt directions.
* Feedback on a state consisting of widths and memory variables:
  a right inverse for `Kernel.b` becomes one for the full integral
  operator via one ODE (`path_fill`).

Compare `Plane.Source` for formulas.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Ruler

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open ZoomCalc Set
open scoped Matrix

variable [Zoom]

/-! ## Rank calculation -/

def traceRev (H : Sq 2 K) : Sq 2 K →ₗ[K] Sq 2 K where
  toFun X := (H⁻¹ * X).trace • H - X
  map_add' _ _ := by simp [mul_add, add_smul]; abel
  map_smul' _ _ := by simp [smul_sub, smul_smul]

def square (e : Col 2 K) : Sq 2 K := Matrix.of fun i j => e i * e j

def coord (d : Fin 3) : Sq 2 K →ₗ[K] K :=
  let a (i j : Fin 2) : Sq 2 K →ₗ[K] K := ⟨⟨(· i j), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  ![a 0 0 - a 0 1, a 1 1 - a 0 1, a 0 1] d

lemma traceRev_apply (H X) : traceRev H X = (H⁻¹ * X).trace • H - X := rfl

lemma traceRev_sq {H : Sq 2 K} (h : H.det ≠ 0) (X) :
    traceRev H (traceRev H X) = X := by
  simp [traceRev_apply, mul_sub, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]
  module

lemma traceRev_sym {H X : Sq 2 K} (h : H.IsSymm) (hX : X.IsSymm) : (traceRev H X).IsSymm :=
  (h.smul _).sub hX

lemma coord_apply (X d) : coord d X = ![X 0 0 - X 0 1, X 1 1 - X 0 1, X 0 1] d := by
  fin_cases d <;> rfl

lemma coord_sum {X : Sq 2 K} (h : X.IsSymm) :
    ∑ d, coord d X • square (direction d) = X := by
  rw [Fin.sum_univ_three]
  apply Matrix.ext
  simp [coord_apply, square, direction, Fin.forall_fin_two, h.apply 0 1]

def unframe (t : Thread) (e : Col 2 K) (z : K) : Sq 2 K →ₗ[K] Sq 2 K where
  toFun X := (co t e z)ᵀ * X * co t e z
  map_add' _ _ := by rw [mul_add, add_mul]
  map_smul' _ _ := by simp

lemma unframe_apply (t e z X) : unframe t e z X = (co t e z)ᵀ * X * co t e z := rfl

lemma unframe_sym (t e z) {X : Sq 2 K} (h : X.IsSymm) : (unframe t e z X).IsSymm := by
  simp [unframe_apply, Matrix.IsSymm, h.eq, Matrix.transpose_mul, mul_assoc]

variable {t : Thread} {z : K}

section
variable (h : Site t z) (e : Col 2 K)
include h
local notation "U" => unframe t e z

lemma frame_unframe (X) : inFrame t e z (U X) = X := by
  rw [inFrame, unframe_apply, mul_assoc, mul_assoc, mul_assoc, h.co_mul, mul_one,
    ← mul_assoc, ← Matrix.transpose_mul, h.co_mul]; simp

lemma unframe_one : U 1 = t.H z := by rw [unframe_apply, mul_one, h.co_sq]

lemma unframe_trace (X) : ((t.H z)⁻¹ * U X).trace = X.trace := by
  rw [← h.frame_sq e, mul_assoc, Matrix.trace_mul_comm]
  change (inFrame _ _ _ _).trace = _
  rw [frame_unframe h]

lemma unframe_rev (X) :
    traceRev (t.H z) (U X) = U (X.trace • (1 : Sq 2 K) - X) := by
  rw [traceRev_apply, unframe_trace h, map_sub, map_smul, unframe_one h]

lemma unframe_square :
    square e = len t e z ^ 2 • U (form 1 0 0) := by
  have d : ![len t e z, 0] ᵥ* co t e z = e := by
    rw [← h.aim, Matrix.vecMul_vecMul, h.mul_co, Matrix.vecMul_one]
  have f i : len t e z * co t e z 0 i = e i := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using congrFun d i
  apply Matrix.ext
  intro i j
  simp [square, unframe_apply, Matrix.mul_apply, Fin.sum_univ_two, form]
  rw [← f i, ← f j]; ring

lemma rev_square :
    traceRev (t.H z) (square e) = len t e z ^ 2 • U (form 0 0 1) := by
  have d : let X : Sq 2 K := form 1 0 0; X.trace • (1 : Sq 2 K) - X = form 0 0 1 := by
    apply Matrix.ext
    simp [Matrix.trace, form, Fin.sum_univ_two, Fin.forall_fin_two]
  rw [unframe_square h, map_smul, unframe_rev h, d]

end

def rotL (θ : K) : Vec K →ₗ[K] Vec K :=
  θ.cos • LinearMap.id + θ.sin • JL

def frameL (t : Thread) (e : Col 2 K) (z : K) : Sq 2 K →ₗ[K] Sq 2 K where
  toFun := inFrame t e z
  map_add' _ _ := by simp only [inFrame, mul_add, add_mul]
  map_smul' _ _ := by simp [inFrame]

def leafL (t : Thread) (e : Col 2 K) (z : K) : Sq 2 K →ₗ[K] Vec K :=
  (env t z / env t 0) • (rotL (angle t e z)).comp (polL.comp ((chi 0)⁻¹ • frameL t e 0))

lemma leafL_apply (t e z X) : leafL t e z X = leaf t e z X := rfl

lemma rotL_neg (θ x) : rotL θ (rotL (-θ) x) = x := by
  change rot _ (rot _ _) = _
  have h := K.sin_sq_add_cos_sq θ
  apply Prod.ext <;> simp [rot, J]
  · linear_combination x.1 * h
  · linear_combination x.2 * h

def plus : Vec K := (1, 0)

/-- Wall slope launching the plus polarization at depth z. -/
def aim (t : Thread) (e : Col 2 K) (z : K) :=
  unframe t e 0 (chi 0 • hat ((env t 0 / env t z) • rotL (-(angle t e z)) plus))

lemma aim_sym (t e z) : (aim t e z).IsSymm :=
  unframe_sym _ _ _ ((form_symm ..).smul _)

lemma aim_trace (h : Site t 0) (e z) : ((t.H 0)⁻¹ * aim t e z).trace = 0 := by
  rw [aim, unframe_trace h, Matrix.trace_smul, hat_trace, smul_zero]

lemma leaf_aim (h : Site t 0) (p : Site t z) (e) :
    leaf t e z (aim t e z) = plus := by
  rw [aim, leaf, start, frame_unframe h, inv_smul_smul₀ h.chi_pos.ne', pol_hat]
  change _ • rotL _ ((_ : K) • _) = _
  rw [map_smul, rotL_neg, smul_smul, div_mul_div_comm]
  rw [mul_comm (env t z), div_self (mul_ne_zero h.env_pos.ne' p.env_pos.ne'), one_smul]

/-! ### Using the available initial slopes -/

lemma trace_zero_row (h : Site t z) {X : Sq 2 K} (hs : X.IsSymm)
    (ht : ((t.H z)⁻¹ * X).trace = 0) (hr : ∀ i, X 0 i = 0) : X = 0 := by
  rw [Matrix.inv_def, Matrix.adjugate_fin_two] at ht
  simp [Matrix.trace, Fin.sum_univ_two, Matrix.vecMul, dotProduct, hs.apply 0 1, hr, h.entry.ne', h.det.ne'] at ht
  apply Matrix.ext
  simp [Fin.forall_fin_two, hs.apply 0 1, hr, ht]

variable {V : Type} [Fintype V] {N : ℕ}

def firstRow (s : V → Sq 2 K) := Matrix.of fun i v => s v 0 i

def expand (s : V → Sq 2 K) (X : Sq 2 K) : V → K :=
  (firstRow s)ᵀ *ᵥ ((gram s)⁻¹ *ᵥ X 0)

lemma row_expand {s : V → Sq 2 K} (p : Polar N (t.H z) s) (X : Sq 2 K) :
    firstRow s *ᵥ expand s X = X 0 := by
  have d : IsUnit (gram s).det := by
    refine isUnit_iff_ne_zero.mpr (fun e => ?_)
    apply (not_le_of_gt (show (0 : K) < 1 by norm_num))
    simpa [e] using p.minor
  rw [expand, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change (gram s * (gram s)⁻¹) *ᵥ X 0 = _
  rw [Matrix.mul_nonsing_inv _ d, Matrix.one_mulVec]

lemma sum_sym {f : V → Sq 2 K} (hf : ∀ i, (f i).IsSymm) :
    (∑ i, f i).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_sum]
  exact Finset.sum_congr rfl (fun _ _ => (hf _).eq)

lemma sum_expand (h : Site t z) {s : V → Sq 2 K} (p : Polar N (t.H z) s)
    {X : Sq 2 K} (hs : X.IsSymm) (ht : ((t.H z)⁻¹ * X).trace = 0) :
    ∑ v, expand s X v • s v = X := by
  apply sub_eq_zero.mp
  apply trace_zero_row h
  · exact (sum_sym (fun v => (p.symm v).smul _)).sub hs
  · simp [mul_sub, Finset.mul_sum, ht, p.trace]
  · intro i
    simp only [Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [sub_eq_zero]
    refine (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans ?_
    exact congrFun (row_expand p X) i

def beta (t : Thread) (e : Col 2 K) (z : K) (s : V → Sq 2 K) := expand s (aim t e z)

lemma beta_sum (h : Site t 0) (a : Site t z) {s : V → Sq 2 K} (p : Polar N (t.H 0) s) (e) :
    ∑ v, beta t e z s v • leaf t e z (s v) = plus := by
  have d := congrArg (leafL t e z)
    (sum_expand h p (aim_sym t e z) (aim_trace h e z))
  simpa [leafL_apply, leaf_aim h a, beta] using d

/-! ### Three pluses -/

lemma dot_ext {x y : Vec K} (h : ∀ z, dot z x = dot z y) : x = y := by
  apply Prod.ext
  · simpa [dot] using h (1, 0)
  · simpa [dot] using h (0, 1)

omit [Zoom] in
private lemma next_ne (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i := by simp

lemma dot_update [DecidableEq (Fin 3)] (u i x z) :
    dot z (inkK.source (Function.update u i x)) =
      dot (inkK.grad i z (u (i + 1)) (u (i + 2))) x := by
  rw [← Ink.dot_grad _ _ i]
  obtain ⟨h1, h2⟩ := next_ne i
  rw [Function.update_self, Function.update_of_ne h1, Function.update_of_ne h2, dot_comm]

def sourceL : MultilinearMap K (fun _ : Fin 3 => Vec K) (Vec K) where
  toFun := inkK.source
  map_update_add' _ i _ _ := dot_ext (fun z => by simp [dot_add, dot_update])
  map_update_smul' _ i c x := dot_ext (fun z => by
    have d (a b : Vec K) : dot a (c • b) = c * dot a b := dot_sc ..
    simp [dot_update, d])

def fastL : Vec K →ₗ[K] Sq 2 K where
  toFun := inkK.fast
  map_add' _ _ := by
    apply Matrix.ext; simp [Fin.forall_fin_two, Ink.fast, form, mul_add]
  map_smul' _ _ := by
    apply Matrix.ext; simp [Fin.forall_fin_two, Ink.fast, form]; ring

def minus : K := -5 - K.sqrt 2 / 2
def gain := minus * K.pi

lemma source_plus : inkK.source (fun _ => plus) = (minus, 0) := by
  apply Prod.ext <;> simp [Ink.source, plus, sum3, dot, Ink.alpha, sc, inkK, minus]
  ring

lemma fast_plus :
    fastL (sourceL (fun _ => plus)) = minus • form 0 0 1 := by
  change inkK.fast (inkK.source (fun _ => plus)) = _
  rw [source_plus]
  apply Matrix.ext; simp [Fin.forall_fin_two, Ink.fast, form]

lemma gain_lt : gain < 0 := by
  apply mul_neg_of_neg_of_pos _ K.pi_pos
  unfold minus
  linarith [K.sqrt_nonneg 2]

def fastOut (t : Thread) (e : Col 2 K) (z : K) :=
  (t.eta z e) • ((2 * K.pi) • (unframe t e z).comp fastL)

lemma fast_out (h : Site t z) (e) :
    fastOut t e z (sourceL (fun _ => plus)) =
      gain • traceRev (t.H z) (square e) := by
  rw [fastOut, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    fast_plus, map_smul, rev_square h, h.eta, gain]
  module

lemma fast_live (t : Thread) (e z sl) :
    fastOut t e z (sourceL (fun i => leaf t e z (sl i))) = (response t e sl).b z := rfl

def weight (t : Thread) (e : Col 2 K) (z : K) (sl : Palette V) (v : Fin 3 → V) :=
  ∏ i, beta t e z (sl i) (v i)

lemma plus_sum (h : Site t 0) (a : Site t z) {sl : Palette V}
    (p : ∀ i, Polar N (t.H 0) (sl i)) (e) :
    ∑ v, weight t e z sl v • (response t e (fun i => sl i (v i))).b z =
      gain • traceRev (t.H z) (square e) := by
  let f i v := beta t e z (sl i) v • leaf t e z (sl i v)
  have g : (fun i => ∑ v, f i v) = fun _ => plus :=
    funext (fun i => beta_sum h a (p i) e)
  rw [← fast_out a, ← g, sourceL.map_sum, map_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  unfold f
  rw [sourceL.map_smul_univ, map_smul, fast_live]
  rfl

/-! ## Linear system

Per column:

* state slot 0: the width
* slots 1 and 2: slow and fast memory outputs as in `Kernel.say`
* `ask`: total desired output, after rescaling
* `echo`: current total output before adding the instantaneous
  width-derivative term
* `knob`: width-derivative control, normalized by dividing by Lt.

Thus feeding (ask,state) to the knob gives exactly the requested
output if slots 1 and 2 correctly track the memory. Differentiate
widths and memory integrals; this gives `step`.
-/

structure Desk (V : Type) where
  t : Thread
  sl : Palette V

abbrev Index (V : Type) := ColId V × Fin 3
abbrev State (V : Type) := Index V → K
abbrev Feed (V : Type) := Sq 2 K × State V

namespace Desk
variable (d : Desk V)

def col (i : ColId V) := response d.t (direction i.1) (ink d.sl i)

/-- Explicit right inverse for the instantaneous squared-direction matrix columns. -/
def dial (z : K) (i : ColId V) : Sq 2 K →ₗ[K] K :=
  weight d.t (direction i.1) z d.sl i.2 •
    (gain⁻¹ • (coord i.1).comp (traceRev (d.t.H z)))

lemma dial_apply (z i X) :
    d.dial z i X = weight d.t (direction i.1) z d.sl i.2 *
      (gain⁻¹ * coord i.1 (traceRev (d.t.H z) X)) := rfl

lemma dial_group (h : Site d.t 0) (a : Site d.t z) (p : ∀ i, Polar N (d.t.H 0) (d.sl i))
    (j X) :
    ∑ v, d.dial z (j, v) X • (d.col (j, v)).b z =
      coord j (traceRev (d.t.H z) X) • traceRev (d.t.H z) (square (direction j)) := by
  have g := plus_sum h a p (direction j)
  change ∑ v, weight d.t (direction j) z d.sl v • (d.col (j, v)).b z = _ at g
  simp_rw [dial_apply, mul_comm (weight ..), mul_smul]
  rw [← Finset.smul_sum, ← Finset.smul_sum, g]
  rw [smul_comm, inv_smul_smul₀ gain_lt.ne]

lemma dial_total (h : Site d.t 0) (a : Site d.t z) (p : ∀ i, Polar N (d.t.H 0) (d.sl i))
    {X : Sq 2 K} (hs : X.IsSymm) :
    ∑ i, d.dial z i X • (d.col i).b z = X := by
  rw [Fintype.sum_prod_type]
  simp_rw [d.dial_group h a p, ← map_smul (traceRev _)]
  rw [← map_sum, coord_sum (traceRev_sym a.sym hs), traceRev_sq a.det.ne']

def echo (z : K) : State V →ₗ[K] Sq 2 K :=
  ∑ i, ((LinearMap.proj (i, 0)).smulRight ((d.col i).c z) +
    (LinearMap.proj (i, 1)).smulRight ((d.col i).A z 1) +
    (LinearMap.proj (i, 2)).smulRight ((d.col i).B z 0))

def knob (z : K) (i : ColId V) : Feed V →ₗ[K] K :=
  (d.dial z i).comp (LinearMap.fst .. - (d.echo z).comp (LinearMap.snd ..))

lemma echo_apply (z) (x : State V) :
    d.echo z x =
      ∑ i, (x (i, 0) • (d.col i).c z + x (i, 1) • (d.col i).A z 1 + x (i, 2) • (d.col i).B z 0) := by
  rw [echo, LinearMap.sum_apply]; rfl

lemma knob_apply (z i) (x : Feed V) :
    d.knob z i x = d.dial z i (x.1 - d.echo z x.2) := rfl

omit [Fintype V] in
lemma column_sym (z i) :
    ((d.col i).c z).IsSymm ∧ ((d.col i).A z 1).IsSymm ∧ ((d.col i).B z 0).IsSymm := by
  have h (e x y w) : (outFrame d.t e z (form x y w)).IsSymm :=
    (unframe_sym d.t e z (form_symm x y w)).smul _
  exact ⟨h .., (h ..).smul _, (h ..).smul _⟩

lemma echo_sym (z x) : (d.echo z x).IsSymm := by
  rw [echo_apply]
  refine sum_sym (fun i => ?_)
  obtain ⟨s, t, u⟩ := d.column_sym z i
  exact ((s.smul _).add (t.smul _)).add (u.smul _)

def eta (z : K) (i : ColId V) := d.t.eta z (direction i.1)
def spark (z : K) (i : ColId V) := drive d.t (direction i.1) (ink d.sl i) z

/-- Dot-system. -/
def step (z : K) (ix : Index V) : Feed V →ₗ[K] K :=
  let i := ix.1
  let read (j) : Feed V →ₗ[K] K := (LinearMap.proj (i, j)).comp (LinearMap.snd ..)
  ![d.eta z i • d.knob z i,
    ell d.t z • read 1 + d.spark z i 1 • read 0,
    d.spark z i 0 • d.knob z i] ix.2

lemma step_apply (z i j) (x : Feed V) :
    d.step z (i, j) x = ![
      d.eta z i * d.knob z i x,
      ell d.t z * x.2 (i, 1) + d.spark z i 1 * x.2 (i, 0),
      d.spark z i 0 * d.knob z i x] j := by fin_cases j <;> rfl

def ask (T : K → Sq 2 K) (z : K) := (Lt z ^ 2 / z.sin ^ 2) • T z

variable (T : K → Sq 2 K)

/-- Vector field. -/
def field (z : K) (x : State V) : State V :=
  fun i => (rate d.t z)⁻¹ * d.step z i (ask T z, x)

def f₀ (x : K → State V) : Width V := fun z i => x z (i, 0)
def f₁ (x : K → State V) : Width V := fun z i => Lt z * d.knob z i (ask T z, x z)

lemma field_zero (h : T z = 0) : d.field T z 0 = 0 := by
  funext i
  simp [field, ask, h, Prod.mk_zero_zero]

lemma widths_zero {x} (h : T z = 0) (hx : x z = 0) : f₀ x z = 0 ∧ d.f₁ T x z = 0 := by
  constructor <;> funext i
  · rw [f₀, hx]; rfl
  · simp [f₁, hx, ask, h, Prod.mk_zero_zero]

structure Path (Z a : K) (x : K → State V) : Prop where
  early : ∀ z ∈ Icc 0 Z, z ≤ a → x z = 0
  silent : (∀ z ∈ Icc 0 Z, T z = 0) → ∀ z ∈ Icc 0 Z, x z = 0
  lift : LiftsOn x (Icc 0 Z)
  lift₁ : LiftsOn (d.f₁ T x) (Icc 0 Z)
  has : ∀ z ∈ Ioo 0 Z, HasDifZ x z 1 (d.field T z (x z))

/-! ## Trajectory gives solution -/

lemma rate_inv (h : Site t z) (p : 0 < z) : (rate t z)⁻¹ = Lt z * (t.D z / chi z ^ 2) := by
  apply mul_left_cancel₀ (h.rate_ne p)
  rw [mul_inv_cancel₀ (h.rate_ne p), ← mul_assoc, h.rate_mul_Lt p]
  field_simp [h.chi_pos.ne', h.shift]

omit [Fintype V] in
lemma h_eq (z i j) : (d.col i).h z j = d.t.D z / chi z ^ 2 * d.spark z i j := rfl

variable {d T} {Z a : K} {x : K → State V}
variable (p : Need N Z a d.t d.sl T) (h : d.Path T Z a x)
include p h

lemma path_der (hz : z ∈ Ioo 0 Z) (i) :
    difZ (fun y => f₀ x y i) z 1 =
      d.f₁ T x z i * (d.t.eta z (direction i.1) * d.t.D z / chi z ^ 2) := by
  unfold f₀
  rw [((h.has z hz).apply (i, 0)).difZ]
  rw [field, step_apply, rate_inv (p.span.site (Ioo_subset_Icc_self hz)) hz.1, f₁,
    Matrix.cons_val_zero, eta]
  ring

lemma path_fast (hz : z ∈ Ioo 0 Z) (i) :
    HasDifZ (fun y => x y (i, 2)) z 1 ((d.col i).h z 0 * d.f₁ T x z i) := by
  refine ((h.has z hz).apply (i, 2)).congr_value ?_
  rw [field, step_apply, rate_inv (p.span.site (Ioo_subset_Icc_self hz)) hz.1, f₁, h_eq]
  simp
  ring

variable [ElemTheory]

lemma path_slow (hz : z ∈ Ioo 0 Z) (i) :
    HasDifZ (fun y => x y (i, 1) / Lt y) z 1 ((d.col i).h z 1 * f₀ x z i) := by
  have g := p.span.site (Ioo_subset_Icc_self hz)
  have u := (g.Lt_pos hz.1).ne'
  have w := g.rate_ne hz.1
  apply has_unscale w
  refine ((has_scale ((h.has z hz).apply (i, 1)) _).div (g.Lt_has hz.1) u).congr_value ?_
  rw [field, step_apply, Matrix.cons_val_one, Matrix.cons_val_zero, h_eq, f₀,
    smul_eq_mul, mul_inv_cancel_left₀ w, smul_eq_mul]
  dsimp only
  have e : rate d.t z * (d.t.D z / chi z ^ 2) = (Lt z)⁻¹ := by
    apply mul_left_cancel₀ u
    rw [mul_left_comm, ← rate_inv g hz.1, mul_inv_cancel₀ u, mul_inv_cancel₀ w]
  rw [← mul_assoc (rate _ _), ← mul_assoc (rate _ _), e]
  field_simp
  ring

variable [ArcTheory] [IntegrationTheory]

omit h in
lemma col_lift (i) : (d.col i).Lift Z := p.span.response_lift _ _

lemma slow_integral (hz : z ∈ Icc 0 Z) (i) :
    integralZ (boxZ 0 z) (fun y => (d.col i).h y 1 * f₀ x y i) = x z (i, 1) / Lt z := by
  have v : LiftsOn (fun y => (Lt y)⁻¹) (Icc 0 Z) := by
    simp only [Lt, inv_div]
    exact (sin_gloss.div chi_gloss (fun _ hy => (p.span.site hy).chi_pos.ne')).lift
  have f : LiftsOn (fun y => x y (i, 1) / Lt y) (Icc 0 Z) := by
    simp only [div_eq_mul_inv]
    exact (h.lift.apply _).mul v
  have g : LiftsOn (fun y => (d.col i).h y 1 * f₀ x y i) (Icc 0 Z) :=
    ((col_lift p i).h.apply 1).mul (h.lift.apply _)
  have k := uIcc_subset_Icc p.span.lower hz
  rw [integralZ_eq_sub (f.mono k) (g.mono k)
    (fun _ hy => path_slow p h (uIoo_sub hz hy) i)]
  simp [Lt]

variable (ha : 0 ≤ a)
include ha

lemma fast_integral (hz : z ∈ Icc 0 Z) (i) :
    integralZ (boxZ 0 z) (fun y => (d.col i).h y 0 * d.f₁ T x y i) = x z (i, 2) := by
  have g := ((col_lift p i).h.apply 0).mul (h.lift₁.apply i)
  have k := uIcc_subset_Icc p.span.lower hz
  rw [integralZ_eq_sub ((h.lift.apply (i, 2)).mono k) (g.mono k)
    (fun _ hy => path_fast p h (uIoo_sub hz hy) i), h.early _ p.span.lower ha]
  simp

def message (d : Desk V) (T) (x) (i) :=
  (d.col i).say (fun y => f₀ x y i) (fun y => d.f₁ T x y i)

lemma say_eq (hz : z ∈ Ioc 0 Z) (i) :
    d.message T x i z =
      (x z (i, 0) • (d.col i).c z + x z (i, 1) • (d.col i).A z 1 + x z (i, 2) • (d.col i).B z 0) +
      d.knob z i (ask T z, x z) • (d.col i).b z := by
  have y := Ioc_subset_Icc_self hz
  have e₁ : (d.col i).A z 0 = 0 := rfl
  have e₂ : (d.col i).B z 1 = 0 := rfl
  have u := ((p.span.site y).Lt_pos hz.1).ne'
  rw [message, Kernel.say, Fin.sum_univ_two, e₁, e₂, smul_zero, smul_zero,
    slow_integral p h y, fast_integral p h ha y, mul_div_cancel₀ _ u, f₁, mul_div_cancel_left₀ _ u, f₀]
  abel

lemma say_sum (hz : z ∈ Ioc 0 Z) :
    ∑ i, d.message T x i z = ask T z := by
  simp_rw [say_eq p h ha hz, knob_apply]
  have y := Ioc_subset_Icc_self hz
  have hy : (ask T z).IsSymm := (p.symm z y).smul _
  rw [Finset.sum_add_distrib, ← echo_apply, d.dial_total (p.span.site p.span.lower)
    (p.span.site y) p.polar (hy.sub (d.echo_sym z (x z)))]
  exact add_sub_cancel _ _

attribute [local instance] makeKernelData

theorem path_fill :
    Fill Z a d.t d.sl T (f₀ x) (d.f₁ T x) where
  early z hz e := d.widths_zero T (p.early z hz e) (h.early z hz e)
  silent t z hz := d.widths_zero T (t z hz) (h.silent t z hz)
  der z hz := path_der p h hz
  eqn z hz := by
    change T z = _ • ∑ i, d.message T x i z
    have g := p.span.site (Ioc_subset_Icc_self hz)
    have e : z.sin ^ 2 / Lt z ^ 2 * (Lt z ^ 2 / z.sin ^ 2) = 1 := by
      field_simp [(g.Lt_pos hz.1).ne', (g.sin_pos hz.1).ne']
    rw [say_sum p h ha hz, ask, smul_smul, e, one_smul]

end Desk

/-! ## Lipschitz cost from coefficient bounds -/

/-- Feed coordinate indices, independent of zoom. -/
abbrev Ticket (V : Type) :=
  ((_ : Fin 2) × (_ : Fin 2) × Unit) ⊕ ((_ : Index V) × Unit)

def key (i : Ticket V) : Feed V := Cart.unit i

lemma key_coord_bound (i j : Ticket V) : |Cart.coord (key i) j| ≤ 1 := by
  classical
  rw [key, Cart.coord_unit, Pi.single_apply]
  split <;> simp

lemma key_entry (i : Ticket V) (j k) : |(key i).1 j k| ≤ 1 :=
  key_coord_bound i (.inl ⟨j, k, ()⟩)

lemma key_slot (i : Ticket V) (j) : |(key i).2 j| ≤ 1 :=
  key_coord_bound i (.inr ⟨j, ()⟩)

lemma key_expand (L : Feed V →ₗ[K] K) (x : Feed V) :
    ∑ i : Ticket V, Cart.coord x i * L (key i) = L x := by
  let : Fintype (Cart.Index (Feed V)) := inferInstanceAs (Fintype (Ticket V))
  have h := congrArg L (Cart.sum_coord x)
  rw [map_sum] at h
  simp only [map_smul] at h
  exact h

lemma rate_bound (h : Site t z) (hz : 0 < z) (hD : |t.D z| ≤ N) :
    |(rate t z)⁻¹| ≤ N * (1 / z + 1 / chi z) := by
  have hp := h.chi_pos
  have hs := h.sin_pos hz
  have hi := K.pi_pos
  rw [rate, inv_div, abs_div, abs_of_pos (mul_pos hp hs)]
  calc
    _ ≤ (N : K) / (chi z * (2 / K.pi * z)) := div_le_div₀ (by positivity) hD (by positivity)
      (mul_le_mul_of_nonneg_left (sin_lower hz hp) hp.le)
    _ = _ := by
      field_simp
      unfold chi
      ring

section
variable [GenericTheory]

lemma size_state {x : State V} {B} :
    Cart.size x ≤ B ↔ 0 ≤ B ∧ ∀ i, |x i| ≤ B := by
  rw [Cart.size_le_iff]
  refine and_congr_right (fun _ => ⟨fun h i => h ⟨i, ()⟩, fun h i => h i.1⟩)

lemma coord_state_bound (x : State V) (i : Ticket V) :
    |Cart.coord ((0, x) : Feed V) i| ≤ Cart.size x := by
  rcases i with (⟨j, k, ⟨⟩⟩|⟨j, ⟨⟩⟩)
  · change |(0 : K)| ≤ _
    rw [abs_zero]; exact Cart.size_nonneg _
  · exact (size_state.mp (le_refl (Cart.size x))).2 j

lemma key_state_bound (L : Feed V →ₗ[K] K) (x : State V)
    (b : ℕ) (h : ∀ i, |L (key i)| ≤ b) :
    |L (0, x)| ≤ Fintype.card (Ticket V) * (Cart.size x * b) := by
  rw [← key_expand]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun i _ => by
    rw [abs_mul]
    exact mul_le_mul (coord_state_bound x _) (h i) (abs_nonneg _) (Cart.size_nonneg _))

def bill (V : Type) [Fintype V] (N b : ℕ) :=
  2 * N * Fintype.card (Ticket V) * b

lemma Desk.field_lip (d : Desk V) (T) (h : Site d.t z) (hz : 0 < z)
    (hD : |d.t.D z| ≤ N) (b : ℕ) (hb : ∀ i j, |d.step z i (key j)| ≤ b)
    (x y : State V) :
    Cart.size (d.field T z x - d.field T z y) ≤
      (bill V N b / z + bill V N b / chi z) / 2 * Cart.size (x - y) := by
  have hs := Cart.size_nonneg (x - y)
  have p := h.chi_pos
  refine size_state.mpr ⟨by positivity, fun i => ?_⟩
  rw [Pi.sub_apply, Desk.field, Desk.field, ← mul_sub, ← map_sub, Prod.mk_sub_mk, sub_self, abs_mul]
  apply (mul_le_mul (rate_bound h hz hD) (key_state_bound _ _ b (hb i))
    (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by unfold bill; push_cast; ring)

end

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Ext.G.Cubic.Plane.Score.Ruler
