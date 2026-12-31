module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom.Motion
import OAI.MathematicalPhysics.NewtonianGravity.Turn
import OAI.MathematicalPhysics.NewtonianGravity.Est
import OAI.MathematicalPhysics.NewtonianGravity.TriplePass
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
open Triple Real Filter
open scoped Topology

/-! ## Normalized equations -/

/-- Pair generator for eigenvalue k of the normalized constrained Hessian. -/
def gen (k v : ℝ) (z : Pair) : Pair :=
  (-(3/2 * v) * z.1 + 2 * z.2, (k-1) * z.1 + 3/2 * v * z.2)

/-- Coupled planar generator. -/
def coupled (k₁ k₂ v r : ℝ) (z : W) : W :=
  (gen k₂ v z.1 - (2*r) • z.2,
   gen k₁ v z.2 + (2*r) • z.1)

/-- Pair normalization. -/
def normPair (b : ℝ) (z : Pair) : Pair :=
  (z.1, z.2 / b)

def weighted (b ρ : ℝ) (z : Pair) : Pair :=
  √ρ • normPair b z

def weightedW (b ρ : ℝ) (z : W) : W :=
  (weighted b ρ z.1, weighted b ρ z.2)

variable {d : ℕ}

/-- Endpoint variation reads as z. -/
def Reads (ρ : ℝ) (f : Q d) (x : Pt d) (z : Pair) : Prop :=
  pairing d f x.1 = ρ^2 * z.1 ∧ pairing d f x.2 = ρ⁻¹ * z.2

namespace Track
variable (P : Track)

def Solution (o : PFrame) (z : ℝ → W) : Prop :=
  ∀ t, HasDerivAt z (coupled o.k₁ o.k₂ (P.V t) (P.S t) (z t)) t

/-! ## Evolution of the weights -/

def scale (t : ℝ) : ℝ := P.R t * √(P.R t)

def scaleK (b t : ℝ) : ℝ := P.scale t / b

def proj (b t : ℝ) (f : Q d) (x : Pt d) : Pair :=
  ((P.scale t)⁻¹ * pairing d f x.1, P.scaleK b t * pairing d f x.2)

variable {P} {o : PFrame} {h j a b t ρ k : ℝ} {i : Lift d}

section
variable (C : P.Complete b h j)
include C

private lemma scale_pos : 0 < P.scale t :=
  mul_pos (C.reg t).pos (sqrt_pos.2 (C.reg t).pos)

private lemma scale_sq : (P.scale t)^2 = (P.R t)^3 := by
  rw [scale, mul_pow, sq_sqrt (C.reg t).pos.le, pow_succ _ 2]

private lemma d_scale : HasDerivAt P.scale (3/2 * P.V t * P.scale t) t := by
  have hR := (C.reg t).dR
  rw [C.one, one_mul] at hR
  refine (hR.mul (hR.sqrt (C.reg t).pos.ne')).congr_deriv ?_
  rw [scale]
  est [(C.reg t).pos]

private lemma d_inv : HasDerivAt (fun x => (P.scale x)⁻¹)
    (-(3/2 * P.V t) * (P.scale t)⁻¹) t := by
  have hp : P.scale t ≠ 0 := (scale_pos C).ne'
  exact ((d_scale C).inv hp).congr_deriv (by field_simp)

private lemma d_scaleK : HasDerivAt (P.scaleK b)
    (3/2 * P.V t * P.scaleK b t) t :=
  ((d_scale C).div_const b).congr_deriv (mul_div_assoc ..)

private lemma rate_div_scale :
    (P.scale t)⁻¹ * (P.rate b t).1 = 2 * P.scaleK b t := by
  rw [rate, C.one, one_smul, scaleK]
  dsimp only
  have hp : P.scale t ≠ 0 := (scale_pos C).ne'
  rw [← scale_sq C]
  field_simp

end

private lemma scaleK_accel (C : P.Complete o.b h j) (ho : o.Good) (k : ℝ) :
    P.scaleK o.b t * (P.rate o.b t).1 * (o.U * (k-1) / P.R t ^ 6) =
      (k-1) * (P.scale t)⁻¹ := by
  have hp : P.scale t ≠ 0 := (scale_pos C).ne'
  have hb := ho.b_pos
  have hu : o.U = o.b ^ 2 / 2 := by rw [ho.b_sq, mul_div_cancel_left₀ _ two_ne_zero]
  rw [rate, C.one, one_smul, scaleK, hu]
  dsimp only
  rw [show (6 : ℕ) = 3*2 from rfl, pow_mul, ← scale_sq C]
  field_simp

/-! ## Evolution of projections -/

private lemma d_pair {f v : ℝ → Q d} {f' v' : Q d}
    (hf : HasDerivAt f f' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun x => pairing d (f x) (v x))
      (pairing d (f t) v' + pairing d f' (v t)) t :=
  ContinuousLinearMap.hasDerivAt_of_bilinear (fun _ => hf) (fun _ => hv)

private lemma pair_smul (c : ℝ) (v w : Q d) :
    pairing d (c • v) w = c * pairing d v w := by
  rw [map_smul]
  rfl

/-- Component calculation. Modeling the other component by a scalar Z. -/
private lemma d_comp {f v : ℝ → Q d} {c r s Z : ℝ} {g w : Q d} {A : ℝ → ℝ}
    (hf : HasDerivAt f (c • g) t) (hv : HasDerivAt v (r • w) t)
    (ha : HasDerivAt A (s * A t) t) (hz : A t * r * pairing d (f t) w = Z) :
    HasDerivAt (fun x => A x * pairing d (f x) (v x))
      (s * (A t * pairing d (f t) (v t)) + Z + c * (A t * pairing d g (v t))) t := by
  refine (ha.mul (d_pair hf hv)).congr_deriv ?_
  rw [pair_smul, map_smul, smul_eq_mul, mul_assoc s, mul_add, ← add_assoc,
    ← mul_assoc (A t) r, hz, mul_left_comm _ c]

variable {y : ℝ → Pt d}

/-- Project the variational equation against a (possibly rotating) test. -/
lemma Variation.d_proj (H : P.Variation o i a y) (C : P.Complete o.b h j)
    (ho : o.Good) (hi : IsIso i) {f : ℝ → Q d} (T : P.Test o i a t k (f t))
    {c : ℝ} {g : Q d} (hf : HasDerivAt f (c • g) t) :
    HasDerivAt (fun x => P.proj o.b x (f x) (y x))
      (gen k (P.V t) (P.proj o.b t (f t) (y t)) + c • P.proj o.b t g (y t)) t := by
  let w := fderiv ℝ (Split.A.accel o.m) (P.state o i a t).1 (y t).1
  have dq : HasDerivAt (fun x => (y x).1) ((P.rate o.b t).1 • (y t).2) t := (H t).fst
  have dv : HasDerivAt (fun x => (y x).2) ((P.rate o.b t).1 • w) t := (H t).snd
  have d₁ := d_comp hf dq (d_inv C) (Z := 2 * (P.proj o.b t (f t) (y t)).2) (by
    rw [rate_div_scale C, mul_assoc]; rfl)
  have d₂ := d_comp hf dv (d_scaleK C) (Z := (k-1) * (P.proj o.b t (f t) (y t)).1) (by
    dsimp only [w]
    rw [← Split.pairing_fderiv_accel _ ho.central.pos ((C.reg t).mem ho hi a),
      T.eigen, pair_smul, ← mul_assoc, scaleK_accel C ho, mul_assoc]
    rfl)
  rw [add_comm (3/2 * _ * _)] at d₂
  exact d₁.prodMk d₂

/-- Project at an endpoint, allowing for variation of arrival time. -/
lemma Test.project (C : P.Complete o.b h j) (ho : o.Good) (hi : IsIso i)
    {f : Q d} (T : P.Test o i a t k f) {x v : Pt d} {r : ℝ} {z : Pair}
    (hx : v + r • Split.A.vec o.m (P.state o i a t) = x)
    (hr : P.R t = ρ) (hz : Reads ρ f x z) :
    P.proj o.b t f v = weighted o.b ρ z := by
  subst x ρ
  have hp := (C.reg t).pos
  have hs := sqrt_pos.2 hp
  have hn := T.normal (C.reg t) ho hi
  simp only [Reads, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    map_add, map_smul, hn.1, hn.2, smul_zero, add_zero] at hz
  dsimp only [proj, scaleK, scale, weighted, normPair]
  rw [hz.1, hz.2]
  apply Prod.ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · field_simp
    rw [sq_sqrt hp.le]
  · field_simp

/-- Real and imaginary in-plane tests (longitudinal and transverse). -/
def realTest (P : Track) (o : PFrame) (i : Lift d) (a t : ℝ) : Q d :=
  basis o (P.rot o i a t) (0, 1)

def imagTest (P : Track) (o : PFrame) (i : Lift d) (a t : ℝ) : Q d :=
  basis o (P.rot o i a t) (0, Complex.I)

def projectW (P : Track) (o : PFrame) (i : Lift d) (a t : ℝ) (v : Pt d) : W :=
  (P.proj o.b t (P.imagTest o i a t) v,
   P.proj o.b t (P.realTest o i a t) v)

section
variable (C : P.Complete o.b h j) (ho : o.Good) (hi : IsIso i)
include C ho hi

lemma test_real (a t) : P.Test o i a t o.k₁ (P.realTest o i a t) :=
  (C.reg t).test_in_plane ho hi a (mat_real _)

lemma test_imag (a t) : P.Test o i a t o.k₂ (P.imagTest o i a t) :=
  (C.reg t).test_in_plane ho hi a (mat_imag _)

lemma projectW_solution (H : P.Variation o i a y) :
    P.Solution o (fun t => P.projectW o i a t (y t)) := by
  intro t
  have d₁ : HasDerivAt (P.realTest o i a) ((2*P.S t) • P.imagTest o i a t) t := by
    refine ((C.arc a t).deriv_basis i (0, 1)).congr_deriv ?_
    have he : Complex.I • ((0, 1) : ℂ × ℂ) = (0, Complex.I) := Prod.ext (mul_zero _) (mul_one _)
    rw [C.one, one_mul, he]
    rfl
  have d₂ : HasDerivAt (P.imagTest o i a) ((-(2*P.S t)) • P.realTest o i a t) t := by
    refine ((C.arc a t).deriv_basis i (0, Complex.I)).congr_deriv ?_
    have he : Complex.I • ((0, Complex.I) : ℂ × ℂ) = -(0, 1) :=
      Prod.ext ((mul_zero _).trans neg_zero.symm) Complex.I_mul_I
    rw [C.one, one_mul, he, map_neg, smul_neg, neg_smul]
    rfl
  have h₁ := H.d_proj C ho hi (test_real C ho hi a t) d₁
  have h₂ := H.d_proj C ho hi (test_imag C ho hi a t) d₂
  rw [neg_smul, ← sub_eq_add_neg] at h₂
  exact h₂.prodMk h₁

lemma projectW_end {x v : Pt d} {r : ℝ} {z : W}
    (hx : v + r • Split.A.vec o.m (P.state o i a t) = x) (hr : P.R t = ρ)
    (h₁ : Reads ρ (P.realTest o i a t) x z.2)
    (h₂ : Reads ρ (P.imagTest o i a t) x z.1) :
    P.projectW o i a t v = weightedW o.b ρ z :=
  Prod.ext ((test_imag C ho hi a t).project C ho hi hx hr h₂)
    ((test_real C ho hi a t).project C ho hi hx hr h₁)

end

/-! ## Reading at planar endpoints -/

private lemma diff_rotate {q : ℝ → Q 2} {θ : ℝ → ℝ} (ho : o.Good)
    (hq : DifferentiableAt ℝ q 0) (hθ : DifferentiableAt ℝ θ 0) :
    DifferentiableAt ℝ (fun r => mapQ (azimuth 2 (θ r)) (q r)) 0 := by
  have hp := o.pull.differentiableAt.comp (0 : ℝ) hq
  have he := (hθ.hasDerivAt.ofReal_comp.mul_const Complex.I).cexp.differentiableAt
  have hg := o.push.differentiableAt.comp (0 : ℝ) (he.fun_smul hp)
  refine hg.congr_of_eventuallyEq (.of_forall fun r => ?_)
  dsimp only [Function.comp_apply]
  rw [← o.azimuth_push, ho.central.unitary.push_pull]

variable {s s' : Side}

/-- Endpoint at a cut and a specified yaw. -/
private def cutYaw (o : PFrame) (s : Side) (ρ h j : ℝ) (z : W) (θ : ℝ) : Pt 2 :=
  mapPt (azimuth 2 θ) (o.cut s ρ h j z)

private lemma diff_cutYaw (ho : o.Good) (s : Side) {z : ℝ → W} {θ : ℝ → ℝ}
    (hz : DifferentiableAt ℝ z 0) (hθ : DifferentiableAt ℝ θ 0)
    (hon : o.On ρ h j (z 0)) :
    DifferentiableAt ℝ (fun r => cutYaw o s ρ h j (z r) (θ r)) 0 := by
  have harg : DifferentiableAt ℝ (fun r => (ρ, h, j, z r)) 0 :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk
      ((differentiableAt_const _).prodMk hz))
  have hd := (ho.analytic_cut s hon).differentiableAt.comp (0 : ℝ) harg
  dsimp only [Function.comp_def] at hd
  have h1 := diff_rotate ho hd.fst hθ
  have h2 := diff_rotate ho hd.snd hθ
  have hv := h1.prodMk h2
  exact hv

private def probe (o : PFrame) (θ : ℝ) (w : ℂ) : Q 2 :=
  basis o (plane 1 θ) (0, w)

/-- A moving yaw is irrelevant when testing at zero shape component. -/
private lemma move {θ : ℝ → ℝ} (hθ : DifferentiableAt ℝ θ 0)
    {q : ℝ → Q 2} {u : ℝ → ℂ} {dq : Q 2} {du : ℂ} {c : ℝ}
    (hq : HasDerivAt q dq 0) (hu : HasDerivAt u du 0) (h0 : u 0 = 0)
    (he : ∀ r w, pairing 2 (probe o (θ r) w) (q r) = c * inner ℝ w (u r)) (w : ℂ) :
    pairing 2 (probe o (θ 0) w) dq = c * inner ℝ w du := by
  have hf : HasDerivAt (fun r => probe o (θ r) w)
      (deriv θ 0 • probe o (θ 0) (Complex.I*w)) 0 := by
    refine (basis_deriv o 1 hθ.hasDerivAt (0, w)).congr_deriv ?_
    have e : Complex.I • ((0, w) : ℂ × ℂ) = (0, Complex.I*w) :=
      Prod.ext (mul_zero _) rfl
    rw [e]
    rfl
  have hd := d_pair hf hq
  rw [pair_smul, he 0, h0, inner_zero_right, mul_zero, mul_zero, add_zero] at hd
  have hr : HasDerivAt (fun r => inner ℝ w (u r)) (inner ℝ w du) 0 :=
    (innerSL ℝ w).hasFDerivAt.comp_hasDerivAt 0 hu
  exact hd.unique ((hr.const_mul c).congr_of_eventuallyEq (.of_forall fun r => he r w))

private lemma probe_axis (ho : o.Good) (θ c : ℝ) (x y w : ℂ) :
    pairing 2 (probe o θ w) (mapQ (azimuth 2 θ) (c • o.push (x, y))) =
      c * inner ℝ w y := by
  change pairing 2 (mapQ (azimuth 2 θ) (o.push (0, w))) _ = _
  rw [pairing_mapQ (yaw_iso _), map_smul, ho.central.unitary.pairing_push,
    inner_zero_left, zero_add]
  rfl

private lemma move_cut (ho : o.Good) {θ : ℝ → ℝ} (hθ : DifferentiableAt ℝ θ 0)
    {z : ℝ → W} {dz : W} (hz : HasDerivAt z dz 0) (h0 : z 0 = 0)
    {x : Pt 2} (hx : HasDerivAt (fun r => cutYaw o s ρ h j (z r) (θ r)) x 0) (w : ℂ) :
    Reads ρ (probe o (θ 0) w) x (inner ℝ w dz.w, inner ℝ w dz.p) := by
  have hw : HasDerivAt (fun r => (z r).w) dz.w 0 :=
    W.wL.hasFDerivAt.comp_hasDerivAt 0 hz
  have hp : HasDerivAt (fun r => (z r).p) dz.p 0 :=
    W.pL.hasFDerivAt.comp_hasDerivAt 0 hz
  refine ⟨move hθ hx.fst hw ?_ (fun r w => ?_) w, move hθ hx.snd hp ?_ (fun r w => ?_) w⟩
  · rw [h0]; rfl
  · exact probe_axis ho _ _ _ _ _
  · rw [h0]; rfl
  · exact probe_axis ho _ _ _ _ _

private lemma Reg.planar_end (D : P.Reg o.b h j t) (ho : o.Good) (c : P.Cut t s ρ)
    {θ : ℝ → ℝ} (hθ : DifferentiableAt ℝ θ 0) (e : θ 0 = (P.fee o.b a t).2)
    {z : ℝ → W} {dz : W} (hz : HasDerivAt z dz 0) (h0 : z 0 = 0) :
    let g := fun r => cutYaw o s ρ h j (z r) (θ r)
    g 0 = P.state o 1 a t ∧
    ∃ x, HasDerivAt g x 0 ∧
      Reads ρ (P.realTest o 1 a t) x dz.2 ∧ Reads ρ (P.imagTest o 1 a t) x dz.1 := by
  have hon : o.On ρ h j (z 0) := h0.symm ▸ (D.radial c).on ho
  have hd := (diff_cutYaw ho s hz.differentiableAt hθ hon).hasDerivAt
  refine ⟨?_, _, hd, ?_⟩
  · dsimp only
    rw [h0, e, D.state_eq ho c]
    rfl
  have h1 (w : ℂ) : inner ℝ 1 w = w.re := by rw [← re_conj_mul, map_one, one_mul]
  have h2 (w : ℂ) : inner ℝ Complex.I w = w.im := by
    rw [← re_conj_mul, Complex.conj_I, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg]
  have hL := move_cut ho hθ hz h0 hd 1
  have hT := move_cut ho hθ hz h0 hd Complex.I
  rw [h1, h1] at hL
  rw [h2, h2] at hT
  rw [realTest, imagTest, rot, ← e]
  exact ⟨hL, hT⟩

private lemma cutYaw_zero (o : PFrame) (s : Side) (ρ h j : ℝ) (z : W) :
    cutYaw o s ρ h j z 0 = o.cut s ρ h j z := by
  rw [cutYaw, azimuth_zero]
  rfl

variable {σ : ℝ} {e : Pair}

private lemma planar_across (C : P.Complete o.b h j) (ho : o.Good)
    (D : P.Span o.b h j a t s s' ρ σ e)
    {z w : ℝ → W} {δ : ℝ → Pair} {v v' : W}
    (hz : HasDerivAt z v 0) (hw : HasDerivAt w v' 0) (hd : DifferentiableAt ℝ δ 0)
    (hz0 : z 0 = 0) (hw0 : w 0 = 0) (hd0 : δ 0 = e)
    (hp : ∀ᶠ r in 𝓝 0, Hop o.m h (o.slice s ρ h (j, z r)) (o.slice s' σ h (j, w r)) (δ r)) :
    ∃ y, P.Solution o y ∧ y a = weightedW o.b ρ v ∧ y t = weightedW o.b σ v' := by
  have hi : IsIso (1 : Lift 2) := fun _ => rfl
  have ed : δ 0 = P.fee o.b a t := hd0.trans D.fee.symm
  obtain ⟨e1, x, hx, rx, ix⟩ := (C.reg a).planar_end ho D.source (a := a)
    (differentiableAt_const (0 : ℝ)) (by rw [fee_self]; rfl) hz hz0
  obtain ⟨e2, x', hx', rx', ix'⟩ := (C.reg t).planar_end ho D.target hd.snd
    (congrArg Prod.snd ed) hw hw0
  have H : Joined o.m (P.fee o.b a t).1 (P.state o 1 a a) (P.state o 1 a t) x x' := by
    refine ⟨fun r => (δ r).1,
      fun r => cutYaw o s ρ h j (z r) 0,
      fun r => cutYaw o s' σ h j (w r) (δ r).2,
      congrArg Prod.fst ed, e1, e2, hd.fst, hx, hx',
      hp.mono fun r h => ?_⟩
    dsimp only
    rw [cutYaw_zero]
    exact ((hop_iff ho.central.pos).mp h).1
  obtain ⟨y, hy, ey, r, hr⟩ := C.transfer ho hi H
  refine ⟨_, projectW_solution C ho hi hy,
    projectW_end C ho hi (r := 0) ?_ D.source.radius rx ix,
    projectW_end C ho hi hr D.target.radius rx' ix'⟩
  rw [zero_smul, add_zero]
  exact ey

lemma transition (C : P.Complete o.b h j) (ho : o.Good)
    (D : P.Span o.b h j a t s s' ρ σ e)
    {F δ} (hF : Transition o s s' h j ρ σ e F δ) (z : W) :
    ∃ y, P.Solution o y ∧ y a = weightedW o.b ρ z ∧
      y t = weightedW o.b σ (fderiv ℝ F 0 z) := by
  let v := fun r : ℝ => r • z
  have dv : HasDerivAt v z 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const z).congr_deriv (one_smul _ _)
  have ev : v 0 = 0 := zero_smul _ _
  refine planar_across C ho D dv
    (hF.diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 dv ev.symm)
    (hF.fee_diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 dv ev.symm).differentiableAt
    ev ((congrArg F ev).trans hF.zero) ((congrArg δ ev).trans hF.fee_zero) ?_
  have vt : Tendsto v (𝓝 0) (𝓝 0) := by rw [← ev]; exact dv.continuousAt
  exact vt.eventually hF.hop

end Track

/-! ## The radial spectrum -/

/-- Normalized radial equation. -/
def Primary (s : Side) (k : ℝ) (y : ℝ → Pair) : Prop :=
  ∀ t, HasDerivAt y (gen k (s.time 1) (y t)) t

variable {s : Side} {k : ℝ} {y : ℝ → Pair}

lemma gen_primary_saddle (s : Side) (hk : -1/8 < k) (z : Pair) :
    saddle s 1 k (gen k (s.time 1) z) =
      (s.time (μ k) * (saddle s 1 k z).1,
       -s.time (μ k) * (saddle s 1 k z).2) := by
  obtain ⟨x, rfl⟩ := (saddle s 1 k).symm.surjective z
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply (saddle s 1 k).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,
    saddle_symm_apply s zero_lt_one hk, saddle_symm_apply s zero_lt_one hk,
    ← time_one s (μ k)]
  have hs : (s.time 1)^2 = 1 := (time_sq ..).trans (one_pow _)
  dsimp only [gen]
  congr 1
  · est
  · est [hs, μ_sq hk]

lemma gen_primary_center (s : Side) (hk : k < -1/8) (z : Pair) :
    center s 1 k (gen k (s.time 1) z) =
      s.time (freq k) * Complex.I * center s 1 k z := by
  obtain ⟨x, rfl⟩ := (center s 1 k).symm.surjective z
  rw [ContinuousLinearEquiv.apply_symm_apply]
  apply (center s 1 k).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply,
    center_symm_apply s zero_lt_one hk, center_symm_apply s zero_lt_one hk,
    ← time_one s (freq k), mul_assoc (_ : ℂ)]
  have hs : (s.time 1)^2 = 1 := (time_sq ..).trans (one_pow _)
  rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.I_mul_re, Complex.I_mul_im]
  dsimp only [gen]
  congr 1
  · est
  · est [hs, freq_sq hk]

private lemma integrate_cexp {f : ℝ → ℂ} {c : ℂ}
    (hf : ∀ t, HasDerivAt f (c * f t) t) (t : ℝ) :
    f t = Complex.exp (t * c) * f 0 := by
  let g := fun t : ℝ => Complex.exp (t * (-c)) * f t
  have hd t : HasDerivAt g 0 t := by
    refine (((hasDerivAt_id' t).ofReal_comp.mul_const (-c)).cexp.mul (hf t)).congr_deriv ?_
    rw [Complex.ofReal_one, one_mul, mul_assoc, neg_mul, mul_neg, neg_add_cancel]
  have h := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt)
    (fun x => (hd x).deriv) 0 t
  dsimp only [g] at h
  rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h
  rw [h, ← mul_assoc, ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero, one_mul]

private lemma integrate_exp {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ t, HasDerivAt f (c * f t) t) (t : ℝ) :
    f t = exp (t * c) * f 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_mul]
  exact integrate_cexp (f := fun x => (f x : ℂ))
    (fun t => (hf t).ofReal_comp.congr_deriv (Complex.ofReal_mul ..)) t

private lemma sign_cancel (s : Side) (x y : ℝ) : s.time x * s.time y = y * x := by
  rw [mul_comm y x]
  cases s
  · rfl
  · exact neg_mul_neg x y

lemma Primary.as_center (hy : Primary s k y) (hk : k < -1/8) (t : ℝ) :
    center s 1 k (y (s.time t)) =
      Complex.exp (↑(freq k * t) * Complex.I) * center s 1 k (y 0) := by
  rw [← sign_cancel s t, Complex.ofReal_mul, mul_assoc]
  exact integrate_cexp (f := fun t => center s 1 k (y t))
    (fun t => ((center s 1 k).hasFDerivAt.comp_hasDerivAt t (hy t)).congr_deriv
      (gen_primary_center s hk _)) _

lemma Primary.period (hy : Primary s k y) (hk : k < -1/8) {t : ℝ}
    (ht : freq k * t = 2 * π) : y (s.time t) = y 0 := by
  apply (center s 1 k).injective
  rw [hy.as_center hk, ht, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.exp_two_pi_mul_I, one_mul]

lemma Primary.as_saddle (hy : Primary s k y) (hk : -1/8 < k) (t : ℝ) :
    saddle s 1 k (y (s.time t)) =
      (exp (μ k * t) * (saddle s 1 k (y 0)).1,
       exp (-μ k * t) * (saddle s 1 k (y 0)).2) := by
  have d t := ((saddle s 1 k).hasFDerivAt.comp_hasDerivAt t (hy t)).congr_deriv
    (gen_primary_saddle s hk _)
  rw [neg_mul, ← sign_cancel s t, ← mul_neg]
  exact Prod.ext
    (integrate_exp (f := fun t => (saddle s 1 k (y t)).1) (fun t => (d t).fst) _)
    (integrate_exp (f := fun t => (saddle s 1 k (y t)).2) (fun t => (d t).snd) _)

section
variable {b ρ σ t : ℝ}

private lemma signed_half (s : Side) (b : ℝ) :
    b * (s.time 1 / 2) = s.time b / 2 := by
  rw [← mul_div_assoc, mul_comm b, time_one]

lemma saddle_normPair (s : Side) (hb : 0 < b) (hk : -1/8 < k) (z : Pair) :
    saddle s 1 k (normPair b z) = saddle s b k z := by
  rw [saddle_apply s zero_lt_one hk, saddle_apply s hb hk]
  dsimp only [normPair]
  rw [div_div (_ : ℝ) b, signed_half]

lemma center_normPair (s : Side) (hb : 0 < b) (hk : k < -1/8) (z : Pair) :
    center s 1 k (normPair b z) = center s b k z := by
  rw [center_apply s zero_lt_one hk, center_apply s hb hk]
  dsimp only [normPair]
  rw [div_div (_ : ℝ) b, signed_half]

private lemma shift (hρ : 0 < ρ) (hσ : σ = ρ * exp t) :
    √σ * exp (-t/2) = √ρ := by
  have sqrt_exp : √(exp t) = exp (t/2) :=
    (sqrt_eq_iff_eq_sq (exp_pos _).le (exp_pos _).le).2
      (by rw [sq, ← exp_add, add_halves])
  rw [hσ, sqrt_mul hρ.le, sqrt_exp, mul_assoc, ← exp_add, neg_div, add_neg_cancel,
    exp_zero, mul_one]

private lemma rescale (hρ : 0 < ρ) (hσ : σ = ρ * exp t) (u v : ℝ) :
    √σ * (exp ((u-1/2)*t)*v) = exp (u*t) * (√ρ * v) := by
  rw [show (u-1/2)*t = u*t + -t/2 by est, exp_add, mul_assoc (exp _),
    mul_left_comm, ← mul_assoc (√σ), shift hρ hσ]

lemma Primary.transport (hy : Primary s k y) (hb : 0 < b) (hρ : 0 < ρ)
    (hσ : σ = ρ * exp t) {z z' : Pair} (hz : y 0 = weighted b ρ z)
    (hz' : y (s.time t) = weighted b σ z') :
    Transport s b k t z z' := by
  have hp : √σ ≠ 0 := by rw [hσ]; exact (sqrt_pos.2 (mul_pos hρ (exp_pos _))).ne'
  constructor
  · intro hk
    apply (smul_right_inj hp).mp
    rw [← saddle_normPair _ hb hk z', ← map_smul, ← weighted, ← hz',
      hy.as_saddle hk, hz, weighted, map_smul, saddle_normPair _ hb hk]
    exact Prod.ext (rescale hρ hσ _ _).symm (rescale hρ hσ _ _).symm
  · intro hk
    apply (smul_right_inj hp).mp
    rw [← center_normPair _ hb hk z', ← map_smul, ← weighted, ← hz',
      hy.as_center hk, hz, weighted, map_smul, center_normPair _ hb hk,
      ← mul_smul, shift hρ hσ, mul_smul_comm]

lemma Track.Solution.line_primary {o : PFrame} {z : ℝ → W}
    (h : (Track.line s ρ).Solution o z) :
    Primary s o.k₂ (fun t => (z t).1) ∧ Primary s o.k₁ (fun t => (z t).2) := by
  simp only [Solution, Track.line, coupled, mul_zero, zero_smul, add_zero, sub_zero] at h
  exact ⟨fun t => (h t).fst, fun t => (h t).snd⟩

/-- Linearization of a radial step. -/
lemma Transition.linear {o : PFrame} (ho : o.Good) (hρ : 0 < ρ)
    (hσ : σ = ρ * exp t) {F δ}
    (hF : Transition o s s 0 0 ρ σ (radialFee s o.b 0 0 ρ σ) F δ) (z : W) :
    Transport s o.b o.k₂ t z.1 (fderiv ℝ F 0 z).1 ∧
    Transport s o.b o.k₁ t z.2 (fderiv ℝ F 0 z).2 := by
  have hb := ho.b_pos
  obtain ⟨y, hy, ha, ht⟩ := Track.transition (Track.line_complete s hb hρ) ho
    (Track.line_span s hb hρ hσ) hF z
  exact ⟨hy.line_primary.1.transport hb hρ hσ (congrArg Prod.fst ha) (congrArg Prod.fst ht),
    hy.line_primary.2.transport hb hρ hσ (congrArg Prod.snd ha) (congrArg Prod.snd ht)⟩

end

end OAI.MathematicalPhysics.NewtonianGravity.Two.Euler.Hom
