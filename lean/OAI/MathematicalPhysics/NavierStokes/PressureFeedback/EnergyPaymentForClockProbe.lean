module

public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Orr.Schedule
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.TriGram
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.Energy
public import OAI.MathematicalPhysics.NavierStokes.PressureFeedback.Stroke.AxialAlgebra
public import OAI.Analysis.AsymptoticField.Param
public import OAI.Analysis.AsymptoticField.MatrixCD
public import OAI.Analysis.AsymptoticField.NI
import OAI.Analysis.AsymptoticField.Integral
import OAI.Analysis.AsymptoticField.Regular

/-!
# Energy payment for clock-probe (Paper III §RO.p1)

Work along a Seat — a history of a moving frame.
* Compute the angular velocity of the orthonormal axes
  and evolution of the shape, in entries of the gradient in those axes.
* `Seat.Good.mismatch`: pay the one remaining unknown in-plane entry
  (equivalently, the trace) by a scalar energy ODE. We give an exact
  identity for arbitrary targets, useful for estimates when energy isn't
  paid exactly or the tensor isn't exactly planar.
* `Seat.Good.passed`: passing a probe through a clock stroke pays
  energy; its column and inlet trace come from a squared Lorentzian,
  so uniqueness identifies the whole tensor response.
-/

open scoped OAI.Analysis.NormEstimates

namespace OAI.MathematicalPhysics.NavierStokes

@[expose] public noncomputable section

namespace PressureFeedback.Orr

open Analysis.AsymptoticField MovingDomain Set Matrix
open scoped FastCol Matrix.Norms.Elementwise

variable [Scale]

lemma _root_.OAI.MathematicalPhysics.NavierStokes.PressureFeedback.GramTriple.shape_Q_inv
    (v : GramTriple) :
    v.shape.Q = v.q⁻¹ ^ 2 := by rw [inv_pow, GramTriple.q_sq]; rfl

namespace Seat

variable {D : Set 𝓡} {a t : 𝓡} {s : Seat}

/-! ## Smoothness -/

namespace Good
variable (h : s.Good D)
include h

lemma Q_pos {t} (ht : t ∈ D) : 0 < (s.shape t).Q := (h.valid _ ht).shape_pos.1

lemma D_pos {t} (ht : t ∈ D) : 0 < (s.shape t).D := (h.valid _ ht).shape_pos.2

lemma r_pos {t} (ht : t ∈ D) : 0 < (s.shape t).r := div_pos (h.Q_pos ht) (h.D_pos ht)

lemma shape : RegularOn s.shape D :=
  GramTriple.reg_shape.comp h.reg (fun _ ht => h.valid _ ht)

lemma r : RegularOn (fun t => (s.shape t).r) D :=
  h.shape.fst.fst.div h.shape.snd (fun _ ht => (h.D_pos ht).ne')

lemma hat : RegularOn (fun t => (s.frame t).hat) D :=
  GramTriple.reg_hat.comp h.reg (fun _ ht => h.valid _ ht)

lemma X : RegularOn s.X D := h.hat.fst.fst

lemma N : RegularOn s.N D := h.hat.fst.snd

lemma time : RegularOn s.time D :=
  h.shape.fst.fst.intervalIntegral_right h.open' h.ord h.launch

lemma time_deriv {t} (ht : t ∈ D) : HasDerivAt s.time (s.shape t).Q t :=
  (hasDerivWithinAt_intervalIntegral h.ord h.shape.fst.fst.ni h.launch ht).hasDerivAt
    (h.open'.mem_nhds ht)

lemma elapsed {a b} (ha : a ∈ D) (hb : b ∈ D) :
    s.time b - s.time a = intervalIntegral a b fun t => (s.shape t).Q :=
  sub_eq_iff_eq_add'.mpr (h.shape.fst.fst.ni.intervalIntegral_adjacent h.ord h.launch ha hb).symm

lemma time_strict : StrictMonoOn s.time D := by
  intro a ha b hb e
  rw [← sub_pos, h.elapsed ha hb]
  have sub := h.ord.out ha hb
  exact intervalIntegral_pos e (h.shape.fst.fst.ni.mono sub) (fun _ hx => (h.Q_pos (sub hx)).le)
    ⟨a, left_mem_Icc.mpr e.le, h.Q_pos ha⟩

lemma time_mono : MonotoneOn s.time D := h.time_strict.monotoneOn

lemma time_lower {a b} (ha : a ∈ D) (hb : b ∈ D) {C : ℝ} (hc : 0 ≤ C)
    (hl : ∀ t ∈ uIcc a b, 1 ≤ C * ‖(s.shape t).Q‖) :
    ‖b - a‖ ≤ C * ‖s.time b - s.time a‖ := by
  have sub := h.ord.uIcc_subset ha hb
  rw [h.elapsed ha hb, ← show intervalIntegral a b (fun _ => (1 : 𝓡)) = b - a by simp]
  exact norm_intervalIntegral_le_norm_intervalIntegral (.const _) (h.shape.fst.fst.ni.mono sub)
    (fun _ ht => (h.Q_pos (sub ht)).le) hc (by simpa)

lemma kernel : RegularOn (fun z : 𝓡 × 𝓡 × 𝓡 => s.kernel z.2.1 z.2.2 z.1)
    (D ×ˢ univ) := by
  have ht : MapsTo Prod.fst (D ×ˢ (univ : Set (𝓡 × 𝓡))) D := fun _ hz => hz.1
  have hq := h.shape.comp RegularOn.id.fst ht
  have hr := h.r.comp RegularOn.id.fst ht
  have he := (hq.fst.snd.add (RegularOn.id.snd.fst.mul (h.time.comp RegularOn.id.fst ht))).sub
    RegularOn.id.snd.snd
  have hd := (he.pow 2).add (hr.pow 2)
  refine (hq.fst.fst.div (hd.pow 2) ?_).smul (((hr.pow 2).prod (he.mul hr)).prod hd)
  intro z hz
  have := h.r_pos hz.1
  positivity

section

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace 𝓡 Y]
  {Y₀ : ℕ → Type} [Model Y Y₀]
variable {S : Set Y} {u : Y → 𝓡} {col : Y → 𝓡 × 𝓡}

lemma tensor {tr} (ht : RegularOn u S) (ht' : MapsTo u S D)
    (hc : RegularOn col S) (hq : RegularOn tr S) :
    RegularOn (fun y => s.tensor (u y) (col y) (tr y)) S :=
  have hx := h.X.comp ht ht'
  have hn := h.N.comp ht ht'
  ((hc.fst.smul (hn.vecMulVec hn)).add
    (hc.snd.smul ((hx.vecMulVec hn).add (hn.vecMulVec hx)))).add
    ((hq.sub hc.fst).smul (hx.vecMulVec hx))

lemma integrand (ht : RegularOn u S) (ht' : MapsTo u S D) (hc : RegularOn col S) :
    RegularOn (fun y => s.duct (u y) (col y)) S :=
  ((RegularOn.const _).mul
      ((h.reg_grad.comp ht ht').transpose.matMul (h.tensor ht ht' hc (.const _))).trace).div
    (h.shape.fst.fst.comp ht ht') (fun _ hy => (h.Q_pos (ht' hy)).ne')

end

lemma probe : RegularOn (fun z : 𝓡 × 𝓡 × 𝓡 => s.probe z.2.1 z.2.2 z.1)
    (D ×ˢ univ) := by
  have ht : MapsTo Prod.fst (D ×ˢ (univ : Set (𝓡 × 𝓡))) D := fun _ hz => hz.1
  have hq := h.shape.fst.fst.comp RegularOn.id.fst ht
  refine h.tensor RegularOn.id.fst ht h.kernel.fst (hq.mul (RegularOn.add ?_ ?_))
  · refine RegularOn.div ?_ (.const _) (fun _ _ => (h.Q_pos h.launch).ne')
    have hb := h.kernel.snd.comp
      (S := D ×ˢ (univ : Set (𝓡 × 𝓡))) ((RegularOn.const s.launch).prod RegularOn.id.snd)
      (fun _ _ => ⟨h.launch, trivial⟩)
    exact hb
  · exact (h.integrand RegularOn.id.fst ht h.kernel.fst).intervalIntegral_first
      h.open' isOpen_univ h.ord h.launch

/-! ## Rotation

Express derivatives using only gradient and active geometry:
no need to keep estimates for all three *input* vectors of the frame.

After identifying the spin, skew symmetry suffices to recover
orthonormal axis derivatives. Write in terms of `Z = X ⨯₃ N`
so as not to carry an extra orientation sign in estimates.
-/

variable (ht : t ∈ D)
include ht

lemma evolves : HasRegularDerivAlongAt t 1 s.frame ((s.frame t).push (s.grad t)) := by
  let d := (h.reg.regAt (h.open'.mem_nhds ht)).cdat 1
  have m : HasRegularDerivAlongAt t 1 (fun u => (s.frame u).mat) ((s.frame t).push (s.grad t)).mat :=
    ⟨(d.fst.fst.vecCons (d.fst.snd.vecCons (d.snd.vecCons .vecEmpty))).matrix_of.transpose.reg,
      by rw [h.evolution t ht, GramTriple.push_mat]⟩
  exact ((m.col 0).prod (m.col 1)).prod (m.col 2)

omit h ht in
private lemma expansion (A : AsymptoticMatrix3) (v : AsymptoticVector3) {q : 𝓡} (hq : q ≠ 0) :
    ((A *ᵥ (q • v)) ⬝ᵥ (q • v)) / q = q * (v ⬝ᵥ (A *ᵥ v)) := by
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    mul_div_cancel_left₀ _ hq, dotProduct_comm]

lemma cd_q : HasRegularDerivAlongAt t 1 (fun u => (s.frame u).q)
    ((s.frame t).q * (s.X t ⬝ᵥ (s.grad t *ᵥ s.X t))) :=
  let v := h.valid t ht
  ((v.cd_q _).comp (h.evolves ht)).of_eq (by
    rw [v.hat_X]
    exact expansion _ _ v.q_pos.ne')

lemma cd_D : HasRegularDerivAlongAt t 1 (fun u => (s.frame u).D)
    ((s.frame t).D * ((s.frame t).hat.d ⬝ᵥ (s.grad t *ᵥ (s.frame t).hat.d))) :=
  let v := h.valid t ht
  ((v.cd_D _).comp (h.evolves ht)).of_eq (by
    rw [GramTriple.dD, v.hat_d]
    exact expansion _ _ v.D_pos.ne')

lemma evolves_Q :
    HasRegularDerivAlongAt t 1 (fun u => (s.shape u).Q)
      (-2 * (s.X t ⬝ᵥ (s.grad t *ᵥ s.X t)) * (s.shape t).Q) := by
  simp only [Seat.shape, GramTriple.shape_Q_inv, sq]
  have hq := (h.valid _ ht).q_pos.ne'
  have d := (h.cd_q ht).inv hq
  refine (d.mul d).of_eq ?_
  field_simp
  ring

lemma evolves_η :
    HasRegularDerivAlongAt t 1 (fun u => (s.shape u).η)
      ((s.shape t).r * (s.X t ⬝ᵥ (s.grad t *ᵥ s.N t) + s.N t ⬝ᵥ (s.grad t *ᵥ s.X t))) := by
  refine (((h.valid t ht).cd_shape _).comp (h.evolves ht)).fst.snd.of_eq ?_
  let R := s.frame t
  let A := s.grad t
  have hv : R.Valid := h.valid t ht
  change -(R.xx⁻¹) ^ 2 * R.dxx A * R.xy + R.xx⁻¹ * R.dxy A =
    R.shape.r * (R.hat.x ⬝ᵥ (A *ᵥ R.hat.y) + R.hat.y ⬝ᵥ (A *ᵥ R.hat.x))
  have e : R.xy = R.q ^ 2 * R.shape.η := by
    rw [GramTriple.q_sq]
    exact (mul_inv_cancel_left₀ hv.xx_pos.ne' R.xy).symm
  rw [e, GramTriple.dxx, GramTriple.dxy, ← R.q_sq, hv.hat_X, hv.hat_Y]
  simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm R.hat.x, dotProduct_comm R.hat.y]
  field_simp [hv.q_pos.ne']
  ring

lemma evolves_D :
    let Z := s.X t ⨯₃ s.N t
    HasRegularDerivAlongAt t 1 (fun u => (s.shape u).D) ((s.shape t).D * (Z ⬝ᵥ (s.grad t *ᵥ Z))) := by
  dsimp only
  refine (h.cd_D ht).of_eq ?_
  have hv := h.valid t ht
  rw [show (s.X t ⨯₃ s.N t) = _ from hv.hat_cross]
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_smul, hv.Ω_mul, one_smul]
  rfl

private lemma spin :
    s.N t ⬝ᵥ dirDerivWithin univ 1 s.X t = s.N t ⬝ᵥ (s.grad t *ᵥ s.X t) := by
  have hv := h.valid t ht
  have hd := ((((hv.cd_q _).inv hv.q_pos.ne').smul (hv.cd_X _)).comp (h.evolves ht)).eqn
  let R := s.frame t
  have hx : s.N t ⬝ᵥ R.X = 0 := by
    rw [show R.X = _ from hv.hat_X, dotProduct_smul]
    exact smul_eq_zero.mpr (.inr hv.hat_yx)
  have hy : s.N t ⬝ᵥ R.d = 0 := by
    rw [show R.d = _ from hv.hat_d, dotProduct_smul]
    exact smul_eq_zero.mpr (.inr hv.hat_yd)
  unfold Seat.X
  rw [hd, dotProduct_add, dotProduct_smul, hx, smul_zero, zero_add,
    dotProduct_smul, GramTriple.dproj, dotProduct_sub, dotProduct_smul, hy,
    smul_zero, sub_zero, mulVec_smul, dotProduct_smul]
  rfl

private lemma skew {v w : 𝓡 → AsymptoticVector3} {dv dw : AsymptoticVector3} {c : 𝓡}
    (hv : HasRegularDerivAlongAt t 1 v dv) (hw : HasRegularDerivAlongAt t 1 w dw)
    (e : ∀ u ∈ D, v u ⬝ᵥ w u = c) :
    v t ⬝ᵥ dw = -(w t ⬝ᵥ dv) := by
  have a : dirDerivWithin univ 1 (fun u => v u ⬝ᵥ w u) t = dirDerivWithin univ 1 (fun _ => c) t :=
    dirDerivWithin_congr_open h.open' ht (fun _ hu => e _ hu) 1
  rw [(hv.dot hw).eqn, dirDerivWithin_const, dotProduct_comm dv] at a
  exact eq_neg_of_add_eq_zero_right a

private lemma axis {v : 𝓡 → AsymptoticVector3}
    {dv : AsymptoticVector3} (hv : HasRegularDerivAlongAt t 1 v dv)
    (e : ∀ u ∈ D, (s.frame u).hat.d ⬝ᵥ v u = 0) :
    let Z := s.X t ⨯₃ s.N t
    dv = (s.X t ⬝ᵥ dv) • s.X t + (s.N t ⬝ᵥ dv) • s.N t -
      (v t ⬝ᵥ (s.grad t *ᵥ Z)) • Z := by
  have hd : HasRegularDerivAlongAt t 1 (fun u => (s.frame u).d) (s.grad t *ᵥ (s.frame t).d) :=
    (h.evolves ht).snd
  have a := h.skew ht hd hv (c := 0) (fun u hu => by
    rw [(h.valid _ hu).hat_d, smul_dotProduct, e _ hu, smul_zero])
  have g := h.valid _ ht
  rw [g.hat_d, mulVec_smul, smul_dotProduct, dotProduct_smul, ← smul_neg] at a
  dsimp only
  conv_lhs => rw [← g.hat_expansion dv, smul_right_injective _ g.D_pos.ne' a]
  rw [show (s.X t ⨯₃ s.N t) = _ from g.hat_cross, mulVec_smul, dotProduct_smul,
    smul_smul, smul_eq_mul, mul_comm _ (s.frame t).Ω, ← _root_.mul_assoc,
    g.Ω_mul, one_mul, neg_smul, ← sub_eq_add_neg]
  rfl

lemma evolves_X :
    let Z := s.X t ⨯₃ s.N t
    HasRegularDerivAlongAt t 1 s.X ((s.N t ⬝ᵥ (s.grad t *ᵥ s.X t)) • s.N t -
      (s.X t ⬝ᵥ (s.grad t *ᵥ Z)) • Z) := by
  have x := (h.X.regAt (h.open'.mem_nhds ht)).cdat 1
  have e := h.skew ht x x (fun _ hu => (h.valid _ hu).hat_xx)
  refine x.of_eq ((h.axis ht x (fun _ hu => (h.valid _ hu).hat_dx)).trans ?_)
  rw [eq_zero_of_neg_eq e.symm, h.spin ht, zero_smul, zero_add]

lemma evolves_N :
    let Z := s.X t ⨯₃ s.N t
    HasRegularDerivAlongAt t 1 s.N ((-(s.N t ⬝ᵥ (s.grad t *ᵥ s.X t))) • s.X t -
      (s.N t ⬝ᵥ (s.grad t *ᵥ Z)) • Z) := by
  have x := (h.X.regAt (h.open'.mem_nhds ht)).cdat 1
  have y := (h.N.regAt (h.open'.mem_nhds ht)).cdat 1
  have e := h.skew ht y y (fun _ hu => (h.valid _ hu).hat_yy)
  refine y.of_eq ((h.axis ht y (fun _ hu => (h.valid _ hu).hat_dy)).trans ?_)
  rw [eq_zero_of_neg_eq e.symm, h.skew ht x y (fun _ hu => (h.valid _ hu).hat_xy),
    h.spin ht, zero_smul, add_zero]

end Good

/-! ## Energy payment -/

lemma read_zero (m : Seat) (t : 𝓡) : m.read t 0 = 0 := by simp [read]

variable {m : Seat}

lemma off_axis (h : (m.frame t).Valid) (U : AsymptoticMatrix3) :
    U *ᵥ (m.X t ⨯₃ m.N t) = (m.frame t).Ω • ((m.shape t).D⁻¹ • (U *ᵥ (m.frame t).d)) := by
  let r := m.frame t
  change U *ᵥ (r.hat.x ⨯₃ r.hat.y) = _
  rw [h.hat_cross, ← mulVec_smul, ← mulVec_smul]
  rfl

lemma plane_read (h : (m.frame t).Valid) {U : AsymptoticMatrix3} (hu : U *ᵥ (m.frame t).d = 0) :
    U *ᵥ (m.X t ⨯₃ m.N t) = 0 := by
  rw [off_axis h, hu, smul_zero, smul_zero]

/-- The discrepancy of `V` from a plane tensor of the same trace
and reading. -/
def slip (s : Seat) (t : 𝓡) (V : AsymptoticMatrix3) :=
  V - s.tensor t (s.read t V) V.trace

lemma tensor_change (s : Seat) (t c q r) :
    s.tensor t c q - s.tensor t c r =
      (q - r) • vecMulVec (s.X t) (s.X t) := by
  rw [tensor, tensor, add_sub_add_left_eq_sub, ← sub_smul, sub_sub_sub_cancel_right]

/-- Read slip using only the off-plane column. -/
lemma slip_symm (h : (s.frame t).Valid) (V : AsymptoticMatrix3) (hs : Vᵀ = V) :
    let d := s.X t ⨯₃ s.N t
    let w := V *ᵥ d
    s.slip t V = (vecMulVec w d + vecMulVec d w) -
      (d ⬝ᵥ w) • (vecMulVec d d + vecMulVec (s.X t) (s.X t)) := by
  dsimp only [slip, tensor, read]
  rw [show s.X t = (s.frame t).hat.x from rfl, show s.N t = (s.frame t).hat.y from rfl]
  rw [h.hat_cross, h.hat_trace]
  simp only [mulVec_smul, smul_vecMulVec, vecMulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_smul, h.Ω_mul, one_smul]
  conv_lhs => arg 1; rw [h.hat_symm V hs]
  module

lemma slip_zero (h : (s.frame t).Valid) (V : AsymptoticMatrix3) (hs : Vᵀ = V)
    (hd : V *ᵥ (s.frame t).d = 0) : s.slip t V = 0 := by
  have e := plane_read h hd
  simpa only [e, dotProduct_zero, zero_vecMulVec, vecMulVec_zero, zero_smul, add_zero, sub_zero]
    using slip_symm h V hs

/-- For an arbitrary stress path, its energy bill less the energy
payment due to its slip. The remaining mismatch in trace is the
primitive of this exact quantity times Q. -/
def debt (s : Seat) (U : Set 𝓡) (V : 𝓡 → AsymptoticMatrix3) (t : 𝓡) :=
  (Stroke.bill U s.grad V t - 2 * ((s.grad t)ᵀ * s.slip t (V t)).trace) / (s.shape t).Q

namespace Good
variable (h : s.Good D) {U : Set 𝓡} (ho : IsOpen U) (hs : U ⊆ D)
  {V : 𝓡 → AsymptoticMatrix3} (hv : RegularOn V U)
include h ho hs hv

lemma debt_formula (ht : t ∈ U) :
    s.debt U V t =
      dirDerivWithin U 1 (fun u => (V u).trace / (s.shape u).Q) t -
        s.duct t (s.read t (V t)) := by
  have hq := (h.Q_pos (hs ht)).ne'
  have hd := h.evolves_Q (hs ht)
  have e := s.tensor_change t (s.read t (V t)) (V t).trace 0
  rw [sub_eq_iff_eq_add, sub_zero] at e
  rw [debt, Stroke.bill, slip, duct, e, Matrix.mul_sub, Matrix.mul_add,
    mul_smul_comm, trace_sub, trace_add, trace_smul, Stroke.trace_pair_outer, smul_eq_mul]
  have q : RegularOn (fun u => (s.shape u).Q) U := h.shape.fst.fst.mono hs
  rw [(hv.trace.cdr ho.uniqueDiffOn ht).dirDerivWithin_div
    (q.cdr ho.uniqueDiffOn ht) hq]
  rw [show dirDerivWithin U 1 (fun u => (s.shape u).Q) t = _ from
    (dirDerivWithin_of_mem_nhds (ho.mem_nhds ht) 1).trans hd.eqn]
  field_simp
  ring

/-- Exact cost of filling with the target's own column and inlet:
just the instant off-plane slip plus accumulated debt in `XX`. -/
lemma mismatch (ha : a ∈ U) (ht : t ∈ U) (hc : U.OrdConnected) :
    V t - s.fill a (fun u => s.read u (V u)) (V a).trace t =
      s.slip t (V t) +
        ((s.shape t).Q * intervalIntegral a t (s.debt U V)) • vecMulVec (s.X t) (s.X t) := by
  let f (u : 𝓡) := (V u).trace / (s.shape u).Q
  have hf : RegularOn f U := hv.trace.div (h.shape.fst.fst.mono hs)
    (fun _ hu => (h.Q_pos (hs hu)).ne')
  have hx := h.X.mono hs
  have hn := h.N.mono hs
  have hr : RegularOn (fun u => s.read u (V u)) U :=
    (hn.dot (hv.mulVec hn)).prod (hx.dot (hv.mulVec hn))
  have hi := h.integrand .id (fun _ hu => hs hu) hr
  have sub := hc.uIcc_subset ha ht
  have ht' : intervalIntegral a t (dirDerivWithin U 1 f) = f t - f a :=
    intervalIntegral_eq_sub_of_derivWithin hc hf.ni (fun _ hu =>
      (hf.cdr ho.uniqueDiffOn hu).diff.hasFDerivWithinAt.hasDerivWithinAt) ha ht
  -- After integration only a trace change remains.
  rw [slip, ← sub_eq_iff_eq_add', sub_sub_sub_cancel_left, fill, tensor_change]
  rw [intervalIntegral_congr (fun _ hu => h.debt_formula ho hs hv (sub hu)),
    intervalIntegral_sub ((hf.cd ho.uniqueDiffOn _).ni.mono sub) (hi.ni.mono sub), ht']
  congr 1
  dsimp only [f]
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ (h.Q_pos (hs ht)).ne', mul_add]
  abel

end Good

/-- A plane target that pays energy is uniquely determined by column and inlet trace. -/
lemma Good.energy_unique (h : s.Good D) {V : 𝓡 → AsymptoticMatrix3} (hv : RegularOn V D)
    (ha : a ∈ D) (hs : ∀ t ∈ D, (V t)ᵀ = V t)
    (hd : ∀ t ∈ D, V t *ᵥ (s.frame t).d = 0)
    (hp : ∀ t ∈ D, Stroke.bill D s.grad V t = 0) :
    EqOn V (s.fill a (fun u => s.read u (V u)) (V a).trace) D := by
  have he (t) (ht : t ∈ D) := slip_zero (h.valid t ht) _ (hs t ht) (hd t ht)
  have hz : EqOn (s.debt D V) (fun _ => 0) D :=
    fun u hu => by simp [debt, he u hu, hp u hu]
  intro t ht
  rw [← sub_eq_zero, h.mismatch h.open' Subset.rfl hv ha ht h.ord, he t ht,
    intervalIntegral_eq_zero_of_uIcc (fun _ hu => hz (h.ord.uIcc_subset ha ht hu)),
    mul_zero, zero_smul, add_zero]

/-! ## Linearity -/

def tensorL (s : Seat) (t : 𝓡) : ((𝓡 × 𝓡) × 𝓡) →ₗ[𝓡] AsymptoticMatrix3 where
  toFun z := s.tensor t z.1 z.2
  map_add' := by intros; simp only [tensor, Prod.fst_add, Prod.snd_add]; module
  map_smul' := by
    intros
    simp only [tensor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]
    module

lemma tensor_smul (s : Seat) (t) (c : 𝓡) (z q) :
    s.tensor t (c • z) (c • q) = c • s.tensor t z q :=
  (s.tensorL t).map_smul c (z, q)

lemma tensor_add (s : Seat) (t z z' q q') :
    s.tensor t (z + z') (q + q') = s.tensor t z q + s.tensor t z' q' :=
  (s.tensorL t).map_add (z, q) (z', q')

lemma duct_add (s : Seat) (t z z') :
    s.duct t (z + z') = s.duct t z + s.duct t z' := by
  have e := s.tensor_add t z z' 0 0
  rw [add_zero] at e
  rw [duct, duct, duct, e, Matrix.mul_add, trace_add, mul_add, add_div]

lemma duct_smul (s : Seat) (t) (c : 𝓡) (z) :
    s.duct t (c • z) = c • s.duct t z := by
  have e := s.tensor_smul t c z 0
  rw [smul_zero] at e
  rw [duct, duct, e, mul_smul_comm, trace_smul, mul_smul_comm, smul_div_assoc]

lemma duct_zero (s : Seat) (t) : s.duct t 0 = 0 := by simpa using s.duct_smul t 0 0

variable (s : Seat) {z y : 𝓡 → 𝓡 × 𝓡}

lemma fill_congr (he : EqOn z y (uIcc a t)) (r) :
    s.fill a z r t = s.fill a y r t := by
  rw [fill, fill, he right_mem_uIcc, intervalIntegral_congr (fun u hu => congrArg (s.duct u) (he hu))]

lemma fill_zero (he : ∀ u ∈ uIcc a t, z u = 0) :
    s.fill a z 0 t = 0 := by
  rw [s.fill_congr (y := fun _ => 0) he, fill]
  simp [duct_zero, tensor]

/-- Fill, taking the initial trace from the input. -/
def complete (s : Seat) (a t : 𝓡) (B : 𝓡 → (𝓡 × 𝓡) × 𝓡) :=
  s.fill a (fun u => (B u).1) (B a).2 t

lemma complete_congr {B C} (he : EqOn B C (uIcc a t)) :
    s.complete a t B = s.complete a t C := by
  unfold complete
  rw [he left_mem_uIcc]
  exact s.fill_congr (fun _ hu => congrArg Prod.fst (he hu)) _

variable {s}

namespace Good
variable (h : s.Good D)
include h

lemma ni_duct {X : Type} {X₀ : ℕ → Type} [Model X X₀] {S : Set X}
    {t : X → 𝓡} (ht : NearlyInternalOn t S) (hm : MapsTo t S D)
    {z : X → 𝓡 × 𝓡} (hz : NearlyInternalOn z S) :
    NearlyInternalOn (fun x => s.duct (t x) (z x)) S := by
  have hv : NearlyInternalOn (fun p : 𝓡 × (𝓡 × 𝓡) => s.duct p.1 p.2) (D ×ˢ univ) := by
    exact (h.integrand RegularOn.id.fst (fun _ hp => hp.1) RegularOn.id.snd).ni
  have hh := hv.comp (ht.prod hz) (fun _ hx => ⟨hm hx, trivial⟩)
  exact hh

/-- Energy completion is linear; in particular, commutes with
hyperfinite sums. -/
lemma functional (ha : a ∈ D) (ht : t ∈ D) :
    IsNIFunctional (uIcc a t) (s.complete a t) := by
  have sub := h.ord.uIcc_subset ha ht
  refine ⟨s.complete_congr, ?_, ?_, ?_⟩
  · intro f g hf hg
    simp only [complete, fill, Prod.fst_add, Prod.snd_add, ← tensor_add, duct_add, add_div]
    rw [intervalIntegral_add (h.ni_duct .id sub hf.fst) (h.ni_duct .id sub hg.fst), add_add_add_comm,
      mul_add]
  · intro f hf c
    simp only [complete, fill, Prod.smul_fst, Prod.smul_snd, ← tensor_smul, duct_smul]
    rw [intervalIntegral_smul (h.ni_duct .id sub hf.fst), smul_div_assoc, ← smul_add,
      mul_smul_comm]
  · intro X X₀ _ S f hf
    have i := h.ni_duct NearlyInternalOn.id.snd (fun _ hu => sub hu.2) hf.fst
    have tr := ((hf.snd.holdRight left_mem_uIcc).div_const (s.shape a).Q).add
      (NearlyInternalOn.intervalIntegral_const (F := fun x u => s.duct u (f x u).1) i)
    have n := ((hf.fst.holdRight right_mem_uIcc).prod
      ((NearlyInternalOn.const (s.shape t).Q).mul tr)).linear (s.tensorL t)
    exact n

lemma fill_sub (ha : a ∈ D) (ht : t ∈ D) {b c : 𝓡 → 𝓡 × 𝓡}
    (hb : NearlyInternalOn b (uIcc a t)) (hc : NearlyInternalOn c (uIcc a t)) :
    s.fill a (fun u => b u - c u) 0 t = s.fill a b 0 t - s.fill a c 0 t := by
  simpa [complete] using (h.functional ha ht).sub (hb.prod (.const 0)) (hc.prod (.const 0))

lemma kernel_scale (ht : t ∈ D) (L p c : 𝓡) :
    s.complete s.launch t (fun u => c • s.kernel L p u) = c • s.probe L p t :=
  (h.functional h.launch ht).smul
    ((h.kernel.ni.holdRight (mem_univ (L, p))).mono (h.ord.uIcc_subset h.launch ht)) c

end Good

namespace Good
variable (h : s.Good D) {r : Stroke} (hr : r.Good D) {R : GramTriple}
  (hf : ∀ t ∈ D, s.frame t = R.push (r.F t)) (ht : t ∈ D)
include h hr hf ht

/-! ## Clock passage -/

lemma grad_eq (hv : R.Valid) : s.grad t = Stroke.grad D r.F t := by
  have e : EqOn (fun u => (s.frame u).mat) (fun u => r.F u * R.mat) D :=
    fun u hu => by dsimp; rw [hf u hu, GramTriple.push_mat]
  have de : dirDerivWithin D 1 (fun u => (s.frame u).mat) t =
      dirDerivWithin D 1 (fun u => r.F u * R.mat) t :=
    cds_congr e ht [1]
  rw [dirDerivWithin_of_mem_nhds (h.open'.mem_nhds ht),
    h.evolution t ht, hf t ht, GramTriple.push_mat, ← Matrix.mul_assoc,
    (hr.reg.cdr hr.unique ht).dirDerivWithin_matMul ((RegularOn.const _).cdr hr.unique ht),
    dirDerivWithin_const, mul_zero, add_zero] at de
  have eu : IsUnit R.mat.det := by rw [GramTriple.det_mat, isUnit_iff_ne_zero]; exact hv.Ω_ne
  have dex := congrArg (· * R.mat⁻¹) de
  rw [mul_nonsing_inv_cancel_right _ _ eu, mul_nonsing_inv_cancel_right _ _ eu] at dex
  rw [Stroke.grad, ← dex, mul_nonsing_inv_cancel_right _ _ (by simp [hr.det t ht])]

variable {g : AsymptoticVector3} (ha : Stroke.Axis R r.k g) (hn : r.Flash D g)
include ha

lemma pass_N {V : 𝓡 → AsymptoticMatrix3} (hv : RegularOn V D) :
    r.pass s.launch V t *ᵥ s.N t = V t *ᵥ s.N t := by
  have e : r.pass s.launch V t *ᵥ r.K t = V t *ᵥ r.K t :=
    (hr.solver_zero h.launch).via_K hr h.launch hv ht
  have hv' := h.valid t ht
  rw [ha.wave_K (hr.det t ht), ← hf t ht, hv'.hat_ky_eq, smul_smul,
    mulVec_smul, mulVec_smul] at e
  exact smul_right_injective _ (mul_ne_zero ha.ky_ne
    (mul_ne_zero hv'.D_pos.ne' hv'.q_pos.ne')) e

private def tilt (p : 𝓡) : PlaneKinematics.Flag := ((-p, 1), (-1, 0))

include hn

private lemma tilt_X (p) :
    ((R.rotate (tilt p)).push (r.child s.launch t)).X =
      (s.frame t).q •
        ((s.peak (Stroke.amp R r.k g) t - p) • s.X t + (s.shape t).r • s.N t) := by
  have e : PlaneKinematics.Shape.clock (fun u => (R.push (r.F u)).shape) s.launch t = s.time t :=
    intervalIntegral_congr (fun u hu => by
      dsimp [Seat.shape]
      rw [hf u (h.ord.uIcc_subset h.launch ht hu)])
  have hv := h.valid t ht
  rw [GramTriple.rotate_push, GramTriple.rotate_X]
  change (-p) • (R.push (r.child s.launch t)).X +
    (1 : 𝓡) • (R.push (r.child s.launch t)).Y = _
  rw [ha.child_X, ha.child_Y hr h.launch ht, ha.coeff_l hr hn h.launch ht,
    e, ← hf t ht, hv.hat_Y, hv.hat_X]
  rw [show s.X t = (s.frame t).hat.x from rfl, show s.N t = (s.frame t).hat.y from rfl]
  unfold peak Stroke.amp Seat.shape
  module

omit hr hf ha hn in
/-- With an axial probe slipping along projected column `T.X`,
identify its velocity square's coefficients. -/
lemma slip_square {T : GramTriple} {L p c : 𝓡} {v : AsymptoticVector3}
    (he : T.X = (s.frame t).q • ((s.peak L t - p) • s.X t + (s.shape t).r • s.N t))
    (hv : v = (c * T.shape.Q) • T.X) :
    (s.read t (vecMulVec v v), (vecMulVec v v).trace) = c ^ 2 • s.kernel L p t := by
  let q := (s.frame t).q
  let E := s.peak L t - p
  let r₀ := (s.shape t).r
  let b := E ^ 2 + r₀ ^ 2
  have hh := h.valid t ht
  -- The tilted first column in the orthonormal axes.
  let d := E • (s.frame t).hat.x + r₀ • (s.frame t).hat.y
  change T.X = q • d at he
  have tx : (s.frame t).hat.x ⬝ᵥ d = E := by
    simp [d, dotProduct_add, dotProduct_smul, hh.hat_xx, hh.hat_xy]
  have ty : (s.frame t).hat.y ⬝ᵥ d = r₀ := by
    simp [d, dotProduct_add, dotProduct_smul, hh.hat_yx, hh.hat_yy]
  have dd : d ⬝ᵥ d = b := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, tx, ty, smul_eq_mul, smul_eq_mul]
    exact (congrArg₂ (· + ·) (sq E).symm (sq r₀).symm)
  change s.X t ⬝ᵥ d = E at tx
  change s.N t ⬝ᵥ d = r₀ at ty
  have tu : T.shape.Q = (q ^ 2 * b)⁻¹ := by
    change (T.X ⬝ᵥ T.X)⁻¹ = _
    rw [he, smul_dotProduct, dotProduct_smul, smul_smul, dd, sq, smul_eq_mul]
  have v₀ : v = (c * (q⁻¹ / b)) • d := by
    have hq : q ≠ 0 := hh.q_pos.ne'
    rw [hv, he, smul_smul, tu, sq, mul_inv, mul_inv, mul_assoc, mul_right_comm _ b⁻¹,
      inv_mul_cancel_right₀ hq, div_eq_mul_inv]
  -- Now v₀ gives the readings, with denominator squared.
  change _ = c ^ 2 • (((s.shape t).Q / b ^ 2) • ((r₀ ^ 2, E * r₀), b))
  have su : (s.shape t).Q = q⁻¹ ^ 2 := (s.frame t).shape_Q_inv
  rw [smul_smul, su, ← div_pow, ← mul_pow, v₀, smul_vecMulVec, vecMulVec_smul, smul_smul, ← sq,
    read, smul_mulVec, trace_smul, dotProduct_smul, dotProduct_smul, trace_vecMulVec, dd,
    GramTriple.outer_mulVec, dotProduct_comm _ (s.N t), ty, dotProduct_smul, dotProduct_smul, ty, tx,
    smul_eq_mul r₀ E, mul_comm r₀ E, smul_eq_mul r₀ r₀, ← sq]
  rfl

end Seat.Good

open Seat.Good in
/-- Response for a plane probe (phase covector `k`, launch `m`)
passed through the clock. -/
theorem Seat.Good.passed {D : Set 𝓡} {s : Seat} {r : Stroke}
    {R : GramTriple} {k m g : AsymptoticVector3} {p : 𝓡} :
    s.Good D → r.Good D → (∀ t ∈ D, s.frame t = R.push (r.F t)) →
    Stroke.Axis R r.k g → r.Flash D g →
    k ≠ 0 → k ⬝ᵥ R.d = 0 → k ⬝ᵥ (R.y - p • R.x) = 0 → m ⬝ᵥ R.d = 0 →
    let probe := Stroke.flash (r.child s.launch) k m
    ∀ t ∈ D,
      r.pass s.launch (fun u => vecMulVec (probe.N u) (probe.N u)) t =
        (m ⬝ᵥ (R.y - p • R.x)) ^ 2 • s.probe (Stroke.amp R r.k g) p t := by
  intro h hr hf ha hn hk hd hy hm j
  let a := s.launch
  let L := Stroke.amp R r.k g
  let c := m ⬝ᵥ (R.y - p • R.x)
  let T := R.rotate (tilt p)
  let S (t : 𝓡) := vecMulVec (j.N t) (j.N t)
  have ex : T.x = R.y - p • R.x := by
    change (-p) • R.x + (1 : 𝓡) • R.y = _
    module
  have tv : T.Valid := ha.valid.rotate (show (tilt p).det = 1 by
    change (-p) * 0 - 1 * (-1) = 1
    ring)
  have ax : Stroke.Axis T j.k m := ⟨tv, hk, by rw [ex]; exact hy, hd, hm⟩
  have hj : j.Good D :=
    Stroke.good_flash hr.unique hr.ord (hr.child_reg h.launch)
      (fun _ => hr.child_det h.launch) _ _
  have hS : RegularOn S D := hj.N_reg.vecMulVec hj.N_reg

  -- Read the column pre- and post-pass, and the inlet trace.
  have square (t) (ht : t ∈ D) :
      (s.read t (S t), (S t).trace) = c ^ 2 • s.kernel L p t := by
    have slip := ax.N_eq (hj.det _ ht) rfl
    rw [ex] at slip
    exact h.slip_square ht (h.tilt_X hr hf ht ha hn p) slip
  have read (t) (ht : t ∈ D) :
      s.read t (r.pass a S t) = c ^ 2 • (s.kernel L p t).1 := by
    rw [Seat.read, h.pass_N hr hf ht ha hS]
    exact congrArg Prod.fst (square t ht)
  have inlet : (r.pass a S a).trace = c ^ 2 * (s.kernel L p a).2 := by
    rw [Stroke.pass, (hr.solver_zero h.launch).via_start hr h.launch hS]
    exact congrArg Prod.snd (square a h.launch)

  -- It pays energy and is in the plane.
  have plane (t) (ht : t ∈ D) :
      (r.pass a S t)ᵀ = r.pass a S t ∧ r.pass a S t *ᵥ (s.frame t).d = 0 := by
    rw [hf t ht]
    refine hr.pass_symm_plane h.launch ha.kd hS.ni
      (fun _ _ => transpose_vecMulVec ..) ?_ ht (ha.N_dot (hr.det t ht) (hn t ht))
    intro u hu
    unfold S
    rw [GramTriple.outer_mulVec, dotProduct_comm]
    change (j.F u *ᵥ T.d ⬝ᵥ j.N u) • _ = 0
    rw [ax.N_dot (hj.det u hu) rfl, zero_smul]
  have bill (t) (ht : t ∈ D) : Stroke.bill D s.grad (r.pass a S) t = 0 := by
    rw [Stroke.bill, h.grad_eq hr hf ht ha.valid,
      ← Stroke.bill, hr.bill_pass h.launch hn hS ht]
    exact hj.bill_square h.launch (j.still_zero D)
      (((j.flat_zero D).tangent_n_iff hj h.launch m).mpr fun _ _ => rfl) ht

  -- Consequently uniqueness and linearity give its value.
  intro t ht
  change r.pass a S t = c ^ 2 • s.probe L p t
  rw [h.energy_unique (hr.pass_reg h.launch hS) h.launch
    (fun u hu => (plane u hu).1) (fun u hu => (plane u hu).2) bill ht,
    inlet]
  refine (s.fill_congr (fun _ hu => read _ (h.ord.uIcc_subset h.launch ht hu)) _).trans ?_
  exact h.kernel_scale ht L p _

end PressureFeedback.Orr

end

end OAI.MathematicalPhysics.NavierStokes
