module

public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold.Bridge
public import OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold.Certificate
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OAI.MathematicalPhysics.NewtonianGravity.CAt
import Mathlib.Topology.Instances.Irrational
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace OAI.MathematicalPhysics.NewtonianGravity.FastNormed
open ContinuousLinearMap renaming map_add → clm_add, map_smul → clm_smul

/-! ## Spectrum

Write `i > 1` for the expansion factor (a real number) and `r` for
its reciprocal. For rotation angle `θ` we want to solve

`m = r² + i² + 4 cos² θ` and `m b = -2 (r+i) cos θ`.

Indeed, this will give the real symplectic frame at zero
(`Model.frame` below).

Thus `r+i ± 2 cos θ` can be obtained just by taking real square roots.
We use these identities directly to define the spectrum and to
certify the angular velocity along the fold (instead of computing
a complex square root). Across the parameter window we check the
expanding multiplier enclosure.
-/

/-- Coefficient identities, symmetric in contraction/expansion. -/
structure Factor (m b θ r i : ℝ) : Prop where
  recip : r * i = 1
  onsite : m = r^2 + i^2 + 4 * Real.cos θ ^ 2
  nearest : m * b = -2 * (r+i) * Real.cos θ

structure Focus (m b θ r i : ℝ) : Prop extends Factor m b θ r i where
  sine : 0 < Real.sin θ
  pos : 0 < r
  small : r < 1

lemma Factor.swap {m b θ r i : ℝ} (h : Factor m b θ r i) : Factor m b θ i r :=
  ⟨by rw [mul_comm, h.recip], by rw [add_comm (i^2), ← h.onsite],
    by rw [add_comm i, h.nearest]⟩

namespace Spectrum

section
variable (m b : ℝ)
def plus : ℝ := Real.sqrt (m+2 - 2*m*b)
def minus : ℝ := Real.sqrt (m+2 + 2*m*b)
def c : ℝ := (plus m b - minus m b) / 4
def z : ℝ := (plus m b + minus m b) / 2

def angle : ℝ := Real.arccos (c m b)
def r : ℝ := (z m b - Real.sqrt (z m b ^ 2 - 4)) / 2
def i : ℝ := (z m b + Real.sqrt (z m b ^ 2 - 4)) / 2
end

section
variable {m b : ℝ} (h : Soft.Params m b)
include h

private lemma plus_pos : 0 < m+2 - 2*m*b := by est [h.abs_m, h.abs_b]
private lemma minus_pos : 0 < m+2 + 2*m*b := by est [h.abs_m, h.abs_b]

private lemma plus_bound : 4.3295 < plus m b ∧ plus m b < 4.3337 := by
  unfold plus
  constructor <;> est [h.abs_m, h.abs_b]

private lemma minus_bound : 1.105 < minus m b ∧ minus m b < 1.1196 := by
  unfold minus
  constructor <;> est [h.abs_m, h.abs_b]

private lemma c_bound : 0.802375 < c m b ∧ c m b < 0.807175 := by
  unfold c
  constructor <;> est [plus_bound h, minus_bound h]

private lemma z_bound : 2.71725 < z m b ∧ z m b < 2.72665 := by
  unfold z
  constructor <;> est [plus_bound h, minus_bound h]

private lemma cos_eq : Real.cos (angle m b) = c m b :=
  Real.cos_arccos (by est [c_bound h]) (by est [c_bound h])

private lemma sin_bound :
    0.5903 < Real.sin (angle m b) ∧ Real.sin (angle m b) < 0.5969 := by
  rw [angle, Real.sin_arccos]
  constructor <;> est [c_bound h]

private lemma i_bound : 2.2783 < i m b ∧ i m b < 2.29 := by
  unfold i
  constructor <;> est [z_bound h]

def InDisk (m b : ℝ) : Prop :=
  (i m b * Real.cos (angle m b) - 1.84)^2 + (i m b * Real.sin (angle m b) - 1.36)^2 <
    0.02^2

theorem disk : InDisk m b := by
  unfold InDisk
  rw [cos_eq h]
  have re : 1.828 < i m b * c m b ∧ i m b * c m b < 1.852 := by
    constructor <;> est [c_bound h, i_bound h]
  have im : 1.344 < i m b * Real.sin (angle m b) ∧ i m b * Real.sin (angle m b) < 1.376 := by
    constructor <;> est [sin_bound h, i_bound h]
  est [re, im]

theorem focus : Focus m b (angle m b) (r m b) (i m b) := by
  have prod : r m b * i m b = 1 := by unfold r i; est [z_bound h]
  have sum : r m b + i m b = z m b := by unfold r i; est
  have p : plus m b ^ 2 = _ := Real.sq_sqrt (plus_pos h).le
  have n : minus m b ^ 2 = _ := Real.sq_sqrt (minus_pos h).le
  have a : m + 2 = z m b ^ 2 + 4 * c m b ^ 2 := by unfold z c; est [p, n]
  refine ⟨⟨prod, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [cos_eq h]; est [prod, sum, a]
  · rw [cos_eq h, sum]; unfold z c; est [p, n]
  · est [sin_bound h]
  · est [prod, i_bound h]
  · est [prod, i_bound h]

private lemma cd_plus :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ => plus p.1 p.2) (m, b) := by
  unfold plus
  exact ContDiffAt.sqrt (by cd) (plus_pos h).ne'

private lemma cd_minus :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ => minus p.1 p.2) (m, b) := by
  unfold minus
  exact ContDiffAt.sqrt (by cd) (minus_pos h).ne'

theorem cd_angle : ContDiffAt ℝ ω (fun p : ℝ × ℝ => angle p.1 p.2) (m, b) := by
  have hc : ContDiffAt ℝ ω (fun p : ℝ × ℝ => c p.1 p.2) (m, b) := by
    unfold c
    cd [cd_plus h, cd_minus h]
  exact (Real.contDiffAt_arccos (by est [c_bound h]) (by est [c_bound h])).comp _ hc

theorem cd_rates :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ => r p.1 p.2) (m, b) ∧
    ContDiffAt ℝ ω (fun p : ℝ × ℝ => i p.1 p.2) (m, b) := by
  have hz : ContDiffAt ℝ ω (fun p : ℝ × ℝ => z p.1 p.2) (m, b) := by
    unfold z
    cd [cd_plus h, cd_minus h]
  have hd := ((hz.pow 2).sub (contDiffAt_const (c := (4 : ℝ)))).sqrt
    (show z m b ^ 2 - 4 ≠ 0 by est [z_bound h])
  exact ⟨(hz.sub hd).div_const _, (hz.add hd).div_const _⟩

end

/-! ### Angular velocity enclosure -/

def velocity (m b db : ℝ) : ℝ :=
  let p := 2 * (b + m * db)
  let dp := (1-p) / (2 * plus m b)
  let dn := (1+p) / (2 * minus m b)
  (-(1 / Real.sqrt (1 - c m b ^ 2)) * ((dp - dn) / 4))

theorem angle_derivative {m : ℝ} {b : ℝ → ℝ} {db : ℝ}
    (h : Soft.Params m (b m)) (hb : HasDerivAt b db m) :
    HasDerivAt (fun t => angle t (b t)) (velocity m (b m) db) m := by
  have hp : HasDerivAt (fun t => t+2 - 2*t*b t) (1 - 2*(b m + m*db)) m := by
    cd [hb]; est
  have hn : HasDerivAt (fun t => t+2 + 2*t*b t) (1 + 2*(b m + m*db)) m := by
    cd [hb]; est
  exact (Real.hasDerivAt_arccos (x := c m (b m)) (by est [c_bound h]) (by est [c_bound h])).comp m
    (((hp.sqrt (plus_pos h).ne').sub (hn.sqrt (minus_pos h).ne')).div_const 4)

theorem velocity_enclosure {b a t : ℝ}
    (hb : |b - b0| ≤ 3e-13)
    (ha : a ∈ Icc 1.928 1.930)
    (ht : t ∈ Icc 0.234 0.235) :
    velocity 8 b (t / (8^2 * a)) ∈ Ioo (-0.112713) (-0.112674) := by
  unfold b0 at hb
  have plus8 : 4.33158951 < plus 8 b ∧ plus 8 b < 4.33158952 := by
    unfold plus; constructor <;> est [hb]
  have minus8 : 1.11235438 < minus 8 b ∧ minus 8 b < 1.11235439 := by
    unfold minus; constructor <;> est [hb]
  have hc : 0.80480877 < c 8 b ∧ c 8 b < 0.80480879 := by
    unfold c; constructor <;> est [plus8, minus8]
  have root : Real.sqrt (1 - c 8 b ^ 2) ∈ Ioo 0.5935341 0.5935342 := by
    constructor <;> est [hc]
  unfold velocity
  extract_lets p dp dn
  have hp : -1.06502259 < p ∧ p < -1.06486147 := by
    unfold p; constructor <;> est [hb, ha.1, ha.2, ht.1, ht.2]
  have hdp : 0.23834916 < dp ∧ dp < 0.23836777 := by
    unfold dp; constructor <;> est [hp, plus8]
  have hdn : -0.02922747 < dn ∧ dn < -0.02915503 := by
    unfold dn; constructor <;> est [hp, minus8]
  generalize Real.sqrt _ = s at root ⊢
  constructor <;> est [hdp, hdn, root.1, root.2]

/-- In particular this applies to the branch through the certified zero. -/
theorem along_fold {z : ℝ → Aug}
    (hz : FoldArc z) :
    ∃ v ∈ Ioo (-0.112713) (-0.112674), HasDerivAt (fun m => angle m (z m).2.2) v 8 := by
  have h := hz.points.self_of_nhds
  exact ⟨_, velocity_enclosure (by est [h.close]) (Ioo_subset_Icc_self h.pair1)
    (Ioo_subset_Icc_self h.pair2),
    angle_derivative h.params (fold_derivative hz.smooth hz.points)⟩

end Spectrum

namespace Model

open Symp Transmit

def map (m b : ℝ) : M Q :=
  ((pcIso 2).symm.toEquiv.trans (Soft.T m b)).trans (pcIso 2).toEquiv

def rev (m : ℝ) : M Q :=
  ((pcIso 2).symm.toEquiv.trans (Soft.rev m)).trans (pcIso 2).toEquiv

section
variable (m b : ℝ)

lemma map_pc (z : PC 2) : map m b (pcIso 2 z) = pcIso 2 (Soft.T m b z) :=
  congrArg (pcIso 2 <| Soft.T m b ·) ((pcIso 2).symm_apply_apply z)

lemma symm_pc (z : PC 2) : (map m b).symm (pcIso 2 z) = pcIso 2 ((Soft.T m b).symm z) :=
  congrArg (pcIso 2 <| (Soft.T m b).symm ·) ((pcIso 2).symm_apply_apply z)

lemma rev_pc (z : PC 2) : rev m (pcIso 2 z) = pcIso 2 (Soft.rev m z) :=
  congrArg (pcIso 2 <| Soft.rev m ·) ((pcIso 2).symm_apply_apply z)

lemma fixed : map m b 0 = 0 := by
  rw [← ContinuousLinearEquiv.map_zero (pcIso 2), map_pc, Soft.T_zero]

lemma rev_fixed : rev m 0 = 0 := by
  rw [← ContinuousLinearEquiv.map_zero (pcIso 2), rev_pc, Soft.rev_zero]

lemma rev_map (z : P4) : rev m (map m b z) = (map m b).symm (rev m z) := by
  obtain ⟨z, rfl⟩ := (pcIso 2).surjective z
  rw [map_pc, rev_pc, rev_pc, symm_pc, Soft.rev_T]

lemma chart : IsChart (canon Q) (canon Q) (map m b) 1 :=
  let a := isChart_pcIso 2
  ((a.symm_one (isSymp_std 2)).trans_one (Soft.isChart_T m b)).trans_one a

lemma jac (x p : Q) :
    fderiv ℝ (map m b) 0 (x, p) =
      (vector (Y x) (X p - (m * X x + m * b * Y x)),
        vector (Y p - m * b * X x) (-X x)) := by
  change fderiv ℝ (fun z => pcIso 2 (Soft.T m b ((pcIso 2).symm z))) _ _ = _
  fd [Soft.analytic_T m b]
  rw [ContinuousLinearEquiv.map_zero, Soft.fderiv_T]
  have f (x y : ℝ) : Soft.dF m b 0 0 x y = m * b * y := by unfold Soft.dF; est
  simp only [Prod.fst_zero, Pi.zero_apply, f]
  exact pc_pair ..

end

lemma cd_map : ContDiff ℝ ω (fun p : ℝ × ℝ × P4 => map p.1 p.2.1 p.2.2) := by
  exact (pcIso 2).contDiff.comp (Soft.contDiff_T contDiff_fst contDiff_snd.fst
    ((pcIso 2).symm.contDiff.comp contDiff_snd.snd))

lemma cd_rev : ContDiff ℝ ω (fun p : ℝ × P4 => rev p.1 p.2) := by
  exact (pcIso 2).contDiff.comp (Soft.contDiff_rev contDiff_fst
    ((pcIso 2).symm.contDiff.comp contDiff_snd))

/-! ## Real invariant planes -/

open Real (sin cos)

def position (θ r : ℝ) (v : Q) : Q :=
  vector (X v) (r * (cos θ * X v - sin θ * Y v))

def momentum (m θ r i : ℝ) (x : Q) : Q :=
  vector ((m-r^2) * X x - 2*i*cos θ * Y x) (-2*i*cos θ * X x + i^2 * Y x)

def graph (m θ r i : ℝ) (v : Q) : P4 :=
  (position θ r v, momentum m θ r i (position θ r v))

def shift (θ r : ℝ) (x : Q) : Q :=
  vector (Y x) (-(r^2) * X x + 2*r*cos θ * Y x)

lemma X_combo (a b : ℝ) (v : Q) : X (combo a b v) = a * X v + b * (-Y v) := rfl
lemma Y_combo (a b : ℝ) (v : Q) : Y (combo a b v) = a * Y v + b * X v := rfl

lemma rotation (θ r : ℝ) (v : Q) :
    position θ r (r • rot θ v) = shift θ r (position θ r v) := by
  rw [position, position, shift, X_vector, Y_vector]
  apply congrArg₂ vector <;>
    simp only [rot, clm_smul, X_combo, Y_combo, smul_eq_mul] <;> est [Real.sin_sq_add_cos_sq θ]

variable {m b θ r i : ℝ}

lemma invariant (h : Factor m b θ r i) (x : Q) :
    fderiv ℝ (map m b) 0 (x, momentum m θ r i x) =
      (shift θ r x, momentum m θ r i (shift θ r x)) := by
  rw [jac, momentum, momentum, shift, X_vector, Y_vector, X_vector, Y_vector]
  apply congrArg₂ Prod.mk
  · exact congrArg _ (by est [h.nearest])
  · apply congrArg₂ vector <;> est [h.recip, h.onsite, h.nearest]

lemma linearization (h : Factor m b θ r i) (v : Q) :
    fderiv ℝ (map m b) 0 (graph m θ r i v) = graph m θ r i (r • rot θ v) := by
  rw [graph, invariant h, graph, rotation]

/-! ## Cross-pairing -/

private lemma dot (x y : Q) : ⟪x, y⟫ = X x * X y + Y x * Y y :=
  dot_two x y

lemma iso (m θ r i : ℝ) (v w : Q) :
    canon Q (graph m θ r i v) (graph m θ r i w) = 0 := by
  rw [graph, graph]
  simp only [canon_apply, dot, momentum, X_vector, Y_vector]
  est

def a (θ r i : ℝ) : ℝ := (r-i)*(r+i)*sin θ ^ 2
def d (θ r i : ℝ) : ℝ := (r-i)^2 * cos θ * sin θ

lemma pairing (m θ r i : ℝ) (h : r * i = 1) (v w : Q) :
    canon Q (graph m θ r i v) (graph m θ i r w) =
      ⟪v, combo (a θ r i) (d θ r i) w⟫ := by
  rw [graph, graph, a, d]
  simp only [canon_apply, dot, momentum, position, X_vector, Y_vector, X_combo, Y_combo]
  est [h, Real.sin_sq_add_cos_sq θ]

def normalize (a d : ℝ) : Op Q :=
  combo (a / (a^2 + d^2)) (-d / (a^2 + d^2))

lemma normalize_apply {a d : ℝ} (h : a^2 + d^2 ≠ 0) (v : Q) :
    combo a d (normalize a d v) = v := by
  suffices combo a d * normalize a d = 1 from DFunLike.congr_fun this v
  rw [normalize, combo_mul, ← combo_one]
  apply congrArg₂ combo <;> est [h]

lemma normalize_rot (a d θ : ℝ) (v : Q) :
    rot θ (normalize a d v) = normalize a d (rot θ v) := by
  suffices rot θ * normalize a d = normalize a d * rot θ from DFunLike.congr_fun this v
  rw [rot, normalize, combo_mul, combo_mul]
  apply congrArg₂ combo <;> est

def dual (θ r i : ℝ) : Op Q := normalize (a θ r i) (d θ r i)

lemma det_ne (h : Focus m b θ r i) :
    a θ r i ^ 2 + d θ r i ^ 2 ≠ 0 := by
  have hi : 1 < i := by est [h.recip, h.pos, h.small]
  have : a θ r i < 0 := by unfold a; est [hi, h.pos, h.small, h.sine]
  est [this]

lemma cd_dual (h : Focus m b θ r i) :
    ContDiffAt ℝ ω (fun p : ℝ × ℝ × ℝ => dual p.1 p.2.1 p.2.2) (θ, r, i) := by
  have ca : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ => a p.1 p.2.1 p.2.2) := by
    unfold a
    cd [Real.contDiff_sin (n := ω)]
  have cd' : ContDiff ℝ ω (fun p : ℝ × ℝ × ℝ => d p.1 p.2.1 p.2.2) := by
    unfold d
    cd [Real.contDiff_sin (n := ω), Real.contDiff_cos (n := ω)]
  unfold dual normalize combo
  cd [ca, cd']; exact det_ne h

/-! ## Frame -/

/-- The frame map, combining the two graph parametrizations after
normalization. For convenience we bundle the linear map by taking a
derivative, see `basis_apply`. -/
def basis (m θ r i : ℝ) : Op P4 :=
  fderiv ℝ (fun z : P4 => graph m θ r i z.1 + graph m θ i r (dual θ r i z.2)) 0

lemma basis_apply (m θ r i : ℝ) (v w : Q) :
    basis m θ r i (v, w) =
      graph m θ r i v + graph m θ i r (dual θ r i w) := by
  unfold basis graph momentum position vector
  fd

lemma cd_basis (h : Focus m b θ r i) :
    ContDiffAt ℝ ω
      (fun p : ℝ × ℝ × ℝ × ℝ => basis p.1 p.2.1 p.2.2.1 p.2.2.2)
      (m, θ, r, i) := by
  unfold basis graph momentum position vector
  cd [cd_dual h, Real.contDiff_cos (n := ω), Real.contDiff_sin (n := ω)]

lemma cross (h : Focus m b θ r i) (v w : Q) :
    canon Q (graph m θ r i v) (graph m θ i r (dual θ r i w)) = ⟪v, w⟫ := by
  rw [pairing _ _ _ _ h.recip, dual, normalize_apply (det_ne h)]

lemma frame (h : Focus m b θ r i) :
    Frame (map m b) 0 (basis m θ r i) (r • rot θ) := by
  refine ⟨fixed .., ?_, fun v w => ?_⟩
  · rintro ⟨x, p⟩ ⟨y, q⟩
    rw [basis_apply, basis_apply, clm_add, clm_add, add_apply, add_apply,
      iso, iso, zero_add, add_zero, (isSymp_canon Q).skew, cross h, cross h, add_comm,
      canon_apply, sub_eq_add_neg]
  · rw [basis_apply, basis_apply, clm_add, linearization h.toFactor,
      linearization h.toFactor.swap, adj_smul, adj_rot, smul_apply,
      dual, normalize_rot, clm_smul (rot θ), ← rot_add_apply, add_neg_cancel, rot_zero,
      ← clm_smul (normalize ..) i, smul_smul, mul_comm i, h.recip, one_smul]
    rfl

end Model

/-! ## Results of the finite calculation -/

section
open Candidate Spectrum

def Candidate.seed : Aug := (orbit, tangent, b)

structure Verified : Prop where
  fold_seed : FoldSeed orbit tangent b
  past_seed : PastSeed pastLine pastTangent
  inverse_exists : Function.Bijective (jac 8⁻¹ seed)
  inverse_bound (v : Aug) : ‖v‖ ≤ 40000 * ‖jac 8⁻¹ seed v‖
  in_disk {m c : ℝ} : Soft.Params m c → InDisk m c
  arc : ∃ z, FoldArc z ∧ Validated seed (z 8) ∧
    (∃ v ∈ Ioo (-0.112713) (-0.112674), HasDerivAt (fun m => angle m (z m).2.2) v 8) ∧
    (∃ x, PastArc pastLine pastTangent (z 8).2.2 x)

theorem finite : Verified := by
  obtain ⟨z, h, hv⟩ := fold_seed.continuation
  exact ⟨fold_seed, past_seed, fold_seed.bijective, fold_seed.lower, disk,
    z, h, hv, along_fold h, (past_seed.entry h.points.self_of_nhds.close).1⟩

theorem exists_arc : ∃ z, FoldArc z :=
  let ⟨z, h, _⟩ := finite.arc
  ⟨z, h⟩

end

/-! ## Contact data -/

def Midpoint (D : Slide) : Plane :=
  (D.m D.S.p0, D.b D.S.p0)

/-- A contact of the soft map at the fold point indexed by `m`.
Here `z` will give the fold arc.

* `midpoint` pins down the system parameters;
* `center` locates the center of the Darboux chart at the actual
  homoclinic;
* in the coordinates provided, the first control is the signed displacement
  in b from the arc; the second control gives the focus angle. -/
structure Touches (z : ℝ → Aug) (m : ℝ) (D : Slide) : Prop where
  contact : D.Contact
  midpoint : Midpoint D = (m, (z m).2.2)
  center : (pcIso 2).symm (D.A.point D.S.p0 0) = state m (z m).2.2 (z m).1 0
  split : ∀ᶠ p in 𝓝 D.S.p0, D.b p = (z (D.m p)).2.2 + p.1
  angle : ∀ᶠ p in 𝓝 D.S.p0, Spectrum.angle (D.m p) (D.b p) = p.2

namespace Model

open Transmit Spectrum

variable {g : Plane → Plane} {p : Plane}

/-! ## Soft saddle -/

section
variable (g : Plane → Plane)

def rho (p : Plane) := r (g p).1 (g p).2

def saddle (p : Plane) : Saddle Plane Q where
  p0 := p
  f t := map (g t).1 (g t).2
  o _ := 0
  L t := basis (g t).1 t.2 (rho g t) (i (g t).1 (g t).2)
  d t := rho g t • rot t.2
  r := rho g p

def mirror : Mirror Plane Q :=
  ⟨fun t => rev (g t).1, id, Neg.neg⟩

end

section
variable (cg : ContDiffAt ℝ ω g p)
include cg

lemma family : Family p (fun t => map (g t).1 (g t).2) :=
  ⟨Eventually.of_forall fun _ => chart .., fun _ => by cd [cd_map, cg]⟩

lemma acts : Acts (saddle g p) true (mirror g) := by
  have : ContDiffAt ℝ ω (fun z : Plane × P4 => rev (g z.1).1 z.2) (p, 0) := by
    cd [cd_rev, cg]
  exact ⟨this.continuousAt, Eventually.of_forall (fun _ => rev_map _ _),
    continuous_id, continuous_neg⟩

variable (hg : Soft.Params (g p).1 (g p).2)
include hg

lemma ev_params : ∀ᶠ t in 𝓝 p, Soft.Params (g t).1 (g t).2 :=
  hg.eventually cg.fst.continuousAt cg.snd.continuousAt

lemma cd_rho : ContDiffAt ℝ ω (rho g) p :=
  (ccomp (cd_rates hg).1 cg : _)

lemma valid (ha : ∀ᶠ t in 𝓝 p, angle (g t).1 (g t).2 = t.2) : Valid (saddle g p) := by
  have hf : ∀ᶠ t in 𝓝 p, Focus (g t).1 (g t).2 t.2 (rho g t) (i (g t).1 (g t).2) := by
    filter_upwards [ev_params cg hg, ha] with t ht eq
    rw [← eq]
    exact focus ht
  have h := hf.self_of_nhds
  refine ⟨family cg, contDiffAt_const, ?_, ?_, hf.mono (fun _ h' => frame h'),
    h.pos, h.small, fun x => ?_⟩
  · change ContDiffAt ℝ ω (fun t => basis (g t).1 t.2 (rho g t) (i (g t).1 (g t).2)) p
    cd [cd_basis h, cg, cd_rho cg hg, (cd_rates hg).2]
  · exact ((cd_rho cg hg).smul (contDiff_rot.contDiffAt.comp p contDiffAt_snd) : _)
  · change ‖rho g p • rot p.2 x‖ = rho g p * ‖x‖
    rw [norm_smul, norm_rot_apply, Real.norm_of_nonneg h.pos.le]

end

/-! ## Arc station -/

open Entry

def up : Pos ≃L[ℝ] Q := (EuclideanSpace.equiv _ _).symm

def entry (g : Plane → Plane) (v : Input → Pos) : Station Plane Q :=
  ⟨fun t => iter (map (g t).1 (g t).2) 5,
    fun t x => up (v (g t, up.symm x))⟩

def curve (t : ℝ) : Q := up (pos t)

lemma cd_curve : ContDiff ℝ ω curve := up.contDiff.comp cd_pos

variable {v : Input → Pos}

lemma entry_point (g : Plane → Plane) (v : Input → Pos) (t : Plane) (x : Q) :
    (entry g v).point t x = pcIso 2 (Entry.point v (g t) (up.symm x)) := by
  have sem : Function.Semiconj (pcIso 2)
      (Soft.T (g t).1 (g t).2) (map (g t).1 (g t).2) := fun _ => (map_pc ..).symm
  rw [Entry.point, sem.iterate_right]
  have iter_apply (ν : ℕ) (k : M Q) (z : P4) : iter k ν z = k^[ν] z := rfl
  simp only [entry, Station.point, iter_apply]
  apply congrArg
  exact Prod.ext (up.apply_symm_apply x).symm rfl

lemma entry_arc (hv : Entry.At v (g p)) :
    Soft.Arc (g p).1 (g p).2
      (fun t => (pcIso 2).symm ((entry g v).point p (curve t))) := by
  simp only [entry_point, curve, ContinuousLinearEquiv.symm_apply_apply]
  exact hv.tested

lemma entry_branch (cg : ContDiffAt ℝ ω g p) (hv : Entry.At v (g p)) :
    UnstableAt (saddle g p) (entry g v) (curve 0) := by
  let pull (w : Plane × Q) : Input := (g w.1, up.symm w.2)
  have cp : ContDiffAt ℝ ω pull (p, curve 0) := by unfold pull; cd [cg]
  have eq : pull (p, curve 0) = (g p, pos 0) :=
    Prod.ext rfl (up.symm_apply_apply _)
  constructor
  · exact (family cg).iter 5
  · exact (ccomp up.contDiff.contDiffAt (ccomp hv.smooth cp eq) : _)
  · have tp : Tendsto pull (𝓝 (p, curve 0)) (𝓝 (g p, pos 0)) :=
      eq ▸ cp.continuousAt.tendsto
    have t := (pcIso 2).continuous.continuousAt.tendsto.comp
      (hv.tail.comp (tendsto_id.prodMap tp))
    rw [ContinuousLinearEquiv.map_zero] at t
    refine t.congr ?_
    rintro ⟨n, s, x⟩
    change _ = (map (g s).1 (g s).2).symm^[n] ((entry g v).point s x)
    rw [entry_point]
    have sem : Function.Semiconj (pcIso 2)
        (Soft.T (g s).1 (g s).2).symm (map (g s).1 (g s).2).symm :=
      fun _ => (symm_pc ..).symm
    exact sem.iterate_right n _

/-! ## Fold station and assembly -/

lemma mirror_branch (cg : ContDiffAt ℝ ω g p) {A : Station Plane Q}
    (ha : StableAt (saddle g p) A 0)
    (he : ∀ t z, rev (g t).1 (A.g t z) = A.g t (z.1, -z.2)) :
    UnstableAt (saddle g p) ⟨A.g, fun t x => -A.v t x⟩ 0 := by
  refine ⟨ha.family, ha.smooth.neg, ?_⟩
  have tc : ContinuousAt (fun z : Plane × P4 => rev (g z.1).1 z.2) (p, 0) :=
    (acts cg).continuous
  have t := tc.tendsto.comp (tendsto_snd.fst_nhds.prodMk_nhds ha.tendsto)
  simp only [rev_fixed] at t
  refine t.congr ?_
  rintro ⟨n, s, x⟩
  change rev (g s).1 ((map (g s).1 (g s).2)^[n] (A.g s (x, A.v s x))) = _
  rw [Function.Semiconj.iterate_right (rev_map (g s).1 (g s).2), he]
  rfl

/-- Combination with the fold bridge. Here `g` maps the two
controls to `(m,b)`; the next step is to set up the controls. -/
theorem touches {z : ℝ → Aug} {m : ℝ}
    (cg : ContDiffAt ℝ ω g p) (ig : (fderiv ℝ g p).IsInvertible)
    (h : AtFold (fun t => (g t).1) (fun t => (g t).2) p (z m).1 (z m).2.1)
    (ha : ∀ᶠ t in 𝓝 p, angle (g t).1 (g t).2 = t.2)
    (hv : ∀ᶠ t in 𝓝 p, Entry.At v (g t))
    (hz : p.1 = 0) (g0 : g p = (m, (z m).2.2))
    (eq : ∀ t, (g t).2 = (z (g t).1).2.2 + t.1) :
    ∃ D, Touches z m D := by
  obtain ⟨W⟩ := h.bridge
  let D : Slide := {
    m := fun t => (g t).1
    b := fun t => (g t).2
    S := saddle g p
    rho := rho g
    rev := fun t => rev (g t).1
    A := W.station h
    C := entry g v
    curve := curve }
  have params := h.point.params
  have st := W.stable h (saddle g p) rfl rfl (fun _ => map_pc _ _)
  have center : (pcIso 2).symm (D.A.point D.S.p0 0) = state m (z m).2.2 (z m).1 0 := by
    have := (W.orbit_state h).self_of_nhds 0
    dsimp only [Function.iterate_zero_apply, Nat.cast_zero] at this
    rw [W.orbit0] at this
    exact this.trans (by simp only [g0, Nat.cast_zero])
  refine ⟨D, ?_, g0, center, Eventually.of_forall eq, ha⟩
  exact {
    zero := hz
    regular := ig
    valid := valid cg params ha
    origin := fun _ => rfl
    rho_smooth := cd_rho cg params
    rotation := fun _ => rfl
    rho_base := rfl
    m_smooth := h.cm
    b_smooth := h.cb
    params := ev_params cg params
    soft := fun _ => map_pc _ _
    rev := fun _ => rev_pc _
    acts := acts cg
    stable := st
    unstable := mirror_branch cg st (W.rev h)
    through := W.through h
    hom_nonzero := W.nonzero h
    rev_station := Eventually.of_forall (W.rev h)
    jet := ⟨smul_eq_zero_of_right _ (W.through h), W.linear h,
      W.quadratic h, W.transverse h⟩
    unstable_arc := entry_branch cg hv.self_of_nhds
    curve_smooth := cd_curve
    arc := hv.mono (fun _ ht => (entry_arc ht : _)) }

end Model

/-! ## Controls -/

namespace Control

open Spectrum

private lemma regular {f g : Plane → Plane} {p : Plane}
    (cf : ContDiffAt ℝ ω f (g p)) (cg : ContDiffAt ℝ ω g p)
    (eq : ∀ᶠ t in 𝓝 p, f (g t) = t) :
    (fderiv ℝ g p).IsInvertible := by
  have left (x) := AutoDiff.diffEq ℝ eq x
  have inj : Function.Injective (fderiv ℝ g p).toLinearMap := by
    apply Function.LeftInverse.injective (g := fderiv ℝ f (g p))
    intro x
    specialize left x
    fd [cf, cg] at left
    exact left
  exact invertible ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩

/-- Local coordinates: `g` from (split, angle) to (m, b).
We clamp the m-coordinate from below only to have global positivity,
convenient for constructing the station chart. -/
lemma coordinates {m : ℝ} {β : ℝ → ℝ} (h : Soft.Params m (β m))
    (cb : ContDiffAt ℝ ω β m)
    (dn : deriv (fun s => angle s (β s)) m ≠ 0) :
    let p : Plane := (0, angle m (β m))
    ∃ g : Plane → Plane, g p = (m, β m) ∧
      (∀ t, 0 < (g t).1) ∧ ContDiffAt ℝ ω g p ∧ (fderiv ℝ g p).IsInvertible ∧
      (∀ t, (g t).2 = β (g t).1 + t.1) ∧
      ∀ᶠ t in 𝓝 p, angle (g t).1 (g t).2 = t.2 := by
  intro p
  let f (z : Plane × ℝ) := angle z.2 (β z.2 + z.1.1) - z.1.2
  have cf : ContDiffAt ℝ ω f (p, m) := by
    unfold f
    cd [cd_angle h, cb]
    exact Prod.ext rfl (add_zero _)
  have zero : f (p, m) = 0 := by simp only [f, p, add_zero, sub_self]
  have inv : (fderiv ℝ (fun s => f (p, s)) m).IsInvertible := by
    simp only [f, p, add_zero, fderiv_sub_const]
    exact fderiv_isInvertible_real dn
  obtain ⟨l, l0, cl, hl, -⟩ := exists_implicit cf (by simp) zero inv
  let k (t) := max (l t) 1
  have ek : k =ᶠ[𝓝 p] l :=
    (cl.continuousAt.eventually (lt_mem_nhds (show 1 < l p by est [l0, h.abs_m]))).mono
      (fun _ ht => max_eq_left ht.le)
  have k0 := ek.self_of_nhds.trans l0
  let g (t) := (k t, β (k t) + t.1)
  have g0 : g p = (m, β m) := by unfold g; rw [k0, show p.1 = 0 from rfl, add_zero]
  have cg : ContDiffAt ℝ ω g p := by
    unfold g
    cd [cb, cl.congr_of_eventuallyEq ek]
    exact k0
  have hz : ∀ᶠ t in 𝓝 p, angle (g t).1 (g t).2 = t.2 := by
    filter_upwards [ek, hl] with t et ht
    unfold g
    rw [et]
    exact sub_eq_zero.mp ht
  refine ⟨g, g0, fun _ => lt_of_lt_of_le zero_lt_one (le_max_right ..), cg, ?_, fun _ => rfl, hz⟩
  apply regular (f := fun x => (x.2 - β x.1, angle x.1 x.2)) _ cg
  · exact hz.mono fun _ ht => Prod.ext (add_sub_cancel_left _ _) ht
  · rw [g0]
    cd [cb, cd_angle h]

private lemma splits {m b : Plane → ℝ} {β : ℝ → ℝ} {p : Plane} {u e : L}
    (h : FoldPoint (m p) (b p) u e) (cm : ContDiffAt ℝ ω m p)
    (eq : ∀ t, b t = β (m t) + t.1)
    (db : HasDerivAt β (⟪e, T 2 u⟫ / ((m p)^2 * ⟪e, T 1 u⟫)) (m p)) (v : Plane) :
    fderiv ℝ b p v * ⟪e, T 1 u⟫ -
      fderiv ℝ m p v / (m p)^2 * ⟪e, T 2 u⟫ = v.1 * ⟪e, T 1 u⟫ := by
  rw [funext eq]
  fd [db, cm]
  est [h.pos, h.pair1.1]

def b (z : ℝ → Aug) (s : ℝ) := (z s).2.2

def theta (z : ℝ → Aug) (s : ℝ) := angle s (b z s)

/-- The point on the arc indexed by `m` is ready for the contact
construction. This is an open condition in `m` (`Ready.near`). -/
structure Ready (z : ℝ → Aug) (v : Entry.Input → Entry.Pos) (m : ℝ) : Prop where
  smooth : ContDiffAt ℝ ω z m
  points : ∀ᶠ s in 𝓝 m, FoldPoint s (b z s) (z s).1 (z s).2.1
  entry : ∀ᶠ p in 𝓝 (m, b z m), Entry.At v p
  deriv_ne : deriv (theta z) m ≠ 0

namespace Ready

variable {z : ℝ → Aug} {v : Entry.Input → Entry.Pos} {m : ℝ} (h : Ready z v m)
include h

lemma cd_b : ContDiffAt ℝ ω (b z) m := h.smooth.snd.snd

lemma cd_theta : ContDiffAt ℝ ω (theta z) m := by
  unfold theta
  cd [h.cd_b, cd_angle h.points.self_of_nhds.params]

lemma touches : ∃ D, Touches z m D := by
  let p : Plane := (0, theta z m)
  have point := h.points.self_of_nhds
  obtain ⟨g, g0, pos, cg, ig, eq, ha⟩ := coordinates point.params h.cd_b h.deriv_ne
  change g p = _ at g0
  have fold : FoldPoint (g p).1 (g p).2 (z m).1 (z m).2.1 := by rw [g0]; exact point
  have hf : AtFold (fun t => (g t).1) (fun t => (g t).2) p (z m).1 (z m).2.1 := by
    refine ⟨fold, pos, cg.fst, cg.snd, splits fold cg.fst eq ?_⟩
    rw [g0]
    exact fold_derivative h.smooth h.points
  change ContDiffAt ℝ ω g p at cg
  have hv := cg.continuousAt.tendsto
  rw [g0] at hv
  exact Model.touches cg ig hf ha (hv.eventually h.entry) rfl g0 eq

lemma near : ∀ᶠ s in 𝓝 m, Ready z v s := by
  have curve := tendsto_id.prodMk_nhds h.cd_b.continuousAt.tendsto
  have vel : ContDiffAt ℝ ω (fun t => deriv (theta z) t) m := by
    cd [h.cd_theta]
  filter_upwards [h.smooth.eventually (by simp), eventually_eventually_nhds.mpr h.points,
    curve.eventually (eventually_eventually_nhds.mpr h.entry),
    vel.continuousAt.eventually_ne h.deriv_ne] with s a b c d
  exact ⟨a, b, c, d⟩

lemma frequent : ∃ᶠ s in 𝓝 m, Irrational (theta z s / Real.pi) := by
  have hd := (h.cd_theta.hasStrictDerivAt (by simp)).div_const Real.pi
  have he := hd.map_nhds_eq (div_ne_zero h.deriv_ne Real.pi_ne_zero)
  have h' := mem_closure_iff_frequently.mp (dense_irrational (theta z m / Real.pi))
  rw [← he] at h'
  exact h'

end Ready

lemma ready {z : ℝ → Aug} (h : FoldArc z) : ∃ v, Ready z v 8 := by
  obtain ⟨v, hv⟩ := (Candidate.past_seed.entry h.points.self_of_nhds.close).2
  obtain ⟨a, ha, da⟩ := along_fold h
  exact ⟨v, h.smooth, h.points, hv, ne_of_eq_of_ne da.deriv (by est [ha.2])⟩

end Control

/-! ## Conclusion -/

/-- All along a short arc we have the homoclinic contact, including
the controls and the large-arc test. In particular this applies to
the arc in `finite`. -/
theorem touch {z : ℝ → Aug} (h : FoldArc z) :
    ∀ᶠ m in 𝓝 8, ∃ D, Touches z m D :=
  let ⟨_, hv⟩ := Control.ready h
  hv.near.mono fun _ hm => hm.touches

/-- These fold parameters are approximated by ones with irrational angle. -/
theorem accum {z : ℝ → Aug} (h : FoldArc z) :
    ∀ᶠ m in 𝓝 8, (m, (z m).2.2) ∈ closure (Midpoint '' {D | D.Good}) := by
  obtain ⟨_, hv⟩ := Control.ready h
  filter_upwards [hv.near, (touch h).eventually_nhds] with m hm ht
  apply mem_closure_iff_frequently.mpr
  refine (tendsto_id.prodMk_nhds hm.cd_b.continuousAt.tendsto).frequently ?_
  refine (hm.frequent.and_eventually ht).mono ?_
  rintro s ⟨irr, D, hD⟩
  have eq : Control.theta z s = D.S.p0.2 := by
    have := congrArg (fun p => Spectrum.angle p.1 p.2) hD.midpoint
    exact this.symm.trans hD.angle.self_of_nhds
  rw [eq] at irr
  exact ⟨D, ⟨hD.contact, irr⟩, hD.midpoint⟩

theorem fold : FoldSpec := by
  obtain ⟨_, h⟩ := exists_arc
  obtain ⟨_, D, hD, _⟩ := closure_nonempty_iff.mp ⟨_, (accum h).self_of_nhds⟩
  exact ⟨D, hD⟩

end OAI.MathematicalPhysics.NewtonianGravity.Two.U.Fold
