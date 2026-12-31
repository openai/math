module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.API
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh.Weld
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Change.ChangeAPI
public import Mathlib.Analysis.Matrix.PosDef
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.Radialize
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.AnalysisCompactIntegral
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Render.Gas.GasCoeff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Glass: plane amplitudes, sparks and weld moments

Deterministic identities used to weld the deck data.

* `Cof`: write the constraint residual exactly in the quadratic
  form used by our abstract weld analysis (`Mill`); (de)coding.
* `Note`: amplitudes at a single frequency for one polarization and
  sign. Signs, transformations of amplitudes and plane identities
  connecting different variables (raw metric, ADM forms, cofactor
  variables, split variables and rotation between them).
* `vat`, `send`, `den`: constraints as charges; response to a null
  dust source agrees with `Plane.src`. The denominator allows us to
  express profile weights using only spatial geometry.
* `dose`: integrating ink as a source; only sees brightness.
* `gram`: response Gram matrix, invertible where there's a positive
  patch in a nonnegative spectrum.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open scoped _root_.Matrix ComplexConjugate Matrix.Norms.Elementwise Topology _root_.ContDiff
open scoped FastInstances FastInstances.Normed FastInstances.Elementwise
sb_fix_matrix
open Ultra Micro Stat _root_.Filter Constraint Stat.Rf CEFE Plane
open Constraint.Change (Jet)
open CEFE.Wave (Pol)
local notation "G4" => Mat 4 4

local notation "N" => Freq.N
local infixr:25 " ⟶ᵣ " => Line
local notation "M" => Mat 3 3

attribute [local irreducible] GBound
attribute [local instance 1002] Pi.addCommGroup Pi.addCommMonoid Pi.module

open scoped QuickFinite

/-! ## Cofactor residual at zero cosmological constant

First write the lower term as a quadratic form. -/

namespace Cof

section
variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

def polarize (q : E → G) : E ⟶ᵣ E ⟶ᵣ G :=
  (2:ℝ)⁻¹ • fderiv ℝ (fderiv ℝ q) 0

lemma polarize_sq (q : E → G) (hq : ContDiff ℝ ∞ q) (v : E)
    (hv : ∀ r : ℝ, q (r • v) = r^2 • q v) :
    polarize q v v = q v := by
  have dl (r : ℝ) : HasDerivAt (fun s : ℝ => s • v) v r := by
    simpa only [one_smul] using (hasDerivAt_id' r).smul_const v
  have dd (r : ℝ) : fderiv ℝ q (r • v) v = (2*r) • q v := by
    have h := (hq.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (dl r)
    simp only [Function.comp_def, hv] at h
    apply h.unique
    simpa using (hasDerivAt_pow 2 r).smul_const (q v)
  have dd' := ((hq.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _).hasFDerivAt
    |>.comp_hasDerivAt 0 (dl 0)
    |>.clm_apply (hasDerivAt_const _ v)
  simp only [Function.comp_apply, map_zero, add_zero, dd, zero_smul] at dd'
  have d := dd'.unique (((hasDerivAt_id' _).const_mul _).smul_const _)
  simp [polarize,d]

lemma cd_polarize {h : H} {q : H → E → G}
    (hq : ContDiffAt ℝ ∞ (Function.uncurry q) (h,0)) :
    ContDiffAt ℝ ∞ (fun z => polarize (q z)) h := by
  unfold polarize
  apply ContDiffAt.const_smul
  refine ContDiffAt.fderiv (n := ∞) ?_ contDiffAt_const (by simp)
  refine ContDiffAt.fderiv (f := fun z : H × E => q z.1) (n := ∞) ?_
    contDiffAt_snd (by simp)
  exact hq.comp ((h,(0:E)),0) (contDiffAt_fst.fst.prodMk contDiffAt_snd)

end

def form (h : M) (j : Jet) : Bill :=
  Change.lower 0 ((h,j.1.2),j.2)

lemma toK_linear (h : M) : IsLinearMap ℝ (toK h) := by
  constructor
  · simp only [toK, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, add_smul]
    exact fun _ _ => add_sub_add_comm ..
  · simp [toK, smul_sub, mul_smul]

lemma fromK_linear (h : M) : IsLinearMap ℝ (fromK h) := by
  constructor
  · simp only [fromK, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, add_div, add_smul]
    exact fun _ _ => add_sub_add_comm ..
  · simp [fromK, smul_sub, mul_div_assoc, mul_smul]

section
open Constraint.Change
variable (h : M) (f : Sp3 M)
    (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (r : ℝ)

lemma gamma_smul : gamma h (r • f) = r • gamma h f := by
  funext i a b
  simp only [gamma, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub,
    mul_left_comm _ r, ← Finset.mul_sum]

lemma lowScalar_quad :
    lowScalar h (r • f) (r • Γ) = r ^ 2 * lowScalar h f Γ := by
  simp only [lowScalar, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    sq, mul_mul_mul_comm r _ r, ← mul_sub, ← Finset.mul_sum, mul_left_comm _ (r*r)]

lemma extrinsic_quad (k : M) : extrinsic 0 h (r • k) = r ^ 2 * extrinsic 0 h k := by
  simp [extrinsic]
  ring

lemma lowMom_quad :
    lowMom (r • h) (r • Γ) = r ^ 2 • lowMom h Γ := by
  funext i
  simp only [lowMom, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
    sq, mul_mul_mul_comm r _ r, ← mul_add, ← Finset.mul_sum]

lemma form_quad (j : Jet) : form h (r • j) = r ^ 2 • form h j := by
  have e : (fun i => fderiv ℝ fromH h ((r • j.2) i)) =
      r • fun i => fderiv ℝ fromH h (j.2 i) :=
    funext fun i => map_smul (fderiv ℝ fromH h) r (j.2 i)
  simp only [form, lower, dec, Prod.smul_fst, Prod.smul_snd, e, gamma_smul,
    (fromK_linear _).map_smul, lowScalar_quad, extrinsic_quad, lowMom_quad, ← mul_add]
  rfl

end

variable [Change.API]

lemma cd_form {h : M} (hd : 0 < h.det) (j : Jet) :
    ContDiffAt ℝ ∞ (Function.uncurry form) (h,j) :=
  ContDiffAt.comp (h,j) (Change.API.lower 0 (z := ((h,j.1.2),j.2)) hd)
    ((contDiffAt_fst.prodMk contDiffAt_snd.fst.snd).prodMk contDiffAt_snd.snd)

def mill : Mill where
  head := (ContinuousLinearMap.fst ℝ M M).comp (.fst ℝ _ _)
  C h := polarize (form h)
  domain := {h | 0 < h.det}
  cd _ hd := cd_polarize (cd_form hd _)
  seat _ := rfl

lemma burst {h : M} (hd : 0 < h.det) (j : Jet) :
    mill.burst h j = Change.lower 0 ((h,j.1.2),j.2) := by
  apply polarize_sq (form h) _ _ (fun r => form_quad h r j)
  exact contDiff_iff_contDiffAt.mpr fun v =>
    (cd_form hd v).comp v (contDiffAt_const.prodMk contDiffAt_id)

lemma demand_encode {d : Pair} {x} (hv : Constraint.Valid d)
    (hc : ContDiffAt ℝ 2 d x) :
    mill.demand (encode d) x = Constraint.Res 0 d x := by
  have he := Change.API.identity_at 0
    (.of_forall fun y => And.intro (hv.2 y) (hv.1 y).2) hc
  rw [he]
  exact congrArg (_ + ·) (burst ((Change.encode_valid hv).2 x).det_pos
    (Change.jet (encode d) x))

end Cof

/-! ## Charting -/

section
variable {E G H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

variable [TorBoxAPI] [Harmony] [Freq] [Later]
variable {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]
  {F : Film c I J}

theorem Film.Low.acts {s : Set E} (f : E → G → H)
    {y : Shot E} {a : Stage E} {A : Amp J E}
    {z : Shot G} {b : Stage G} {B : Amp J G}
    (h : F.Low y a A) (k : F.High z b B)
    (ha : ∀ x : Hy (V 3), Halo 2 s (a x))
    (hl : ∀ e, IsLinearMap ℝ (f e))
    (hc : ∀ e ∈ s, ∀ g, ContDiffAt ℝ ∞ (fun x => f x g) e) :
    F.High (fun ω₀ => fun x => f (y ω₀ x) (z ω₀ x)) (fun x => f (a x) (b x))
      (fun p => f (a p.x) (B p)) := by
  have he := h.chart (φ := fun e => Rf.F.Lin.cl (hl e))
    (fun e h => cd_clm (hc e h)) ha
  exact he.mul_high k (.id ℝ _)

end

/-- The metric field stays (in the sharp-standard-part sense)
in the positive cone. -/
def Space (a : Stage M) : Prop :=
  ∀ x : Hy (V 3), Halo 2 {z : M | z.PosDef} (a x)

lemma Space.safe {a : Stage M} (ha : Space a) :
    Ev (∀ x, (a x).IsSymm → (a x).PosDef) :=
  ev_forall.mpr fun x => (ha x).ev (fun _ hz => Matrix.PosDef.eventually_symm hz)

section
variable [Change.API]

lemma cd_toH {h : M} (hd : 0 < h.det) :
    ContDiffAt ℝ ∞ toH h :=
  ((Change.API.enc (z := (h,0)) hd).comp h
    (contDiffAt_id.prodMk contDiffAt_const)).fst

lemma cd_fromH {h : M} (hd : 0 < h.det) :
    ContDiffAt ℝ ∞ fromH h :=
  ((Change.API.dec (z := (h,0)) hd).comp h
    (contDiffAt_id.prodMk contDiffAt_const)).fst

lemma Space.encode {a : Stage M} (ha : Space a) : Space (toH ∘ a) :=
  fun x => (ha x).map (fun _ hz => (cd_toH (Matrix.PosDef.det_pos hz)).continuousAt)
    fun _ hz => Change.toH_posDef hz

lemma Space.decode {a : Stage M} (ha : Space a) : Space (fromH ∘ a) :=
  fun x => (ha x).map (fun _ hz => (cd_fromH (Matrix.PosDef.det_pos hz)).continuousAt)
    fun _ hz => Change.fromH_posDef hz

lemma Space.anchor {a : Stage Stack} (ha : Space (fst a)) : Cof.mill.Anchor a :=
  fun x => (ha x).mono fun _ hz => Matrix.PosDef.det_pos hz

def key (h : M) (v : Stack) : Stack :=
  (fderiv ℝ toH h v.1, toK h v.2)

def unk (h : M) (v : Stack) : Stack :=
  (fderiv ℝ fromH h v.1, fromK (fromH h) v.2)

omit [Change.API] in
lemma key_smul (h : M) (r : ℝ) (v : Stack) : key h (r • v) = r • key h v :=
  Prod.ext (map_smul _ _ _) ((Cof.toK_linear h).map_smul r _)

omit [Change.API] in
lemma key_zero (h : M) : key h 0 = 0 := by
  simpa only [zero_smul] using key_smul h 0 0

lemma unk_key {h : M} (hd : 0 < h.det) (v : Stack) : unk (toH h) (key h v) = v := by
  have hH : 0 < (toH h).det := by rw [Change.det_toH hd]; exact pow_pos hd _
  have he : fromH ∘ toH =ᶠ[𝓝 h] id :=
    (continuous_id.matrix_det.continuousAt.eventually (lt_mem_nhds hd)).mono
      fun _ hx => Change.fromH_toH hx
  have hd' := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ ((cd_fromH hH).differentiableAt (by simp))
    ((cd_toH hd).differentiableAt (by simp)), fderiv_id] at hd'
  rw [unk, key, Change.fromH_toH hd]
  exact Prod.ext (DFunLike.congr_fun hd' v.1) (Change.fromK_toK hd v.2)

namespace Film.Stave

variable [TorBoxAPI] [Harmony] [Freq] [Later]
variable {S : Session} {c : Codec S} {I J : Type} [Fintype I] [Fintype J]
  {F : Film c I J}

variable {a : Stage Stack} {A : Amp J Stack} {y : Shot Stack}

lemma keyed (h : F.Stave y a A) (ha : Space (fst a)) :
    F.Stave (fun δ => encode (y δ)) (encode a)
      (fun p => key (fst a p.x) (A p)) :=
  ⟨h.low.chart (φ := toH) (fun _ hz => cd_toH (Matrix.PosDef.det_pos hz)) ha,
    h.low.acts toK h.high ha Cof.toK_linear fun g hg k =>
      ((Change.API.enc (z := (g,k)) (Matrix.PosDef.det_pos hg)).comp g
        (contDiffAt_id.prodMk contDiffAt_const)).snd⟩

lemma unkeyed (h : F.Stave y a A) (ha : Space (fst a)) :
    F.Stave (fun δ => decode (y δ)) (decode a)
      (fun p => unk (fst a p.x) (A p)) :=
  ⟨h.low.chart (φ := fromH) (fun _ hz => cd_fromH (Matrix.PosDef.det_pos hz)) ha,
    h.low.acts (fun g => fromK (fromH g)) h.high ha (fun _ => Cof.fromK_linear _) fun g hg k =>
      ((Change.API.dec (z := (g,k)) (Matrix.PosDef.det_pos hg)).comp g
        (contDiffAt_id.prodMk contDiffAt_const)).snd⟩

lemma unkey (h : F.Stave y (encode a) (fun p => key (fst a p.x) (A p)))
    (ha : Space (fst a)) (hv : Ev (Constraint.Valid a)) :
    F.Stave (fun δ => decode (y δ)) a A :=
  (h.unkeyed ha.encode).congr (always fun _ _ => rfl)
    (hv.mono Change.decode_encode)
    (hv.mono fun hv _ _ => unk_key (hv.2 _).det_pos _)

omit [Change.API] in
lemma safe (h : F.Stave y a A) (ha : Space (fst a)) :
    ∀ᶠ δ in S.hp, Ev (Constraint.IsSymm (y δ) → Constraint.Valid (y δ)) := by
  filter_upwards [h.low.halo ha] with δ ha
  exact (Space.safe ha).mono fun k t => ⟨t, fun x => k x (t x).1⟩

end Film.Stave

end

/-! ## Mirrored notes

A note encodes one of the vectors in a covariance fan. It includes
the polarization and longitudinal map, and the mirror flag for
conjugating the wave. The plane formulas in Plane are for direct
(nonmirror) waves. -/

section
variable {E : Type*}

def rev [Neg E] (m : Bool) (η : E) : E :=
  if m then -η else η

lemma rev_rev [InvolutiveNeg E] (m : Bool) (η : E) :
    rev m (rev m η) = η := by cases m <;> simp [rev]

lemma rev_ne [AddGroup E] (m : Bool) {η : E} (he : η ≠ 0) : rev m η ≠ 0 := by
  cases m <;> simp [rev,he]

end

def revStar {E : Type*} [Star E] (m : Bool) (x : E) : E :=
  if m then star x else x

def swap (v : Stack) : Stack := (v.1,-v.2)

lemma swap_swap (v : Stack) : swap (swap v) = v :=
  Prod.ext rfl (neg_neg _)

lemma key_swap (h : M) (v : Stack) : key h (swap v) = swap (key h v) :=
  Prod.ext rfl ((Cof.toK_linear h).map_neg _)

lemma enc_swap (v : Stack) : enc (swap v) = swap (enc v) :=
  Prod.ext rfl ((Cof.toK_linear _).map_neg _)

lemma dec_swap (v : Stack) : dec (swap v) = swap (dec v) :=
  Prod.ext rfl ((Cof.fromK_linear _).map_neg _)

structure Note where
  m : Bool
  v : Pol
  l : F.LongValue

namespace Note

variable (u : Note)

def gauge (h : M) (η : V 3) : V 4 :=
  u.l (TT h (rev u.m η) u.v)

/-- ADM amplitude: spatial metric amplitude, then K amplitude without i. -/
def forms (h : M) (η : V 3) : Stack :=
  let e := rev u.m η; let l := u.gauge h η
  (ac h e u.v l, rev u.m (bc h e u.v l))

def coded (h : M) (η : V 3) : Stack :=
  key h (u.forms h η)

def metric (G : G4) (η : V 3) : G4 :=
  Plane.mode G (rev u.m η) u.v (u.gauge (sliceMetric G) η)

def dt (G : G4) (η : V 3) : G4 :=
  rev u.m (Bichar.wav G (rev u.m η) 0 • u.metric G η)

def turn (h : M) (η : V 3) : LorAlg :=
  rot h (rev u.m η) u.v (u.gauge h η)

def leg (G : G4) (η : V 3) : Sp3 (V 4) :=
  let h := sliceMetric G; let e := rev u.m η
  tail (Wave.waveE (sliceCoframe G) 1 (size h e) (normal h e) u.v (u.gauge h η))

def spin (G : G4) (η : V 3) : Sp3 LorAlg :=
  let h := sliceMetric G; let e := rev u.m η
  rev u.m (tail (Wave.waveA (sliceCoframe G) (size h e) (normal h e) u.v))

def lifted (m : G4) (i : Tcr) (η : V 3) : F.CV F.State :=
  revStar u.m (F.lifted m i true (rev u.m η) u.l u.v)

def raw (G : G4) (η : V 3) : Ri.RawIx → ℂ :=
  revStar u.m (Ri.rawMode G (rev u.m η) u.l u.v)

lemma raw_metric (G : G4) (η : V 3) (i j : Fin 4) :
    u.raw G η (.inl (true,i,j)) = rad η * (u.metric G η i j : ℂ) := by
  rcases u with ⟨_ | _,v,l⟩ <;> simp only [raw, metric, Ri.rawMode, revStar, rev,
    Bool.false_eq_true, ↓reduceIte, Pi.star_apply, rad_neg, Complex.star_def, map_mul,
    Complex.conj_ofReal, gauge, Plane.TT]

lemma raw_dt (G : G4) (η : V 3) (i j : Fin 4) :
    u.raw G η (.inl (false,i,j)) = Complex.I * (u.dt G η i j : ℂ) := by
  rcases u with ⟨_ | _,v,l⟩ <;> simp only [raw, dt, metric, Ri.rawMode, revStar, rev,
    Bool.false_eq_true, ↓reduceIte, Pi.star_apply, Complex.star_def, map_mul,
    Complex.conj_ofReal, Complex.conj_I,
    Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg,
    Complex.ofReal_mul, neg_mul, mul_neg, mul_assoc, gauge, Plane.TT]

lemma raw_pad (G : G4) (η : V 3) (i) : u.raw G η (.inr i) = 0 := by
  simp only [raw, revStar]
  split
  · exact star_zero _
  · rfl

lemma turn_from_forms (h : M) (η : V 3) :
    rotH h η (u.forms h η).1 + rotK h η (u.forms h η).2 = u.turn h η := by
  rcases u with ⟨_|_,v,l⟩
  · rfl
  · simp only [forms, turn, rot, rev, ↓reduceIte, map_neg, rotH_neg, rotK_neg,
      _root_.neg_apply]

lemma coded_eq (h : M) (η : V 3) : u.coded h η =
    (encH h (rev u.m η) u.v (u.gauge h η),
      rev u.m (encK h (rev u.m η) u.v (u.gauge h η))) := by
  rcases u with ⟨_|_,v,l⟩
  · rfl
  · exact Prod.ext rfl ((Cof.toK_linear _).map_neg _)

variable [Plane.API]

lemma coded_symm {h : M} (hp : h.PosDef) (η : V 3) :
    (u.coded h η).1.IsSymm ∧ (u.coded h η).2.IsSymm := by
  rw [coded_eq]
  refine ⟨encH_symm hp .., ?_⟩
  rcases u with ⟨_|_,v,l⟩
  · exact encK_symm hp.isSymm ..
  · exact (encK_symm hp.isSymm ..).neg

section
variable {G : G4} {η : V 3} (hg : Sliced G) (he : η ≠ 0)
include hg he

lemma metric_forms : sliceMetric (u.metric G η) = (u.forms (sliceMetric G) η).1 :=
  slice_mode hg (rev_ne _ he) _ _

lemma dt_forms :
    kData G (Fin.cons (u.dt G η) (long3 η (u.metric G η))) =
      (u.forms (sliceMetric G) η).2 := by
  have r (a : G4) :
      (Fin.cons (rev u.m (Bichar.wav G (rev u.m η) 0 • a))
        (long3 η a) : Frm G4) =
        rev u.m (long4 (Bichar.wav G (rev u.m η)) a) := by
    funext i
    cases i using Fin.cases with
    | zero => cases u.m <;> rw [Fin.cons_zero] <;> rfl
    | succ i =>
      cases u.m <;> simp [rev, long3, long4, Bichar.wav]
  have b (v : Frm G4) :
      kData G (rev u.m v) = rev u.m (kData G v) := by
    cases u.m
    · rfl
    · exact map_neg _ _
  rw [dt, r, b, metric, kData_mode hg (rev_ne _ he)]
  rfl

lemma leg_response :
    fderiv ℝ (fun z => boostLeg z.1 z.2) (sliceMetric G,1)
      ((u.forms (sliceMetric G) η).1, (u.turn (sliceMetric G) η).mat) = u.leg G η :=
  Plane.API.leg_response hg (rev_ne _ he) u.v _

lemma spin_response [InitialAPI] :
    boostGamma (sliceMetric G) 1 (u.forms (sliceMetric G) η).2
      (long3 η (u.forms (sliceMetric G) η).1)
      (long3 η (u.turn (sliceMetric G) η).mat) =
      u.spin G η := by
  rcases u with ⟨_|_,v,l⟩
  · exact Plane.API.spin_response hg he _ _
  · have r (b a : M) (d : G4) :
        boostGamma (sliceMetric G) 1 (-b) (long3 η a) (long3 η d) =
          -boostGamma (sliceMetric G) 1 b (long3 (-η) a) (long3 (-η) d) := by
      rw [show long3 η a = -long3 (-η) a by funext; simp [long3],
        show long3 η d = -long3 (-η) d by funext; simp [long3]]
      exact (linear_boostGamma _ _).map_neg (b,_,_)
    simp only [forms, turn, spin, rev, ↓reduceIte]
    rw [r, Plane.API.spin_response hg (neg_ne_zero.mpr he)]

end

end Note

/-! ## Principal symbol and stress -/

lemma flux_tip (v : Stack) (η : V 3) :
    ∑ i, flux i (η i • tip η v) = (bil v.1 η η, v.2 *ᵥ η) := by
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sum]
    change ∑ i, ∑ j, η i * (η j * v.1 i j) = _
    simp only [← Finset.mul_sum, mul_comm (η _) (v.1 _ _)]
    rfl
  · rw [Prod.snd_sum]
    funext r
    rw [Finset.sum_apply]
    change ∑ i, η i * v.2 r i = _
    simp only [mul_comm (η _)]
    rfl

lemma rev_tip (m : Bool) (a b : M) (η : V 3) :
    tip η (a, rev m b) = rev m (tip (rev m η) (a,b)) := by
  cases m
  · rfl
  · exact Prod.ext (Prod.ext (neg_zero.symm) rfl) (by funext; simp [tip,rev])

lemma silent_rev (m : Bool) {a b : M} {η : V 3}
    (h : Silent (rev m η) (a,b)) : Silent η (a, rev m b) := by
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl (fun i _ => congrArg _ ?_)
  rw [rev_tip]
  cases m
  · rfl
  · simp only [rev, ↓reduceIte, Pi.neg_apply, neg_smul, smul_neg]

lemma burst_rev (m : Bool) (P : Mill) (h : M) (j : Jet) :
    P.burst h (rev m j) = P.burst h j := by
  cases m
  · rfl
  · simp [rev, Press.burst]

lemma burst_zero (P : Mill) (h : M) :
    P.burst h 0 = 0 :=
  map_zero _

lemma burst_smul (P : Mill) (h : M) (r : ℝ) (j : Jet) :
    P.burst h (r • j) = r ^ 2 • P.burst h j := by
  simp only [Press.burst, map_smul, smul_apply, sq, mul_smul]

lemma tip_zero (η : V 3) : tip η 0 = 0 := by
  simpa only [zero_smul] using tip_smul η 0 0

namespace Note

variable [Plane.API] {h : M} {η : V 3} (hp : h.PosDef) (he : η ≠ 0) (u : Note)
include hp he

lemma silent : Silent η (u.coded h η) := by
  rw [coded_eq]
  apply silent_rev
  rw [Silent, flux_tip, principalH hp (rev_ne _ he), principalK hp (rev_ne _ he)]
  rfl

lemma burst [Change.API] : Cof.mill.burst (toH h) (tip η (u.coded h η)) =
    (-Plane.tone h (rev u.m η) u.v) • src h (rev u.m η) := by
  rw [coded_eq, rev_tip, burst_rev, Cof.burst (Change.toH_posDef hp).det_pos]
  exact Plane.API.stress hp (rev_ne _ he) _ _

end Note

/-! ## Reversal -/

lemma note_flip {l l' : F.LongValue} (hl : ∀ v, l' v = -Plane.flip (l v))
    (m : Bool) (h : M) (η : V 3) (v : Pol) :
    (Note.mk (!m) v l').forms h η = swap ((Note.mk m v l).forms h η) := by
  have e : rev (!m) η = -rev m η := by cases m; rfl; exact (neg_neg _).symm
  simp only [Note.forms, Note.gauge, hl, e, TT_neg, ac_flip, bc_flip]
  cases m
  · rfl
  · exact Prod.ext rfl (neg_neg _).symm

/-! ## Matching split plane lifts -/

/-- Legs contribution to weighted variables (without the radial factor). -/
def legLo : Sp3 (V 4) ⟶ᵣ F.LoSp :=
  F.Lin.cl (f := fun x => (0,fun i => (0,x i,0,0),0))
    (by
      refine ⟨fun x y => ?_, fun r x => ?_⟩
      · exact Prod.ext (add_zero _).symm
          (Prod.ext (funext fun _ => Prod.ext (add_zero _).symm
            (Prod.ext rfl (add_zero _).symm)) (add_zero _).symm)
      · exact Prod.ext (smul_zero _).symm
          (Prod.ext (funext fun _ => Prod.ext (smul_zero _).symm
            (Prod.ext rfl (smul_zero _).symm)) (smul_zero _).symm))

def spinHi : Sp3 LorAlg ⟶ᵣ F.HiSp :=
  F.Lin.cl (f := fun x => (0,x,0))
    (F.lin_zero.pair (F.lin_id.pair F.lin_zero))

def momHi : V 4 ⟶ᵣ F.HiSp :=
  F.Lin.cl (f := fun x => (0,0,x))
    (F.lin_zero.pair (F.lin_zero.pair F.lin_id))

section
variable [Plane.API] {G : G4} (hg : Sliced G)
include hg

lemma coframe_root (η : V 3) :
    pull₁ (sliceCoframe G)⁻¹ (F.root (sliceCoframe G) true η) =
      size (sliceMetric G) η • CEFE.join 1 (normal (sliceMetric G) η) := by
  change pull₁ _ (Bichar.wav (pull (eta 4) (sliceCoframe G)) η) = _
  rw [hg.sliceCoframe_pull, wav_eq_freq hg, Wave.freq, F.pull₁_eq, F.pull₁_eq,
    Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ hg.det_sliceCoframe_pos.ne'.isUnit,
    Matrix.transpose_one, Matrix.one_mulVec]

lemma coframe_size (η : V 3) :
    F.size (sliceCoframe G) true η = size (sliceMetric G) η := by
  rw [F.size, coframe_root hg]
  exact mul_one _

lemma coframe_normal {η : V 3} (he : η ≠ 0) :
    F.normal (sliceCoframe G) true η = normal (sliceMetric G) η := by
  funext i
  rw [F.normal, coframe_size hg, coframe_root hg,
    Pi.smul_apply, tail, Pi.smul_apply, inv_smul_smul₀
      (size_pos hg.sliceMetric_posDef he).ne']
  fin_cases i <;> rfl

variable {η : V 3} (he : η ≠ 0)
include he

lemma Note.low_lift (u : Note) :
    F.fromU (F.uWave (sliceCoframe G) (1,0,0) true
      (rev u.m η) u.l u.v) =
      (legLo (u.leg G η), 0) := by
  erw [F.uWave, F.polAt, coframe_size hg, coframe_normal hg (rev_ne _ he),
    Wave.waveU_physical]
  rfl

lemma Note.high_lift (u : Note) :
    rev u.m (F.fromA (F.aWave (sliceCoframe G) true (rev u.m η) u.v)) =
      (0, spinHi (u.spin G η)) := by
  rw [F.aWave, coframe_size hg, coframe_normal hg (rev_ne _ he)]
  rcases u with ⟨_|_,v,l⟩
  · rfl
  · simp only [spin, rev, ↓reduceIte, map_neg]
    exact Prod.ext (neg_zero) rfl

end

lemma rad_rev (m : Bool) (η : V 3) : rad (rev m η) = rad η := by
  cases m
  · rfl
  · exact rad_neg _

lemma Note.lifted_plane [Plane.API] {G : G4} (u : Note) (hg : Sliced G) {η : V 3} (he : η ≠ 0) :
    u.lifted (sliceCoframe G) (1,0,0) η =
      rad η • F.enc (legLo (u.leg G η), (0:F.HiSp)) +
      Complex.I • F.enc ((0:F.LoSp), spinHi (u.spin G η)) := by
  erw [lifted, F.lifted, rad_rev, ← u.low_lift hg he, ← u.high_lift hg he]
  rcases u with ⟨_|_,v,l⟩
  · rfl
  · simp only [revStar, rev, ↓reduceIte, star_add, star_smul, star_trivial, F.star_enc,
      Complex.star_def, Complex.conj_I, neg_smul, F.enc_neg, smul_neg]

/-! ## Encoded charge -/

open _root_.Matrix
open Bichar (wav aff)

def vat (h : M) (v : V 4) : Bill :=
  ((-2 * h.det) * ((cholesky h).det⁻¹ * v 0),
    -(h⁻¹ *ᵥ ((cholesky h)ᵀ *ᵥ ((cholesky h).det⁻¹ • sp v))))

lemma vat_linear (h : M) : IsLinearMap ℝ (vat h) := by
  constructor
  · intro x y
    simp only [vat, Pi.add_apply, _root_.mul_add, sp_add, smul_add, mulVec_add, neg_add]
    rfl
  · intro r x
    simp only [vat, sp_smul, Pi.smul_apply]
    rewrite [smul_comm _ r, mulVec_smul, mulVec_smul, ← smul_neg,
      smul_eq_mul, mul_left_comm (cholesky h).det⁻¹ r,
      mul_left_comm (-2 * _) r]
    rfl

lemma vat_eval {h : M} (hp : h.PosDef) (t : ℝ) (v : V 3) :
    vat h ((cholesky h).det • tx t v) =
      (-2 * h.det * t, -(h⁻¹ *ᵥ ((cholesky h)ᵀ *ᵥ v))) := by
  rw [vat, sp_smul, sp_tx, Pi.smul_apply, tx_zero,
    inv_smul_smul₀ (det_cholesky_pos hp).ne',
    smul_eq_mul, inv_mul_cancel_left₀ (det_cholesky_pos hp).ne']

lemma vat_charge {d : Data} {x} (hd : d.ValidAt x) :
    vat (d.h x) (charge 0 d x) = Constraint.Res 0 d x := by
  rw [charge, vat_eval hd.pos, mulVec_neg, mulVec_mulVec, ← transpose_mul,
    nonsing_inv_mul _ (isUnit_det_cholesky hd.pos), transpose_one, one_mulVec,
    mulVec_neg, neg_neg]
  change _ = (-(d.h x).det * (d.ham x - 2*0), (d.h x)⁻¹ *ᵥ d.mom x)
  congr 1; ring

def send (e : G4) : G4 ⟶ᵣ V 4 :=
  F.Lin.cl (f := fun s => current e s 0)
    ⟨fun _ _ => congrFun (current_add ..) 0,
     fun _ _ => congrFun (current_smul ..) 0⟩

lemma send_eq (e : G4) (s) : send e s = current e s 0 := rfl

/-- The price denominator $\det C \cdot t$, depending only on
spatial metric and frequency. -/
def den (h : M) (η : V 3) : ℝ :=
  (cholesky h).det * size h η

lemma den_pos {h : M} {η : V 3} (hp : h.PosDef) (he : η ≠ 0) :
    0 < den h η :=
  mul_pos (det_cholesky_pos hp) (size_pos hp he)

section
variable [Plane.API] {G : G4} (hg : Sliced G)
include hg

omit [Plane.API] in
lemma vol_frame :
    √(-G.det) = (sliceCoframe G).det := by
  have e : (eta 4).det = -1 := by simp [eta]
  rw [← Real.sqrt_sq hg.det_sliceCoframe_pos.le]
  congr 1
  conv => lhs; rw [← hg.sliceCoframe_pull]
  rw [pull, det_mul, det_mul, det_transpose, e]
  ring

lemma raised_wave (η : V 3) :
    sliceCoframe G *ᵥ (G⁻¹ *ᵥ wav G η) =
      tx (-size (sliceMetric G) η) (co (sliceMetric G) η) := by
  have i : G⁻¹ =
      (sliceCoframe G)⁻¹ * eta 4 * (sliceCoframe G)⁻¹ᵀ :=
    (congrArg Inv.inv hg.sliceCoframe_pull).symm.trans (by rw [inv_pull, inv_eta])
  have r : pull₁ (sliceCoframe G)⁻¹ (wav G η) = size (sliceMetric G) η •
      CEFE.join 1 (normal (sliceMetric G) η) := by
    simpa only [F.root, ↓reduceIte, F.metric, hg.sliceCoframe_pull] using coframe_root hg η
  rw [i, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec,
    mul_nonsing_inv _ hg.det_sliceCoframe_pos.ne'.isUnit,
    one_mulVec, ← F.pull₁_eq, r, ← size_normal]
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [eta_mulVec_apply, ite_eq_left rfl, tx_zero]
    exact congrArg Neg.neg (mul_one _)
  | succ j =>
    rw [eta_mulVec_apply, ite_eq_right j.succ_ne_zero, tx_succ]
    fin_cases j <;> rfl

lemma den_eq (η : V 3) :
    (sliceCoframe G).det * (-aff G η) = den (sliceMetric G) η := by
  have ht := congrFun (raised_wave hg η) 0
  rw [sliceCoframe_mulVec, tx_zero, tx_zero] at ht
  rw [det_sliceCoframe, mul_comm (sliceLapse G), mul_assoc, aff, mul_neg, ht, neg_neg]
  rfl

lemma price_eq (η : V 3) (d : ℝ) :
    F.price (sliceCoframe G) η d = cell * (d / den (sliceMetric G) η) := by
  rw [F.price, F.metric, hg.sliceCoframe_pull, den_eq hg, mul_div_assoc]
  rfl

lemma send_wave (η : V 3) :
    send (sliceCoframe G) (vecMulVec (wav G η) (wav G η)) =
      (-den (sliceMetric G) η) •
        tx (-size (sliceMetric G) η) (co (sliceMetric G) η) := by
  rw [send_eq, current, hg.sliceCoframe_pull, mul_vecMulVec, vecMulVec_mul,
    ← mulVec_mulVec, raised_wave hg, ← mulVec_transpose,
    hg.isSymm.inv.eq, ← den_eq hg, mul_neg, neg_neg, aff]
  funext i
  simp only [col_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma vat_wave (η : V 3) :
    vat (sliceMetric G) (send (sliceCoframe G) (vecMulVec (wav G η) (wav G η))) =
      src (sliceMetric G) η := by
  rw [send_wave hg, den, mul_comm (cholesky _).det, ← neg_mul, mul_smul,
    (vat_linear _).map_smul, vat_eval hg.sliceMetric_posDef,
    co_back hg.sliceMetric_posDef, src]
  apply Prod.ext
  · simp only [Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.smul_snd, Prod.snd_neg, neg_smul, smul_neg, neg_neg]

end

/-! ## Source kernel -/

/-- Source per unit ink. -/
def rate (h : M) (η : V 3) : Bill :=
  (den h η)⁻¹ • src h η

section
variable {h : M} {η : V 3} {k : ℕ∞ω}

lemma cd_den (hp : h.PosDef) (he : η ≠ 0) :
    ContDiffAt ℝ k (fun z => den z.1 z.2) (h,η) :=
  ((contDiffAt_cholesky hp).matrix_det.comp (h,η) contDiffAt_fst).mul (cd_size hp he)

lemma cd_src (hp : h.PosDef) (he : η ≠ 0) :
    ContDiffAt ℝ k (fun z => src z.1 z.2) (h,η) :=
  ((contDiffAt_const.mul contDiffAt_fst.matrix_det).mul
    ((cd_size hp he).pow 2)).prodMk
    ((cd_size hp he).smul
      ((contDiffAt_fst.matrix_inv hp.det_pos.ne').matrix_mulVec contDiffAt_snd))

lemma cd_rate (hp : h.PosDef) (he : η ≠ 0) :
    ContDiffAt ℝ k (fun z => rate z.1 z.2) (h,η) :=
  ((cd_den hp he).inv (den_pos hp he).ne').smul (cd_src hp he)

variable (h η) {r : ℝ} (hr : 0 < r)
include hr

lemma den_smul : den h (r • η) = r * den h η := by
  rw [den, den, size_smul _ _ hr, mul_left_comm]

lemma src_smul : src h (r • η) = r ^ 2 • src h η := by
  rw [src, src, size_smul _ _ hr, mulVec_smul]
  apply Prod.ext
  · simp only [Prod.smul_fst, smul_eq_mul]; ring
  · simp only [Prod.smul_snd, smul_smul]
    congr 1; ring

lemma rate_smul : rate h (r • η) = r • rate h η := by
  rw [rate, rate, den_smul _ _ hr, src_smul _ _ hr, smul_smul, smul_smul,
    _root_.mul_inv_rev, sq, mul_assoc, inv_mul_cancel_left₀ hr.ne', mul_comm]

end

private lemma unique_wave {h : M} (hp : h.PosDef) {η : V 3}
    {a : ℝ} {b : V 3 ⟶ᵣ ℝ} (hu : ∀ᶠ z in 𝓝 η, size h z * a + b z = 0) :
    a = 0 ∧ ∀ z, b z = 0 := by
  have center := hu.self_of_nhds
  have seg (v : V 3) : ∃ r : ℝ, r ≠ 0 ∧
      size h (η + r • v) * a + (b η + r * b v) = 0 ∧
      size h (η - r • v) * a + (b η - r * b v) = 0 := by
    have t : Tendsto (fun r : ℝ => r • v) (𝓝[≠] 0) (𝓝 0) := by
      have t : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using t.smul_const v
    have p : Tendsto (fun r : ℝ => η + r • v) (𝓝[≠] 0) (𝓝 η) := by
      simpa using t.const_add η
    have m : Tendsto (fun r : ℝ => η - r • v) (𝓝[≠] 0) (𝓝 η) := by
      simpa using t.const_sub η
    apply Eventually.exists (f := 𝓝[≠] 0)
    filter_upwards [self_mem_nhdsWithin, p.eventually hu, m.eventually hu] with r hr pu mu
    exact ⟨hr, by simpa using pu, by simpa using mu⟩
  have ha : a = 0 := by
    by_contra hn
    have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := b.toLinearMap)
      (by simp [V])
    obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
    obtain ⟨r,hr,hp₁,hm₁⟩ := seg v
    simp only [show b v = 0 from hv, mul_zero, add_zero, sub_zero] at hp₁ hm₁
    have hp₂ : size h (η + r • v) = size h η :=
      mul_right_cancel₀ hn (add_right_cancel (hp₁.trans center.symm))
    have hm₂ : size h (η - r • v) = size h η :=
      mul_right_cancel₀ hn (add_right_cancel (hm₁.trans center.symm))
    have e (w : V 3) :
        size h (η+w) ^ 2 + size h (η-w) ^ 2 = 2 * (size h η ^ 2 + size h w ^ 2) := by
      simp only [size, co, rad_sq, mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add,
        sub_dotProduct, dotProduct_sub]
      ring
    have q := e (r • v)
    rw [hp₂, hm₂] at q
    linarith only [q, pow_pos (size_pos hp (smul_ne_zero hr hv')) 2]
  refine ⟨ha, fun v => ?_⟩
  obtain ⟨r,hr,hp₁,-⟩ := seg v
  simp only [ha, mul_zero, zero_add] at center hp₁
  simpa [center,hr] using hp₁

/-- Spanning in every angular patch. -/
lemma src_span {h : M} {η : V 3} (hp : h.PosDef) (he : η ≠ 0)
    (L : Bill ⟶ᵣ ℝ) (hu : ∀ᶠ z in 𝓝 η, L (src h z) = 0) :
    ∀ x, L x = 0 := by
  let a := L (-2*h.det,0)
  let b := (L.comp (.inr ℝ _ _)).comp (h⁻¹.mulVecLin.toContinuousLinearMap)
  have hlo : ∀ᶠ z in 𝓝 η, size h z * a + b z = 0 := by
    filter_upwards [hu, eventually_ne_nhds he] with z hz he
    have e : src h z = size h z •
        (size h z • ((-2*h.det,0) : Bill) + (0,h⁻¹ *ᵥ z)) := by
      apply Prod.ext
      · simp only [src, Prod.smul_fst, Prod.fst_add, add_zero, smul_eq_mul]; ring
      · simp only [src, Prod.smul_snd, Prod.snd_add, smul_zero, zero_add]
    rw [e,map_smul,map_add,map_smul,smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (size_pos hp he).ne'
  obtain ⟨ha,hb⟩ := unique_wave hp hlo
  rintro ⟨x,v⟩
  have av : L (0,v) = 0 := by
    have k : L (0,h⁻¹ *ᵥ (h *ᵥ v)) = 0 := hb _
    rwa [mulVec_mulVec,nonsing_inv_mul _ hp.det_pos.ne'.isUnit,one_mulVec] at k
  change L _ = 0 at ha
  have ax : L (x,0) = 0 := by
    rw [show (x,(0:V 3)) = (x / (-2*h.det)) • ((-2*h.det,0):Bill) from ?_,
      map_smul,ha,smul_zero]
    exact Prod.ext (div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hp.det_pos.ne')).symm
      (smul_zero _).symm
  rw [show (x,v) = (x,0)+(0,v) by simp, map_add, ax,av,add_zero]

/-! ## Integrals in a hard annulus -/

open Render.Gas MeasureTheory _root_.Set

section
variable {E : Type} [NormedAddCommGroup E]

def Clear (f : V 3 → E) : Prop :=
  ∀ η, η ≠ 0 → ContinuousAt f η

structure Band (f : V 3 → E) : Prop where
  clear : Clear f
  hard : ∃ a b : ℝ, 0 < a ∧ ∀ η, f η ≠ 0 → rad η ∈ Icc a b

variable {f : V 3 → E}

lemma Band.zero (hf : Band f) : f 0 = 0 := by
  obtain ⟨a,b,ha,h⟩ := hf.hard
  by_contra hz
  simpa using lt_of_lt_of_le ha (h 0 hz).1

lemma Band.norm (hf : Band f) :
    ∃ a b : ℝ, 0 < a ∧ ∀ η, f η ≠ 0 → ‖η‖ ∈ Icc a b := by
  obtain ⟨a,b,ha,h⟩ := hf.hard
  refine ⟨a / √(↑(3:ℕ)), b, by positivity, fun η he => ?_⟩
  exact ⟨(div_le_iff₀' (by positivity)).mpr ((h η he).1.trans (rad_le _)),
    (norm_le_rad _).trans (h η he).2⟩

lemma Band.cont (hf : Band f) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun η => ?_
  by_cases he : η = 0
  · subst η
    obtain ⟨a,b,ha,h⟩ := hf.hard
    apply (continuousAt_const (y := (0:E))).congr
    have hlt : rad (0:V 3) < a := by simpa
    filter_upwards [continuous_rad.continuousAt.eventually (gt_mem_nhds hlt)] with η hη
    symm
    by_contra he
    exact not_le.mpr hη (h η he).1
  · exact hf.clear _ he

lemma Band.compact (hf : Band f) : HasCompactSupport f := by
  obtain ⟨a,b,-,h⟩ := hf.norm
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b)
  intro η he
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (h η he).2

lemma Band.int (hf : Band f) : Integrable f :=
  hf.cont.integrable_of_hasCompactSupport hf.compact

end

lemma Band.smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V 3 → ℝ} {g : V 3 → E} (hf : Band f) (hg : Clear g) :
    Band (fun η => f η • g η) := by
  obtain ⟨a,b,ha,h⟩ := hf.hard
  exact ⟨fun η he => (hf.clear η he).smul (hg η he),
    a,b,ha,fun η hn => h η (fun hz => hn (by rw [hz, zero_smul]))⟩

section
variable {f : V 3 → ℝ}

lemma Band.ray_int (hf : Band f) {η : V 3} (he : η ≠ 0) :
    Integrable (fun r : ℝ => r^3 * f (r • η)) := by
  have h : Continuous (fun r : ℝ => r^3 * f (r • η)) :=
    (continuous_id'.pow 3).mul (hf.cont.comp (continuous_id'.smul continuous_const))
  refine h.integrable_of_hasCompactSupport ?_
  obtain ⟨a,b,-,hb⟩ := hf.norm
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (b / ‖η‖))
  intro r hn
  rw [Metric.mem_closedBall,dist_zero_right, le_div_iff₀ (norm_pos_iff.mpr he), ← norm_smul]
  exact (hb _ (right_ne_zero_of_mul hn)).2

lemma Band.radial_clear (hf : Band f) : Clear (radialize f) := by
  obtain ⟨a,b,-,hb⟩ := hf.norm
  intro η he
  exact continuousAt_radialize he hf.cont
    fun z hz => not_ne_iff.mp fun hn => not_le.mpr hz (hb z hn).2

lemma radial_linear {g : V 3 → ℝ} (hf : Band f) (hg : Band g)
    (a b : ℝ) {η : V 3} (he : η ≠ 0) :
    radialize (fun z => a * f z + b * g z) η = a * radialize f η + b * radialize g η := by
  simp only [radialize, ← integral_const_mul]
  rw [← integral_add ((hf.ray_int he).const_mul _).restrict
    ((hg.ray_int he).const_mul _).restrict]
  exact integral_congr_ae (.of_forall fun r => by ring)

end

/-! ## Requested dose (macro constraint source) -/

def dose (h : M) (f : V 3 → ℝ) : Bill :=
  ∫ η, f η • rate h η

lemma clear_rate {h : M} (hp : h.PosDef) : Clear (rate h) :=
  fun _ he => ((cd_rate (k := 0) hp he).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id))

/-- Hard ink associated to brightness. -/
def gasInk (B : V 3 → ℝ) (η : V 3) : ℝ :=
  B η * (chi (rad η)^2 / mass)

lemma gasInk_chi {B : V 3 → ℝ} {η} (hne : gasInk B η ≠ 0) :
    chi (rad η) ≠ 0 := by
  intro hz; exact hne (by simp [gasInk,hz])

lemma gasInk_zero (B : V 3 → ℝ) : gasInk B 0 = 0 := by simp [gasInk]

lemma Clear.band {B : V 3 → ℝ} (hb : Clear B) : Band (gasInk B) where
  clear _ he := (hb _ he).mul ((contDiff_chi_rad.continuous.continuousAt.pow 2).div_const _)
  hard := ⟨_,_,by norm_num, fun _ hn => Ioo_subset_Icc_self (chi_support (gasInk_chi hn))⟩

lemma cd_gasInk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → V 3 → ℝ} {x : E} {k : ℕ∞ω} (hk : k ≤ ∞)
    (hb : ∀ η, η ≠ 0 → ContDiffAt ℝ k (Function.uncurry B) (x,η)) (η) :
    ContDiffAt ℝ k (fun y => gasInk (B y.1) y.2) (x,η) := by
  have cd := contDiffAt_masked (u := (x,η)) hk (by decide : (2:ℕ) ≠ 0)
    contDiffAt_snd (hb η)
  exact (cd.div_const mass).congr_of_eventuallyEq
    (.of_forall fun _ => by simp only [gasInk,Function.uncurry]; ring)

lemma radial_gasInk {B : V 3 → ℝ} (hb : Homo (-4) B) {η} (he : η ≠ 0) :
    radialize (gasInk B) η = B η := by
  have hu {u} (hu : rad u = 1) : radialize (gasInk B) u = B u := by
    have hn : u ≠ 0 := rad_pos_iff.mp (hu.symm ▸ one_pos)
    calc
      _ = ∫ r in Ioi (0:ℝ), (chi r^2 / r) * (B u / mass) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hp : 0 < r := hr
        rw [gasInk,rad_smul,abs_of_pos hp,hu,mul_one,hb hp hn,
          _root_.zpow_neg,_root_.zpow_ofNat]
        field_simp [mass_pos.ne']
      _ = _ := by rw [integral_mul_const,integral_mass,mul_div_cancel₀ _ mass_pos.ne']
  rw [(radialize_homo _).dir he,hu (rad_dir he), hb.dir he]

lemma dose_radialize {h : M} (hp : h.PosDef) {f} (hf : Band f) :
    dose h (gasInk (radialize f)) = dose h f := by
  simp only [dose,gasInk,mul_smul]
  obtain ⟨a,b,ha,hb⟩ := hf.norm
  exact integral_radialize ha hf.cont hb (clear_rate hp) (fun _ hr _ _ => rate_smul _ _ hr)

/-- Cost of a packet against the constraint charge equals its contribution to macro dose. -/
lemma dose_vat [Plane.API] {G : G4} (hg : Sliced G) {B} (hb : Clear B) :
    vat (sliceMetric G) (send (sliceCoframe G) (tensor G B)) =
      dose (sliceMetric G) (gasInk B) := by
  let L := (F.Lin.cl (vat_linear (sliceMetric G))).comp (send (sliceCoframe G))
  change L (∫ η, B η • tensorKernel G η) = _
  rw [← L.integral_comp_comm (integrable_tensorKernel hg hb)]
  refine integral_congr_ae (.of_forall fun η => ?_)
  dsimp only
  rw [tensorKernel,vol_frame hg,_root_.mul_assoc,den_eq hg,map_smul,map_smul]
  change B η • _ • vat _ (send _ _) = _
  rw [vat_wave hg,gasInk,rate]
  simp only [smul_smul]
  congr 1
  ring

/-! ## Moment Gram -/

abbrev Debit := Bill ⟶ᵣ ℝ
abbrev Gram := Debit ⟶ᵣ Bill

def bond (h : M) (η : V 3) : Gram :=
  (ContinuousLinearMap.apply ℝ ℝ (src h η)).smulRight (rate h η)

lemma cd_bond {k : ℕ∞ω} {h : M} {η} (hp : h.PosDef) (he : η ≠ 0) :
    ContDiffAt ℝ k (fun z => bond z.1 z.2) (h,η) :=
  ((ContinuousLinearMap.smulRightL ℝ Debit Bill).contDiff.comp_contDiffAt _
    ((ContinuousLinearMap.apply ℝ ℝ).contDiff.comp_contDiffAt _ (cd_src hp he))).clm_apply
    (cd_rate hp he)

lemma clear_bond {h : M} (hp : h.PosDef) : Clear (bond h) :=
  fun _ he => (cd_bond (k := 0) hp he).continuousAt.comp
    (continuousAt_const.prodMk continuousAt_id)

def gram (h : M) (f : V 3 → ℝ) : Gram :=
  ∫ η, f η • bond h η

section
variable {h : M} {f : V 3 → ℝ} (hp : h.PosDef) (hf : Band f)
include hp hf

lemma gram_apply (L : Debit) :
    gram h f L = ∫ η, f η • L (src h η) • rate h η :=
  ContinuousLinearMap.integral_apply (hf.smul (clear_bond hp)).int _

lemma gram_inj (hn : 0 ≤ f) {η} (he : 0 < f η) :
    Function.Injective (gram h f) := by
  rw [injective_iff_map_eq_zero]
  intro L hL
  let A : Gram ⟶ᵣ ℝ := L.comp (ContinuousLinearMap.apply ℝ Bill L)
  let s (z) := A (f z • bond h z)
  have hb := hf.smul (clear_bond hp)
  have zero : ∫ z, s z = 0 := by
    rw [show (∫ z, s z) = L (gram h f L) from A.integral_comp_comm hb.int,hL,map_zero]
  have eq (z) : s z = f z * (den h z)⁻¹ * L (src h z)^2 := by
    change L (f z • L (src h z) • (den h z)⁻¹ • src h z) = _
    simp only [map_smul,smul_eq_mul]
    ring
  have sn : 0 ≤ s := by
    intro z
    rw [Pi.zero_apply,eq]
    by_cases hz : z = 0
    · simp [hz,hf.zero]
    · exact mul_nonneg (mul_nonneg (hn _) (inv_pos.mpr (den_pos hp hz)).le) (sq_nonneg _)
  have ne : η ≠ 0 := by rintro rfl; exact he.ne' hf.zero
  apply ContinuousLinearMap.ext
  apply src_span hp ne L
  filter_upwards [eventually_ne_nhds ne,hf.cont.continuousAt.eventually
    (lt_mem_nhds he)] with z nz pos
  by_contra hz
  have hnz : s z ≠ 0 := by
    rw [eq]; exact mul_ne_zero (mul_ne_zero (ne_of_gt pos)
      (inv_ne_zero (den_pos hp nz).ne')) (pow_ne_zero _ hz)
  exact zero.not_gt (integral_pos_of_integrable_nonneg_nonzero
    (A.continuous.comp hb.cont) (A.integrable_comp hb.int) sn hnz)

end

/-- A simple fixed annulus for gas integrals, also containing
the white mask. -/
def collar : Set (V 3) := rad ⁻¹' Icc (1/2) 2

lemma compact_collar : IsCompact collar :=
  (isCompact_closedBall (0 : V 3) 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_rad)
    (fun _ h => Metric.mem_closedBall.mpr (by
      rw [dist_zero_right]; exact (norm_le_rad _).trans h.2))

lemma collar_ne {η} (he : η ∈ collar) : η ≠ 0 :=
  rad_pos_iff.mp (lt_of_lt_of_le (by norm_num) he.1)

lemma chi_collar {η} (he : chi (rad η) ≠ 0) : η ∈ collar :=
  Icc_subset_Icc (by norm_num) (by norm_num)
    (Ioo_subset_Icc_self (chi_support he))

lemma gasInk_out (B : V 3 → ℝ) {η} (he : η ∉ collar) :
    gasInk B η = 0 :=
  not_ne_iff.mp fun hn => he (chi_collar (gasInk_chi hn))

lemma cd_gram {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : E → V 3 → ℝ} {H : E → M} {x} {k : ℕ∞ω} (hk : k ≤ ∞)
    (hp : (H x).PosDef) (hd : ContDiffAt ℝ k H x)
    (hb : ∀ η, η ≠ 0 → ContDiffAt ℝ k (Function.uncurry B) (x,η)) :
    ContDiffAt ℝ k (fun y => gram (H y) (gasInk (B y))) x := by
  have eq (y) : gram (H y) (gasInk (B y)) =
      ∫ η in collar, gasInk (B y) η • bond (H y) η := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro η he
    rw [gasInk_out _ he,zero_smul]
  simp only [eq]
  refine contDiffAt_setIntegral_compact compact_collar (fun η he => ?_)
    (hk.trans_lt (WithTop.coe_lt_top _)).ne
  exact (cd_gasInk hk hb η).smul
    ((cd_bond hp (collar_ne he)).comp (x,η)
      ((hd.comp (x,η) contDiffAt_fst).prodMk contDiffAt_snd))

lemma gas_gram_inj {h : M} (hp : h.PosDef) {B} (hb : Clear B) (hhom : Homo (-4) B)
    (hn : 0 ≤ B) (hz : B 0 = 0) {p} (hpos : 0 < B p) :
    Function.Injective (gram h (gasInk B)) := by
  have ne : p ≠ 0 := by rintro rfl; exact hpos.ne' hz
  rw [hhom.dir ne] at hpos
  have pp : 0 < B (dir p) := pos_of_mul_pos_right hpos (zpow_pos (rad_pos_iff.mpr ne) _).le
  apply gram_inj (η := dir p) hp hb.band
  · exact fun _ => mul_nonneg (hn _) (div_nonneg (sq_nonneg _) mass_pos.le)
  · rw [gasInk,rad_dir ne,chi_one,one_pow]
    exact mul_pos pp (one_div_pos.mpr mass_pos)

/-! ## Thresholded inverse of a Gram -/

lemma Gram.rank {g : Gram} (hg : Function.Injective g) : g.IsInvertible := by
  have e : Bill ≃ₗ[ℝ] Debit :=
    (Module.finBasis ℝ Bill).toDualEquiv.trans LinearMap.toContinuousLinearMap
  have b : Function.Bijective g.toLinearMap :=
    ⟨hg, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      e.symm.finrank_eq).mp hg⟩
  exact ⟨(LinearEquiv.ofBijective g.toLinearMap b).toContinuousLinearEquiv, rfl⟩

lemma test_exists :
    ∃ t : Gram → ℝ, ContDiff ℝ ∞ t ∧ ∀ g, 0 < t g ↔ g.IsInvertible := by
  have ho : IsOpen {g : Gram | g.IsInvertible} := ContinuousLinearEquiv.isOpen
  obtain ⟨t,ht,cd,ran⟩ := ho.exists_contDiff_support_eq (n := ⊤)
  refine ⟨t,cd, fun g => ?_⟩
  rw [lt_iff_le_and_ne, and_iff_right (ran (mem_range_self g)).1, ne_comm,
    ← Function.mem_support,ht]
  rfl

/-- A smooth invertibility test (think determinant squared). -/
def Gram.test : Gram → ℝ := test_exists.choose

lemma test_pos (g : Gram) : 0 < g.test ↔ g.IsInvertible :=
  test_exists.choose_spec.2 _

lemma cd_test : ContDiff ℝ ∞ Gram.test := test_exists.choose_spec.1

open Real (smoothTransition)

def resolve (a : ℝ) (g : Gram) : Bill ⟶ᵣ Debit :=
  smoothTransition ((g.test - a) / a) • g.inverse

lemma resolve_right {a} (ha : 0 < a) {g : Gram} (hg : 2*a ≤ g.test) (b : Bill) :
    g (resolve a g b) = b := by
  have hh : 1 ≤ (g.test - a) / a :=
    (le_div_iff₀ ha).mpr (by linarith only [hg])
  rw [resolve,Real.smoothTransition.one_of_one_le hh,one_smul]
  exact ((test_pos g).mp (lt_of_lt_of_le (by positivity) hg)).self_apply_inverse b

lemma cd_resolve {a} (ha : 0 < a) : ContDiff ℝ ∞ (resolve a) := by
  apply contDiff_iff_contDiffAt.mpr
  intro g
  by_cases hg : 0 < g.test
  · exact (Real.smoothTransition.contDiff.comp
      ((cd_test.sub contDiff_const).div_const _)).contDiffAt.smul
        ((test_pos g).mp hg).contDiffAt_map_inverse
  · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
    filter_upwards [cd_test.continuous.continuousAt.eventually
      (gt_mem_nhds ((not_lt.mp hg).trans_lt ha))] with g hg
    rw [resolve,Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg.le) ha.le),zero_smul]

abbrev Tap := Fin (Module.finrank ℝ Debit)

def fork : Module.Basis Tap ℝ Debit := Module.finBasis ℝ Debit

def row (a : ℝ) (i : Tap) (g : Gram) : Debit :=
  (fork.coord i).toContinuousLinearMap.comp (resolve a g)

lemma cd_row {a} (ha : 0 < a) (i : Tap) : ContDiff ℝ ∞ (row a i) :=
  contDiff_const.clm_comp (cd_resolve ha)

lemma row_sum {a} (ha : 0 < a) {g : Gram} (hg : 2*a ≤ g.test) (b : Bill) :
    ∑ i, row a i g b • g (fork i) = b := by
  conv_lhs => enter [2,i]; rw [← map_smul]
  rw [← map_sum]
  exact (congrArg g (fork.sum_repr (resolve a g b))).trans (resolve_right ha hg b)

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.DeckStat.Rh
