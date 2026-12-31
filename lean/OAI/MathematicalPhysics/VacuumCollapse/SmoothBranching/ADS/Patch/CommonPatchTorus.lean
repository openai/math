module

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.Unique

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch.CommonPatchFlat
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.AdjScale
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Param
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.Contract
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Constraint.FlatLemmas
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PDE.SobolevNonlinear
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Equivariant solver with residual columns

A version of the constraint argument (Zd1), on the torus. Here:

* Equivariance of the operators in the encoded variables, and thus also
  of the residual itself, under time reversal and/or mirror reflection.
* Symmetrization of the column parametrix of `Param.column` (average the
  operator pair against its conjugate). This retains the operator norm bounds.
* An equivariant correction in such problems, by uniqueness in the contraction.
* Decoding to obtain a smooth correction.
* A tame Lipschitz estimate. We build a calculus of graded families: pairs
  of data, controlled in a staircase of Sobolev norms (one parameter for
  distance and one for high-derivative cost). The solver fixed points themselves preserve
  such bounds. This is by a low order difference estimate from the
  contraction, followed by induction using the fixed point equation.

Entrance: `Tor.solver`, and the properties of the correction `Solver.corr`
including `estimate`.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch

set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false

@[expose] public section

noncomputable section

open Constraint PDE Set Function Filter MeasureTheory
open scoped ContDiff Matrix.Norms.Elementwise Topology
open scoped FastInstances FastInstances.Elementwise

local notation "MM" => Mat 3 3 × Mat 3 3

/-! ## Symmetry -/

/-- Generators of the symmetry group. -/
inductive Flip
  | time
  | parity

namespace Flip

def x : Flip → (V 3 → V 3)
  | time => id
  | parity => (- ·)

def signs (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : (E × F) ≃L[ℝ] (E × F) :=
  (ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.neg ℝ)

def pairVal : Flip → ((MM) ≃L[ℝ] (MM))
  | time => signs _ _
  | parity => .refl ℝ _

def sourceVal := signs ℝ (V 3)

variable (r s : Flip)

/-- Field actions. -/
def pair (r : Flip) : Pair →ₗ[ℝ] Pair where
  toFun v := fun y => r.pairVal (v (r.x y))
  map_add' _ _ := by simp [← Pi.add_def]
  map_smul' _ _ := by funext; simp

def source (r : Flip) : Source →ₗ[ℝ] Source where
  toFun g := fun y => sourceVal (g (r.x y))
  map_add' _ _ := by simp [← Pi.add_def]
  map_smul' _ _ := by funext; simp

lemma pair_time (v) : time.pair v = turn v := rfl
lemma pair_parity (v) : parity.pair v = mirror v := rfl
lemma source_time (g) : time.source g = turnS g := rfl
lemma source_parity (g) : parity.source g = mirrorS g := rfl

lemma pair_apply (v y) : r.pair v y = r.pairVal (v (r.x y)) := rfl
lemma source_apply (g y) : r.source g y = sourceVal (g (r.x y)) := rfl

lemma xx (y) : r.x (r.x y) = y := by cases r <;> simp [x]

lemma x_comm (y) : r.x (s.x y) = s.x (r.x y) := by cases r <;> cases s <;> rfl

lemma neg_x (y) : -r.x y = r.x (-y) := by cases r <;> rfl

lemma smul_x (a : ℝ) (y) : a • r.x y = r.x (a • y) := by cases r <;> simp [x]

lemma cd : ContDiff ℝ ∞ r.x := by
  cases r
  · exact contDiff_id
  · exact contDiff_id.neg

lemma pair_pair (v) : r.pair (r.pair v) = v := by
  funext y
  cases r
  · simp [pair_time, turn]
  · simp [pair_parity, mirror]

lemma source_source (g) : r.source (r.source g) = g := by
  funext y
  cases r
  · simp [source_time, turnS]
  · simp [source_parity, mirrorS, turnS]

lemma pair_comm (v) : r.pair (s.pair v) = s.pair (r.pair v) := by cases r <;> cases s <;> rfl

lemma source_comm (g) : r.source (s.source g) = s.source (r.source g) := by
  funext y
  simp only [source_apply]
  rw [x_comm]

variable {U : Set (V 3)} {v : Pair} {f : Source}

lemma pair_support (h : MapsTo r.x U U) (hv : support v ⊆ U) :
    support (r.pair v) ⊆ U := by
  intro y hy
  rw [← r.xx y]
  refine h (hv fun e => hy ?_)
  rw [pair_apply, e, map_zero]

lemma source_support (h : MapsTo r.x U U) (hf : support f ⊆ U) :
    support (r.source f) ⊆ U := by
  intro y hy
  rw [← r.xx y]
  refine h (hf fun e => hy ?_)
  rw [source_apply, e, map_zero]

lemma symm (h : IsSymm v) : IsSymm (r.pair v) := by
  cases r
  · exact fun y => ⟨(h y).1, (h y).2.neg⟩
  · exact fun y => h _

lemma good (h : Good U v) : Good (r.x ⁻¹' U) (r.pair v) where
  smooth := r.pairVal.contDiff.comp_contDiffOn
    (h.smooth.comp r.cd.contDiffOn (mapsTo_preimage ..))
  valid y hy := by
    cases r
    · exact ⟨(h.valid y hy).pos, (h.valid y hy).symm.neg⟩
    · exact ⟨(h.valid (-y) hy).pos, (h.valid (-y) hy).symm⟩

/-! ### Covariance -/

open Constraint.Change

lemma encode_pair (v) : encode (r.pair v) = r.pair (encode v) := by
  cases r
  · funext y
    exact Prod.ext rfl (by simpa using! toK_smul (-1) (v y).1 (v y).2)
  · rfl

private lemma fromK_neg (h k) : fromK h (-k) = -fromK h k := by
  simpa using fromK_smul (-1) h k

lemma decode_pair (v) : decode (r.pair v) = r.pair (decode v) := by
  cases r
  · exact funext fun y => Prod.ext rfl (fromK_neg (fromH (v y).1) (v y).2)
  · rfl

private lemma L_turn (v) : L (turn v) = turnS (L v) := by
  have e : snd (turn v) = -snd v := rfl
  funext y
  refine Prod.ext rfl (funext fun i => ?_)
  simp [turnS, L, e]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (fun M : Mat 3 3 => M i j) (pd_neg (f := snd v) (x := y) (i := j))

private def timeJet : Jet ≃L[ℝ] Jet :=
  (signs _ _).prodCongr (.refl ℝ _)

private lemma time_lower (Λ : ℝ) : lower Λ ∘ timeJet = sourceVal ∘ lower Λ := by
  have h h k : extrinsic Λ h (-k) = extrinsic Λ h k := by
    simpa using extrinsic_smul Λ (-1) h k
  have h' k Γ : lowMom (-k) Γ = -lowMom k Γ := by
    funext i
    simp only [lowMom, Matrix.neg_apply, mul_neg, Pi.neg_apply, ← neg_add, Finset.sum_neg_distrib]
  funext q
  have e : timeJet q = ((q.1.1, -q.1.2), q.2) := rfl
  simp only [comp_apply, e, lower, dec, fromK_neg, h, h']
  rfl

private lemma N_turn (Λ v) : N Λ (turn v) = turnS (N Λ v) :=
  funext fun y => congrFun (time_lower Λ) (jet v y)

private lemma equiv_fderiv
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {e : E ≃L[ℝ] E} {d : F ≃L[ℝ] F} {g : E → F}
    (h : g ∘ e = d ∘ g) (z w : E) :
    fderiv ℝ g (e z) (e w) = d (fderiv ℝ g z w) := by
  have h' := congrArg (fun u => fderiv ℝ u z) h
  rw [e.comp_right_fderiv, d.comp_fderiv] at h'
  exact DFunLike.congr_fun h' w

private lemma DN_turn (Λ v w) : DN Λ (turn v) (turn w) = turnS (DN Λ v w) := by
  funext y
  exact equiv_fderiv (time_lower Λ) (jet v y) (jet w y)

private lemma negate (v) : parity.pair v = dilatePair (-1) (turn v) := by
  funext y
  simp [pair_parity, mirror, dilatePair, turn]

lemma L_pair (v) : L (r.pair v) = r.source (L v) := by
  cases r
  · exact L_turn v
  · funext y
    rw [negate, L_dilate, L_turn]
    simp [source_parity, mirrorS]

lemma N_pair (Λ v) : N Λ (r.pair v) = r.source (N Λ v) := by
  cases r
  · exact N_turn Λ v
  · funext y
    rw [negate]
    simpa [N_turn] using! N_dilate Λ (-1) (turn v) y

lemma DN_pair (Λ v w) : DN Λ (r.pair v) (r.pair w) = r.source (DN Λ v w) := by
  cases r
  · exact DN_turn Λ v w
  · funext y
    rw [negate, negate]
    simpa [DN_turn] using! DN_dilate Λ (neg_ne_zero.mpr one_ne_zero) (turn v) (turn w) y

lemma Res_pair [Change.API] (Λ) (hu : IsOpen U) (hv : Good U v) :
    EqOn (Res Λ (r.pair v)) (r.source (Res Λ v)) (r.x ⁻¹' U) := by
  intro y hy
  rw [(r.good hv).res_eq Λ (hu.preimage r.cd.continuous) hy, encode_pair, L_pair, N_pair,
      source_apply, source_apply, source_apply, hv.res_eq Λ hu hy, map_add]

/-! ### Isometry on the torus -/

private lemma reflect_integral {g : V 3 → ℂ} (hg : IsPeriodic g) :
    ∫ y, g (-y) ∂vol = ∫ y, g y ∂vol := by
  have em : MeasurableEmbedding (1 - · : V 3 → V 3) :=
    (Homeomorph.subLeft _).measurableEmbedding
  have h := (volume.measurePreserving_sub_left 1).restrict_preimage_emb em cube
  have e : (1 - ·) ⁻¹' cube = cube := by
    ext
    simp [cube]
  rw [e] at h
  have t y : g (1 - y) = g (-y) := by
    rw [sub_eq_add_neg, add_comm]
    simpa using! hg (-y) 1
  simpa only [t] using! h.integral_comp em g

private lemma coeff_reflect {g : V 3 → ℝ} (hg : IsPeriodic g) (n : Freq) :
    ‖coeff (fun y => g (-y)) n‖ = ‖coeff g n‖ := by
  have e y : mode (-n) y = mode n (-y) := by simp [mode, freqVal_neg]
  have h : coeff (fun y => g (-y)) n = coeff g (-n) := by
    simp only [coeff, neg_neg, e]
    exact reflect_integral (g := fun y => mode n y * g y) (by
      intro y k; dsimp; rw [isPeriodic_mode n y k, hg])
  rw [h, coeff_neg_freq, RCLike.norm_conj]

private lemma hreflect {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : V 3 → E} {m a} (hg : HBall m g a) :
    HBall m (fun y => g (-y)) a := by
  refine ⟨?_, hg.continuous.comp continuous_neg, hg.nonneg, ?_⟩
  · intro y n
    simpa only [neg_add, Pi.neg_apply, Int.cast_neg] using! hg.periodic (-y) (-n)
  intro L S
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (hg.bound L S)
  exact le_of_eq (congrArg (fun t => weight n ^ m * t ^ 2)
    (coeff_reflect (hg.periodic.comp L) n))

variable {m : ℕ} {a : ℝ}

lemma pair_ball (hv : PairBall m v a) : PairBall m (r.pair v) a := by
  cases r
  · exact ⟨hv.1, hv.2.neg⟩
  · exact ⟨hreflect hv.1, hreflect hv.2⟩

lemma source_ball (hf : HBall m f a) : HBall m (r.source f) a := by
  have h : HBall m (f ∘ r.x) a := by
    cases r
    · exact hf
    · exact hreflect hf
  refine (h.clm sourceVal.toContinuousLinearMap).mono (mul_le_of_le_one_left hf.nonneg ?_)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  change ‖(z.1, -z.2)‖ ≤ _
  simp [Prod.norm_def]

end Flip

/-! ## Symmetrizing the parametrix -/

namespace Tor

/-- Symmetry assumptions on the problem. -/
structure Invariant (r : Flip) (D : Set (V 3)) (S : Submodule ℝ Source) (w : Pair) : Prop where
  region : MapsTo r.x D D
  cols (f) (hf : f ∈ S) : r.source f ∈ S
  field : r.pair w = w

structure Equivariant (r : Flip) (P : Source → Pair) (B : Source → Source) : Prop where
  p (f) : P (r.source f) = r.pair (P f)
  b (f) : B (r.source f) = r.source (B f)

structure CoParam (T : Pair → Source) (D : Set (V 3)) (S : Submodule ℝ Source)
    (P : Source → Pair) (B : Source → Source) : Prop
    extends Parametrix T {D} (fun _ => ∅) (1/4) P B where
  column {f a} (hf : HBall 6 f a) (hs : support f ⊆ D) : L (P f) + B f - f ∈ S

variable {P P' : Source → Pair} {B B' : Source → Source} {D : Set (V 3)}
  {S : Submodule ℝ Source} {w : Pair} {r : Flip} {Λ₀ : ℝ} {T : Pair → Source}

private lemma CoParam.pair_ball (h : CoParam T D S P B)
    {f a} (hf : HBall 6 f a) : ∃ b, PairBall 6 (P f) b := by
  obtain ⟨_, _, hb⟩ := h.P_bound 6 le_rfl
  exact ⟨_, (hb hf).lower (by decide)⟩

private lemma CoParam.conjugate (h : CoParam (DN Λ₀ w) D S P B)
    (hr : Invariant r D S w) :
    CoParam (DN Λ₀ w) D S (fun f => r.pair (P (r.source f)))
      (fun f => r.source (B (r.source f))) where
  P_sub hf hg := by rw [map_sub, h.P_sub (r.source_ball hf) (r.source_ball hg), map_sub]
  B_sub hf hg := by rw [map_sub, h.B_sub (r.source_ball hf) (r.source_ball hg), map_sub]
  P_symm hf := r.symm (h.P_symm (r.source_ball hf))
  P_bound m hm := by
    obtain ⟨C, hc, h⟩ := h.P_bound m hm
    exact ⟨C, hc, fun hf => r.pair_ball (h (r.source_ball hf))⟩
  B_bound m hm := by
    obtain ⟨C, hc, h⟩ := h.B_bound m hm
    exact ⟨C, hc, fun hf => r.source_ball (h (r.source_ball hf))⟩
  small hf := by
    rw [← hr.field, r.DN_pair, ← map_sub]
    exact r.source_ball (h.small (r.source_ball hf))
  spec := by
    rintro D' rfl f a hf hs
    obtain ⟨hp, hb, -⟩ := h.spec rfl (r.source_ball hf) (r.source_support hr.region hs)
    exact ⟨r.pair_support hr.region hp, r.source_support hr.region hb, eqOn_empty ..⟩
  column hf hs := by
    have h' := hr.cols _ (h.column (r.source_ball hf) (r.source_support hr.region hs))
    rwa [map_sub, map_add, ← r.L_pair, r.source_source] at h'

section

local notation "c" => (1 / 2 : ℝ)

private lemma CoParam.mid (h : CoParam T D S P B) (ht : LowerOrder T)
    (h' : CoParam T D S P' B') :
    CoParam T D S (fun f => c • (P f + P' f)) (fun f => c • (B f + B' f)) where
  P_sub hf hg := by
    rw [h.P_sub hf hg, h'.P_sub hf hg, ← smul_sub, add_sub_add_comm]
  B_sub hf hg := by
    rw [h.B_sub hf hg, h'.B_sub hf hg, ← smul_sub, add_sub_add_comm]
  P_symm hf := ((h.P_symm hf).add (h'.P_symm hf)).smul _
  P_bound m hm := by
    obtain ⟨C, hc, h⟩ := h.P_bound m hm
    obtain ⟨C', hc', h'⟩ := h'.P_bound m hm
    refine ⟨|c| * (C + C'), by positivity, fun hf => ?_⟩
    rw [mul_assoc, add_mul]
    exact ((h hf).add (h' hf)).smul c
  B_bound m hm := by
    obtain ⟨C, hc, h⟩ := h.B_bound m hm
    obtain ⟨C', hc', h'⟩ := h'.B_bound m hm
    refine ⟨|c| * (C + C'), by positivity, fun hf => ?_⟩
    rw [mul_assoc, add_mul]
    exact ((h hf).add' (h' hf)).smul c
  small hf := by
    obtain ⟨_, hp⟩ := h.pair_ball hf
    obtain ⟨_, hp'⟩ := h'.pair_ball hf
    rw [ht.smul c (hp.add hp'), ht.add hp hp', ← smul_sub, add_sub_add_comm]
    refine (((h.small hf).add' (h'.small hf)).smul c).mono ?_
    rw [abs_of_pos (by norm_num : 0 < c)]
    exact le_of_eq (by ring)
  spec := by
    rintro D' rfl f a hf hs
    obtain ⟨hp, hb, -⟩ := h.spec rfl hf hs
    obtain ⟨hp', hb', -⟩ := h'.spec rfl hf hs
    exact ⟨(support_const_smul_subset ..).trans ((support_add ..).trans (union_subset hp hp')),
      (support_const_smul_subset ..).trans ((support_add ..).trans (union_subset hb hb')),
      eqOn_empty ..⟩
  column {f} _ hf hs := by
    obtain ⟨_, hp⟩ := h.pair_ball hf
    obtain ⟨_, hp'⟩ := h'.pair_ball hf
    have hcol := S.smul_mem c (S.add_mem (h.column hf hs) (h'.column hf hs))
    rw [← add_sub_add_comm, add_add_add_comm, smul_sub, ← two_smul ℝ f,
        smul_smul, show c * 2 = 1 by norm_num, one_smul] at hcol
    rwa [L_smul, L_add (by decide) hp hp', ← smul_add]

private lemma CoParam.average (h : CoParam (DN Λ₀ w) D S P B)
    (ht : LowerOrder (DN Λ₀ w)) (r : Flip) :
    ∃ P' B', CoParam (DN Λ₀ w) D S P' B' ∧
      (Invariant r D S w → Equivariant r P' B') ∧
      (∀ s, Equivariant s P B → Equivariant s P' B') := by
  by_cases hr : Invariant r D S w
  swap
  · exact ⟨P, B, h, fun e => (hr e).elim, fun _ e => e⟩
  refine ⟨_, _, h.mid ht (h.conjugate hr), fun _ => ⟨?_, ?_⟩, fun s e => ⟨?_, ?_⟩⟩
  all_goals intro f; rw [map_smul, map_add]
  · rw [r.source_source, r.pair_pair, add_comm]
  · rw [r.source_source, r.source_source, add_comm]
  · rw [e.p, r.source_comm, e.p, r.pair_comm]
  · rw [e.b, r.source_comm, e.b, r.source_comm]

private lemma coParam (ht : LowerOrder (DN Λ₀ w)) (hc : ConeFamily {D})
    (hs : Columns D S) (hd : ColumnDensity (DN Λ₀ w) D S) :
    ∃ P B, CoParam (DN Λ₀ w) D S P B ∧ ∀ r, Invariant r D S w → Equivariant r P B := by
  obtain ⟨_, _, h, h'⟩ := Param.column ht hc hs hd (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨_, _, h, t, -⟩ := CoParam.average ⟨h,h'⟩ ht .time
  obtain ⟨_, _, h, p, q⟩ := h.average ht .parity
  exact ⟨_, _, h, fun | .time => fun i => q _ (t i) | .parity => p⟩

end

/-! ## Solving -/

/-- A smooth periodic datum. -/
structure Datum (v : Pair) : Prop where
  smooth : ContDiff ℝ ∞ v
  periodic : IsPeriodic v
  valid : Valid v

/-- A solver request (also used outside the torus). -/
structure Request where
  Λ : ℝ
  v : Pair
  f : Source

def Request.flip (r : Flip) (i : Request) : Request :=
  ⟨i.Λ, r.pair i.v, r.source i.f⟩

structure Input (Λ₀ : ℝ) (w : Pair) (D : Set (V 3)) (δ : ℝ) (i : Request) : Prop where
  cosmo : |i.Λ - Λ₀| ≤ δ
  datum : Datum i.v
  near : HBall 8 (i.v - w) δ
  smooth : ContDiff ℝ ∞ i.f
  low : HBall 6 i.f δ
  supp : support i.f ⊆ D

/-- Compact subset of the safe region for data. -/
structure Safe where
  K : Set (MM)
  compact : IsCompact K
  pos : ∀ z ∈ K, 0 < z.1.det

/-- Fixed-point solver package, with neighborhood of inputs restricted
also to ensure uniform positivity. -/
structure Solver (Λ₀ : ℝ) (w : Pair) (D : Set (V 3)) (S : Submodule ℝ Source) where
  datum : Datum w
  P : Source → Pair
  B : Source → Source
  param : CoParam (DN Λ₀ (encode w)) D S P B
  equiv ⦃r : Flip⦄ (hr : Invariant r D S w) : Equivariant r P B
  δ : ℝ
  pos : 0 < δ
  a : ℝ
  margin : 3*δ ≤ 2*a
  u : Request → Source
  solved ⦃i⦄ (h : Input Λ₀ w D δ i) :
    Contract.Solves D a (Contract.step (N i.Λ) P B (encode i.v) i.f) (u i)
  regular ⦃i⦄ (h : Input Λ₀ w D δ i) : ContDiff ℝ ∞ (P (u i))
  raw : Safe
  enc : Safe
  before ⦃i⦄ (h : Input Λ₀ w D δ i) (x) : i.v x ∈ raw.K
  afterWide ⦃i⦄ (h : Input Λ₀ w D δ i) {f : Source} (hf : HBall 6 f (3*δ)) :
    Valid (encode i.v + P f) ∧ ∀ x, (encode i.v + P f) x ∈ enc.K

namespace Datum

lemma ball (h : Datum w) (n : ℕ) : ∃ b, HBall n w b :=
  h.periodic.exists_hBall (contDiff_infty.mp h.smooth n)

lemma pair (h : Datum w) (n : ℕ) : ∃ b, PairBall n w b :=
  (h.ball _).imp fun _ => PairBall.of_both

lemma encode' [Change.API] (h : Datum w) : Datum (encode w) where
  smooth := contDiff_iff_contDiffAt.mpr fun x =>
    (Change.API.enc (h.valid.2 x).det_pos).comp x h.smooth.contDiffAt
  periodic := h.periodic.comp _
  valid := Change.encode_valid h.valid

lemma decode' [Change.API] (h : Datum w) : Datum (decode w) where
  smooth := contDiff_iff_contDiffAt.mpr fun x =>
    (Change.API.dec (h.valid.2 x).det_pos).comp x h.smooth.contDiffAt
  periodic := h.periodic.comp _
  valid := Change.decode_valid h.valid

private lemma safe (h : Datum w) :
    ∃ K : Safe, ∃ δ > (0:ℝ), ∀ {v}, HBall 6 (v - w) δ → ∀ x, v x ∈ K.K := by
  have kc := isCompact_cube.image h.smooth.continuous
  have ho : IsOpen {z : MM | 0 < z.1.det} :=
    isOpen_lt continuous_const (continuous_fst.matrix_det)
  obtain ⟨ε, he, hp⟩ := kc.exists_cthickening_subset_open ho
    (by rintro _ ⟨x,-,rfl⟩; exact (h.valid.2 x).det_pos)
  refine ⟨⟨_, kc.cthickening, fun z => hp (a := z)⟩, ε / embConst,
    div_pos he embConst_pos, ?_⟩
  intro v hv x
  apply Metric.mem_cthickening_of_dist_le _ (w x)
  · exact h.periodic.exists_mem_cube x
  rw [dist_eq_norm]
  exact (hv.norm_le (by decide) x).trans_eq (mul_div_cancel₀ ε embConst_pos.ne')

private lemma close_encode [Change.API] (h : Datum w) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ {v}, HBall 8 (v - w) δ →
      PairBall 7 (encode v - encode w) ε := by
  obtain ⟨b, hb⟩ := h.ball 8
  obtain ⟨k, a, ha, hk⟩ := h.safe
  obtain ⟨C, hc, lip⟩ := comp_lip_estimate (by decide : 4 ≤ 8) k.compact
    (fun x hx => (Change.API.enc (k.pos x hx)).of_le (by decide)) (a + b)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds
    (ge_mem_nhds (lt_min ha (div_pos he hc)))] with δ hδ v hv
  have hw := hv.mono (le_min_iff.mp hδ).1
  have hsub := lip (hw.of_sub_right hb) (hb.mono (le_add_of_nonneg_left ha.le))
    (hk (hw.lower (by decide)))
    (hk (by rw [sub_self]; exact HBall.zero_of_nonneg ha.le)) hv
  exact .of_both (hsub.mono ((le_div_iff₀' hc).mp (le_min_iff.mp hδ).2))

end Datum

/-- Construction from the contraction solver. -/
theorem solver [Change.API] (hw : Datum w) (hc : ConeFamily {D}) (hs : Columns D S)
    (hd : ColumnDensity (DN Λ₀ (encode w)) D S) :
    Nonempty (Solver Λ₀ w D S) := by
  have he := hw.encode'
  obtain ⟨_, h₇⟩ := he.pair 7
  have h₆ := h₇.lower (by decide : 6 ≤ 7)
  obtain ⟨P, B, hp, eqv⟩ :=
    coParam (Change.API.lowerOrder Λ₀ he.valid h₆) hc hs hd
  obtain ⟨a, ha, u, sol, fix⟩ := Contract.solveData h₇
    (Change.API.operator Λ₀ he.valid h₆) (fun _ h => hc.closed h) hp.toParametrix
  -- Safeguards, with room for P applied to any small-enough iterate variable.
  obtain ⟨raw, b, hb, rb⟩ := hw.safe
  obtain ⟨enc, e, epos, ke⟩ := he.safe
  obtain ⟨d, dpos, stable⟩ := Change.API.stable he.valid h₆
  obtain ⟨C, cpos, cp⟩ := hp.P_bound 6 le_rfl
  let t := min a (min e d)
  have ht : 0 < t := lt_min ha (lt_min epos dpos)
  have small : ∀ᶠ δ in 𝓝[>] (0:ℝ), (δ ≤ a/2 ∧ δ ≤ b) ∧ C * (3 * δ) ≤ t/2 := by
    apply eventually_nhdsWithin_of_eventually_nhds
    refine ((ge_mem_nhds (half_pos ha)).and (ge_mem_nhds hb)).and ?_
    exact (show ContinuousAt (fun x => C * (3 * x)) 0 by fun_prop).eventually
      (ge_mem_nhds (by simpa using half_pos ht))
  obtain ⟨δ, hδ, ⟨⟨da', db⟩, dc⟩, close⟩ := ((eventually_mem_nhdsWithin
    (s := Ioi 0)).and (small.and (hw.close_encode (half_pos ht)))).exists
  have da := da'.trans (half_le_self ha.le)
  have ienc {i} (h : Input Λ₀ w D δ i) :
      Contract.Input (encode w) D a (encode i.v) i.f :=
    ⟨h.datum.encode'.valid.1,
      (close h.near).mono ((half_le_self ht.le).trans (min_le_left ..)),
      h.low.mono da, h.supp⟩
  refine ⟨{
    datum := hw
    P := P
    B := B
    param := hp
    equiv := fun _ hr => eqv _ {hr with field := by rw [← Flip.encode_pair, hr.field]}
    δ := δ
    pos := hδ
    a := a
    u := fun i => u i.Λ (encode i.v) i.f
    solved := fun _ h => fix rfl (h.cosmo.trans da) (ienc h)
    regular := ?_
    raw := raw
    enc := enc
    before := fun _ h => rb ((h.near.lower (by decide)).mono db)
    margin := by linarith only [da', ha]
    afterWide := ?_ }⟩
  · intro i h
    refine contDiff_infty.mpr fun n => ?_
    obtain ⟨_, est⟩ := sol.estimate (n+6) (by omega)
    obtain ⟨p, h₁⟩ := h.datum.encode'.pair (n+6+1)
    obtain ⟨q, h₂⟩ := h.low.periodic.exists_hBall (contDiff_infty.mp h.smooth (n+6))
    exact (est.bound rfl (h.cosmo.trans da) (ienc h)
      (h₁.mono (le_max_left p q)) (h₂.mono (le_max_right ..)) h₂).both.contDiff (by omega)
  · intro i h f hf
    have near : PairBall 6 (encode i.v + P f - encode w) t := by
      rw [add_sub_right_comm]
      simpa only [add_halves] using
        ((close h.near).add ((cp hf).mono dc)).lower (by decide : 6 ≤ 7)
    have symm := (ienc h).symm.add (hp.P_symm hf)
    have le : t ≤ e ∧ t ≤ d := le_min_iff.mp (min_le_right ..)
    exact ⟨stable symm (near.mono le.2), ke (near.both.mono le.1)⟩

namespace Solver

variable (s : Solver Λ₀ w D S) {i : Request}

lemma room : 2*s.δ < 3*s.δ :=
  mul_lt_mul_of_pos_right (by norm_num) s.pos

lemma after (h : Input Λ₀ w D s.δ i) {f : Source} (hf : HBall 6 f (2*s.δ)) :
    Valid (encode i.v + s.P f) ∧ ∀ x, (encode i.v + s.P f) x ∈ s.enc.K :=
  s.afterWide h (hf.mono s.room.le)

def step (i : Request) :=
  Contract.step (N i.Λ) s.P s.B (encode i.v) i.f

def raised (i : Request) :=
  encode i.v + s.P (s.u i)

def corr (i : Request) :=
  decode (s.raised i) - i.v

lemma fixed (h : Input Λ₀ w D s.δ i) : s.step i (s.u i) = s.u i :=
  (s.solved h).fixed

lemma P_zero : s.P 0 = 0 := by
  simpa using s.param.P_sub HBall.zero' HBall.zero'

lemma step_zero : s.step i 0 = i.f := by
  have : s.B 0 = 0 := by simpa using s.param.B_sub HBall.zero' HBall.zero'
  rw [step, Contract.step, this, P_zero, add_zero, sub_self, sub_zero, add_zero]

lemma u_low (h : Input Λ₀ w D s.δ i) {b} (hb : HBall 6 i.f b) :
    HBall 6 (s.u i) (2*b) := by
  have z : Contract.Adm D s.a 0 :=
    ⟨.zero_of_nonneg (s.solved h).adm.1.nonneg, by simp⟩
  have low : HBall 6 (s.step i 0 - 0) b := by rwa [step_zero, sub_zero]
  simpa only [sub_zero] using (s.solved h).low z low

lemma zero (h : Input Λ₀ w D s.δ i) (hf : i.f = 0) : s.corr i = 0 := by
  have hu := s.u_low h (b := 0) (by rw [hf]; exact .zero)
  rw [mul_zero] at hu
  rw [corr, raised, hu.eq_zero, P_zero, add_zero,
      Change.decode_encode h.datum.valid, sub_self]

private lemma raised_datum [Change.API] (h : Input Λ₀ w D s.δ i) :
    Datum (s.raised i) where
  smooth := h.datum.encode'.smooth.add (s.regular h)
  periodic := by
    obtain ⟨_, hp⟩ := s.param.pair_ball (s.solved h).adm.1
    exact h.datum.encode'.periodic.add hp.periodic
  valid := (s.after h (s.u_low h h.low)).1

lemma corrected [Change.API] (h : Input Λ₀ w D s.δ i) : Datum (i.v + s.corr i) := by
  rw [corr, add_sub_cancel]
  exact (s.raised_datum h).decode'

lemma smooth [Change.API] (h : Input Λ₀ w D s.δ i) : ContDiff ℝ ∞ (s.corr i) :=
  (s.raised_datum h).decode'.smooth.sub h.datum.smooth

lemma periodic [Change.API] (h : Input Λ₀ w D s.δ i) : IsPeriodic (s.corr i) :=
  (s.raised_datum h).decode'.periodic.sub h.datum.periodic

lemma supp (h : Input Λ₀ w D s.δ i) : support (s.corr i) ⊆ D := by
  have hu := (s.solved h).adm
  refine subset_trans ?_ (s.param.spec rfl hu.1 hu.2).1
  intro x hx he
  apply hx
  rw [corr, raised, Pi.sub_apply, decode, Pi.add_apply, he, add_zero, sub_eq_zero]
  exact congrFun (Change.decode_encode h.datum.valid) x

lemma column [Change.API] (h : Input Λ₀ w D s.δ i) :
    Res i.Λ (i.v + s.corr i) - Res i.Λ i.v - i.f ∈ S := by
  have id {v} (hv : Datum v) :=
    Change.API.identity i.Λ hv.valid (hv.pair 6).choose_spec
  rw [id (s.corrected h), id h.datum, corr, add_sub_cancel,
      Change.encode_decode (s.raised_datum h).valid]
  have hu := (s.solved h).adm
  have he : s.u i = i.f + (s.B (s.u i) -
      (N i.Λ (s.raised i) - N i.Λ (encode i.v))) := (s.fixed h).symm
  have yl : L (s.raised i) = L (encode i.v) + L (s.P (s.u i)) :=
    L_add (by decide) (h.datum.encode'.pair 6).choose_spec
      (s.param.pair_ball hu.1).choose_spec
  convert s.param.column hu.1 hu.2 using 1
  rw [yl]
  conv => rhs; rhs; rw [he]
  abel

lemma step_flip (hr : Invariant r D S w) (f : Source) :
    s.step (i.flip r) (r.source f) = r.source (s.step i f) := by
  simp only [step, Contract.step, Request.flip, map_sub, map_add]
  rw [(s.equiv hr).p, (s.equiv hr).b, r.encode_pair, ← map_add, r.N_pair, r.N_pair]

lemma flip (hr : Invariant r D S w)
    (h : Input Λ₀ w D s.δ i) (h' : Input Λ₀ w D s.δ (i.flip r)) :
    s.corr (i.flip r) = r.pair (s.corr i) := by
  have hu := (s.solved h).adm
  have eu : s.u (i.flip r) = r.source (s.u i) := by
    apply sub_eq_zero.mp
    have test : HBall 6 (s.step (i.flip r) (r.source (s.u i)) - r.source (s.u i)) 0 := by
      rw [s.step_flip hr, s.fixed h, sub_self]; exact .zero
    have low := (s.solved h').low
      ⟨r.source_ball hu.1, r.source_support hr.region hu.2⟩ test
    rw [mul_zero] at low
    exact low.eq_zero
  rw [corr, raised, eu, (s.equiv hr).p]
  simp only [Request.flip, r.encode_pair]
  rw [← map_add, r.decode_pair, corr, raised, map_sub]

end Solver
end Tor

namespace Tor

/-! ## A graded calculus

We want linear (not polynomial) losses in a high norm. Suppose a family is
bounded at low Sobolev level n (≥4), and bounded by O(Q) m levels higher.
With q = Q^(1/m) this interpolates to a staircase of O(q^j) bounds.
Such families are closed under smooth compositions. For two such families
differing by a factor d (budget for the difference: O(q^j d)), this
relation too is closed under smooth compositions.

We use `OK` at the top filter to keep constants implicit. -/

structure Scale (ι : Type) where
  q : ι → ℝ
  large : ∀ i, 1 ≤ q i
  d : ι → ℝ
  nonneg : ∀ i, 0 ≤ d i

variable {ι : Type}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Stair (t : Scale ι) (n m : ℕ) (f : ι → V 3 → E) (a : ι → ℝ) : Prop where
  level {j} (hj : j ≤ m) : OK (HBall (n+j)) ⊤ f (t.q ^ j * a)

variable {t : Scale ι} {n m : ℕ} {a b : ι → ℝ} {f f' : ι → V 3 → E} {g : ι → V 3 → F}

namespace Stair

lemma low (h : Stair t n m f a) : OK (HBall n) ⊤ f a := by
  simpa using h.level (Nat.zero_le _)

lemma nonneg (h : Stair t n m f a) : ∀ i, 0 ≤ a i :=
  eventually_top.mp h.low.nonneg

lemma zero_steps (h : OK (HBall n) ⊤ f a) : Stair t n 0 f a :=
  ⟨by rintro _ hj; simpa [Nat.eq_zero_of_le_zero hj]⟩

lemma weaken (h : Stair t n m f a) {n' m'} (h₁ : n' ≤ n) (h₂ : n'+m' ≤ n+m) :
    Stair t n' m' f a where
  level {j} hj := ((h.level (min_le_right j m)).h_lower (by omega)).mono
    (.of_forall fun i => mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (t.large i) (min_le_left ..)) (h.nonneg i))

lemma add (h : Stair t n m f a) (h' : Stair t n m f' a) :
    Stair t n m (fun i => f i + f' i) a :=
  ⟨fun hj => (h.level hj).add (h'.level hj)⟩

lemma sub (h : Stair t n m f a) (h' : Stair t n m f' a) :
    Stair t n m (fun i => f i - f' i) a :=
  ⟨fun hj => (h.level hj).sub (h'.level hj)⟩

lemma prod (h : Stair t n m f a) (h' : Stair t n m g a) :
    Stair t n m (fun i x => (f i x, g i x)) a :=
  ⟨fun hj => (h.level hj).h_prodMk (h'.level hj)⟩

lemma diff [FiniteDimensional ℝ E] (h : Stair t n m f a) (hn : 4 ≤ n) (i) :
    ContDiff ℝ 1 (f i) := by
  simpa using eventually_top.mp (h.low.h_contDiff (by omega : 1 + 2 ≤ n)) i

lemma pd_step [FiniteDimensional ℝ E] (h : Stair t n (m+1) f a) (hn : 4 ≤ n) (i) :
    Stair t n m (fun i' => pd i (f i')) (t.q * a) where
  level {j} hj := by
    rw [← mul_assoc, ← pow_succ]
    exact (h.level (Nat.succ_le_succ hj)).h_pd (by omega) le_rfl i

lemma succ (h : Stair t n m f a) (hd : ∀ i, ContDiff ℝ 1 (f i))
    (hp : ∀ k, Stair t n m (fun i => pd k (f i)) (t.q * a)) :
    Stair t n (m+1) f a where
  level {j} hj := by
    cases j
    · exact h.level (Nat.zero_le _)
    case succ j =>
      have b : j ≤ m := by omega
      refine OK.h_succ ((h.level b).mono (.of_forall fun i =>
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (t.large i) j.le_succ)
          (h.nonneg i))) (.of_forall hd) ?_
      intro k
      rw [pow_succ, mul_assoc]
      exact (hp k).level b

lemma pred (h : Stair t n (m+1) f a) : Stair t n m f a := h.weaken le_rfl (by omega)

lemma mul [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →L[ℝ] F →L[ℝ] G) (hf : Stair t n m f a) (hg : Stair t n m g b) (hn : 4 ≤ n) :
    Stair t n m (fun i x => L (f i x) (g i x)) (a*b) := by
  induction m generalizing f g a b with
  | zero => exact zero_steps (hf.low.h_mul hg.low L le_rfl le_rfl (by omega))
  | succ m ih =>
    refine (ih hf.pred hg.pred).succ (fun i =>
      (L.contDiff.comp (hf.diff hn i)).clm_apply (hg.diff hn i)) ?_
    intro k
    have h₁ := ih hf.pred (hg.pd_step hn k)
    rw [mul_left_comm a] at h₁
    have h₂ := ih (hf.pd_step hn k) hg.pred
    rw [mul_assoc] at h₂
    convert h₁.add h₂ using 1
    funext i x
    have u := ((hf.diff hn i).differentiable one_ne_zero x).hasFDerivAt
    have v := ((hg.diff hn i).differentiable one_ne_zero x).hasFDerivAt
    have h := (L.hasFDerivAt.comp x u).clm_apply v
    exact DFunLike.congr_fun h.fderiv (Pi.single k 1)

lemma comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hf : Stair t n m f 1) (hn : 4 ≤ n)
    {K : Set E} (hK : IsCompact K) {φ : E → F}
    (hφ : ∀ x ∈ K, ContDiffAt ℝ (n + m : ℕ) φ x) (r : ∀ i x, f i x ∈ K) :
    Stair t n m (fun i x => φ (f i x)) 1 := by
  induction m generalizing F with
  | zero => exact zero_steps (hf.low.h_comp hn hK hφ (.of_forall r))
  | succ m ih =>
    have d i := contDiff_iff_contDiffAt.mpr fun x =>
      ((hφ _ (r i x)).of_le (by norm_cast; omega)).comp x (hf.diff hn i).contDiffAt
    refine (ih hf.pred (fun x h => (hφ x h).of_le (by norm_cast; omega))).succ d ?_
    intro k
    have D := ih hf.pred (φ := fderiv ℝ φ)
      (fun x h => (hφ x h).fderiv_right (by simp [← Nat.add_assoc]))
    have p := D.mul (ContinuousLinearMap.id _ _) (hf.pd_step hn k) hn
    rw [one_mul] at p
    convert p using 1
    funext i x
    exact pd_comp ((hφ _ (r i x)).differentiableAt (by simp))
      ((hf.diff hn i).differentiable one_ne_zero x)

lemma interp (lo : OK (HBall n) ⊤ f a) (hi : OK (HBall (n+m)) ⊤ f (t.q^m*a)) :
    Stair t n m f a := by
  induction m with
  | zero => exact zero_steps lo
  | succ m ih =>
    constructor
    intro j hj
    rcases hj.eq_or_lt with rfl | h
    · exact hi
    refine (ih ?_).level (by omega)
    obtain ⟨C, hc, b⟩ := lo.bound₂ hi
    refine ⟨C+C, add_pos hc hc, b.mono fun i p => ?_⟩
    refine (p.1.interp p.2 (by omega) (by omega) (t.large i)).mono (le_of_eq ?_)
    simp only [Pi.mul_apply, Pi.pow_apply, Nat.add_sub_cancel_left, pow_succ]
    have hq := lt_of_lt_of_le zero_lt_one (t.large i)
    field_simp

end Stair

/-- Two families within distance of order d along the staircase. -/
structure Link (t : Scale ι) (n m : ℕ) (f g : ι → V 3 → E) : Prop where
  left : Stair t n m f 1
  right : Stair t n m g 1
  gap : Stair t n m (fun i => f i - g i) t.d

namespace Link

lemma weaken (h : Link t n m f f') {n' m'} (h₁ : n' ≤ n) (h₂ : n'+m' ≤ n+m) :
    Link t n' m' f f' :=
  ⟨h.left.weaken h₁ h₂, h.right.weaken h₁ h₂, h.gap.weaken h₁ h₂⟩

lemma add (h : Link t n m f f') {u u'} (h' : Link t n m u u') :
    Link t n m (fun i => f i + u i) (fun i => f' i + u' i) :=
  ⟨h.left.add h'.left, h.right.add h'.right, by
    simp_rw [add_sub_add_comm (f _) (u _)]
    exact h.gap.add h'.gap⟩

lemma sub (h : Link t n m f f') {u u'} (h' : Link t n m u u') :
    Link t n m (fun i => f i - u i) (fun i => f' i - u' i) :=
  ⟨h.left.sub h'.left, h.right.sub h'.right, by
    simp_rw [sub_sub_sub_comm (f _) (u _)]
    exact h.gap.sub h'.gap⟩

lemma prod (h : Link t n m f f') {g'} (h' : Link t n m g g') :
    Link t n m (fun i x => (f i x, g i x)) (fun i x => (f' i x, g' i x)) :=
  ⟨h.left.prod h'.left, h.right.prod h'.right, h.gap.prod h'.gap⟩

lemma fst {p q : ι → V 3 → E × F} (h : Link t n m p q) :
    Link t n m (fun i x => (p i x).1) (fun i x => (q i x).1) :=
  ⟨⟨fun hj => (h.left.level hj).h_fst⟩, ⟨fun hj => (h.right.level hj).h_fst⟩,
    ⟨fun hj => (h.gap.level hj).h_fst⟩⟩

lemma grad [FiniteDimensional ℝ E] (h : Link t (n+1) m f f') (hn : 4 ≤ n) :
    Link t n m (fun i x k => pd k (f i) x) (fun i x k => pd k (f' i) x) := by
  refine ⟨⟨fun hj => OK.h_pi fun k =>
      (h.left.level hj).h_pd (by omega) (by omega) k⟩,
    ⟨fun hj => OK.h_pi fun k =>
      (h.right.level hj).h_pd (by omega) (by omega) k⟩,
    ⟨fun hj => OK.h_pi fun k =>
      ((h.gap.level hj).h_pd (by omega) (by omega) k).congr (.of_forall fun i => ?_)⟩⟩
  exact funext fun x => pd_sub
    ((h.left.diff (by omega) i).differentiable one_ne_zero x)
    ((h.right.diff (by omega) i).differentiable one_ne_zero x)

lemma zero_steps (hl : PDE.Good (HBall n) ⊤ f) (hr : PDE.Good (HBall n) ⊤ f')
    (hd : OK (HBall n) ⊤ (fun i => f i - f' i) t.d) : Link t n 0 f f' :=
  ⟨.zero_steps hl, .zero_steps hr, .zero_steps hd⟩

lemma comp [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (h : Link t n m f f') (hn : 4 ≤ n)
    {K : Set E} (hK : IsClosed K) {φ : E → F}
    (hφ : ∀ x ∈ K, ContDiffAt ℝ ∞ φ x)
    (r : ∀ i x, f i x ∈ K) (r' : ∀ i x, f' i x ∈ K) :
    Link t n m (fun i x => φ (f i x)) (fun i x => φ (f' i x)) := by
  obtain ⟨C, _, b⟩ := h.left.low.bound₂ h.right.low
  simp only [Pi.one_apply, mul_one, eventually_top] at b
  have kc := (isCompact_closedBall (0:E) (embConst * C)).inter_right hK
  have rb i x := mem_inter (mem_closedBall_zero_iff.mpr ((b i).1.norm_le (by omega) x)) (r i x)
  have rb' i x := mem_inter (mem_closedBall_zero_iff.mpr ((b i).2.norm_le (by omega) x)) (r' i x)
  refine ⟨h.left.comp hn kc (fun x hx => contDiffAt_infty.mp (hφ _ hx.2) _) rb,
    h.right.comp hn kc (fun x hx => contDiffAt_infty.mp (hφ _ hx.2) _) rb', ?_⟩
  obtain ⟨S, hs, eqn, -⟩ := exists_secant (f := φ) (n+m) kc
    (fun x hx => by rw [← Nat.cast_succ]; exact contDiffAt_infty.mp (hφ _ hx.2) _)
  have e := ((h.left.prod h.right).comp hn (kc.prod kc)
    (fun _ _ => hs.contDiffAt) (fun i x => ⟨rb i x, rb' i x⟩)).mul
    (ContinuousLinearMap.id _ _) h.gap hn
  rw [one_mul] at e
  convert e using 1
  exact funext fun i => funext fun x => eqn _ (rb i x) _ (rb' i x)

lemma operator (h : Link t n m f f') {l : ℕ} (A : (V 3 → E) → (V 3 → F))
    (bound : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ {x r}, HBall (n+j) x r → HBall (l+j) (A x) (C * r))
    (sub : ∀ {x y p q}, HBall n x p → HBall n y q → A (x-y) = A x - A y) :
    Link t l m (fun i => A (f i)) (fun i => A (f' i)) := by
  have act {x c} (hx : Stair t n m x c) : Stair t l m (fun i => A (x i)) c := by
    constructor
    intro j hj
    obtain ⟨_, hc, b⟩ := bound j
    exact (hx.level hj).imp_mul hc (.of_forall fun _ _ => b)
  refine ⟨act h.left, act h.right, ?_⟩
  obtain ⟨_, _, b⟩ := h.left.low.bound₂ h.right.low
  convert act h.gap using 1
  funext i
  exact (sub (eventually_top.mp b i).1 (eventually_top.mp b i).2).symm

lemma constant {x y : ι → E} (hx : PDE.Good NormBall ⊤ x) (hy : PDE.Good NormBall ⊤ y)
    (hd : OK NormBall ⊤ (fun i => x i - y i) t.d) :
    Link t n m (fun i _ => x i) (fun i _ => y i) := by
  have act {z : ι → E} {r} (h : OK NormBall ⊤ z r) :
      Stair t n m (fun i _ => z i) r := by
    constructor
    intro j _
    exact (h.h_const _).mono (h.nonneg.mono fun i hi =>
      le_mul_of_one_le_left hi (one_le_pow₀ (t.large i)))
  exact ⟨act hx, act hy, act hd⟩

lemma nonlinear [Change.API] {v w : ι → Pair} {l r : ι → ℝ}
    (h : Link t 6 m v w) (h' : Link t 7 m (Constraint.fst ∘ v) (Constraint.fst ∘ w))
    (hl : Link t 6 m (fun i _ => l i) (fun i _ => r i)) (k : Safe)
    (hv : ∀ i x, v i x ∈ k.K) (hw : ∀ i x, w i x ∈ k.K) :
    Link t 6 m (fun i => N (l i) (v i)) (fun i => N (r i) (w i)) :=
  (hl.prod (h.prod (h'.grad (by decide)))).comp (by decide)
    (k.compact.isClosed.preimage (continuous_snd.fst : Continuous
      (fun z : ℝ × Change.Jet => z.2.1)))
    (fun z hz => lower_joint z (k.pos _ hz)) hv hw

end Link

/-! ## Tameness of the solver -/

namespace Solver

variable {Λ₀ : ℝ} {w : Pair} {D : Set (V 3)} {S : Submodule ℝ Source}
  (s : Solver Λ₀ w D S)

structure Paired (s : Solver Λ₀ w D S) (t : Scale ι) (m : ℕ) (p q : ι → Request) : Prop where
  left i : Input Λ₀ w D s.δ (p i)
  right i : Input Λ₀ w D s.δ (q i)
  v : Link t 7 m (Request.v ∘ p) (Request.v ∘ q)
  f : Link t 6 m (Request.f ∘ p) (Request.f ∘ q)
  Λ : Link t 6 m (fun i _ => (p i).Λ) (fun i _ => (q i).Λ)

lemma link_P {x y : ι → Source} (h : Link t 6 m x y) :
    Link t 7 m (s.P ∘ x) (s.P ∘ y) ∧ Link t 8 m (fst ∘ s.P ∘ x) (fst ∘ s.P ∘ y) := by
  constructor
  · refine h.operator s.P ?_ s.param.P_sub
    intro j
    obtain ⟨C, hc, b⟩ := s.param.P_bound (6+j) (by omega)
    exact ⟨C, hc, fun hf => (b hf).both.lower (by omega)⟩
  · refine h.operator (fst ∘ s.P) ?_ (fun hf hg => congrArg fst (s.param.P_sub hf hg))
    intro j
    obtain ⟨C, hc, b⟩ := s.param.P_bound (6+j) (by omega)
    exact ⟨C, hc, fun hf => (b hf).1.lower (by omega)⟩

lemma link_B {x y : ι → Source} (h : Link t 6 m x y) :
    Link t 7 m (s.B ∘ x) (s.B ∘ y) := by
  refine h.operator s.B ?_ s.param.B_sub
  intro j
  obtain ⟨C, hc, b⟩ := s.param.B_bound (7+j) (by omega)
  exact ⟨C, hc, fun hf => b (hf.lower (by omega))⟩

lemma before_enc {p} (h : Input Λ₀ w D s.δ p) : ∀ x, encode p.v x ∈ s.enc.K := by
  simpa only [s.P_zero, add_zero] using (s.after h
    (HBall.zero_of_nonneg (mul_nonneg zero_le_two s.pos.le))).2

namespace Paired

variable [Change.API] {s} {p q : ι → Request} (h : s.Paired t m p q)
include h

omit [Change.API] in
lemma lower {n} (hn : n ≤ m) : s.Paired t n p q where
  left := h.left
  right := h.right
  v := h.v.weaken le_rfl (by omega)
  f := h.f.weaken le_rfl (by omega)
  Λ := h.Λ.weaken le_rfl (by omega)

lemma enc_link : Link t 7 m (encode ∘ Request.v ∘ p) (encode ∘ Request.v ∘ q) :=
  h.v.comp (by decide) s.raw.compact.isClosed
    (fun z hz => Change.API.enc (s.raw.pos z hz))
    (fun i => s.before (h.left i)) (fun i => s.before (h.right i))

/-- The fixed point step gains one level, up to the data's regularity. -/
lemma step {x y : ι → Source} (u : Link t 6 (m-1) x y)
    (hx : ∀ i, HBall 6 (x i) (2*s.δ)) (hy : ∀ i, HBall 6 (y i) (2*s.δ)) :
    Link t 6 m (fun i => s.step (p i) (x i)) (fun i => s.step (q i) (y i)) := by
  have e := h.enc_link.weaken (by decide : 6 ≤ 7) (by omega : 6+m ≤ 7+m)
  have e' := h.enc_link.fst
  have p' := s.link_P u
  have nv := e.nonlinear e' h.Λ s.enc (fun i => s.before_enc (h.left i))
    (fun i => s.before_enc (h.right i))
  have nw := (e.add (p'.1.weaken (by decide) (by omega))).nonlinear
    (e'.add (p'.2.weaken (by decide) (by omega))) h.Λ s.enc
    (fun i => (s.after (h.left i) (hx i)).2)
    (fun i => (s.after (h.right i) (hy i)).2)
  have b : Link t 6 m (s.B ∘ x) (s.B ∘ y) := (s.link_B u).weaken (by decide) (by omega)
  exact h.f.add (b.sub (nw.sub nv))

lemma u_link : Link t 6 m (s.u ∘ p) (s.u ∘ q) := by
  induction m with
  | zero =>
    have l := fun i => s.u_low (h.left i) (h.left i).low
    have r := fun i => s.u_low (h.right i) (h.right i).low
    have rr : PDE.Good (HBall 6) ⊤ (s.u ∘ q) := .of_bound (.of_forall r)
    have u : Link t 6 0 (s.u ∘ q) (s.u ∘ q) := by
      refine .zero_steps rr rr ?_
      simp_rw [sub_self]
      exact .zero (.of_forall t.nonneg)
    refine .zero_steps (.of_bound (.of_forall l)) rr
      ((h.step u r r).gap.low.imp_mul zero_lt_two (.of_forall ?_))
    intro i a hi
    change HBall _ (s.step _ _ - s.step _ (s.u (q i))) _ at hi
    rw [s.fixed (h.right i)] at hi
    exact (s.solved (h.left i)).low (s.solved (h.right i)).adm hi
  | succ m ih =>
    have l := fun i => s.u_low (h.left i) (h.left i).low
    have r := fun i => s.u_low (h.right i) (h.right i).low
    convert h.step (ih (h.lower m.le_succ)) l r using 1
    · exact funext fun i => (s.fixed (h.left i)).symm
    · exact funext fun i => (s.fixed (h.right i)).symm

lemma tame : Link t 7 m (s.corr ∘ p) (s.corr ∘ q) := by
  have e : Link t 7 m (s.raised ∘ p) (s.raised ∘ q) :=
    h.enc_link.add (s.link_P h.u_link).1
  have safe {r} (hr : Input Λ₀ w D s.δ r) (x) : s.raised r x ∈ s.enc.K :=
    (s.after hr (s.u_low hr hr.low)).2 x
  exact (e.comp (by decide) s.enc.compact.isClosed
    (fun z hz => Change.API.dec (s.enc.pos z hz))
    (fun i => safe (h.left i)) (fun i => safe (h.right i))).sub h.v

end Paired

/-- Test pair of inputs for a high norm estimate, allowing fixed
normalization factors A (high) and B (low). -/
structure Test (s : Solver Λ₀ w D S) (m : ℕ) (A B : ℝ) where
  x : Request
  y : Request
  Q : ℝ
  d : ℝ
  large : 1 ≤ Q
  nonneg : 0 ≤ d
  left : Input Λ₀ w D s.δ x
  right : Input Λ₀ w D s.δ y
  vx : HBall (m+10) (x.v - w) (A * Q)
  fx : HBall (m+10) x.f (A * Q)
  vy : HBall (m+10) (y.v - w) (A * Q)
  fy : HBall (m+10) y.f (A * Q)
  dl : |x.Λ - y.Λ| ≤ B * d
  dv : HBall 10 (x.v - y.v) (B * d)
  df : HBall 10 (x.f - y.f) (B * d)
  dv' : HBall (m+10) (x.v - y.v) (A * (Q*d))
  df' : HBall (m+10) (x.f - y.f) (A * (Q*d))

lemma estimate [Change.API] (m : ℕ) {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : s.Test m A B,
      HBall (m+2) (s.corr z.x - s.corr z.y) (C * (z.Q*z.d)) := by
  let I := s.Test m A B
  let r : Scale I := {
    q := fun z => z.Q ^ ((m+1:ℝ)⁻¹)
    large := fun z => Real.one_le_rpow z.large (by positivity)
    d := Test.d
    nonneg := Test.nonneg }
  have root : r.q ^ (m+1) = Test.Q := by
    funext z
    rw [Pi.pow_apply]
    simpa using Real.rpow_inv_natCast_pow (zero_le_one.trans z.large) (Nat.succ_ne_zero m)
  suffices h : s.Paired r (m+1) Test.x Test.y by
    have b := h.tame.gap.level le_rfl
    rw [root] at b
    obtain ⟨C, hc, b⟩ := b
    exact ⟨C, hc, fun z => (eventually_top.mp b z).lower (by omega)⟩
  have fv {p : I → Request} (hp : ∀ i, Input Λ₀ w D s.δ (p i))
      (hi : ∀ i, HBall (m+10) ((p i).v - w) (A*i.Q)) :
      Stair r 7 (m+1) (Request.v ∘ p) 1 := by
    have h : Stair r 7 (m+1) (fun i => (p i).v - w) 1 := by
      refine Stair.interp (.of_bound (.of_forall fun i => (hp i).near.lower (by decide))) ?_
      rw [root, mul_one]
      exact ⟨A, ha, .of_forall fun i => (hi i).lower (by omega)⟩
    have hw : Stair r 7 (m+1) (fun _ => w) 1 := by
      constructor
      intro j _
      rw [mul_one]
      obtain ⟨_, b⟩ := s.datum.ball (7+j)
      exact (OK.of_bound (.of_forall fun _ => b)).mono (.of_forall fun i =>
        one_le_pow₀ (r.large i))
    simpa only [sub_add_cancel] using! (h.add hw)
  have ff {p : I → Request} (hp : ∀ i, Input Λ₀ w D s.δ (p i))
      (hi : ∀ i, HBall (m+10) (p i).f (A*i.Q)) :
      Stair r 6 (m+1) (Request.f ∘ p) 1 := by
    refine Stair.interp (.of_bound (.of_forall fun i => (hp i).low)) ?_
    rw [root, mul_one]
    exact ⟨A, ha, .of_forall fun i => (hi i).lower (by omega)⟩
  have fl {p : I → Request} (hp : ∀ i, Input Λ₀ w D s.δ (p i)) :
      PDE.Good NormBall ⊤ (fun i => (p i).Λ) :=
    OK.of_bound (C := s.δ + |Λ₀|) (.of_forall fun i =>
      by
        simpa only [NormBall, Real.norm_eq_abs, sub_add_cancel] using
          (abs_add_le ((p i).Λ-Λ₀) Λ₀).trans (add_le_add_left (hp i).cosmo _))
  refine ⟨Test.left, Test.right,
    ⟨fv Test.left Test.vx, fv Test.right Test.vy, ?_⟩,
    ⟨ff Test.left Test.fx, ff Test.right Test.fy, ?_⟩,
    .constant (fl Test.left) (fl Test.right) ⟨B, hb, .of_forall Test.dl⟩⟩
  · refine Stair.interp ⟨B, hb, .of_forall fun i => i.dv.lower (by decide)⟩ ?_
    rw [root]
    exact ⟨A, ha, .of_forall fun i => i.dv'.lower (by omega)⟩
  · refine Stair.interp ⟨B, hb, .of_forall fun i => i.df.lower (by decide)⟩ ?_
    rw [root]
    exact ⟨A, ha, .of_forall fun i => i.df'.lower (by omega)⟩

end Solver
end Tor
end

end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ADS.Patch
