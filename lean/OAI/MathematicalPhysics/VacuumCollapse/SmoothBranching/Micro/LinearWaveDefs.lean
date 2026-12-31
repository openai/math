module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.LinearDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierArray
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.FourierGaugeDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro.ParaDefs
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.FastInstances.FastInstances

/-!
# Linear wave operators on the torus

See V A5.

* `WC n I`: coefficients (snapshot) for a wave system in spatial dimension `n`
  with components indexed by `I`. A matrix `a` (normalized **dual** metric),
  first order coefficients `b`, potential. Analogous to WaveJet's physical coefficients
  when `n = 3`. Here complex matrices are allowed in lower order terms.
* `WC.trueGen`: wave generator acting on Fourier arrays. These are of type
  `FSeq n (Bool × I)`, the first block (`false`) being displacement and second (`true`)
  velocity.
* `WC.paraGen`: replace multiplication by paraproducts.
* `WaveChoice n`: indexing both possibilities.
* `waveWt s`: Sobolev level `s` (velocity at `s-1`).
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro

set_option autoImplicit false

@[expose] public section

noncomputable section

open scoped Extensions.Matrix

open scoped Matrix.Norms.Elementwise ComplexConjugate
open scoped FastInstances FastInstances.Elementwise

sb_fix_matrix

variable {I : Type} {n : ℕ}

/-! ## Coefficients -/

abbrev WCVal (n : ℕ) (I : Type) :=
  Mat (n + 1) (n + 1) × (Fin (n + 1) → Matrix I I ℂ) × Matrix I I ℂ

/-- Snapshot in time of spatially varying coefficients
for a linear wave equation. Sign convention for residual:
`− (a ∂∂ + b ∂ + pot)u`, so
the equation reads
`u'' = c ∂x∂x u + 2d ∂x u' + L ∂x u + L0 u' + pot u + source`. -/
abbrev WC (n : ℕ) (I : Type) := V n → WCVal n I

namespace WC

variable (w : WC n I)

def a (x) := (w x).1
def b (x) := (w x).2.1
def pot (x) := (w x).2.2

def c (x : V n) : Mat n n := (w.a x).submatrix Fin.succ Fin.succ
def d (x : V n) : V n := fun i => w.a x 0 i.succ
def L (x) (i : Fin n) := w.b x i.succ
def L0 (x) := w.b x 0

/-- Real lower-order coefficients. -/
def IsReal : Prop :=
  (∀ x i, (w.b x i).map conj = w.b x i) ∧
  ∀ x, (w.pot x).map conj = w.pot x

/-- Normalized, quantitatively sliced-hyperbolic. Thus
`a = ((−1,d),(d,c))` and `c + d dᵀ` is positive definite. -/
structure Hyp (M : ℝ) : Prop where
  one_le : 1 ≤ M
  symm (x) : (w.a x).IsSymm
  time (x) : w.a x 0 0 = -1
  pos (x) (ξ : V n) :
    ξ ⬝ᵥ ξ ≤ M * ((w.d x ⬝ᵥ ξ) ^ 2 + ξ ⬝ᵥ (w.c x).mulVec ξ)

/-- Principal part (zero lower-order coefficients). -/
def principal : WC n I := fun x => (w.a x, 0, 0)

def principalLin : WC n I →ₗ[ℝ] WC n I where
  toFun := principal
  map_add' _ _ := funext fun _ => Prod.ext rfl (Prod.ext (zero_add _).symm (zero_add _).symm)
  map_smul' z _ := funext fun _ => Prod.ext rfl (Prod.ext (smul_zero z).symm (smul_zero z).symm)

theorem principal_a : w.principal.a = w.a := rfl
theorem principal_b : w.principal.b = 0 := rfl
theorem principal_pot : w.principal.pot = 0 := rfl

theorem Hyp.principal {w : WC n I} {M} (h : w.Hyp M) : w.principal.Hyp M :=
  ⟨h.one_le, h.symm, h.time, h.pos⟩

theorem Hyp.mono {w : WC n I} {M N} (h : w.Hyp M) (hm : M ≤ N) : w.Hyp N := by
  refine ⟨h.one_le.trans hm, h.symm, h.time, fun x ξ => (h.pos x ξ).trans ?_⟩
  exact mul_le_mul_of_nonneg_right hm (nonneg_of_mul_nonneg_right
    ((show 0 ≤ ξ ⬝ᵥ ξ from Finset.sum_nonneg fun _ _ => mul_self_nonneg _).trans (h.pos x ξ))
    (zero_lt_one.trans_le h.one_le))

section
variable [Fintype I]

/-- Spatial Sobolev regularity uniformly in time, and hyperbolicity. -/
structure PathReg (T : Set ℝ) (r M : ℝ) (w : ℝ → WC n I) : Prop where
  hyp (t) : t ∈ T → (w t).Hyp M
  tor (t) : t ∈ T → TorBall (sob r) (w t) M
  cont (x) : ContinuousOn (fun t => w t x) T

/-- Also one time derivative, allowed within the interval. -/
structure PathC1 (T : Set ℝ) (r M : ℝ) (w w' : ℝ → WC n I) : Prop
    extends PathReg T r M w where
  tor' (t) : t ∈ T → TorBall (sob r) (w' t) M
  cont' (x) : ContinuousOn (fun t => w' t x) T
  deriv (x t) : t ∈ T → HasDerivWithinAt (fun s => w s x) (w' t x) T t

/-- One time derivative of principal coefficients. No condition on lower order terms. -/
def PrincipalReg (T : Set ℝ) (r M : ℝ) (w : ℝ → WC n I) : Prop :=
  ∃ w', PathC1 T r M (fun t => (w t).principal) w'

variable {T T' : Set ℝ} {r M : ℝ} {u u' : ℝ → WC n I}

theorem PathReg.restrict (h : PathReg T r M u) (ht : T' ⊆ T) : PathReg T' r M u where
  hyp t hm := h.hyp t (ht hm)
  tor t hm := h.tor t (ht hm)
  cont x := (h.cont x).mono ht

theorem PathC1.restrict (h : PathC1 T r M u u') (ht : T' ⊆ T) : PathC1 T' r M u u' where
  toPathReg := h.toPathReg.restrict ht
  tor' t hm := h.tor' t (ht hm)
  cont' x := (h.cont' x).mono ht
  deriv x t hm := (h.deriv x t (ht hm)).mono ht

theorem PrincipalReg.restrict (h : PrincipalReg T r M u) (ht : T' ⊆ T) :
    PrincipalReg T' r M u :=
  let ⟨_, h'⟩ := h; ⟨_, h'.restrict ht⟩
end
end WC

/-! ## Displacement-velocity pairs -/

abbrev WaveIdx (n : ℕ) (I : Type) := Λ n × Bool × I

/-- Weight for displacement and velocity. -/
def waveWt (s : ℝ) : Wt (WaveIdx n I) where
  val p := sob (if p.2.1 then s - 1 else s) p.1
  pos' p := (sob _).pos p.1

theorem waveWt_false (s : ℝ) (k : Λ n) (i : I) :
    waveWt s (k, false, i) = sob s k := rfl

theorem waveWt_true (s : ℝ) (k : Λ n) (i : I) :
    waveWt s (k, true, i) = sob (s - 1) k := rfl

/-- Package displacement and velocity. -/
def joinWave (u v : FSeq n I) : FSeq n (Bool × I) :=
  binj false u + binj true v

@[simp] theorem bpr_false_joinWave (u v : FSeq n I) : bpr false (joinWave u v) = u := by
  simp [joinWave]

@[simp] theorem bpr_true_joinWave (u v : FSeq n I) : bpr true (joinWave u v) = v := by
  simp [joinWave]

theorem wave_ext {x y : FSeq n (Bool × I)} (h : bpr false x = bpr false y)
    (k : bpr true x = bpr true y) : x = y :=
  bpr_ext fun b => by cases b; exact h; exact k

@[simp] theorem joinWave_bpr (x : FSeq n (Bool × I)) :
    joinWave (bpr false x) (bpr true x) = x := wave_ext (by simp) (by simp)

theorem joinWave_add (u v u' v' : FSeq n I) :
    joinWave (u + u') (v + v') = joinWave u v + joinWave u' v' := by
  apply wave_ext <;> simp

theorem joinWave_sub (u v u' v' : FSeq n I) :
    joinWave (u - u') (v - v') = joinWave u v - joinWave u' v' := by
  apply wave_ext <;> simp

theorem joinWave_smul (c : ℂ) (u v : FSeq n I) :
    joinWave (c • u) (c • v) = c • joinWave u v := by
  apply wave_ext <;> simp

theorem joinWave_zero : joinWave (0 : FSeq n I) 0 = 0 := by simp [joinWave]

/-! ## Generator -/

namespace WC

/-- A choice of multiplication operator, e.g., paraproduct. -/
abbrev MulOp (n : ℕ) (I : Type) :=
  (V n → Matrix I I ℂ) →ₗ[ℂ] FOp n I I

/-- Scalar times identity (without a decidability parameter). -/
def eye : ℝ →ₗ[ℝ] Matrix I I ℂ :=
  LinearMap.toSpanSingleton ℝ _ (Matrix.of fun i j => unit j i)

theorem eye_eq [DecidableEq I] (x : ℝ) : eye x = x • (1 : Matrix I I ℂ) := by
  rw [eye, LinearMap.toSpanSingleton_apply]
  apply congrArg (x • ·)
  ext
  simp only [Matrix.of_apply, unit_apply, Matrix.one_apply]

abbrev Probe (n : ℕ) (I : Type) :=
  WCVal n I →ₗ[ℝ] Matrix I I ℂ

def probeA (i j : Fin (n + 1)) : Probe n I :=
  eye ∘ₗ { toFun := fun c => c.1 i j, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

def probeB (i : Fin (n + 1)) : Probe n I where
  toFun c := c.2.1 i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def probePot : Probe n I where
  toFun c := c.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

section
variable {J K : Type}

def compLeft (T : Op J K) : Op I J →ₗ[ℝ] Op I K where
  toFun P := T ∘ₗ P
  map_add' _ _ := LinearMap.comp_add _ _ _
  map_smul' _ _ := LinearMap.comp_smul _ _ _

def compRight (T : Op I J) : Op J K →ₗ[ℝ] Op I K where
  toFun P := P ∘ₗ T
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end

/-- `(Qw) D` term in a generator. -/
def term (m : MulOp n I) (Q : Probe n I) (D : FOp n I I) :
    WC n I →ₗ[ℝ] FOp n I I :=
  compRight D ∘ₗ m.restrictScalars ℝ ∘ₗ
    LinearMap.pi fun x => Q ∘ₗ LinearMap.proj x

theorem term_apply (m : MulOp n I) (Q D) (w) :
    term m Q D w = m (fun x => Q (w x)) ∘ₗ D := rfl

/-- Action on displacement in the acceleration equation.
`m` used for multiplication except `p` for the potential. -/
def disp (m p : MulOp n I) : WC n I →ₗ[ℝ] FOp n I I :=
  (∑ i : Fin n, ∑ j : Fin n, term m (probeA i.succ j.succ) (vdiffOp i ∘ₗ vdiffOp j)) +
  (∑ i : Fin n, term m (probeB i.succ) (vdiffOp i)) +
  term p probePot LinearMap.id

/-- Action on velocity in the acceleration equation. -/
def velo (m : MulOp n I) : WC n I →ₗ[ℝ] FOp n I I :=
  (2 : ℝ) • (∑ i : Fin n, term m (probeA 0 i.succ) (vdiffOp i)) +
  term m (probeB 0) LinearMap.id

/-- Acceleration. -/
def accel (m p : MulOp n I) : WC n I →ₗ[ℝ] FOp n (Bool × I) I :=
  compRight (bpr false) ∘ₗ disp m p + compRight (bpr true) ∘ₗ velo m

/-- Variable part of generator (linear in coefficients). -/
def genVar (m p : MulOp n I) : WC n I →ₗ[ℝ] Op (WaveIdx n I) (WaveIdx n I) :=
  compLeft (binj true) ∘ₗ accel m p

/-- Wave generator with a choice of multiplication. -/
def gen (m p : MulOp n I) (w : WC n I) : Op (WaveIdx n I) (WaveIdx n I) :=
  binj false ∘ₗ bpr true + genVar m p w

/-- True (not paradifferentialized) wave generator. -/
def trueGen [Fintype I] (w : WC n I) := gen vmulOp vmulOp w

/-- Paradifferential generator. `cfg` for all terms except `potCfg` for potential. -/
def paraGen [Fintype I] (cfg potCfg : ParaCfg n) (w : WC n I) :=
  gen cfg.pmul potCfg.pmul w

/-! ### Exact formulas -/

variable (m p : MulOp n I) (w : WC n I)

theorem disp_term :
    disp m p w =
      (∑ i : Fin n, ∑ j : Fin n, term m (probeA i.succ j.succ) (vdiffOp i ∘ₗ vdiffOp j) w) +
      (∑ i : Fin n, term m (probeB i.succ) (vdiffOp i) w) +
      term p probePot LinearMap.id w := by
  simp only [disp, LinearMap.add_apply, LinearMap.sum_apply]

theorem velo_term :
    velo m w =
      (2 : ℝ) • (∑ i : Fin n, term m (probeA 0 i.succ) (vdiffOp i) w) +
      term m (probeB 0) LinearMap.id w := by
  simp only [velo, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]

attribute [irreducible] disp velo

theorem disp_eq :
    disp m p w =
      (∑ i : Fin n, ∑ j : Fin n, m (fun x => eye (w.c x i j)) ∘ₗ (vdiffOp i ∘ₗ vdiffOp j)) +
      (∑ i : Fin n, m (fun x => w.L x i) ∘ₗ vdiffOp i) +
      p w.pot := by
  rw [disp_term]
  rfl

theorem velo_eq :
    velo m w =
      (2 : ℝ) • (∑ i : Fin n, m (fun x => eye (w.d x i)) ∘ₗ vdiffOp i) +
      m w.L0 := by
  rw [velo_term]
  rfl

theorem accel_eq :
    accel m p w = disp m p w ∘ₗ bpr false + velo m w ∘ₗ bpr true := rfl

theorem genVar_eq : genVar m p w = binj true ∘ₗ accel m p w := rfl

theorem gen_eq : gen m p w = binj false ∘ₗ bpr true + genVar m p w := rfl

theorem accel_apply (z) :
    accel m p w z = disp m p w (bpr false z) + velo m w (bpr true z) := rfl

theorem gen_apply (z) :
    gen m p w z = joinWave (bpr true z) (accel m p w z) := rfl

theorem bpr_false_gen (z) : bpr false (gen m p w z) = bpr true z :=
  by rw [gen_apply, bpr_false_joinWave]

theorem bpr_true_gen (z) : bpr true (gen m p w z) = accel m p w z :=
  by rw [gen_apply, bpr_true_joinWave]

theorem bentry_gen_ff :
    bentry (gen m p w) false false = 0 :=
  LinearMap.ext fun _ => by
    rw [bentry, LinearMap.comp_apply, LinearMap.comp_apply, bpr_false_gen]
    simp

theorem bentry_gen_ft :
    bentry (gen m p w) false true = LinearMap.id :=
  LinearMap.ext fun _ => by
    rw [bentry, LinearMap.comp_apply, LinearMap.comp_apply, bpr_false_gen]
    exact bpr_binj_self ..

theorem bentry_gen_tf :
    bentry (gen m p w) true false = disp m p w :=
  LinearMap.ext fun _ => by
    rw [bentry, LinearMap.comp_apply, LinearMap.comp_apply, bpr_true_gen, accel_apply]
    simp

theorem bentry_gen_tt :
    bentry (gen m p w) true true = velo m w :=
  LinearMap.ext fun _ => by
    rw [bentry, LinearMap.comp_apply, LinearMap.comp_apply, bpr_true_gen, accel_apply]
    simp

/-! ### Linearity identities -/

theorem gen_sub (v : WC n I) :
    gen m p w - gen m p v = genVar m p (w - v) := by
  rw [gen_eq, gen_eq, add_sub_add_left_eq_sub, map_sub]

theorem term_sub_mul (m' : MulOp n I) (Q D) :
    term (m - m') Q D w = term m Q D w - term m' Q D w := rfl

theorem disp_sub_mul (m' p' : MulOp n I) :
    disp (m - m') (p - p') w = disp m p w - disp m' p' w := by
  simp only [disp_term, term_sub_mul, Finset.sum_sub_distrib, sub_add_sub_comm]

theorem velo_sub_mul (m' : MulOp n I) :
    velo (m - m') w = velo m w - velo m' w := by
  simp only [velo_term, term_sub_mul, Finset.sum_sub_distrib, smul_sub, sub_add_sub_comm]

theorem accel_sub_mul (m' p' : MulOp n I) :
    accel (m - m') (p - p') w = accel m p w - accel m' p' w := by
  simp only [accel_eq, disp_sub_mul, velo_sub_mul, LinearMap.sub_comp, sub_add_sub_comm]

theorem genVar_sub_mul (m' p' : MulOp n I) :
    genVar (m - m') (p - p') w = genVar m p w - genVar m' p' w := by
  simp only [genVar_eq, accel_sub_mul, LinearMap.comp_sub]

theorem gen_sub_mul (m' p' : MulOp n I) :
    gen m p w - gen m' p' w = genVar (m - m') (p - p') w := by
  rw [gen_eq, gen_eq, genVar_sub_mul, add_sub_add_left_eq_sub]

end WC

/-! ## Wave choices -/

/-- Actual equation or a choice of paraproducts (second argument
for the zeroth order term). -/
inductive WaveChoice (n : ℕ) where
  | actual
  | para (cfg potCfg : ParaCfg n)
deriving Inhabited

namespace WaveChoice

def mainT : WaveChoice n → Option (ParaCfg n)
  | .actual => none
  | .para cfg _ => some cfg

def potT : WaveChoice n → Option (ParaCfg n)
  | .actual => none
  | .para _ potCfg => some potCfg

/-- Main configuration should be full (include low frequencies). -/
def Good : WaveChoice n → Prop
  | .actual => True
  | .para cfg _ => cfg.coarse = true

variable [Fintype I]

def mulOp : Option (ParaCfg n) → WC.MulOp n I
  | none => vmulOp
  | some cfg => cfg.pmul

variable (c : WaveChoice n)

def mainOp : WC.MulOp n I := mulOp c.mainT
def potOp : WC.MulOp n I := mulOp c.potT

def accel : WC n I →ₗ[ℝ] FOp n (Bool × I) I := WC.accel c.mainOp c.potOp

def genVar : WC n I →ₗ[ℝ] Op (WaveIdx n I) (WaveIdx n I) :=
  WC.genVar c.mainOp c.potOp

def gen : WC n I → Op (WaveIdx n I) (WaveIdx n I) := WC.gen c.mainOp c.potOp

variable (w : WC n I)

theorem actual_gen : actual.gen w = w.trueGen := rfl

theorem para_gen (cfg potCfg : ParaCfg n) :
    (para cfg potCfg).gen w = w.paraGen cfg potCfg := rfl

theorem gen_sub (v : WC n I) : c.gen w - c.gen v = c.genVar (w - v) :=
  WC.gen_sub ..

theorem gen_apply (z) :
    c.gen w z = joinWave (bpr true z) (c.accel w z) := rfl

theorem bpr_false_gen (z) : bpr false (c.gen w z) = bpr true z := by
  rw [gen_apply, bpr_false_joinWave]

theorem bpr_true_gen (z) : bpr true (c.gen w z) = c.accel w z := by
  rw [gen_apply, bpr_true_joinWave]

end WaveChoice

attribute [irreducible] WC.gen WC.genVar WC.accel

/-! ## Weight estimates -/

variable {s t r r' : ℝ}

private theorem sob_le' (h : s ≤ t) : (sob (n := n) s) ≤ sob t := fun k => by
  refine Real.rpow_le_rpow_of_exponent_le ?_ h
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _))

theorem waveWt_mono : Monotone (waveWt (n := n) (I := I)) := by
  rintro _ _ h ⟨k, _|_, _⟩
  · exact sob_le' h k
  · exact sob_le' (sub_le_sub_right h _) k

theorem vsob_le_waveWt (s) : vsob (s - 1) ≤ waveWt (n := n) (I := I) s := by
  rintro ⟨k, _|_, _⟩
  · exact sob_le' (sub_le_self s zero_le_one) k
  · exact le_refl _

theorem waveWt_le_vsob (s) : waveWt (n := n) (I := I) s ≤ vsob s := by
  rintro ⟨k, _|_, _⟩
  · exact le_refl _
  · exact sob_le' (sub_le_self s zero_le_one) k

theorem vsob_mul_waveWt (t s) :
    vsob t * waveWt (n := n) (I := I) s = waveWt (t + s) := by
  apply Wt.ext'
  rintro ⟨k, _|_, _⟩
  · exact (Real.rpow_add (brk_pos (freq k)) t s).symm
  · rw [waveWt_true, add_sub_assoc]
    exact (Real.rpow_add (brk_pos (freq k)) t (s-1)).symm

private def waveEmb (b : Bool) : (Λ n × I) ↪ WaveIdx n I :=
  ⟨fun x => (x.1, b, x.2),
    fun _ _ h => Prod.ext (Prod.mk.inj h).1 (Prod.mk.inj (Prod.mk.inj h).2).2⟩

section
variable {u v : FSeq n I} {z : FSeq n (Bool × I)}

private theorem waveBpr (h : Ball (waveWt s) z r) (b : Bool) :
    Ball (vsob (if b then s-1 else s)) (bpr b z) r where
  nonneg := h.nonneg
  bound a := by
    have g := h.bound (a.map (waveEmb b))
    rw [Finset.sum_map] at g
    exact g

open Finset in
private theorem waveBinj (b : Bool) (h : Ball (vsob (if b then s-1 else s)) u r) :
    Ball (waveWt s) (binj b u) r where
  nonneg := h.nonneg
  bound a := by
    let d := a.preimage (waveEmb b) (waveEmb b).injective.injOn
    have sub : d.map (waveEmb b) ⊆ a := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
      exact mem_preimage.mp hy
    rw [← sum_subset sub, sum_map]
    · have e (x) : binj b u (waveEmb b x) = u x :=
        congrFun (bpr_binj_self b u) x
      simp only [e]
      exact h.bound _
    · rintro ⟨k,b',i⟩ hx h0
      have ne : b' ≠ b := by
        rintro rfl
        exact h0 (mem_map.mpr ⟨(k,i), mem_preimage.mpr hx, rfl⟩)
      simp [binj_apply, ne]

theorem Ball.wave_bpr_false (h : Ball (waveWt s) z r) : Ball (vsob s) (bpr false z) r :=
  waveBpr h false

theorem Ball.wave_bpr_true (h : Ball (waveWt s) z r) : Ball (vsob (s-1)) (bpr true z) r :=
  waveBpr h true

theorem Ball.wave_binj_false (h : Ball (vsob s) u r) : Ball (waveWt s) (binj false u) r :=
  waveBinj false h

theorem Ball.wave_binj_true (h : Ball (vsob (s-1)) v r) : Ball (waveWt s) (binj true v) r :=
  waveBinj true h

theorem Ball.joinWave (hu : Ball (vsob s) u r) (hv : Ball (vsob (s-1)) v r') :
    Ball (waveWt s) (joinWave u v) (r+r') :=
  hu.wave_binj_false.add hv.wave_binj_true

theorem fits_wave_iff : Fits (waveWt s) z ↔
    Fits (vsob s) (bpr false z) ∧ Fits (vsob (s-1)) (bpr true z) := by
  constructor
  · rintro ⟨_, h⟩
    exact ⟨⟨_, h.wave_bpr_false⟩, _, h.wave_bpr_true⟩
  · rintro ⟨⟨_, hu⟩, ⟨_, hv⟩⟩
    rw [← joinWave_bpr z]
    exact ⟨_, hu.joinWave hv⟩

theorem fits_joinWave_iff : Fits (waveWt s) (joinWave u v) ↔
    Fits (vsob s) u ∧ Fits (vsob (s-1)) v := by
  rw [fits_wave_iff, bpr_false_joinWave, bpr_true_joinWave]

end

theorem bd_wave_bpr_false (s) :
    Bd (waveWt s) (vsob s) (bpr false : FOp n (Bool × I) I) 1 :=
  ⟨zero_le_one, fun h => by rw [one_mul]; exact h.wave_bpr_false⟩

theorem bd_wave_bpr_true (s) :
    Bd (waveWt s) (vsob (s-1)) (bpr true : FOp n (Bool × I) I) 1 :=
  ⟨zero_le_one, fun h => by rw [one_mul]; exact h.wave_bpr_true⟩

theorem bd_wave_binj_false (s) :
    Bd (vsob s) (waveWt s) (binj false : FOp n I (Bool × I)) 1 :=
  ⟨zero_le_one, fun h => by rw [one_mul]; exact h.wave_binj_false⟩

theorem bd_wave_binj_true (s) :
    Bd (vsob (s-1)) (waveWt s) (binj true : FOp n I (Bool × I)) 1 :=
  ⟨zero_le_one, fun h => by rw [one_mul]; exact h.wave_binj_true⟩

/-! ## Projecting and lowering regularity -/

namespace WC

def noPot (w : WC n I) : WC n I := fun x => (w.a x, w.b x, 0)

theorem noPot_a (w : WC n I) : w.noPot.a = w.a := rfl
theorem noPot_b (w : WC n I) : w.noPot.b = w.b := rfl
theorem noPot_pot (w : WC n I) : w.noPot.pot = 0 := rfl

theorem Hyp.noPot {w : WC n I} {M} (h : w.Hyp M) : w.noPot.Hyp M :=
  ⟨h.one_le, h.symm, h.time, h.pos⟩

variable [Fintype I]
variable {M N : ℝ} {T : Set ℝ} {w w' : ℝ → WC n I}

open ContinuousLinearMap in
def principalCLM : WCVal n I →L[ℝ] WCVal n I := (fst ..).prod 0

open ContinuousLinearMap in
def noPotCLM : WCVal n I →L[ℝ] WCVal n I := (fst ..).prod (((fst ..).comp (snd ..)).prod 0)

theorem principalCLM_norm : ‖principalCLM (n := n) (I := I)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, Prod.norm_def]
  exact max_le (norm_fst_le x) (le_trans (le_of_eq norm_zero) (norm_nonneg _))

theorem noPotCLM_norm : ‖noPotCLM (n := n) (I := I)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, Prod.norm_def, Prod.norm_def (noPotCLM x).2]
  exact max_le (norm_fst_le x) (max_le ((norm_fst_le x.2).trans (norm_snd_le x))
    (le_trans (le_of_eq norm_zero) (norm_nonneg _)))

theorem torBall_principal {v : WC n I} {q} (h : TorBall q v M) : TorBall q v.principal M :=
  (h.clm principalCLM).mono (mul_le_of_le_one_left h.nonneg principalCLM_norm)

theorem PathReg.principal (h : PathReg T s M w) :
    PathReg T s M (fun t => (w t).principal) where
  hyp t ht := (h.hyp t ht).principal
  tor t ht := torBall_principal (h.tor t ht)
  cont x := principalCLM.continuous.comp_continuousOn (h.cont x)

theorem PathC1.principal (h : PathC1 T s M w w') :
    PathC1 T s M (fun t => (w t).principal) (fun t => (w' t).principal) where
  toPathReg := h.toPathReg.principal
  tor' t ht := torBall_principal (h.tor' t ht)
  cont' x := principalCLM.continuous.comp_continuousOn (h.cont' x)
  deriv x t ht :=
    (principalCLM (n := n) (I := I)).hasFDerivAt.comp_hasDerivWithinAt _ (h.deriv x t ht)

theorem PrincipalReg.principal (h : PrincipalReg T s M w) :
    PrincipalReg T s M (fun t => (w t).principal) := h

theorem torBall_noPot {v : WC n I} {q} (h : TorBall q v M) : TorBall q v.noPot M :=
  (h.clm noPotCLM).mono (mul_le_of_le_one_left h.nonneg noPotCLM_norm)

theorem PathReg.noPot (h : PathReg T s M w) :
    PathReg T s M (fun t => (w t).noPot) where
  hyp t ht := (h.hyp t ht).noPot
  tor t ht := torBall_noPot (h.tor t ht)
  cont x := noPotCLM.continuous.comp_continuousOn (h.cont x)

theorem PathC1.noPot (h : PathC1 T s M w w') :
    PathC1 T s M (fun t => (w t).noPot) (fun t => (w' t).noPot) where
  toPathReg := h.toPathReg.noPot
  tor' t ht := torBall_noPot (h.tor' t ht)
  cont' x := noPotCLM.continuous.comp_continuousOn (h.cont' x)
  deriv x t ht :=
    (noPotCLM (n := n) (I := I)).hasFDerivAt.comp_hasDerivWithinAt _ (h.deriv x t ht)

theorem PrincipalReg.noPot (h : PrincipalReg T s M w) :
    PrincipalReg T s M (fun t => (w t).noPot) := h

theorem PathC1.principalReg (h : PathC1 T s M w w') : PrincipalReg T s M w :=
  ⟨_, h.principal⟩

theorem PathReg.weaken (h : PathReg T s M w) (hs : r ≤ s) (hm : M ≤ N) :
    PathReg T r N w where
  hyp t ht := (h.hyp t ht).mono hm
  tor t ht := ((h.tor t ht).wmono (sob_le' hs)).mono hm
  cont := h.cont

theorem PathC1.weaken (h : PathC1 T s M w w') (hs : r ≤ s) (hm : M ≤ N) :
    PathC1 T r N w w' where
  toPathReg := h.toPathReg.weaken hs hm
  tor' t ht := ((h.tor' t ht).wmono (sob_le' hs)).mono hm
  cont' := h.cont'
  deriv := h.deriv

theorem PrincipalReg.weaken (h : PrincipalReg T s M w) (hs : r ≤ s) (hm : M ≤ N) :
    PrincipalReg T r N w :=
  let ⟨_, h'⟩ := h; ⟨_, h'.weaken hs hm⟩

end WC

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Micro
