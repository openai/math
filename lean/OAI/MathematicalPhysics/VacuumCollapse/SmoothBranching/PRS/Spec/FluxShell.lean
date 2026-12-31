module

public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.FluxMotion
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec.State
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.BlocksStageBox
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.CalTemporal
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Cyl.Jets

/-!
# Tensor modes in a panel

The input to the mode solver is a pair of real covariant tensors. This file
lets us read it in EF panels as a function of the radial variable with values
in the complex angular space. We also give the change-of-frame rule, to be
used on the overlap.

This concerns *tensors* (including the Ricci forcing), not maintaining EF
gauge on overlaps.
-/

namespace OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec

set_option autoImplicit false

@[expose] public section
noncomputable section

open SmoothBranching.Extensions
open scoped VacuumCollapse.Extensions.Matrix

open _root_.Set _root_.Filter _root_.Matrix
open scoped Topology _root_.ContDiff Matrix.Norms.Elementwise
open scoped FastInstances FastInstances.Elementwise FastInstances.Normed
sb_fix_matrix

open Bichar Sphere Cyl

/-! ## Combining two real matrices -/

lemma part_mul (a b : ℂ) (i : Fin 2) :
    part i (a*b) = cscale a (fun j => part j b) i := by
  fin_cases i
  · simp [cscale_fst]
  · simp [cscale_snd, add_comm]

variable {m k j : ℕ} {ν : ℂ}

lemma realMat_cscale (a : ℂ) (X : CMat j k) (i) :
    realMat i (a • X) = cscale a (fun l => realMat l X) i := by
  ext
  rw [realMat_apply, Matrix.smul_apply, smul_eq_mul, part_mul]
  simp only [cscale_apply, Matrix.sum_apply, Matrix.smul_apply, realMat_apply]

lemma realMat_ext {X Y : CMat j k} (h : ∀ i, realMat i X = realMat i Y) : X = Y :=
  Matrix.ext fun u v => Complex.ext (congrArg (fun z => z u v) (h 0))
    (congrArg (fun z => z u v) (h 1))

def joinPair : (Fin 2 → Mat j k) →L[ℝ] CMat j k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => of fun a b => ⟨X 0 a b, X 1 a b⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => Matrix.ext fun _ _ => Complex.ext (by simp) (by simp) }

@[simp] lemma realMat_joinPair (X : Fin 2 → Mat j k) (i : Fin 2) :
    realMat i (joinPair X) = X i := by
  fin_cases i <;> rfl

@[simp] lemma joinPair_realMat (X : CMat j k) : joinPair (fun i => realMat i X) = X := rfl

lemma joinPair_cscale (a : ℂ) (X : Fin 2 → Mat j k) :
    joinPair (cscale a X) = a • joinPair X :=
  realMat_ext fun i => by simp only [realMat_joinPair, realMat_cscale]

/-- Complex tensor pulled through a real change of frame. -/
def pullC (A : Mat k j) : CMat k k →L[ℂ] CMat j j :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => (complexMat A)ᵀ * X * complexMat A
      map_add' := fun _ _ => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun _ _ => by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }

lemma realMat_pullC (i : Fin 2) (A : Mat k j) (X : CMat k k) :
    realMat i (pullC A X) = pull (realMat i X) A := by
  change realMat i (complexMat Aᵀ * X * complexMat A) = _
  rw [realMat_mul_right, realMat_mul_left]; rfl

lemma joinPair_pull (A : Mat k j) (X : Fin 2 → Mat k k) :
    joinPair (fun i => pull (X i) A) = pullC A (joinPair X) :=
  realMat_ext fun _ => by rw [realMat_joinPair, realMat_pullC, realMat_joinPair]

lemma pullC_smul (A : Mat k j) (X : CMat k k) (r : ℝ) :
    pullC (r • A) X = r ^ 2 • pullC A X :=
  realMat_ext fun _ => by rw [map_smul, realMat_pullC, realMat_pullC, pull_smul]

lemma pullC_symm (A : Mat k j) {X : CMat k k} (h : X.IsSymm) :
    (pullC A X).IsSymm := by
  change ((complexMat A)ᵀ * X * complexMat A)ᵀ = _
  rw [transpose_mul, transpose_mul, h.eq, transpose_transpose, ← Matrix.mul_assoc]; rfl

lemma continuous_pullC_fixed (X : CMat k k) :
    Continuous (fun A : Mat k j => pullC A X) := by
  have hs : Continuous (fun A : Mat k j => complexMat A) :=
    continuous_matrix fun i j => Complex.continuous_ofReal.comp (continuous_id.matrix_elem i j)
  exact (hs.matrix_transpose.matrix_mul (continuous_const (y := X))).matrix_mul hs

/-! ## Reading the mode -/

variable {P Q : Panel} {T T' : Fin 2 → Met} {y z : ℝ} {v v' : Source m}

/-- Complex panel components. -/
def components (P : Panel) (T : Fin 2 → Met) (t : ℝ × ℝ) (g : SO) : CMat 4 4 :=
  joinPair <| fun i => P.read (T i) t g

lemma components_eq (P : Panel) (T : Fin 2 → Met) (t : ℝ × ℝ) (g : SO) :
    components P T t g = pullC (P.frame t g) (joinPair fun i => T i (P.atFrame t g)) :=
  joinPair_pull _ _

@[simp] lemma realMat_components (P : Panel) (T : Fin 2 → Met) (t : ℝ × ℝ) (g : SO) (i) :
    realMat i (components P T t g) = P.read (T i) t g :=
  realMat_joinPair _ i

/-- Collocation at panel time zero. -/
def rep (P : Panel) (m : ℕ) (T : Fin 2 → Met) (y : ℝ) : Source m :=
  Source.pick m (components P T (0,y))

/-- The formula used when saying a radial source represents an actual tensor mode. -/
def Records (P : Panel) (ν : ℂ) (T : Fin 2 → Met) (y : ℝ) (v : Source m) : Prop :=
  ∀ s g, components P T (s,y) g = Complex.exp (-ν * s) • Source.eval g v

lemma records_iff : Records P ν T y v ↔
    ∀ s g i, P.read (T i) (s,y) g =
      realMat i (Complex.exp (-ν * s) • Source.eval g v) := by
  simp_rw [← realMat_components]
  exact ⟨fun h s g i => congrArg (realMat i) (h s g), fun h s g => realMat_ext (h s g)⟩

lemma rep_eq_of_read (h : ∀ g i, P.read (T i) (0,y) g = realMat i (Source.eval g v)) :
    rep P m T y = v := by
  simp_rw [← realMat_components] at h
  exact (congrArg (Source.pick m) (funext fun g => realMat_ext (h g))).trans v.pick_eval

lemma Records.rep_eq (h : Records P ν T y v) : rep P m T y = v :=
  rep_eq_of_read (fun g i => by simpa using records_iff.mp h 0 g i)

lemma rep_zero (h : ∀ g i, T i (P.atFrame (0,y) g) = 0) :
    rep P m T y = 0 :=
  rep_eq_of_read (fun g i => by simp [Panel.read, h, pull])

lemma Records.zero (h : ∀ s g i, T i (P.atFrame (s,y) g) = 0) :
    Records P ν T y (0 : Source m) :=
  records_iff.mpr fun s g i => by simp [Panel.read, h, pull]

lemma Records.sub (h : Records P ν T y v) (h' : Records P ν T' y v') :
    Records P ν (T-T') y (v-v') := by
  apply records_iff.mpr
  intro s g i
  rw [map_sub, smul_sub, map_sub, ← records_iff.mp h, ← records_iff.mp h']
  unfold Panel.read pull
  rw [Pi.sub_apply, Pi.sub_apply, Matrix.mul_sub, Matrix.sub_mul]

lemma Records.congr (h : Records P ν T y v)
    (he : ∀ s g i, T i (P.atFrame (s,y) g) = T' i (P.atFrame (s,y) g)) :
    Records P ν T' y v :=
  records_iff.mpr fun s g i => by rw [Panel.read, ← he]; exact records_iff.mp h s g i

lemma eval_rep (hreg : ∀ g, P.RegularAt 1 (0,y) g)
    (hs : ∀ g, (components P T (0,y) g).IsSymm)
    (hp : APoly m (components P T (0,y))) (g : SO) :
    Source.eval g (rep P m T y) = components P T (0,y) g := by
  refine Source.eval_pick hp hs ?_ g
  intro f f' he
  change pullC (angBlock (SO.rel f f')) _ = _
  apply realMat_ext
  intro i
  rw [realMat_pullC, realMat_components, realMat_components]
  exact Panel.read_rel he ((hreg f).smooth.differentiableAt one_ne_zero) _

lemma cd_rep {n : ℕ∞ω} (hreg : ∀ g, P.RegularAt (n+1) (0,y) g)
    (h : ∀ g i, ContDiffAt ℝ n (T i) (P.atFrame (0,y) g)) :
    ContDiffAt ℝ n (rep P m T) y := by
  refine Source.contDiffAt_pick (f := fun z => components P T (0,z)) (fun g => ?_)
  have hc (i) : ContDiffAt ℝ n (fun z => P.read (T i) (0,z) g) y := by
    have hu : ContDiffAt ℝ n (fun z => ((0:ℝ),z)) y :=
      contDiffAt_const.prodMk contDiffAt_id
    have hf := Panel.contDiffAt_frame (u := fun z => (0,z)) (v := fun _ => g)
      (hreg g).smooth hu contDiffAt_const
    have hx : ContDiffAt ℝ n (fun z => P.atFrame (0,z) g) y :=
      ((hreg g).smooth.of_le (self_le_add_right _ _)).comp y
        (f := fun z => ((0,z), SO.ang g)) (hu.prodMk contDiffAt_const)
    exact (hf.matrix_transpose.matrix_mul
      ((h g i).comp y (f := fun z => P.atFrame (0,z) g) hx)).matrix_mul hf
  exact joinPair.contDiff.comp_contDiffAt y
    (f := fun z i => P.read (T i) (0,z) g) (contDiffAt_pi.mpr hc)

private lemma components_split {A B : Mat 4 4} {t : ℝ × ℝ} {g : SO}
    (e : P.frame t g = B * A) :
    components P T t g = pullC A (joinPair fun i => pull (T i (P.atFrame t g)) B) :=
  realMat_ext fun i => by
    rw [realMat_components, realMat_pullC, realMat_joinPair, Panel.read, e, pull_mul]

lemma WaveSource.poly_components {G : Met} (h : WaveSource k m ν G T)
    {t : ℝ × ℝ} (hne : P.atFrame t 1 ≠ 0)
    (hs : ∀ g, P.atFrame t g = SO.spin g *ᵥ P.atFrame t 1)
    (hf : ∀ g, P.frame t g = SO.spin g * P.frame t 1) :
    APoly m (components P T t) := by
  have hp : APoly m (fun g i => pull (T i (SO.spin g *ᵥ P.atFrame t 1)) (SO.spin g)) :=
    IsPoly.pi fun i => h.poly i _ hne
  have he : components P T t = (fun g => pullC (P.frame t 1)
      (joinPair fun i => pull (T i (SO.spin g *ᵥ P.atFrame t 1)) (SO.spin g))) :=
    funext fun g => by rw [components_split (hf g), hs g]
  rw [he]
  exact (hp.map joinPair.toLinearMap).map (((pullC _).restrictScalars ℝ).toLinearMap)

lemma symm_joinPair {X : Fin 2 → Mat j j} (h : ∀ i, (X i).IsSymm) :
    (joinPair X).IsSymm :=
  Matrix.IsSymm.ext fun _ _ => Complex.ext ((h 0).apply _ _) ((h 1).apply _ _)

lemma WaveSource.records {G : Met} (h : WaveSource k m ν G T)
    (hne : ∀ g, P.atFrame (0,y) g ≠ 0) (hreg : ∀ g, P.RegularAt 1 (0,y) g)
    (hs : ∀ g, P.atFrame (0,y) g = SO.spin g *ᵥ P.atFrame (0,y) 1)
    (hf : ∀ g, P.frame (0,y) g = SO.spin g * P.frame (0,y) 1)
    (hd : ∀ s g, P.atFrame (s,y) g = Real.exp (-s) • P.atFrame (0,y) g)
    (hd' : ∀ s g, P.frame (s,y) g = Real.exp (-s) • P.frame (0,y) g) :
    Records P ν T y (rep P m T y) := by
  have hp := h.poly_components (hne 1) hs hf
  have hsy (g) : (components P T (0,y) g).IsSymm := by
    rw [components_eq]
    exact pullC_symm _ (symm_joinPair (fun i => h.symm i _ (hne g)))
  intro s g
  rw [eval_rep hreg hsy hp, components_eq, components_eq, hd, hd',
    funext (h.wave _ (hne g) (-s)), joinPair_cscale, pullC_smul, map_smul,
    ← Complex.coe_smul ((Real.exp (-s)) ^ 2), smul_smul, Complex.ofReal_pow,
    Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_nat_mul, ← Complex.exp_add]
  rw [show ((2:ℕ):ℂ) * -s + (ν - 2) * -s = -ν * s by push_cast; ring]

/-! ## Changing frame on an overlap -/

def reframe (A : Mat 4 4) : Source m →L[ℂ] Source m :=
  (Source.pick m).comp (ContinuousLinearMap.pi fun g => (pullC A).comp (Source.eval g))

lemma continuous_reframe (m : ℕ) : Continuous (reframe (m := m)) :=
  continuous_clm_apply.mpr fun v =>
    (Source.pick m).continuous.comp (continuous_pi fun g =>
      continuous_pullC_fixed (Source.eval g v))

lemma Records.reframe (h : Records P ν T y v)
    (d : ℝ) (A : Mat 4 4)
    (ep : ∀ s g, Q.atFrame (s,z) g = P.atFrame (s+d,y) g)
    (ef : ∀ s g, Q.frame (s,z) g = P.frame (s+d,y) g * A)
    (hreg : ∀ g, Q.RegularAt 1 (0,z) g) :
    Records Q ν T z (Spec.reframe A (Complex.exp (-ν * d) • v)) := by
  let w := Complex.exp (-ν * d) • v
  have e (s : ℝ) (g : SO) : components Q T (s,z) g =
      Complex.exp (-ν * s) • pullC A (Source.eval g w) := by
    rw [components_split (ef s g), ep]
    change pullC A (components P T (s+d,y) g) = _
    rw [h]
    unfold w
    rw [Complex.ofReal_add, _root_.mul_add, Complex.exp_add, mul_smul, map_smul,
      map_smul, map_smul, map_smul]
  have e0 : components Q T (0,z) = (fun g => pullC A (Source.eval g w)) :=
    funext fun g => by simpa using e 0 g
  have hs (g) : (components Q T (0,z) g).IsSymm := by rw [e0]; exact pullC_symm _ (w.symm _)
  have hp : APoly m (components Q T (0,z)) := by
    rw [e0]; exact w.poly.map (((pullC _).restrictScalars ℝ).toLinearMap)
  have hr : Spec.reframe A w = rep Q m T z := (congrArg (Source.pick m) e0).symm
  intro s g
  rw [hr, e s, eval_rep hreg hs hp, e0]

/-! ## Application in a paired placement -/

open Render

/-- Background field for the paired problem. -/
def background (S : Box) : Motion := fun x => (met S.g x, S.B x)

variable {S : Box} {x : V 4} {i : Bool}

lemma background_exact (H : S.Valid) (hx : S.Regular k x) :
    (background S).ExactAt k x where
  metric := contDiffAt_met (H.g_cd_regular hx)
  symm := ((H.base false).good _ hx.ne).isSymm
  root _ hp := Gas.contDiffAt_promote hx.ne hp (H.root_cd_regular hx _)
  at_zero := by change S.B x 0 = 0; simp [Box.B, Gas.promote]
  homo := Gas.promote_homo 1 S.root x
  sliced := (H.base false).good _ hx.ne
  E := sub_eq_zero.mpr (H.ricci hx.two)
  L _ hp := H.liouville hx.two hp

lemma WaveSource.rep_cd {G : Met} (h : WaveSource k m ν G T) (H : S.Dry) (hy : y < S.top i) :
    ContDiffAt ℝ k (rep (S.panel i) m T) y :=
  cd_rep (fun g => (H.regular hy g).of_le (by rw [← Nat.cast_succ, ← WithTop.coe_natCast, WithTop.coe_le_coe]; exact le_top))
    (fun _ j => h.cd j _ (S.atFrame_ne _ _ _))

lemma WaveSource.rep_records {G : Met} (h : WaveSource k m ν G T)
    (H : S.Dry) (hy : y < S.top i) :
    Records (S.panel i) ν T y (rep (S.panel i) m T y) := by
  apply h.records (S.atFrame_ne _ _) (H.regular_one hy)
  · intro g
    simpa using S.radial i g (0,y) 1
  · intro g
    simpa using H.frame_spin hy g 1
  · intro s g
    simpa using H.similar i (0,y) s g
  · intro s g
    simpa using H.frame_shift (t := (0,y)) hy s g

end
end

end OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.PRS.Spec
