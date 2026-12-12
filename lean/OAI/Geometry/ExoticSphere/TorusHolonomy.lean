import Mathlib.Topology.Homotopy.Lifting
import OAI.AlgebraicTopology.GroupoidVanKampen.CollaredStar
import OAI.Geometry.ExoticSphere.Lattice.AttachingRegions

/-!
A pair of integers determines a based torus loop. Its holonomy transforms by the integral matrix on
slopes, and changing the base point conjugates it.
-/

/-! Paths at actual points. -/

namespace OAI.Geometry.ExoticSphere.TorusHolonomy

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.Transport
  OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient
open scoped PathOrder ContDiff
noncomputable section
variable {A X : Type} [TopologicalSpace X] {G H : Type*} [Group G] [Group H]

section NPath
variable [TopologicalSpace A]

-- Movement given by explicit square from curve paths.
lemma eval_square (T : Transport X G) (L : ParamSquare X) {g f l r : Curve X}
 (H : ∀ u, L (0, u) = l u) (E : ∀ u, L (1, u) = r u) (A : ∀ t, L (t, 0) = g t) (F : ∀ t,
     L (t, 1) = f t) : T.read l*T.read f = T.read g*T.read r := by
  rw [← (ContinuousMap.ext H : row L 0 = l), ←(ContinuousMap.ext E : row L 1 = r), ←(ContinuousMap.ext A : col L 0 = g), ←(ContinuousMap.ext F : col L 1 = f)]; exact T.square L

lemma walk_eq {x y x' y' : X} (T : Transport X G) {p : Path x y} {q : Path x' y'}
    (h : ∀ t, p t = q t) :
    T.walk p = T.walk q :=
  congrArg T.read (ContinuousMap.ext h)

lemma homotopy_conj (T : Transport X G) (f : X × I → X) (h : Continuous f) (g : ∀ x : X, Path x x)
    (r : ∀ x t, g x t = f (x, t)) {x y : X} (p : PathClass x y) : T.walk (g x) =
      MulAut.conj (T.eval p) (T.walk (g y)) := by
  rw [MulAut.conj_apply, eq_mul_inv_iff_mul_eq]
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  let H : ParamSquare X :=
    ⟨fun ⟨t, u⟩ => f (p t, u), h.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  refine T.eval_mk p ▸ eval_square T H (g := p.toContinuousMap) (f := p.toContinuousMap)
    (l := (g x).toContinuousMap) (r := (g y).toContinuousMap) (fun u => ?_) (fun u => ?_)
    (fun t => ?_) (fun t => ?_)
  · change f (p 0, _) = g x u; rw [p.source, r]
  · change f (p 1, _) = g y u; rw [p.target, r]
  · exact ((r ..).symm.trans (g (p t)).source)
  exact ((r ..).symm.trans (g (p t)).target)

-- Additive on paths in topological group.
variable [Group A] [IsTopologicalGroup A]

def basedMul (x : A) : C(A × A, A) := ⟨fun w => w.1*x⁻¹*w.2, by fun_prop⟩

lemma walk_mul (T : Transport A G) {x : A} {p q r : Path x x} (h : ∀ t, r t = p t*x⁻¹*q t) :
    T.walk r = T.walk p*T.walk q := by
  let k := (p.prod q).map (basedMul x).continuous
  have e {x y : A} (p : Path x y) : p 0 = x := Path.source p

  rw [walk_eq (q := k) T h]
  let P := Path.Homotopic.Quotient.mk p; let Q := Path.Homotopic.Quotient.mk q
  change T.eval ((pairClass P Q).map (basedMul x)) = _
  rw [left_then_right, pathClass_map_trans, T.eval_trans]
  congr 1
  · exact walk_eq (p := (p.map (leftSlice (A := A) x).continuous).map (basedMul x).continuous) T
      (fun t => (inv_mul_cancel_right ..))
  exact walk_eq (p := (q.map (rightSlice (B := A) x).continuous).map (basedMul x).continuous) T
    (fun t => (show x*x⁻¹*q t = q t from by group))

end NPath

abbrev Slope := ℤ × ℤ

abbrev firstAxis : Slope := (1, 0)

abbrev secondAxis : Slope := (0, 1)

def cocharacter (w : Slope) (z : Circle) : OAI.Geometry.Manifold.TorusModel.Torus := (z^w.1, z^w.2)

abbrev torusLoop (x : Manifold.TorusModel.Torus) (w : Slope) : Path x x where
  toFun t := x*cocharacter w (Manifold.TorusModel.Tube.positiveCircleLoop t)
  continuous_toFun := by unfold cocharacter; exact continuous_const.mul ((Manifold.TorusModel.Tube.positiveCircleLoop.continuous.zpow _).prodMk (Manifold.TorusModel.Tube.positiveCircleLoop.continuous.zpow _))
  source' := by simp [cocharacter]
  target' := by simp [cocharacter]

def transform (u : TorusMatrix) (w : Slope) : Slope := (u.a*w.1+u.b*w.2, u.c*w.1+u.d*w.2)

def inducedMap (u : TorusMatrix) : C(Manifold.TorusModel.Torus, Manifold.TorusModel.Torus) :=
  ⟨u.act, u.diffeomorph.continuous⟩

lemma act_mul (u : TorusMatrix) (x y : Manifold.TorusModel.Torus) :
    u.act (x*y) = u.act x*u.act y := by
  ext1 <;> simp [TorusMatrix.act, mul_zpow] <;> ac_rfl

lemma act_cocharacter (u : TorusMatrix) (w : Slope) (z : Circle) :
    u.act (cocharacter w z) = cocharacter (transform u w) z := by
  ext1 <;> simp [TorusMatrix.act, transform, cocharacter, ← zpow_mul, zpow_add, mul_comm]

abbrev loopClass (x : Manifold.TorusModel.Torus) (w : Slope) :=
  Path.Homotopic.Quotient.mk (torusLoop x w)

def holonomy (T : Transport Manifold.TorusModel.Torus G) (x : Manifold.TorusModel.Torus)
    (w : Slope) :=
  T.eval (loopClass x w)

lemma holonomy_congr {T U : Transport Manifold.TorusModel.Torus G} (h : T = U)
    (x : Manifold.TorusModel.Torus) (w : Slope) :
    holonomy T x w = holonomy U x w := by
  rw [h]

variable (T : Transport Manifold.TorusModel.Torus G) (x y : Manifold.TorusModel.Torus)

lemma holonomy_zero : holonomy T x 0 = 1 := by
  have e : torusLoop x 0=Path.refl x := by apply DFunLike.ext; intro t; change x * cocharacter 0 (Manifold.TorusModel.Tube.positiveCircleLoop t) = _; simp [cocharacter]
  rw [holonomy, loopClass, e]; exact T.eval_refl _

lemma holonomy_add (u v : Slope) : holonomy T x (u+v) = holonomy T x u*holonomy T x v := by
  apply walk_mul
  intro t; change x*cocharacter (u+v) _ = x*cocharacter u _ * x⁻¹ * (x*cocharacter v _)
  have e : cocharacter (u+v) (Manifold.TorusModel.Tube.positiveCircleLoop t) = cocharacter u (Manifold.TorusModel.Tube.positiveCircleLoop t)*cocharacter v (Manifold.TorusModel.Tube.positiveCircleLoop t) := by ext1 <;> simp [cocharacter,zpow_add]
  rw [e]; group

lemma holonomy_commute (u v : Slope) : Commute (holonomy T x u) (holonomy T x v) := by
  change _*_ = _*_; rw [←holonomy_add, ←holonomy_add, add_comm]

lemma holonomy_neg (u : Slope) : holonomy T x (-u) = (holonomy T x u)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ←holonomy_add, neg_add_cancel, holonomy_zero]

lemma holonomy_sub (u v : Slope) : holonomy T x (u-v) = holonomy T x u*(holonomy T x v)⁻¹ := by
  rw [sub_eq_add_neg, holonomy_add, holonomy_neg]

lemma holonomy_nsmul (n : ℕ) (u : Slope) : holonomy T x (n • u) = holonomy T x u ^ n := by
  induction n with | zero => rw [pow_zero, zero_smul,holonomy_zero] | succ n ih => rw [add_smul, one_smul,holonomy_add,ih,pow_succ]

lemma holonomy_zsmul (n : ℤ) (u : Slope) : holonomy T x (n • u) = holonomy T x u ^ n := by
  cases n with
  | ofNat n => exact Eq.trans (by simpa using (holonomy_nsmul T x n u)) rfl
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n+1) : ℤ) from rfl, neg_smul, holonomy_neg, natCast_zsmul,
        holonomy_nsmul, zpow_neg, zpow_natCast]

lemma holonomy_rebase (p : PathClass x y) (w : Slope) :
    holonomy T x w = MulAut.conj (T.eval p) (holonomy T y w) :=
  homotopy_conj T (fun p => p.1*cocharacter w (Manifold.TorusModel.Tube.positiveCircleLoop p.2)) (continuous_fst.mul (by unfold cocharacter; fun_prop)) (fun z => torusLoop z w) (fun _ _ => rfl) p

lemma holonomy_transform (u : TorusMatrix) (w : Slope) :
    holonomy (T.pull (inducedMap u)) x w = holonomy T (u.act x) (transform u w) := walk_eq
    (p := (torusLoop x w).map (inducedMap u).continuous) (q := torusLoop _ _) T
      (fun t => (act_mul u x (cocharacter w (Manifold.TorusModel.Tube.positiveCircleLoop t))).trans
        (congrArg (u.act x * ·) (act_cocharacter ..)))

lemma holonomy_gauge {T U : Transport Manifold.TorusModel.Torus G} {v : Manifold.TorusModel.Torus→G}
    (h : Gauge v T U) {x : Manifold.TorusModel.Torus} (w : Slope) :
    holonomy T x w = MulAut.conj (v x) (holonomy U x w) := h.eval (loopClass ..)

lemma holonomy_scalar (f : G →* H) (w : Slope) : holonomy (T.mapGroup f) x w = f (holonomy T x w) :=
  T.mapGroup_eval f (loopClass ..)

end

end OAI.Geometry.ExoticSphere.TorusHolonomy

/-! ## Leg slopes as loops in images -/

namespace OAI.Geometry.ExoticSphere.TorusHolonomy

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.Transport
  OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient
open scoped PathOrder ContDiff
noncomputable section
variable {G H A : Type*} [Group G] [Group H] [Group A]
 {B D : OpenManifold 2} {M X Y ι δ : Type} [TopologicalSpace M] [TopologicalSpace X]
   [TopologicalSpace Y]
 [TopologicalSpace ι] [DiscreteTopology ι] [TopologicalSpace δ] [DiscreteTopology δ]

theorem isConj_iff {a b : A} : IsConj a b ↔ ∃ u : A, b = MulAut.conj u a := by
  rw [_root_.isConj_iff]; simp_rw [MulAut.conj_apply, eq_comm (a := b)]

lemma isConj_conj (a b : A) : IsConj a (MulAut.conj b a) := isConj_iff.2 ⟨_, rfl⟩

lemma isConj_map (f : A →* G) {a b : A} (h : IsConj a b) : IsConj (f a) (f b) := by obtain ⟨x,rfl⟩ := isConj_iff.1 h; simp

-- Keep `Parametrization` implicit where convenient.
abbrev boundaryInclusion (L : CollaredManifold X B) (φ : Parametrization B ι) (i : ι) :
    C(Manifold.TorusModel.Torus, X) :=
  L.collar.boundaryMap.comp ⟨φ.chart i, (φ.chart_closedEmbedding i).continuous⟩

def peripheral (T : Transport X G) (L : CollaredManifold X B) (φ : Parametrization B ι) (i : ι) :=
  holonomy (T.pull (boundaryInclusion L φ i))

lemma peripheral_eq_eval (T : Transport X G) (L : CollaredManifold X B) (φ : Parametrization B ι)
    (i : ι) (x v) :
    peripheral T L φ i x v = T.eval ((loopClass x v).map (boundaryInclusion L φ i)) :=
  T.pull_eval _ (loopClass x v)

variable {L : CollaredManifold X B} {R : CollaredManifold Y D} {Q : Parametrization B ι}
  {P : Parametrization D δ}
variable {T U : Transport X G}

def Represents (T : Transport X G) (L : CollaredManifold X B) (φ : Parametrization B ι) (i : ι)
    (v : Slope) (a : G) :=
  IsConj a (peripheral T L φ i 1 v)

variable {x : X} {y : Manifold.TorusModel.Torus} {v w : Slope} {a : G} {i : ι}

lemma peripheral_isConj (x y : Manifold.TorusModel.Torus) :
    IsConj (peripheral T L Q i x v) (peripheral T L Q i y v) := by
  unfold peripheral; rw [holonomy_rebase _ y x (chosenPathClass y x)]; exact isConj_conj ..

lemma Represents.at_point (h : Represents T L Q i v a) (x : Manifold.TorusModel.Torus) :
    IsConj a (peripheral T L Q i x v) :=
  h.trans (peripheral_isConj ..)

lemma Represents.of_point (h : IsConj a (peripheral T L Q i y v)) : Represents T L Q i v a :=
  h.trans (peripheral_isConj ..)

lemma Represents.of_gauge (u : GaugeEquivalent U T) (h : Represents T L Q i v a) :
    Represents U L Q i v a := by
  apply IsConj.trans h; rw [peripheral_eq_eval, peripheral_eq_eval, (u.choose_spec.eval _)]; exact isConj_conj ..

lemma peripheral_pullback (s : MarkedEquiv L Q R P) (x : Manifold.TorusModel.Torus) (v : Slope)
    (T : Transport Y G) :
    peripheral (T.pull (homeoMap s.homeomorph)) L Q i x v = peripheral T R P
      (s.componentMap.index i) ((s.componentMap.matrix i).act x)
      (transform (s.componentMap.matrix i) v) := by
  unfold peripheral; rw [← holonomy_transform, pull_comp, pull_comp]
  congr 1; apply congrArg (T.pull); apply ContinuousMap.ext; intro x
  exact (s.preservesCollar.map_collar (Q.chart i x) 0).trans (congrArg R.collar.boundary
      (s.realizes.map_chart ..))

lemma Represents.transport (s : MarkedEquiv L Q R P) (h : Represents T L Q i v a) :
    Represents (T.pull (homeoMap s.homeomorph.symm)) R P (s.componentMap.index i)
      (transform (s.componentMap.matrix i) v) a := by
  let W := T.pull (homeoMap s.homeomorph.symm)
  have k : T = W.pull (homeoMap s.homeomorph) :=
    T.pull_id.symm.trans (T.pull_congr (.id _) ((homeoMap s.homeomorph.symm).comp
          (homeoMap s.homeomorph)) (fun x => (s.homeomorph.symm_apply_apply x).symm))
  unfold Represents at h; rw [k, peripheral_pullback (s := s)] at h; exact Represents.of_point h

-- Fibre direction along raw product.
open _root_.OAI.Geometry.ExoticSphere.Lattice Lattice.CircleProduct

abbrev circleLoop (w : ℤ) (x : Circle) : Path x x := (torusLoop (x, 1) (w, 0)).map continuous_fst

abbrev fiber_loop_eval (T : Transport (Circle × X) G) (w : ℤ) (x : Circle × X) :=
  (T.pull (leftSlice x.2)).walk (circleLoop w x.1)

lemma fiber_loop_conj (T : Transport (Circle × X) G) (w : ℤ) {x y : Circle × X}
    (p : PathClass x y) :
    fiber_loop_eval T w x = MulAut.conj (T.eval p) (fiber_loop_eval T w y) := homotopy_conj T
 (fun q => (q.1.1*Manifold.TorusModel.Tube.positiveCircleLoop q.2^w, q.1.2)) (by fun_prop)
   (fun z => (circleLoop w z.1).map (leftSlice z.2).continuous) (fun _ _ => rfl) p

lemma fiber_peripheral (n : ℕ) (P : DiskFamily RiemannSphere.smoothStructure (Fin n)) (i : Fin n)
    (T : Transport (Space P) G) (w : ℤ) (x : Manifold.TorusModel.Torus) :
    peripheral T (body P) (parametrization n) i x (w, 0) = fiber_loop_eval T w
      (boundaryInclusion (body P) (parametrization n) i x) := by
  apply walk_eq (p := (torusLoop x (w, 0)).map (boundaryInclusion (body P)
        (parametrization n) i).continuous)
    (q := (circleLoop w x.1).map (leftSlice ((boundaryInclusion (body P) (parametrization n) i x).2)).continuous)
  intro t
  have e :
      (torusLoop x (w, 0)) t = (x.1*((Manifold.TorusModel.Tube.positiveCircleLoop t)^w), x.2) :=
    Prod.ext rfl (by
    change x.2*(Manifold.TorusModel.Tube.positiveCircleLoop t)^ (0 : ℤ) = x.2; simp)
  change boundaryInclusion (body P) (parametrization n) i ((torusLoop x (w, 0)) t) = _
  rw [e]; rfl

end

end OAI.Geometry.ExoticSphere.TorusHolonomy

/-!
## The circle winding in the positive convention

In particular evaluate `circleLoop` with integer power w , and read two halves from -1 for
real-line puncture diagrams.
-/

namespace OAI.Geometry.ExoticSphere.TorusHolonomy

open Set Function Metric Filter unitInterval _root_.Topology TopologicalSpace _root_.Manifold
  Manifold.Gluing Manifold.Surface Manifold.TorusGluing
open OAI.AlgebraicTopology.GroupoidVanKampen OAI.AlgebraicTopology.GroupoidVanKampen.Transport
  OAI.AlgebraicTopology.GroupoidVanKampen.ProductPaths Path.Homotopic.Quotient
open scoped PathOrder ContDiff
noncomputable section
variable {G : Type*} [Group G]
open Real

lemma circleLoop_apply (j : ℤ) (x : Circle) (t : I) :
    circleLoop j x t = x*Manifold.TorusModel.Tube.positiveCircleLoop t^j := rfl

lemma circleLoop_exp (j : ℤ) (x : Circle) (t : I) :
    circleLoop j x t = x*Circle.exp (j*(2*π*t.val)) := by
  rw [circleLoop_apply, Circle.exp_intCast_mul]; rfl

lemma circleLoop_one (x : Circle) (t : I) :
    circleLoop 1 x t = x*Manifold.TorusModel.Tube.positiveCircleLoop t := by
  rw [circleLoop_apply, zpow_one]

variable (T : Transport Circle G) (x : Circle)

abbrev circleHolonomy (w : ℤ) := T.walk (circleLoop w x)
-- Generation, sufficient to test the image of positive at x.
lemma circleHolonomy_eq_holonomy (j : ℤ) :
    circleHolonomy T x j = holonomy (T.pull ContinuousMap.fst) (x, (1 : Circle)) (j, 0) := rfl

lemma circleHolonomy_zpow (j : ℤ) : circleHolonomy T x j = circleHolonomy T x 1^ j := by
  rw [circleHolonomy_eq_holonomy, circleHolonomy_eq_holonomy _ _ 1, show (j, 0) = j • ((1, 0) : Slope) by ext <;> simp, holonomy_zsmul]

lemma exists_winding (p : PathClass x x) : ∃ j : ℤ, T.eval p = circleHolonomy T x j := by
  induction p using Path.Homotopic.Quotient.ind with | mk p =>
  obtain ⟨y, H⟩ := Circle.exp_surjective x
  let A := Circle.isCoveringMap_exp
  obtain ⟨P, e, k⟩ := A.exists_path_lifts p.toContinuousMap y (p.source.trans H.symm)
  obtain ⟨j, r⟩ :=
    Circle.exp_eq_exp.mp ((show Circle.exp (P 1) = x from Eq.trans (congrFun e 1) p.target).trans
        H.symm)
  let L : Path y (y+j*(2*π)) := ⟨P, k, r⟩
  let K : Path y (y+j*(2*π)) := ⟨⟨fun t => y+j*(2*π*t.val), by fun_prop⟩, by simp, by simp⟩
  refine ⟨j, ?_⟩
  have h : T.walk (L.map Circle.exp.continuous) = T.walk (K.map Circle.exp.continuous) :=
    T.lift_eq ((SimplyConnectedSpace.paths_homotopic L K).map Circle.exp)
  calc
    _ = T.walk (L.map Circle.exp.continuous) := walk_eq (p := p) _ (fun t => (congrFun e t).symm)
    _ = T.walk (K.map Circle.exp.continuous) := h
    _ = _ := walk_eq (p := K.map Circle.exp.continuous) (q := circleLoop j x) _ (fun t => by
      rw [circleLoop_exp]; change Circle.exp (_+_) = _; rw [Circle.exp_add, H])

lemma generated_by_circleHolonomy (K : Subgroup G) (h : circleHolonomy T x 1 ∈ K) :
    T.HolonomyLE x K := by
  apply HolonomyLE.iff_pathClass.mpr; intro p; obtain ⟨j, e⟩ := exists_winding T x p; rw [e, circleHolonomy_zpow]; exact K.zpow_mem h j

def negOne : Circle := Circle.exp π

@[simp] lemma coe_negOne : (negOne:ℂ)=-1 := by rw [negOne,Circle.coe_exp]; exact Complex.exp_pi_mul_I

-- Arc half paths starting at -1.
def positiveLoop := circleLoop 1 negOne

lemma positiveLoop_exp (t : I) : positiveLoop t = Circle.exp (π+2*π*t.val) := by
  rw [Circle.exp_add]; exact circleLoop_one _ _

lemma positiveLoop_half : positiveLoop halfI = 1 := by
  rw [positiveLoop_exp, halfI]; convert! Circle.exp_two_pi using 1; congr 1; ring

def lowerArc : Path negOne 1 :=
  (positiveLoop.subpath 0 halfI).cast positiveLoop.source.symm positiveLoop_half.symm

def upperArc : Path (1 : Circle) negOne :=
  (positiveLoop.subpath halfI 1).cast positiveLoop_half.symm positiveLoop.target.symm

lemma walk_positiveLoop : T.walk positiveLoop = T.walk lowerArc * T.walk upperArc :=
  T.split positiveLoop.toContinuousMap halfI

lemma lowerArc_apply (t : I) : lowerArc t = Circle.exp (π+t.val*π) := by
  change positiveLoop (Icc.convexComb 0 halfI t) = _; rw [positiveLoop_exp]; congr 1; simp only [Icc.coe_convexComb, show ((0 : I) : ℝ) = 0 from rfl]; dsimp only [halfI]; ring

lemma upperArc_apply (t : I) : upperArc t = Circle.exp (t.val*π) := by
  change positiveLoop (Icc.convexComb halfI 1 t) = _; rw [positiveLoop_exp]; convert! Circle.exp_add_two_pi (t.val*π) using 1; congr 1; simp only [Icc.coe_convexComb, show ((1 : I) : ℝ) = 1 from rfl]; dsimp only [halfI]; ring

lemma lowerArc_im_nonpos (t : I) : (lowerArc t : ℂ).im ≤ 0 := by
  rw [lowerArc_apply, Circle.coe_exp]; simp only [Complex.add_im, Complex.exp_mul_I, Complex.mul_im,
    Complex.I_im, Complex.I_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sin_ofReal_re]
  have h : 0 ≤ sin (t.val*π) := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_nonneg)
     (mul_le_of_le_one_left Real.pi_nonneg t.2.2)
  simpa [Real.sin_add] using h

lemma upperArc_im_nonneg (t : I) : 0 ≤ (upperArc t : ℂ).im := by
  rw [upperArc_apply, Circle.coe_exp]; have h : 0 ≤ sin (t.val*π) := sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.2.1 Real.pi_nonneg)
     (mul_le_of_le_one_left Real.pi_nonneg t.2.2)
  simp only [Complex.add_im, Complex.exp_mul_I, Complex.mul_im,
    Complex.I_im, Complex.I_re, Complex.cos_ofReal_im, Complex.sin_ofReal_im, Complex.sin_ofReal_re]; simpa using h

end

end OAI.Geometry.ExoticSphere.TorusHolonomy
