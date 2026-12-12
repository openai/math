module

import Mathlib.Analysis.Convex.Contractible
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignTwistLatticeCorrection
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.SignMonodromy
public import OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection.VerticalLoops

/-!
# Local monodromy of the sign twist
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.FlagGeneration.CurveDetection

open OAI.NumberTheory.Transcendence PeriodBounds MarkedSystems
open Matrix

open Filter _root_.Topology

private lemma ordinary_null
    {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
    {ι : Type} [Finite ι] {P : Plain E ι}
    (t : P.Strip) (s : P.H.Pt) (c : ℂ) (h : t.Good s c) :
    ∀ᶠ y in 𝓝[≠] c, ∀ x (p : Path x x),
      (∀ i, t.base.pt (p i) = s) → (∀ i, p i t.z = tateExpression c y i) →
      p.Homotopic (.refl _) := by
  have o : IsOpen {z | t.Good s z} :=
    t.isOpen_good.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨r,hr,d⟩ := Metric.isOpen_iff.mp o c h
  let U := Metric.ball c r
  have : ContractibleSpace U :=
    (convex_ball c r).contractibleSpace ⟨_,Metric.mem_ball_self hr⟩
  let f : C(U,t.total.H.Pt) :=
    ⟨fun z => t.make s z.val (d z.prop),
      t.continuous_make continuous_const continuous_subtype_val⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds c hr)] with y hy x p b e
  let q : Path (⟨y,hy⟩ : U) ⟨y,hy⟩ := {
    toFun i := ⟨tateExpression c y i, Metric.mem_ball.mpr ((coil_dist ..).trans_lt hy)⟩
    continuous_toFun := by unfold tateExpression; fun_prop
    source' := Subtype.ext (coil_zero ..)
    target' := Subtype.ext (coil_one ..) }
  have eq i : p i = f (q i) := t.ext_pt
    ((b i).trans (t.make_base s _ (d (q i).prop)).symm)
    ((e i).trans (t.make_z s _ (d (q i).prop)).symm)
  have at₀ := eq 0
  rw [p.source,q.source] at at₀
  subst x
  rw [show p = q.map f.continuous from Path.ext (funext eq)]
  exact (SimplyConnectedSpace.paths_homotopic q (.refl _)).map f

namespace SignTwist

open Transport Polynomial

variable {E : IntermediateField ℚ ℂ} [FiniteDimensional ℚ E]
  {ι : Type} [Fintype ι] {P : Plain E ι}

namespace TwistGeometry
variable {D : MobiusBoundary P} {B : BoundaryPair E (FaceIx ι)} (m : TwistGeometry D B)

open LineCohomology Geometry

open LogLattice Coefficients

variable {n : Type} [DecidableEq n] [Fintype n]

open MovingPuncture

variable (L : CoefficientLattice D.out n)

private lemma loopMatrix_eq (x) (p : Path (m.geo.H.loc x) (m.geo.H.loc x))
    (h : (p.map m.across.pt.continuous).Homotopic (.refl _)) :
    loopMatrix (m.hoist L).V.toArithmeticSystem x p = spin m.angle x p • (1 : Matrix n n ℂ) := by
  rw [m.correctedLattice_V,loopMatrix_plus,loopMatrix_twist,Coeff.pull_toArithmeticSystem,pull_loopMatrix_null _ _ _ _ h]

private lemma time_eq (x) (p : Path (m.geo.H.loc x) (m.geo.H.loc x))
    (h : Variation m.geo.toStrip (some t) p) :
    loopMatrix (m.hoist L).V.toArithmeticSystem x p = spin m.angle x p • (1 : Matrix n n ℂ) := by
  apply m.loopMatrix_eq
  have e : p.map m.across.pt.continuous = .refl _ := by
    refine Path.ext (funext fun i => ?_)
    change m.across.pt (p i) = m.across.pt _
    apply D.out.ext_pt
    · rw [m.across_over.base_pt,m.across_over.base_pt]
      exact (m.slice (h.1 i)).1.symm
    · rw [m.across_over.z_pt,m.across_over.z_pt]
      exact h.2 i
  rw [e]

private def stem (s : B.H.Pt) (z : ℂ) : ℂ :=
  z * (z-s m.r) * (z-m.p) * (z-m.q)

private lemma stem_ne (s : B.H.Pt) (z : ℂ) (h : m.Free (m.σ.pt s) (s m.r) z) :
    m.stem s z ≠ 0 := by
  obtain ⟨g,p,q,r⟩ := h
  exact mul_ne_zero (mul_ne_zero
    (mul_ne_zero ((D.good ..).mp g).1 (sub_ne_zero.mpr r)) (sub_ne_zero.mpr p)) (sub_ne_zero.mpr q)

private lemma angle_value (x : m.geo.H.Pt) (s : B.H.Pt) (z)
    (h : m.geo.base.pt x = s) (e : x m.geo.z = z) :
    x m.angle.val = m.stem s z * (z - s m.T) := by
  have q := m.geo.ringMap_apply x m.A
  rw [h,e] at q
  calc
    _ = ev s z m.A := q
    _ = _ := by rw [A,N,map_mul,map_mul,ev_X,m.n_eval,m.H_eval,stem]; ring

private lemma angle_time (x : m.geo.H.Pt) (s : B.H.Pt) (z)
    (h : Slice (P := B.toPlain) (some t) s (m.geo.base.pt x)) (e : x m.geo.z = z) :
    x m.angle.val = m.stem s z * (z - MovingPuncture.time m.geo.toStrip (some t) x) := by
  rw [m.angle_value x _ z rfl e,stem,stem,(m.slice h).2]
  rfl

private lemma tempo (s : B.H.Pt) (z c) (j : ℕ) (f : ℂ → ℂ)
    (hf : ContinuousAt f c) (nz : f c ≠ 0)
    (eq : ∀ w, m.stem s z * (z-w) = (w-c)^j * f w) :
    MeridianAction m.geo.toStrip (some t) (m.hoist L).V.toArithmeticSystem s z c (((-1 : ℂ)^j) • 1) := by
  filter_upwards [spin_coil (T := m.geo.H) m.angle hf nz j] with y hy x p h g b r
  have k : spin m.angle x p = (-1)^j := by
    apply hy
    intro i
    rw [m.angle_time (p i) s z (fun a k => (g a k).trans (h.1 i a k))
      ((h.2 i).trans b), r i, eq]
  rw [m.time_eq L x p h, k]

lemma signConditions (shine : FullVerticalSpan D.out.base L.V.toArithmeticSystem) :
    SignConditions m.geo.toStrip (some t) m.p (m.hoist L).V.toArithmeticSystem where
  shines := by
    rw [m.correctedLattice_V]
    exact FullVerticalSpan.twist (V := L.V.pull m.across) (shine.over m.across m.across_over) m.angle
  scalar x p h := ⟨_,m.time_eq L x p h⟩
  fixed s z h := by
    have k := (m.holes_iff ..).mp h
    simpa using m.tempo L s z m.p 0 (fun w => m.stem s z * (z-w)) (by fun_prop)
      (mul_ne_zero (m.stem_ne s z k) (sub_ne_zero.mpr k.2.1)) (by simp)
  diag s z h := by
    simpa using m.tempo L s z z 1 (fun _ => -m.stem s z) continuousAt_const
      (neg_ne_zero.mpr (m.stem_ne s z ((m.holes_iff ..).mp h))) (fun _ => by ring)
  local_neg s := by
    obtain ⟨-,⟨hp,-,-,rp,-⟩,-,tp,-⟩ := m.ok s
    let f (z : ℂ) := z * (z-s m.r) * (z-m.q) * (z-s m.T)
    have nz : f m.p ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero ((D.good ..).mp hp).1 (sub_ne_zero.mpr rp.symm))
        (sub_ne_zero.mpr m.ne)) (sub_ne_zero.mpr tp.symm)
    filter_upwards [spin_coil (T := m.geo.H) m.angle (by unfold f; fun_prop) nz 1,
      ordinary_null D.out _ _ hp] with y hy hu x p h b r
    have v i := (h i).trans b
    rw [m.loopMatrix_eq L x p (hu _ _
      (fun i => (m.across_over.base_pt (p i)).trans (congrArg m.σ.pt (v i)))
      (fun i => (m.across_over.z_pt (p i)).trans (r i)))]
    have k := hy x p (fun i => by
      rw [m.angle_value _ s _ (v i) (r i),stem]; dsimp only [f]; ring)
    rw [k]; simp
