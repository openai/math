import OAI.Geometry.ExoticSphere.Charge.Discriminant
import OAI.Geometry.ExoticSphere.Charge.Localization
import OAI.Geometry.ExoticSphere.Holonomy.PeripheralLoops
import OAI.Geometry.Skein.SolidTorus.TwistedTriangles

/-!
Boundary trace functions and the commutator discriminant control vertical fibers in the localized
vertex.
-/

/-! ## Path measurements -/

namespace OAI.Geometry.ExoticSphere

open scoped OAI.CategoryTheory.BigradedDG.Morita

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

namespace Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder axis
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

open AnnularWords Holonomy Holonomy.Configuration

open Holonomy.PeripheralLoops
open Path.Homotopic.Quotient

abbrev BasedLoopClass {X : Type} [TopologicalSpace X] (x : X) :=
  Path.Homotopic.Quotient x x

abbrev generatorLoop : BasedLoopClass axis := ⟦meridian⟧

namespace CuffRegion
variable (p : CuffRegion)

abbrev basepoint : pantsProductChart.surface.X := p.run.base Holonomy.axis

def turn : Path p.basepoint p.basepoint := meridian.map p.run.cont

lemma see_turn (ρ : VerticalFiber.LocalSystem pantsProductChart) :
    ρ.transport ⟦p.turn⟧ = monodromy (p.run.pull ρ) :=
  monodromy_meridian (p.run.pull ρ)

private lemma exists_base_path {x y : pantsProductChart.surface.X} (h : x = y)
    (u : BasedLoopClass PeripheralLoops.mark)
    (w : Path.Homotopic.Quotient PeripheralLoops.mark y) (q : Path x x)
    (e : w.trans ⟦q.cast h.symm h.symm⟧ = u.trans w) :
    ∃ s : Path.Homotopic.Quotient PeripheralLoops.mark x,
      ∀ ρ : VerticalFiber.LocalSystem pantsProductChart, ρ.transport ⟦q⟧ = ρ.transport s * ρ.transport u *
        (ρ.transport s)⁻¹ := by
  cases h
  refine ⟨w, fun ρ => ?_⟩
  rw [eq_mul_inv_iff_mul_eq, ← ρ.transport_comp, ← ρ.transport_comp]
  exact congrArg ρ.transport e

lemma based :
    ∃ s : Path.Homotopic.Quotient PeripheralLoops.mark p.basepoint,
      ∀ ρ : VerticalFiber.LocalSystem pantsProductChart,
        ρ.transport ⟦p.turn⟧ = ρ.transport s * ρ.transport (boundaryLoop p.label) *
          (ρ.transport s)⁻¹ := by
  have e : p.basepoint = Pages.PlanarCurves.cuff p.label (1, p.level 0) := by
    change Pages.PlanarCurves.cuff p.label (1⁻¹, p.level 0) = _
    rw [inv_one]
  refine exists_base_path e (boundaryLoop p.label) (approach p.label _ (p.reach 0)) p.turn ?_
  have h : p.turn.cast e.symm e.symm = cuffLoop p.label _ (p.reach 0) := by
    apply Path.ext; funext t
    change Pages.PlanarCurves.cuff p.label ((Circle.exp (-(2*Real.pi)*t.val))⁻¹, p.level 0) =
      Pages.PlanarCurves.cuff p.label (Circle.exp (2*Real.pi*t.val), p.level 0)
    rw [neg_mul, Circle.exp_neg, inv_inv]
  rw [h]
  apply PeripheralLoops.conjugacy

end CuffRegion

lemma qt_conj (g h : GL₂) : traceProduct (g*h*g⁻¹) = traceProduct h := by
  change (g.val*h.val*g.inv).trace * (g.val*(h.inv*g.inv)).trace = _
  rw [← mul_assoc g.val h.inv]
  erw [Matrix.trace_units_conj, Matrix.trace_units_conj]
  rfl

lemma qt_inv (g : GL₂) : traceProduct g⁻¹ = traceProduct g :=
  mul_comm g.inv.trace g.val.trace

variable (T : VertexCharge.SeamModel P i)

lemma from_legRegion (j : VertexCharge.Label) (ρ : VerticalFiber.LocalSystem pantsProductChart) :
    traceProduct (monodromy ((pairedPlacement T j).r.pull ρ)) = traceProduct
      (ρ.transport (boundaryLoop j)) := by
  obtain ⟨s, e⟩ := (legRegion T j).based
  change traceProduct (monodromy ((legRegion T j).run.pull ρ)) = _
  rw [← CuffRegion.see_turn, e, legRegion_label, qt_conj]

abbrev basepoint (i : Seam) := (sleeve i).basepoint

abbrev sleeveLoop (i : Seam) : BasedLoopClass (basepoint i) := ⟦(sleeve i).turn⟧

structure PantsTraces (x : VertexCharge.Label → ℂ) (a b : GL₂) : Prop where
  left : x (some 0) = traceProduct a
  right : x none = traceProduct b
  both : x (some 1) = traceProduct (a*b)

lemma exists_pants_loops :
    ∃ u : BasedLoopClass (basepoint i),
      ∀ ρ : VerticalFiber.LocalSystem pantsProductChart,
        PantsTraces (fun j => traceProduct (monodromy ((pairedPlacement T j).r.pull ρ)))
          (ρ.transport u) (ρ.transport (sleeveLoop i)) := by
  obtain ⟨s, e⟩ := (sleeve i).based
  let u := s.symm.trans (PeripheralLoops.p.trans s)
  refine ⟨u, fun ρ => ?_⟩
  have eb : ρ.transport (sleeveLoop i) =
      ρ.transport s * ρ.transport (boundaryLoop none) * (ρ.transport s)⁻¹ := by
    rw [sleeve_label] at e
    exact e ρ
  unfold u
  rw [ρ.transport_comp, ρ.transport_comp, ρ.see_symm s, eb]
  constructor
  · rw [qt_conj, from_legRegion]; rfl
  · rw [qt_conj, from_legRegion]
  rw [from_legRegion]
  change traceProduct (ρ.transport PeripheralLoops.q) = _
  rw [boundaryLoop, ρ.see_symm (PeripheralLoops.p.trans PeripheralLoops.q), ρ.transport_comp]
  conv_lhs => rw [← qt_inv, ← qt_conj (ρ.transport s)]
  congr 1
  group

lemma pants_decomposable : pantsProductChart.Decomposable := ⟨pageTwoHeightDecomposition⟩

/-! ## Factoring the discriminant -/

variable {L : Type*} [Ring L]

abbrev commutator (x y : L) := x*y - y*x

def total (t : VertexCharge.Label → L) := t (some 0) + t (some 1) + t none - 4

def witness (t : VertexCharge.Label → L) (a b c : L) :=
  (VerticalFiber.total t + VerticalFiber.total t - c * commutator a b) * c

lemma map_witness {N F : Type*} [Ring N] [FunLike F L N] [RingHomClass F L N]
    (f : F) (t : VertexCharge.Label → L) (a b c : L) :
    f (witness t a b c) = witness (f ∘ t) (f a) (f b) (f c) := by
  simp [witness, VerticalFiber.total, commutator, map_ofNat]

lemma adj_add (a : Mat2) : a.adjugate + a = a.trace • 1 := by
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [add_comm]

private lemma det_smul_inv (a : GL₂) : a.val.det • a.inv = a.val.adjugate := by
  have e := congrArg (a.inv * ·) (Matrix.mul_adjugate a.val)
  rwa [mul_smul_comm, mul_one, ← mul_assoc, a.inv_val, one_mul, eq_comm] at e

private lemma det_mul_trace_inv (a : GL₂) : a.val.det * a.inv.trace = a.val.trace := by
  rw [← smul_eq_mul, ← Matrix.trace_smul, det_smul_inv,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  exact add_comm _ _

private lemma det_ne_zero (a : GL₂) : a.val.det ≠ 0 := by
  have h := congrArg Matrix.det a.val_inv
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro e
  rw [e, zero_mul] at h
  exact zero_ne_one h

private lemma commutator_adjugate (a b : Mat2) :
    commutator a.adjugate b.adjugate = commutator a b := by
  unfold commutator
  rw [eq_sub_iff_add_eq.mpr (adj_add a)]
  rw [eq_sub_iff_add_eq.mpr (adj_add b)]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  rw [smul_sub, smul_sub, smul_comm a.trace b.trace]
  abel

private def coef (a b : Mat2) :=
  a.trace^2*b.det + a.det*b.trace^2 + (a*b).trace^2 -
    a.trace*b.trace*(a*b).trace - 4*a.det*b.det

set_option maxHeartbeats 500000 in
private lemma commutator_sq (a b : Mat2) :
    commutator a b * commutator a b = coef a b • (1 : Mat2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coef, commutator, Matrix.trace_fin_two, Matrix.det_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def triple (a b : GL₂) := a.val.trace * b.val.trace * (a*b).inv.trace

variable {a b : GL₂} {v : VertexCharge.Label → ℂ}

private lemma coef_eq (h : PantsTraces v a b) :
    (a.val.det*b.val.det)*(VerticalFiber.total v - triple a b) = coef a.val b.val := by
  rw [VerticalFiber.total, h.left, h.right, h.both]
  have k := det_mul_trace_inv (a*b)
  rw [Units.val_mul, Matrix.det_mul] at k
  unfold traceProduct triple coef
  rw [Units.val_mul]
  linear_combination a.val.trace * b.val.det * det_mul_trace_inv a + a.val.det * b.val.trace * det_mul_trace_inv b
    + ((a.val*b.val).trace-a.val.trace*b.val.trace) * k

private lemma triple_sq (a b : GL₂) :
    (triple a b)^2 = traceProduct a * traceProduct (a*b) * traceProduct b := by
  unfold triple traceProduct
  conv => lhs; rw [sq]; rhs; rw [← det_mul_trace_inv a, ← det_mul_trace_inv b]
  conv => rhs; rw [← det_mul_trace_inv (a*b), Units.val_mul, Matrix.det_mul]
  ring

private lemma commutator_product (h : PantsTraces v a b) :
    commutator a.inv b.inv * commutator a.val b.val =
      algebraMap ℂ _ (VerticalFiber.total v - triple a b) := by
  have u : (a.val.det*b.val.det) • commutator a.inv b.inv = commutator a.val b.val := by
    rw [← commutator_adjugate a.val b.val, ← det_smul_inv, ← det_smul_inv]
    unfold commutator
    rw [smul_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
      smul_smul, smul_smul, mul_comm b.val.det]
  apply smul_right_injective _ (mul_ne_zero (det_ne_zero a) (det_ne_zero b))
  dsimp only
  rw [← smul_mul_assoc, u, commutator_sq, Algebra.algebraMap_eq_smul_one, smul_smul, coef_eq h]

lemma PantsTraces.witnesses [_root_.Algebra ℂ L] (f : Mat2 →ₐ[ℂ] L) (h : PantsTraces v a b) :
    discriminant (algebraMap ℂ L ∘ v) =
      witness (algebraMap ℂ L ∘ v) (f a.val) (f b.val) (commutator (f a.inv) (f b.inv)) *
        commutator (f a.val) (f b.val) := by
  have chord' := congrArg f (commutator_product h)
  simp only [commutator, map_mul, map_sub, f.commutes] at chord'
  have tot : VerticalFiber.total (algebraMap ℂ L ∘ v) = algebraMap ℂ L (VerticalFiber.total v) := by
    simp [VerticalFiber.total, map_ofNat]
  rw [← map_discriminant, witness, mul_assoc, tot]
  unfold commutator
  rw [chord', ← map_add, ← map_sub, ← map_sub, ← map_mul]
  congr 1
  change VerticalFiber.total v ^ 2 - v (some 0) * v (some 1) * v none = _
  rw [h.left, h.both, h.right, ← triple_sq]
  ring

end Charge.VerticalFiber

/-! A word on which we can lift arbitrary loop readings as left-actions. -/

namespace Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder axis
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

open AnnularWords Holonomy Holonomy.Configuration

structure MatrixAction (q : Word .bare) where
  action : Mat2 →ₐ[ℂ] RepHom q q
  gauge (g : GL₂) (a : Mat2) :
    action (g.val * a * g.inv) * act q g = act q g * action a

variable {k : AnnularModelAt R b models .bare} {M : ProductChart}

namespace MatrixAction

lemma gauge_center {x : Configuration k M} {c} (e : ∀ j, x.centers j = c) (g) :
    x.gauge g = act x.word (g c) := by
  have eq : g ∘ x.centers = fun _ => g c := funext fun j => congrArg g (e j)
  rw [Configuration.gauge, eq]; rfl

lemma legal (x : Configuration k M) {c} (e : ∀ j, x.centers j = c)
    (P : MatrixAction x.word) (p : BasedLoopClass c) :
    Admissible x x (fun ρ => P.action (ρ.transport p).val) where
  regular i j := by
    have v :=
      (RepresentationTheory.Algebraic.GL2.poly_val.comp (see_reg p)).map P.action.toLinearMap
    exact RepresentationTheory.Algebraic.IsPolynomial.scalar.mp
      (v.map (Matrix.entryLinearMap ℂ _ i j))
  gauge_equivariant ρ g := by
    rw [gauge_center e]
    exact P.gauge (g c) (ρ.transport p).val
  projectively_invariant := by intro; contradiction

lemma exists_holonomy_end (A : HolonomyReader k) (h : M.Decomposable) (x : Configuration k M) {c}
    (e : ∀ j, x.centers j = c)
    (P : MatrixAction x.word) (p : BasedLoopClass c) :
    ∃ u : EndAt x,
      ∀ ρ, evalEnd A h ρ x u = P.action (ρ.transport p).val := by
  obtain ⟨u, g, e⟩ := A.full h _ _ _ (legal x e P p)
  exact ⟨⟨u, g⟩, e⟩

end MatrixAction

abbrev sleeveRibbon (k : AnnularModelAt R b models .bare) (i) (q : Word .bare) :=
  inSleeve i (torusConfig k q)

lemma sleeveRibbon_here (k : AnnularModelAt R b models .bare) (i) (q : Word .bare) (j) :
    (sleeveRibbon k i q).centers j = basepoint i :=
  congrArg (sleeve i).run.base (ribbon_here k q j)

variable (A : HolonomyReader k) (ht : torus.Decomposable) (T : VertexCharge.SeamModel P i)

def ReadsHolonomy (z : TorusEnd R) : Prop :=
  ∀ ρ, traceValue A z ρ = traceProduct (monodromy ρ)

variable {q : Word .bare} (p : MatrixAction q)

structure ActsByMatrix (u : EndAt (sleeveRibbon k i q)) : Prop where
  exists_matrix (ρ) : ∃ m, evalEnd A pants_decomposable ρ _ u = p.action m

include ht

private lemma sleeve_bias (i : Seam) :
    ∃ c : EndAt (torusConfig k q), ∀ ρ,
      evalEnd A pants_decomposable ρ (sleeveRibbon k i q) (sleeveEndMap i (torusConfig k q) c) =
        p.action (ρ.transport (sleeveLoop i)).val := by
  obtain ⟨c, g⟩ :=
    MatrixAction.exists_holonomy_end A ht (torusConfig k q) (ribbon_here k q) p generatorLoop
  refine ⟨c, fun ρ => ?_⟩
  exact (fan_traceValue A ht pants_decomposable _ c ρ).trans (g _)

lemma MatrixAction.exists_action_factorization (z : TorusEnd R) (read : ReadsHolonomy A z) :
    ∃ t, RawLegActions T z (torusConfig k q) t ∧
      ∃ a : EndAt (sleeveRibbon k i q), ∃ c,
        ActsByMatrix A p a ∧ ActsByMatrix A p (sleeveEndMap i (torusConfig k q) c) ∧
        ∃ v, discriminant t = v * commutator a (sleeveEndMap i (torusConfig k q) c) := by
  obtain ⟨t, s, rt⟩ := exists_leg_actions A ht T z pants_decomposable (torusConfig k q)
  obtain ⟨u, h⟩ := exists_pants_loops T
  obtain ⟨a, ra⟩ := MatrixAction.exists_holonomy_end A pants_decomposable _ (sleeveRibbon_here k i q) p u
  obtain ⟨c, rb⟩ := sleeve_bias A ht p i
  obtain ⟨d, rd⟩ :=
    MatrixAction.exists_holonomy_end A pants_decomposable _ (sleeveRibbon_here k i q) p u.symm
  obtain ⟨e, re⟩ :=
    MatrixAction.exists_holonomy_end A pants_decomposable _ (sleeveRibbon_here k i q) p (sleeveLoop i).symm
  refine ⟨t, s, a, c, ⟨fun ρ => ⟨_, ra ρ⟩⟩, ⟨fun ρ => ⟨_, rb ρ⟩⟩,
    witness t a (sleeveEndMap i (torusConfig k q) c) (commutator d e), ?_⟩
  refine evalEnd_ext A pants_decomposable (sleeveRibbon k i q) (fun ρ => ?_)
  let v j := traceProduct (monodromy ((pairedPlacement T j).r.pull ρ))
  have leg : evalEnd A pants_decomposable ρ (sleeveRibbon k i q) ∘ t = algebraMap ℂ _ ∘ v :=
    funext fun j => (rt j ρ).trans (congrArg _ (read _))
  rw [map_discriminant, map_mul, map_witness, leg]
  simp only [commutator, map_sub, map_mul]
  rw [ra, rb, rd, re, ρ.see_symm, ρ.see_symm]
  exact (h ρ).witnesses p.action

omit ht

lemma reads_holonomy (A : HolonomyReader k) (ht : torus.Decomposable) (h : A.Matched)
    (z : TorusEnd R)
    (cost : ∀ g, ((HolonomyReader.holAt h ht).read g).map
      (x := .nil) (y := .nil) z.cls = traceProduct g • 1) :
    ReadsHolonomy A z := by
  intro ρ
  have c : Centered (vac k torus) := fun i => Fin.elim0 i
  rw [traceValue, A.axis_read ht ρ c c, ← HolonomyReader.holAt_diskLabel h ht, cost]
  rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]

namespace SingleFiber

private def index : singleFiber.cols ≃ BasisIndex where
  toFun i := i (0 : Fin 1)
  invFun n _ := n
  left_inv j := by
    ext i
    change Fin 1 at i
    fin_cases i; rfl
  right_inv _ := rfl

private def actionHom : Mat2 →ₐ[ℂ] RepHom singleFiber singleFiber :=
  (Matrix.reindexAlgEquiv ℂ ℂ index.symm).toAlgHom

private lemma action (g : GL₂) : act singleFiber g = actionHom g.val := by
  ext i j
  change ∏ k : Fin 1, g.val (i k) (j k) = _
  rw [Fin.prod_univ_one]
  rfl

def matrixAction : MatrixAction singleFiber where
  action := actionHom
  gauge g a := by
    rw [action, ← map_mul, ← map_mul, mul_assoc, g.inv_val, mul_one]

end SingleFiber

/-! ## Intertwiners with vacuum -/

structure VacuumDuality (p : MatrixAction q) where
  cup : RepHom .nil q
  cap : RepHom q .nil
  cup_equivariant : Intertwines _ _ cup
  cap_equivariant : Intertwines _ _ cap
  exchange (a b : Mat2) :
    let k := 1 - cup * cap
    (k * p.action a * k) * p.action b = p.action b * (k * p.action a * k)

namespace VacuumDuality

private lemma constant (x y : Configuration k M) {c}
    (e : ∀ j, x.centers j = c) (f : ∀ j, y.centers j = c)
    {m : RepHom x.word y.word} (h : Intertwines _ _ m) :
    Admissible x y (fun _ => m) where
  regular i j := (regular M.surface.X).algebraMap_mem _
  gauge_equivariant ρ g := by
    rw [MatrixAction.gauge_center e, MatrixAction.gauge_center f]
    apply h
  projectively_invariant := by intro; contradiction

variable {p}

lemma project (D : VacuumDuality p) (i : Seam) :
    ∃ u : EndAt (sleeveRibbon k i q), (RawCategory R pantsProductChart).InFactorIdeal emptyTangle u ∧
      ∀ ρ, evalEnd A pants_decomposable ρ _ u = D.cup * D.cap := by
  have f : ∀ j, (vac k pantsProductChart).centers j = basepoint i := fun j => Fin.elim0 j
  have g := sleeveRibbon_here k i q
  obtain ⟨a, ga, ra⟩ := A.full pants_decomposable _ _ _ (constant _ _ f g D.cup_equivariant)
  obtain ⟨b, gb, rb⟩ := A.full pants_decomposable _ _ _ (constant _ _ g f D.cap_equivariant)
  refine ⟨⟨a ⋄ b, ?_⟩, .fact gb ga, fun ρ => ?_⟩
  · have h := ga.mul gb
    rw [zero_add] at h
    exact h
  exact (A.map_comp pants_decomposable ρ _ _ _ a b).trans (by rw [ra, rb])

private lemma commutator_factors {S : Morita.BundledCategory} {e x : S}
    (a b u : Morita.DegreeZeroEnd S.underlying x)
    (w : S.InFactorIdeal e u)
    (h : ((1-u)*a*(1-u))*b = b*((1-u)*a*(1-u))) :
    S.InFactorIdeal e (commutator a b) := by
  let y := (1-u)*a
  let v := y*(1-u)
  have n : S.InFactorIdeal e (v-a) := by
    rw [show v-a = -y*u - u*a by
      unfold v y
      rw [neg_mul, mul_sub, mul_one, sub_mul, one_mul]
      abel]
    exact (w.left _).sub (w.right _)
  rw [show commutator a b = b*(v-a)-(v-a)*b by
    change v*b = b*v at h
    rw [mul_sub, sub_mul, h]
    unfold commutator
    abel]
  exact (n.left _).sub (n.right _)

lemma commutator_factors_vacuum (D : VacuumDuality p) {a b : EndAt (sleeveRibbon k i q)}
    (f : ActsByMatrix A p a) (g : ActsByMatrix A p b) :
    (RawCategory R pantsProductChart).InFactorIdeal emptyTangle (commutator a b) := by
  obtain ⟨u, w, e⟩ := D.project A i
  apply commutator_factors _ _ u w
  refine evalEnd_ext A pants_decomposable _ (fun ρ => ?_)
  obtain ⟨x, h⟩ := f.exists_matrix ρ
  obtain ⟨y, l⟩ := g.exists_matrix ρ
  simpa only [map_mul, map_sub, map_one, h, l, e] using D.exchange x y

end VacuumDuality

include ht

lemma VacuumDuality.factorizations {p : MatrixAction dualPair} (D : VacuumDuality p)
    (z : TorusEnd R) (read : ReadsHolonomy A z) :
    DiscriminantFactorizations T z k := by
  constructor
  · obtain ⟨t, s, a, c, f, g, v, e⟩ := MatrixAction.exists_action_factorization A ht T p z read
    refine ⟨t, s, ?_⟩
    rw [e]
    exact (D.commutator_factors_vacuum A f g).left v
  obtain ⟨t, s, a, c, _, _, v, e⟩ :=
    MatrixAction.exists_action_factorization A ht T SingleFiber.matrixAction z read
  exact ⟨t, s, a, v, c, e⟩

end Charge.VerticalFiber

/-! Explicit left action of two-by-two matrices. -/

namespace Charge.VerticalFiber
open OAI.Algebra.BigradedComplex OAI.CategoryTheory.BigradedDG
attribute [local irreducible] Morita.QuasiFunctor.mapCohomology Morita.QuasiFunctor.compose
  Morita.QuasiFunctor.tensor Morita.Bimodule.comp

open Decomposition Skein.EnhancedSewing Skein.FramedCurve
open Skein.PhasedTangle hiding Fiber LocalPhases Field
open SlotActions Skein.TorusSlopes
open Skein.SolidTorus hiding annulusCylinder axis
open OAI.Algebra.BigradedComplex Incidence
open scoped VertexCharge.CohomologyCharts
open Annulus.MixedDiagrams

variable {r : HeightSplitting} {P : SeamDecomposition r} {i : Seam}
variable {H : Morita.PerfectHulls} {R : PhasedCategories} {b : CylinderOps}
variable {F : Skein.TangleOperad.PerfectAction H R} (K : F.action.OperadLaws)

open AnnularWords Holonomy Holonomy.Configuration

namespace DualPair

open scoped Matrix

abbrev D := dualPair.cols

abbrev V := D → ℂ

local notation "𝟎" => (0 : Fin 2)
local notation "𝟏" => (1 : Fin 2)

private def index : BasisIndex × BasisIndex ≃ D where
  toFun t := ![t.1, t.2]
  invFun c := (c 𝟎, c 𝟏)
  left_inv _ := rfl
  right_inv c := by
    funext i
    change Fin 2 at i
    fin_cases i <;> rfl

def toMatrix (v : V) : Mat2 :=
  .of fun i j => v (index (i, j))

lemma toMatrix_inj : Function.Injective toMatrix := by
  intro v w h
  funext c
  obtain ⟨⟨i, j⟩, rfl⟩ := index.surjective c
  exact congrFun (congrFun h i) j

lemma toMatrix_sub (v w) : toMatrix (v-w) = toMatrix v - toMatrix w := rfl

lemma action_ext {ι : Type*} [DecidableEq ι] [Fintype ι]
    {a b : Matrix D ι ℂ} (h : ∀ v, toMatrix (a *ᵥ v) = toMatrix (b *ᵥ v)) : a = b :=
  Matrix.ext_of_mulVec_single (fun _ => toMatrix_inj (h _))

def twoSided (a b : Mat2) : RepHom dualPair dualPair :=
  .of fun i j => a (i 𝟎) (j 𝟎) * b (j 𝟏) (i 𝟏)

lemma twoSided_action (a b v) : toMatrix (twoSided a b *ᵥ v) = a * toMatrix v * b := by
  ext i j
  change (∑ k : D, twoSided a b (index (i, j)) k * v k) = _
  rw [← index.sum_comp, Fintype.sum_prod_type, mul_assoc]
  change (∑ k : Fin 2, ∑ l : Fin 2, a i k * b l j * toMatrix v k l) = _
  simp_rw [Matrix.mul_apply, Finset.mul_sum]
  simp_rw [mul_right_comm (a i _) (b _ _) _, mul_assoc]

lemma act_action (g v) :
    toMatrix (act dualPair g *ᵥ v) = g.val * toMatrix v * g.inv := by
  have e : act dualPair g = twoSided g.val g.inv := by
    ext i j
    rw [act, Matrix.of_apply]
    erw [Fin.prod_univ_two]
    rfl
  rw [e, twoSided_action]

def leftMul : Mat2 →ₗ[ℂ] RepHom dualPair dualPair where
  toFun a := twoSided a 1
  map_add' a b := by ext; simp [twoSided,add_mul]
  map_smul' x a := by ext; simp [twoSided,mul_assoc]

lemma leftMul_action (a v) : toMatrix (leftMul a *ᵥ v) = a * toMatrix v := by
  exact (twoSided_action a 1 v).trans (mul_one _)

def matrixAction : MatrixAction dualPair where
  action := .ofLinearMap leftMul
    (action_ext (fun v => by rw [leftMul_action, Matrix.one_mulVec, one_mul]))
    (fun a b => action_ext (fun v => by
      rw [← Matrix.mulVec_mulVec, leftMul_action, leftMul_action, leftMul_action, mul_assoc]))
  gauge g a := by
    change leftMul _ * _ = _ * leftMul _
    refine action_ext (fun v => ?_)
    rw [← Matrix.mulVec_mulVec, leftMul_action, act_action,
      ← Matrix.mulVec_mulVec, act_action, leftMul_action]
    simp only [mul_assoc]
    rw [← mul_assoc g.inv, g.inv_val, one_mul]

lemma hit_action (a v) : toMatrix (matrixAction.action a *ᵥ v) = a * toMatrix v :=
  leftMul_action ..

abbrev blank : Word .bare := .nil

local instance onlyTip : Unique blank.cols where
  default := vacuumIndex
  uniq _ := funext (fun i => Fin.elim0 i)

def cup : RepHom blank dualPair :=
  .of fun i _ => (1 : Mat2) (i 𝟎) (i 𝟏)

def cap : RepHom dualPair blank :=
  .of fun _ i => (1 : Mat2) (i 𝟎) (i 𝟏)

lemma cup_action (v) : toMatrix (cup *ᵥ v) = v vacuumIndex • 1 := by
  ext i j
  change (∑ k : blank.cols, (1 : Mat2) i j * v k) = v vacuumIndex * _
  rw [Fintype.sum_unique, mul_comm]
  rfl

lemma cap_action (v i) : (cap *ᵥ v) i = (toMatrix v).trace := by
  change (∑ j : D, cap i j * v j) = _
  rw [← index.sum_comp, Fintype.sum_prod_type]
  change (∑ k, ∑ l, (1 : Mat2) k l * toMatrix v k l) = _
  simp [Matrix.one_apply, Matrix.trace]

lemma act_blank (g) : act blank g = 1 := by
  ext i j
  have e : i = j := Subsingleton.elim _ _
  rw [e, Matrix.one_apply_eq, act, Matrix.of_apply]
  exact Fin.prod_univ_zero _

lemma cup_eq : Intertwines blank dualPair cup := by
  intro g
  rw [act_blank, Matrix.mul_one]
  refine action_ext (fun v => ?_)
  rw [← Matrix.mulVec_mulVec, act_action, cup_action, mul_smul_comm, smul_mul_assoc,
    mul_one, g.val_inv]

lemma cap_eq : Intertwines dualPair blank cap := by
  intro g
  rw [act_blank, Matrix.one_mul]
  refine Matrix.ext_of_mulVec_single (fun j => ?_)
  funext i
  rw [← Matrix.mulVec_mulVec, cap_action, cap_action, act_action]
  exact Matrix.trace_units_conj ..

def negAdjugate : RepHom dualPair dualPair := 1 - cup * cap

lemma negAdjugate_action (v) : toMatrix (negAdjugate *ᵥ v) = -(toMatrix v).adjugate := by
  rw [negAdjugate, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    toMatrix_sub, cup_action, cap_action, ← adj_add]
  abel

private lemma adj_swap (a b : Mat2) : -(a * -b.adjugate).adjugate = b * a.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma right (a v) :
    toMatrix ((negAdjugate * matrixAction.action a * negAdjugate) *ᵥ v) = toMatrix v *
      a.adjugate := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    negAdjugate_action, hit_action, negAdjugate_action, adj_swap]

def vacuumDuality : VacuumDuality matrixAction where
  cup := cup
  cap := cap
  cup_equivariant := cup_eq
  cap_equivariant := cap_eq
  exchange a b := by
    change (negAdjugate * _ * negAdjugate) * matrixAction.action b = matrixAction.action b *
      (negAdjugate * _ * negAdjugate)
    refine action_ext (fun v => ?_)
    rw [← Matrix.mulVec_mulVec, right, hit_action]
    conv_rhs => rw [← Matrix.mulVec_mulVec, hit_action, right]
    exact mul_assoc ..

end DualPair

variable {m : PlacementData models P} {k : AnnularModelAt R b models .bare}
variable {g : MixedEvaluation F.action} {K} (fit : F.Comparison K)
variable (s : TwoStrandResolution g) (oven : ParallelEvaluation F g k)
variable (A : HolonomyReader k) (ht : torus.Decomposable)
variable (T : VertexCharge.SeamModel P i) (l : ShortLegs m i)

include fit s oven ht l

theorem baseRanks (a : GeometricActions H R b m .bare) (w : a.PerfectComparison K)
    (read : ReadsHolonomy A a.raw.t) :
    BaseRanks g a T :=
  ((DualPair.vacuumDuality.factorizations A ht T _ read).rankBounds fit w).baseRanks l s oven

end Charge.VerticalFiber

end

end OAI.Geometry.ExoticSphere

namespace OAI.Geometry.ExoticSphere

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Charge.VerticalFiber

theorem short_legs (i) :
    ShortLegs Decomposition.Seams.Sewing.restrictedDecomposition.slotActions i :=
  fun d _ => Decomposition.Seams.Sewing.restrictedDecomposition.armInclusion_else d

theorem bare_base_ranks (i) :
    BaseRanks (F := Annulus.MixedDiagrams.diagramActions) Annulus.MixedDiagrams.mixedEvaluation
      Localization.collarLocalization.bare (Decomposition.Seams.vertexModel i) :=
  baseRanks Annulus.MixedDiagrams.fits (Skein.SolidTorus.ParallelReduction.twoStrandResolution
      Annulus.MixedDiagrams.diagramSystem Annulus.MixedDiagrams.mixedEvaluation
      Annulus.MixedDiagrams.full)
    (Skein.SolidTorus.ParallelReduction.parallelEvaluation
        (F := Annulus.MixedDiagrams.diagramActions) Annulus.MixedDiagrams.diagramSystem
        Annulus.MixedDiagrams.mixedEvaluation Annulus.MixedDiagrams.fits
        (Annulus.parallelCores.model .bare) Annulus.ParallelCores.vacuum_retract)
    (Annulus.Holonomy.sheetEvaluation.holonomyReader .bare) Annulus.Holonomy.sheetEvaluation.chart_decomposable
    (Decomposition.Seams.vertexModel i) (short_legs i) Localization.collarLocalization.bare
      Localization.collarSystem.actions.bare
    (reads_holonomy (Annulus.Holonomy.sheetEvaluation.holonomyReader .bare)
        Annulus.Holonomy.sheetEvaluation.chart_decomposable
      (Annulus.Holonomy.sheetEvaluation.matched .bare) Localization.collarLocalization.bare.raw.t Localization.collarSystem.holonomy.scalar_eval)

end Charge.VerticalFiber

end

end OAI.Geometry.ExoticSphere
