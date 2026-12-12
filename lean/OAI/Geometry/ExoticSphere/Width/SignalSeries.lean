import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import OAI.CategoryTheory.BigradedDG.Morita.LocalNilpotence
import OAI.Geometry.Skein.SweepTrace

/-!
Express the page signals in terms of generator traces, products and constant coefficients.
-/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.PageSeries

open Sweep Skein.SweepTrace

abbrev Word := SignedWord Bool

def single (i : Bool) (s : Bool := true) : Word := [(i, s)]

/-- Word for τ indices, positive and negative. -/
def loopWord : Loop → Bool → Word
  | .a, s => single false s
  | .b, s => single true s
  | .d, true =>
    single false ++ single true ++ single false false ++ single true false
  | .d, false =>
    single true ++ single false ++ single true false ++ single false false

inductive LoopPattern
  | once (l : Loop) (s : Bool := true)
  | twice (i : Bool) (s : Bool)
  | together

def generatorLoop : Bool → Loop
  | false => .a
  | true => .b

def LoopPattern.word : LoopPattern → Word
  | .once l s => loopWord l s
  | .twice i s => loopWord (generatorLoop i) s ++ loopWord (generatorLoop i) s
  | .together => single false ++ single true

inductive SeriesExpr
  | basic (g : LoopPattern)
  | mul (x y : SeriesExpr)
  | halfSub (x y : SeriesExpr)
  | constantCoeff (x : SeriesExpr)

instance : Mul SeriesExpr := ⟨SeriesExpr.mul⟩

def generatorExpr (i : Bool) (s : Bool := true) : SeriesExpr :=
  .basic (.once (generatorLoop i) s)

def inverseConstantExpr (i : Bool) (s : Bool := true) : SeriesExpr :=
  .constantCoeff (generatorExpr i (!s))

def determinantExpr (i : Bool) (s : Bool := true) : SeriesExpr :=
  inverseConstantExpr i s * inverseConstantExpr i s *
    (.halfSub (generatorExpr i s * generatorExpr i s) (.basic (.twice i s)))

def signalExpr : TraceVariable → SeriesExpr
  | .squaredTrace l => .mul (.basic (.once l)) (.basic (.once l false))
  | .a => inverseConstantExpr false * generatorExpr false
  | .b => inverseConstantExpr true * generatorExpr true
  | .c => inverseConstantExpr false * inverseConstantExpr true * (.basic .together)
  | .d => .basic (.once .d)

  | .p => determinantExpr false
  | .q => determinantExpr true
  | .pinv => determinantExpr false false
  | .qinv => determinantExpr true false

def SeriesExpr.winding (i : Bool) : SeriesExpr → Option ℤ
  | .basic g => some (exponent g.word i)
  | .mul x y => do return (← x.winding i) + (← y.winding i)
  | .halfSub x y => do
    let a ← x.winding i
    let b ← y.winding i
    if a = b then some a else none
  | .constantCoeff x => x.winding i

lemma winding_signalExpr (i : Bool) (s : TraceVariable) : (signalExpr s).winding i = some 0 := by
  cases s
  case squaredTrace l => cases l <;> cases i <;> rfl
  all_goals cases i <;> rfl

variable {A B : Type} [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B]

/-- Formula, given the raw sweeps of basic loops. -/
def evaluate (v : LoopPattern → Algebra.LaurentSeriesAtInfinity A) :
    SeriesExpr → Algebra.LaurentSeriesAtInfinity A
  | .basic g => v g
  | .mul x y => PageSeries.evaluate v x * PageSeries.evaluate v y
  | .halfSub x y => (2⁻¹ : ℂ) • (PageSeries.evaluate v x - PageSeries.evaluate v y)
  | .constantCoeff x => Algebra.LaurentSeriesAtInfinity.const (PageSeries.evaluate v x 0)

def signalSeries (v : LoopPattern → Algebra.LaurentSeriesAtInfinity A) (s : TraceVariable) :=
  PageSeries.evaluate v (signalExpr s)

lemma signalSeries_ta (v : LoopPattern → Algebra.LaurentSeriesAtInfinity A) (l : Loop) :
    signalSeries v (.squaredTrace l) = v (.once l) * v (.once l false) := rfl

lemma map_evaluate (f : A →ₐ[ℂ] B) {v : LoopPattern → Algebra.LaurentSeriesAtInfinity A}
    {w : LoopPattern → Algebra.LaurentSeriesAtInfinity B}
    (h : ∀ g, Algebra.LaurentSeriesAtInfinity.mapAlg f (v g) = w g) (x : SeriesExpr) :
    Algebra.LaurentSeriesAtInfinity.mapAlg f (PageSeries.evaluate v x) =
      PageSeries.evaluate w x := by
  induction x with
  | basic g => exact h g
  | mul => simp only [PageSeries.evaluate, map_mul, *]
  | halfSub => simp only [PageSeries.evaluate, map_smul, map_sub, *]
  | constantCoeff x ih =>
    rw [PageSeries.evaluate, PageSeries.evaluate, ← ih]
    exact Algebra.LaurentSeriesAtInfinity.mapAlg_single ..

lemma map_signalSeries (f : A →ₐ[ℂ] B) {v : LoopPattern → Algebra.LaurentSeriesAtInfinity A}
    {w : LoopPattern → Algebra.LaurentSeriesAtInfinity B}
    (h : ∀ g, Algebra.LaurentSeriesAtInfinity.mapAlg f (v g) = w g) (s : TraceVariable) :
    Algebra.LaurentSeriesAtInfinity.mapAlg f (signalSeries v s) = signalSeries w s :=
      map_evaluate f h _

lemma bounded_evaluate {v : LoopPattern → Algebra.LaurentSeriesAtInfinity A}
    (h : ∀ g, (v g).Bound 0) (x : SeriesExpr) :
    (PageSeries.evaluate v x).Bound 0 := by
  induction x with
  | basic g => exact h g
  | mul x y hx hy => exact hx.mul hy
  | halfSub x y hx hy => exact (hx.sub hy).smul _
  | constantCoeff x => exact Algebra.LaurentSeriesAtInfinity.bound_const _

lemma signalSeries_mem (D : Subalgebra ℂ A) {v : LoopPattern → Algebra.LaurentSeriesAtInfinity A}
    (h : ∀ g i, v g i ∈ D)
    (s : TraceVariable) (i : ℤ) : signalSeries v s i ∈ D := by
  have key (g) : v g ∈ (Algebra.LaurentSeriesAtInfinity.mapAlg D.val).range :=
    (Algebra.LaurentSeriesAtInfinity.mem_range_mapAlg ..).mpr (fun j => ⟨⟨_, h g j⟩, rfl⟩)
  choose w hw using key
  rw [← map_signalSeries D.val hw]
  exact (signalSeries w s i).prop

lemma signalSeries_a (v : LoopPattern → Algebra.LaurentSeriesAtInfinity A)
    (h : ∀ g h i j, Commute (v g i) (v h j)) (b : ∀ g, (v g).Bound 0) :
    signalSeries v .a 0 = signalSeries v (.squaredTrace .a) 0 := by
  rw [signalSeries_ta]
  change (Algebra.LaurentSeriesAtInfinity.single 0 (v (.once .a false) 0) * v (.once .a)) 0 = _
  rw [Algebra.LaurentSeriesAtInfinity.single_mul, sub_zero, (h ..).eq]
  exact ((b _).mul_add (b _)).symm

lemma signalSeries_b (v : LoopPattern → Algebra.LaurentSeriesAtInfinity A)
    (h : ∀ g h i j, Commute (v g i) (v h j)) (b : ∀ g, (v g).Bound 0) :
    signalSeries v .b 0 = signalSeries v (.squaredTrace .b) 0 := by
  rw [signalSeries_ta]
  change (Algebra.LaurentSeriesAtInfinity.single 0 (v (.once .b false) 0) * v (.once .b)) 0 = _
  rw [Algebra.LaurentSeriesAtInfinity.single_mul, sub_zero, (h ..).eq]
  exact ((b _).mul_add (b _)).symm

/-! ## Balanced monomials -/

abbrev CoefficientWord := List (Word × ℤ)

def winding (l : CoefficientWord) (i : Bool) := (l.map fun r => exponent r.1 i).sum

variable (a : Word → Algebra.LaurentSeriesAtInfinity A)

def val (l : CoefficientWord) : A := (l.map fun r => a r.1 r.2).prod

def windingSpan (q : Bool → ℤ) : Submodule ℂ A :=
  Submodule.span ℂ (val a '' {l | winding l = q})

lemma windingSpan_mul {q r} {x y} (hx : x ∈ windingSpan a q) (hy : y ∈ windingSpan a r) :
    x*y ∈ windingSpan a (q+r) := by
  induction hx using Submodule.span_induction with
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add => rw [add_mul]; apply Submodule.add_mem <;> assumption
  | smul => rw [smul_mul_assoc]; apply Submodule.smul_mem; assumption
  | mem _ hx =>
    induction hy using Submodule.span_induction with
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add => rw [mul_add]; apply Submodule.add_mem <;> assumption
    | smul => rw [mul_smul_comm]; apply Submodule.smul_mem; assumption
    | mem _ hy =>
      obtain ⟨l, (rfl : winding l = q), rfl⟩ := hx
      obtain ⟨m, (rfl : winding m = r), rfl⟩ := hy
      exact Submodule.subset_span ⟨l ++ m,
        show winding _ = _ from funext fun i => by simp [winding],
        by simp [val]⟩

lemma windingSpan_evaluate (x : SeriesExpr) (i : ℤ) (q) (h : ∀ b, x.winding b = some (q b)) :
    PageSeries.evaluate (fun g => a g.word) x i ∈ windingSpan a q := by
  induction x generalizing i q with
  | basic g =>
    exact Submodule.subset_span ⟨[(g.word, i)],
      show winding _ = _ from funext fun b => by
        simpa [winding, SeriesExpr.winding] using h b,
      by simp [PageSeries.evaluate,val]⟩
  | mul x y hx hy =>
    have cut (b) : ∃ u v, x.winding b = some u ∧ y.winding b = some v ∧ q b = u+v := by
      specialize h b
      cases hx' : x.winding b <;> cases hy' : y.winding b <;>
        simp [SeriesExpr.winding, hx', hy'] at h
      exact ⟨_, _, rfl, rfl, h.symm⟩
    choose u v xu yv eq using cut
    obtain ⟨_, bx⟩ := (PageSeries.evaluate (fun g => a g.word) x).bound
    obtain ⟨_, by'⟩ := (PageSeries.evaluate (fun g => a g.word) y).bound
    rw [show q = u + v from funext eq, PageSeries.evaluate, bx.mul_eq by']
    exact Submodule.sum_mem _ (fun _ _ => windingSpan_mul a (hx _ u xu) (hy _ v yv))
  | halfSub x y hx hy =>
    have cut (b) : x.winding b = some (q b) ∧ y.winding b = some (q b) := by
      specialize h b
      cases hx' : x.winding b <;> cases hy' : y.winding b <;>
        simp [SeriesExpr.winding, hx', hy'] at h ⊢
      exact ⟨h.2, h.1.symm.trans h.2⟩
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _
      (hx _ q (fun b => (cut b).1)) (hy _ q (fun b => (cut b).2)))
  | constantCoeff x hx =>
    rw [PageSeries.evaluate, Algebra.LaurentSeriesAtInfinity.const_eq]
    split
    · exact hx _ q h
    · exact Submodule.zero_mem _

lemma signalSeries_balanced (D : Subalgebra ℂ A) (h : ∀ l, (∀ b, winding l b = 0) → val a l ∈ D)
    (s : TraceVariable) (i : ℤ) : signalSeries (fun g => a g.word) s i ∈ D := by
  have h0 : windingSpan a 0 ≤ D.toSubmodule :=
    Submodule.span_le.mpr (by
      rintro _ ⟨l, (hq : winding l = 0), rfl⟩
      exact h l (congrFun hq))
  exact h0 (windingSpan_evaluate a _ _ _ (fun b => winding_signalExpr b s))

open OAI.Algebra.BigradedComplex

lemma bidegree_add (i j) :
    CategoryTheory.BigradedDG.Morita.denominatorDegree (i+j) =
      CategoryTheory.BigradedDG.Morita.denominatorDegree i +
      CategoryTheory.BigradedDG.Morita.denominatorDegree j := by
  simp [CategoryTheory.BigradedDG.Morita.denominatorDegree, mul_add]

lemma signalSeries_graded {I} {C : CategoryTheory.BigradedDG.Morita.IndexedCategory I} {i}
    {v : LoopPattern → Algebra.LaurentSeriesAtInfinity
      (CategoryTheory.BigradedDG.Morita.CohomologyEnd C i)}
    (h : ∀ g j, CategoryTheory.BigradedDG.Morita.Homogeneous
        (CategoryTheory.BigradedDG.Morita.denominatorDegree j) (v g j).val)
    (s : TraceVariable) (j : ℤ) : CategoryTheory.BigradedDG.Morita.Homogeneous
      (CategoryTheory.BigradedDG.Morita.denominatorDegree j) (signalSeries v s j).val := by
  unfold signalSeries
  induction signalExpr s generalizing j with
  | basic => exact h _ _
  | mul x y hx hy =>
    obtain ⟨_, bx⟩ := (PageSeries.evaluate v x).bound
    obtain ⟨_, by'⟩ := (PageSeries.evaluate v y).bound
    rw [PageSeries.evaluate, bx.mul_eq by']
    refine Submodule.sum_mem _ (fun k _ => ?_)
    rw [show CategoryTheory.BigradedDG.Morita.denominatorDegree j =
        CategoryTheory.BigradedDG.Morita.denominatorDegree k +
        CategoryTheory.BigradedDG.Morita.denominatorDegree
        (j-k) by rw [← bidegree_add, add_sub_cancel]]
    exact (hx _).mul (hy _)
  | halfSub x y hx hy =>
    exact ((hx j).sub (hy j)).smul _
  | constantCoeff x hx =>
    rw [PageSeries.evaluate, Algebra.LaurentSeriesAtInfinity.const_eq]
    split
    · subst j; exact hx _
    · exact CategoryTheory.BigradedDG.Morita.Homogeneous.zero

open Sweep.TraceVariable

structure CubicIdentities (t : TraceVariable → Algebra.LaurentSeriesAtInfinity A) : Prop where
  p_inverse : t p * t pinv = Algebra.LaurentSeriesAtInfinity.const (t .a 0 ^ 2)
  q_inverse : t q * t qinv = Algebra.LaurentSeriesAtInfinity.const (t .b 0 ^ 2)
  a_sq : t .a * t .a = t p * t (squaredTrace .a)
  b_sq : t .b * t .b = t q * t (squaredTrace .b)
  d_sq : t d * t d = t (squaredTrace .d)
  eqn :
    t p * (t q * (2 + t d)) =
      t q * (t .a * t .a) + t p * (t b * t b) + t c * t c - t .a * (t b * t c)

local instance : Finite TraceVariable := by
  classical
  have : Set.Finite (Set.univ : Set TraceVariable) :=
    Set.Finite.subset
      (Set.toFinite (↑({squaredTrace .a, squaredTrace .b, squaredTrace .d, .a, b, c, d, p, q, pinv, qinv} : Finset TraceVariable)))
      (fun x mem => by
        clear mem
        cases x
        case squaredTrace l => cases l <;> simp
        all_goals simp)
  exact Set.finite_univ_iff.mp this

lemma CubicIdentities.to_cubic {t : TraceVariable → Algebra.LaurentSeriesAtInfinity A}
    (h : CubicIdentities t) :
    FrickeRelations (fun s i => t s i) where
  boundedAbove := by
    choose n hn using fun s => (t s).bound
    obtain ⟨k, hk⟩ := (Set.finite_range n).bddAbove
    exact ⟨k, fun s i g => hn s ((hk (Set.mem_range_self s)).trans_lt g)⟩
  punit := congr_arg Algebra.LaurentSeriesAtInfinity.coeffFun h.p_inverse
  qunit := congr_arg Algebra.LaurentSeriesAtInfinity.coeffFun h.q_inverse
  asq := congr_arg Algebra.LaurentSeriesAtInfinity.coeffFun h.a_sq
  bsq := congr_arg Algebra.LaurentSeriesAtInfinity.coeffFun h.b_sq
  dsq := congr_arg Algebra.LaurentSeriesAtInfinity.coeffFun h.d_sq
  fricke := by
    have e := h.eqn
    rw [← map_ofNat (Algebra.LaurentSeriesAtInfinity.const (A := A))] at e
    exact congr_arg Algebra.LaurentSeriesAtInfinity.coeffFun e

lemma CubicIdentities.iff (f : A →ₐ[ℂ] B) (hf : Function.Injective f)
    {t : TraceVariable → Algebra.LaurentSeriesAtInfinity A} {u : TraceVariable →
        Algebra.LaurentSeriesAtInfinity B}
    (e : ∀ s, Algebra.LaurentSeriesAtInfinity.mapAlg f (t s) = u s) :
    CubicIdentities t ↔ CubicIdentities u := by
  have e2 (s) :
      Algebra.LaurentSeriesAtInfinity.mapAlg f (Algebra.LaurentSeriesAtInfinity.const (t s 0 ^ 2)) = Algebra.LaurentSeriesAtInfinity.const (u s 0 ^ 2) := by
    rw [← e, Algebra.LaurentSeriesAtInfinity.mapAlg_eq, ← map_pow]
    exact Algebra.LaurentSeriesAtInfinity.mapAlg_single ..
  have iff_form {C : Type} [Ring C] [_root_.Algebra ℂ C] (t : TraceVariable →
        Algebra.LaurentSeriesAtInfinity C) :
      CubicIdentities t ↔
      t p * t pinv = Algebra.LaurentSeriesAtInfinity.const (t .a 0 ^ 2) ∧
      t q * t qinv = Algebra.LaurentSeriesAtInfinity.const (t .b 0 ^ 2) ∧
      t .a * t .a = t p * t (squaredTrace .a) ∧
      t .b * t .b = t q * t (squaredTrace .b) ∧
      t d * t d = t (squaredTrace .d) ∧
      t p * (t q * (2 + t d)) =
        t q * (t .a * t .a) + t p * (t b * t b) + t c * t c - t .a * (t b * t c) :=
    ⟨fun ⟨m1, m2, m3, m4, m5, m6⟩ => ⟨m1, m2, m3, m4, m5, m6⟩, fun ⟨m1, m2, m3, m4, m5, m6⟩ => ⟨m1, m2, m3, m4, m5, m6⟩⟩
  rw [iff_form, iff_form]
  conv_lhs => simp only [← (Algebra.LaurentSeriesAtInfinity.mapAlg_injective f hf).eq_iff, map_mul, e2, map_sub,
    map_add, map_ofNat, e]

end Width.PageSeries

end

end OAI.Geometry.ExoticSphere

/-! `Denominator` algebra, including characterization on vacuum objects. -/

namespace OAI.Geometry.ExoticSphere

noncomputable section

namespace Width.PageSeries
open Sweep OAI.Algebra.BigradedComplex MvPolynomial

def weight (g : CoefficientIndex) := g.2.2

lemma weight_iff {x : PolynomialRing} {i} :
    HasWeight x i ↔ x.IsWeightedHomogeneous weight i := by
  simp only [HasWeight, IsWeightedHomogeneous, mem_support_iff,
    Finsupp.weight_apply, nsmul_eq_mul, Finsupp.sum, weight]

lemma denominator_one : Denominator 1 := by
  refine ⟨weight_iff.mpr ?_, 1, 0, ?_, ?_⟩
  · apply isWeightedHomogeneous_one
  · rw [map_one]; exact one_ne_zero
  · rw [map_one, pow_zero, mul_one, sub_self]; exact Ideal.zero_mem _

lemma denominator_mul {x y} (hx : Denominator x) (hy : Denominator y) :
    Denominator (x*y) := by
  obtain ⟨lx, r, n, hr, h⟩ := hx
  obtain ⟨ly, s, m, hs, k⟩ := hy
  refine ⟨weight_iff.mpr ((weight_iff.mp lx).mul (weight_iff.mp ly)),
    r*s, n+m, ?_, ?_⟩
  · rw [map_mul]; exact mul_ne_zero hr hs
  · rw [map_mul, pow_add, mul_mul_mul_comm]
    exact Ideal.mul_sub_mul_mem _ h k

section
variable {I} {A : CategoryTheory.BigradedDG.Morita.IndexedCategory I}

structure GradedRows (A : CategoryTheory.BigradedDG.Morita.IndexedCategory I) where
  row (i) : CoefficientMap (CategoryTheory.BigradedDG.Morita.CohomologyEnd A i)
  graded (i g) : CategoryTheory.BigradedDG.Morita.Homogeneous (CategoryTheory.BigradedDG.Morita.denominatorDegree (weight g)) (row i (X g)).val
  variable_commutesLocally (g i j) : A.LocallyNilpotentCommutator (row i (X g)).val (row j (X g)).val

lemma row_graded (f : GradedRows A) (i) {x n} (h : HasWeight x n) :
    CategoryTheory.BigradedDG.Morita.Homogeneous (CategoryTheory.BigradedDG.Morita.denominatorDegree
        n) (f.row i x).val := by
  rw [weight_iff] at h
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact CategoryTheory.BigradedDG.Morita.Homogeneous.zero
  | add _ _ _ _ hx hy => rw [map_add]; exact hx.add hy
  | monomial d r e =>
    subst n
    induction d using Finsupp.induction₂ with
    | zero =>
      rw [map_zero, show monomial 0 r = algebraMap ℂ PolynomialRing r from rfl,
        AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact (A.one_degree i).smul _
    | add_single g k d _ _ ih =>
      rw [monomial_add_single, map_mul, map_add, Finsupp.weight_single, bidegree_add]
      have eg :
          ∀ k : ℕ, CategoryTheory.BigradedDG.Morita.Homogeneous
            (CategoryTheory.BigradedDG.Morita.denominatorDegree (k • weight g))
            (f.row i (X g ^ k)).val := by
        intro l
        induction l with
        | zero => rw [zero_smul,pow_zero,map_one]; exact A.one_degree _
        | succ l e => rw [succ_nsmul,bidegree_add,pow_succ,map_mul]; exact e.mul (f.graded i g)
      exact ih.mul (eg k)

lemma GradedRows.commutesLocally (f : GradedRows A) (x i j) :
    A.LocallyNilpotentCommutator (f.row i x).val (f.row j x).val :=
  CategoryTheory.BigradedDG.Morita.LocalNilpotence.locallyNilpotentCommutator_polynomial _ _
    (fun g => f.variable_commutesLocally g i j) _

lemma GradedRows.ore (f : GradedRows A) :
    CategoryTheory.BigradedDG.Morita.OreSystem (Set.image (fun x i => f.row i x) {p | Denominator p}) where
  one_mem := ⟨1, denominator_one, funext (fun i => map_one (f.row i))⟩
  mul_mem := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x*y, denominator_mul hx hy, funext fun i => map_mul (f.row i) _ _⟩
  comm := by
    rintro _ _ ⟨x, _, rfl⟩ ⟨y, _, rfl⟩
    exact funext fun i => ((Commute.all x y).map (f.row i)).eq
  degree := by
    rintro _ ⟨x, ⟨h, _⟩, rfl⟩
    exact ⟨0, fun i => row_graded f i h⟩
  locallyNilpotent := by
    rintro _ ⟨x, _, rfl⟩
    exact f.commutesLocally x

end

variable {R : Type} [Ring R] [_root_.Algebra ℂ R]

structure ZeroCoeffRules (f : CoefficientMap R) : Prop where
  no_poles (g) : 0 < weight g → f (X g) = 0
  zeroCoeffRules_a (i) : f (X (i, .a, 0)) = f (tauX (i, .a) 0)
  zeroCoeffRules_b (i) : f (X (i, .b, 0)) = f (tauX (i, .b) 0)

abbrev includeTies : MvPolynomial BoundaryLoop ℂ →ₐ[ℂ] PolynomialRing :=
  rename fun t => tau t 0

abbrev zeroTieEval (f : CoefficientMap R) := f.comp includeTies

lemma zeroTieEval_X (f : CoefficientMap R) (t) : zeroTieEval f (X t) = f (tauX t 0) := by
  rw [zeroTieEval, AlgHom.comp_apply, includeTies, rename_X]

def tieProduct : MvPolynomial BoundaryLoop ℂ :=
  ∏ i : Handle, X (i, .a) * X (i, .b)

lemma tieProduct_ok : rename capIndex tieProduct ≠ 0 := by
  rw [tieProduct, map_prod]
  exact Finset.prod_ne_zero_iff.mpr (by
    intro i _
    rw [map_mul, rename_X, rename_X]
    exact mul_ne_zero (X_ne_zero _) (X_ne_zero _))

lemma ZeroCoeffRules.tieProduct_value {f : CoefficientMap R} (h : ZeroCoeffRules f) :
    zeroTieEval f tieProduct = f leader := by
  unfold leader tieProduct
  generalize (Finset.univ : Finset Handle) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s m ih =>
    rw [Finset.prod_insert m, Finset.prod_insert m,
      map_mul, map_mul, zeroTieEval_X, zeroTieEval_X, ih, map_mul, map_mul, h.zeroCoeffRules_a, h.zeroCoeffRules_b]

lemma denominator_tau (q : MvPolynomial BoundaryLoop ℂ) (h : rename capIndex q ≠ 0) :
    Denominator (includeTies q) := by
  refine ⟨weight_iff.mpr ?_, q, 0, h, ?_⟩
  · clear h
    induction q using MvPolynomial.induction_on with
    | C a =>
      rw [includeTies, rename_C]
      apply isWeightedHomogeneous_C
    | add _ _ hx hy => rw [map_add]; exact hx.add hy
    | mul_X _ t hx =>
      rw [map_mul]
      have ht : (includeTies (X t)).IsWeightedHomogeneous weight 0 := by
        rw [includeTies, rename_X]
        exact isWeightedHomogeneous_X _ _ _
      exact hx.mul ht
  · rw [pow_zero, mul_one]
    change includeTies q - includeTies q ∈ PositiveIdeal
    rw [sub_self]; exact PositiveIdeal.zero_mem

lemma ZeroCoeffRules.exact {f : CoefficientMap R} (h : ZeroCoeffRules f) :
    f '' {p | Denominator p} =
    zeroTieEval f '' {q | rename capIndex q ≠ 0} := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p, ⟨_, q, n, hq, e⟩, rfl⟩
    have le : PositiveIdeal ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      rintro _ ⟨g, hg, rfl⟩
      exact h.no_poles g hg
    have m : f (p - includeTies q * leader^n) = 0 := le e
    refine ⟨q * tieProduct^n, ?_, ?_⟩
    · change rename capIndex _ ≠ 0
      rw [map_mul, map_pow]
      exact mul_ne_zero hq (pow_ne_zero _ tieProduct_ok)
    · rw [map_sub, sub_eq_zero, map_mul, map_pow] at m
      rw [map_mul, map_pow, h.tieProduct_value]
      exact m.symm
  · rintro _ ⟨q, hq, rfl⟩
    exact ⟨includeTies q, denominator_tau q hq, rfl⟩

end Width.PageSeries

end

end OAI.Geometry.ExoticSphere
