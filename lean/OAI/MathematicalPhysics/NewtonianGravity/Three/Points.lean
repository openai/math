module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.Local
public import OAI.MathematicalPhysics.NewtonianGravity.Three.PolyHam
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Tensor
import OAI.MathematicalPhysics.NewtonianGravity.FastNormed.Basic

/-!
# Point semantics of germs and polynomial Hamiltonians

In §CG a log on a widened index (say, including the state) should
occasionally really be regarded as a function of the extra index, for
example to reason about sparse support or compare sums using exact
privacy. We evaluate a germ at an index and point, getting an analytic
germ at that point. This semantics reflects equality (if eventual), and
the expected algebraic identities hold eventually.

As a convenience the point semantics maps are chosen *globally*
real-linear: simply choose on a basis, extend, and verify correctness
by linearity.

This file also extends `reidx` and `aggregate` to polynomial Hamiltonians
and gives a `scale` operation.
-/

@[expose] public section
noncomputable section
open Filter Topology Asymptotics

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open scoped FastNormed

variable {ι κ : Type} {l : Filter ι} {u : Filter κ} {ρ : κ → ι}
  {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {S : Set E} {T : Set F}

namespace ADom

/-- Germ domain at a single point. -/
def point {X : Type} [TopologicalSpace X] (x : X) : ADom Unit X where
  filter := map (fun y => ((), y)) (𝓝 x)
  thick := by
    intro P h
    rw [eventually_map] at h ⊢
    exact h.eventually_nhds

theorem eventually_point {X : Type} [TopologicalSpace X] {x : X} {P : Unit × X → Prop} :
    (∀ᶠ z in (point x).filter, P z) ↔ ∀ᶠ y in 𝓝 x, P ((), y) :=
  eventually_map

end ADom

namespace AGerm

variable {d : ADom ι E}

open Module

/-- Point semantics: eventually agrees with the germ of any representative. -/
@[no_expose] def pt (i : ι) (x : E) :
    AGerm d F →ₗ[ℝ] AGerm (.point x) F :=
  let b := Basis.ofVectorSpace ℝ (AGerm d F)
  b.constr ℝ fun j => safe (fun _ => (b j).rep i)

private theorem exists_pt_rep (a : AGerm d F) :
    ∃ f, a.Rep f ∧ ∀ᶠ z in d.filter, (pt z.1 z.2 a).Rep (fun _ => f z.1) := by
  let b := Basis.ofVectorSpace ℝ (AGerm d F)
  have ha : a ∈ Submodule.span ℝ (Set.range b) := b.span_eq.symm ▸ Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨j, rfl⟩ := hm
    refine ⟨_, (b j).rep_ok, (d.thick (b j).analytic_rep).mono fun z hz => ?_⟩
    rw [pt, Basis.constr_basis]
    exact safe_rep (ADom.eventually_point.mpr hz)
  | zero =>
    exact ⟨_, zero_rep, .of_forall fun z => by rw [map_zero]; exact zero_rep⟩
  | add _ _ _ _ h h' =>
    obtain ⟨_, hf, h⟩ := h
    obtain ⟨_, hg, h'⟩ := h'
    exact ⟨_, hf.add hg, h.mp (h'.mono fun _ h₂ h₁ => by rw [map_add]; exact h₁.add h₂)⟩
  | smul c _ _ h =>
    obtain ⟨_, hf, h⟩ := h
    exact ⟨_, hf.const_smul c, h.mono fun _ h => by rw [map_smul]; exact h.const_smul c⟩

theorem Rep.pt {a : AGerm d F} {f} (h : a.Rep f) :
    ∀ᶠ z in d.filter, (pt z.1 z.2 a).Rep (fun _ => f z.1) := by
  obtain ⟨_, hf, h'⟩ := exists_pt_rep a
  filter_upwards [h', d.thick (hf.eventually h)] with z hz e
  exact hz.congr (ADom.eventually_point.mpr e)

theorem pt_ext {a b : AGerm d F}
    (h : ∀ᶠ z in d.filter, pt z.1 z.2 a = pt z.1 z.2 b) : a = b := by
  apply AGerm.ext
  filter_upwards [a.rep_ok.pt, b.rep_ok.pt, h] with z ha hb e
  exact (ADom.eventually_point.mp ((ha.iff hb).mp e)).self_of_nhds

theorem pt_const (c : ι → F) :
    ∀ᶠ z in d.filter,
      pt z.1 z.2 (const c : AGerm d F) = const (fun _ => c z.1) :=
  (const_rep c).pt.mono fun _ h => h.eq' (const_rep _)

variable {R : Type} [NormedCommRing R] [NormedAlgebra ℝ R]

theorem pt_one :
    ∀ᶠ z in d.filter, pt z.1 z.2 (1 : AGerm d R) = 1 :=
  one_rep.pt.mono fun _ h => h.eq' one_rep

theorem pt_mul (a b : AGerm d R) :
    ∀ᶠ z in d.filter,
      pt z.1 z.2 (a * b) = pt z.1 z.2 a * pt z.1 z.2 b := by
  filter_upwards [(a.rep_ok.mul b.rep_ok).pt, a.rep_ok.pt, b.rep_ok.pt] with z h ha hb
  exact h.eq' (ha.mul hb)

theorem pt_pow (a : AGerm d R) (n : ℕ) :
    ∀ᶠ z in d.filter, pt z.1 z.2 (a ^ n) = pt z.1 z.2 a ^ n := by
  filter_upwards [(a.rep_ok.pow n).pt, a.rep_ok.pt] with z h ha
  exact h.eq' (ha.pow n)

/-- Naturality under reindexing. -/
theorem pt_reidx (h : Tendsto ρ u l) (a : LGerm l S F) :
    ∀ᶠ z in (ADom.local u S).filter,
      pt z.1 z.2 (a.reidx h) = pt (ρ z.1) z.2 a := by
  filter_upwards [(a.rep_ok.reidx h).pt, (ADom.tendsto_local_reindex h).eventually a.rep_ok.pt]
    with z h₁ h₂
  exact h₁.eq' h₂

private theorem rep_finite_sum {K : Type} (s : Finset K) {a : K → AGerm d F}
    {f : K → ι → E → F} (h : ∀ j, (a j).Rep (f j)) :
    (∑ j ∈ s, a j).Rep (fun i x => ∑ j ∈ s, f j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact zero_rep
  | insert _ _ hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _).add ih

theorem pt_aggregate (J : ι → Type) [∀ i, Fintype (J i)] (w : ι → ℝ)
    (a : LGerm (widen l J) S F) :
    ∀ᶠ z in (ADom.local l S).filter,
      pt z.1 z.2 (a.aggregate J w) =
        w z.1 • ∑ j : J z.1, pt ⟨z.1, j⟩ z.2 a := by
  filter_upwards [(a.rep_ok.aggregate J w).pt, ADom.eventually_local_widen.mp a.rep_ok.pt]
    with z h₁ h₂
  exact h₁.eq' ((rep_finite_sum _ h₂).const_smul _)

end AGerm

namespace Tensor

/-- Reindexing a tensor. -/
def reidx (h : Tendsto ρ u l) (π : Tensor (ADom.local l S)) :
    Tensor (ADom.local u S) :=
  mkOf _ _ (π.tensor.rep_ok.reidx h) ((ADom.tendsto_local_reindex h).eventually π.poiss)

variable (π : Tensor (ADom.local l S))

theorem reidx_tensor (h : Tendsto ρ u l) : (π.reidx h).tensor = π.tensor.reidx h := rfl

theorem reidx_id : π.reidx tendsto_id = π := ext (AGerm.reidx_id _)

theorem reidx_comp {ν : Type} {v : Filter ν} {σ : ν → κ}
    (h : Tendsto ρ u l) (k : Tendsto σ v u) :
    (π.reidx h).reidx k = π.reidx (h.comp k) :=
  ext (AGerm.reidx_comp h k _)

theorem reidx_ham (h : Tendsto ρ u l) (a : LGerm l S ℝ) :
    (π.ham a).reidx h = (π.reidx h).ham (a.reidx h) := by
  change (π.tensor.app a.der).reidx h = _
  rw [AGerm.reidx_app, AGerm.reidx_der]
  rfl

theorem reidx_pb (h : Tendsto ρ u l) (a b : LGerm l S ℝ) :
    (π.pb a b).reidx h = (π.reidx h).pb (a.reidx h) (b.reidx h) := by
  change (a.dir (π.ham b)).reidx h = _
  rw [AGerm.reidx_dir, π.reidx_ham]
  rfl

variable {d : ADom ι E}

/-- Tensor at a point (with fallback if the representative fails). -/
@[no_expose] def pt (i : ι) (x : E) (t : Tensor d) : Tensor (.point x) :=
  safe (fun _ => t.tensor.rep i)

theorem pt_tensor (t : Tensor d) :
    ∀ᶠ z in d.filter,
      (t.pt z.1 z.2).tensor = AGerm.pt z.1 z.2 t.tensor := by
  filter_upwards [t.tensor.rep_ok.pt, d.thick t.poiss] with z h₁ h₂
  exact (safe_rep h₁.analytic (ADom.eventually_point.mpr h₂)).eq' h₁

theorem pt_reidx (h : Tendsto ρ u l) :
    ∀ᶠ z in (ADom.local u S).filter,
      (π.reidx h).pt z.1 z.2 = π.pt (ρ z.1) z.2 := by
  filter_upwards [(π.reidx h).pt_tensor, AGerm.pt_reidx h π.tensor,
    (ADom.tendsto_local_reindex h).eventually π.pt_tensor] with z h₁ h₂ h₃
  exact ext ((h₁.trans h₂).trans h₃.symm)

theorem pt_pb (t : Tensor d) (a b : AGerm d ℝ) :
    ∀ᶠ z in d.filter,
      AGerm.pt z.1 z.2 (t.pb a b) =
        (t.pt z.1 z.2).pb (AGerm.pt z.1 z.2 a) (AGerm.pt z.1 z.2 b) := by
  filter_upwards [(t.tensor.rep_ok.pb a.rep_ok b.rep_ok).pt,
    t.pt_tensor, t.tensor.rep_ok.pt, a.rep_ok.pt, b.rep_ok.pt] with z h e ht ha hb
  rw [← e] at ht
  exact h.eq' (ht.pb ha hb)

end Tensor

namespace PolyHam

open MvPolynomial

variable {n : ℕ}

/-! ## Reindexing -/

section

variable (h : Tendsto ρ u l)

def reidxHom : PolyHam n (LGerm l S ℝ) →ₐ[ℝ] PolyHam n (LGerm u S ℝ) :=
  mapAlgHom (AGerm.reidxHom h)

/-- Reindex polynomial coefficients. -/
def reidx (p : PolyHam n (LGerm l S ℝ)) : PolyHam n (LGerm u S ℝ) :=
  reidxHom h p

variable (p q : PolyHam n (LGerm l S ℝ)) (a : LGerm l S ℝ)

theorem reidxHom_apply : reidxHom h p = p.reidx h := rfl

theorem reidx_eq_map : p.reidx h = MvPolynomial.map (AGerm.reidxHom h).toRingHom p := rfl

theorem coeff_reidx (m) : (p.reidx h).coeff m = (p.coeff m).reidx h :=
  coeff_map _ _ _

theorem reidx_C : reidx h (C a : PolyHam n _) = C (a.reidx h) := map_C _ _

theorem reidx_monomial (m : Index n) :
    reidx h (monomial m a) = monomial m (a.reidx h) :=
  map_monomial _ _ _

theorem reidx_zero : reidx h (0 : PolyHam n (LGerm l S ℝ)) = 0 :=
  map_zero (reidxHom (n := n) (S := S) h)

theorem reidx_add : reidx h (p + q) = p.reidx h + q.reidx h :=
  map_add (reidxHom h) p q

theorem reidx_neg : reidx h (-p) = -(p.reidx h) :=
  map_neg (reidxHom h) p

theorem reidx_sub : reidx h (p - q) = p.reidx h - q.reidx h :=
  map_sub (reidxHom h) p q

theorem reidx_mul : reidx h (p * q) = p.reidx h * q.reidx h :=
  map_mul (reidxHom h) p q

theorem reidx_const_smul (r : ℝ) : reidx h (r • p) = r • p.reidx h :=
  map_smul (reidxHom h) r p

theorem reidx_smul : reidx h (a • p) = a.reidx h • p.reidx h := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_reidx, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_smul,
    Finsupp.smul_apply, coeff_reidx]
  exact AGerm.reidx_mul h _ _

theorem support_reidx_subset : (p.reidx h).support ⊆ p.support :=
  support_map_subset _ _

theorem reidx_pb (π : Tensor (ADom.local l S)) (p q : PolyHam n (LGerm l S ℝ)) :
    letI := π.poisson
    letI := (π.reidx h).poisson
    reidx h (pb p q) = pb (p.reidx h) (q.reidx h) :=
  letI := π.poisson
  letI := (π.reidx h).poisson
  map_pb (AGerm.reidxHom h).toRingHom (π.reidx_pb h) _ _

end

theorem reidx_id (p : PolyHam n (LGerm l S ℝ)) : p.reidx tendsto_id = p :=
  MvPolynomial.ext _ _ fun m => (coeff_reidx _ _ m).trans (AGerm.reidx_id _)

theorem reidx_comp {ν : Type} {v : Filter ν} {σ : ν → κ}
    (h : Tendsto ρ u l) (k : Tendsto σ v u) (p : PolyHam n (LGerm l S ℝ)) :
    (p.reidx h).reidx k = p.reidx (h.comp k) :=
  MvPolynomial.ext _ _ fun _ => by rw [coeff_reidx, coeff_reidx, coeff_reidx, AGerm.reidx_comp]

theorem totalDegree_reidx_le (h : Tendsto ρ u l) (p : PolyHam n (LGerm l S ℝ)) :
    (p.reidx h).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_reidx_subset h p)

/-! ## Lifting a linear map coefficientwise -/

section
variable {R R' : Type} [CommRing R] [CommRing R'] [Module ℝ R] [Module ℝ R']
    (f : R →ₗ[ℝ] R')

private def mapCoeff : PolyHam n R →ₗ[ℝ] PolyHam n R' where
  toFun := AddMonoidAlgebra.map f.toAddMonoidHom
  map_add' := AddMonoidAlgebra.map_add _
  map_smul' c p := MvPolynomial.ext _ _ fun m => by
    rw [coeff_addMonoidAlgebraMap, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_addMonoidAlgebraMap]
    exact map_smul f c _

private theorem coeff_mapCoeff (p : PolyHam n R) (m) :
    (mapCoeff (n := n) f p).coeff m = f (p.coeff m) :=
  coeff_addMonoidAlgebraMap f.toAddMonoidHom p m

private theorem support_mapCoeff (p : PolyHam n R) :
    (mapCoeff (n := n) f p).support ⊆ p.support :=
  fun _ hm => mem_support_iff.mpr fun e => mem_support_iff.mp hm (by
    rw [coeff_mapCoeff, e, map_zero])

private theorem mapCoeff_monomial (m : Index n) (a : R) :
    mapCoeff (n := n) f (monomial m a) = monomial m (f a) :=
  MvPolynomial.ext _ _ fun _ => by
    rw [coeff_mapCoeff, coeff_monomial, coeff_monomial]
    split
    · rfl
    · exact map_zero _

end

/-! ## Aggregation -/

section
variable (J : ι → Type) [∀ i, Fintype (J i)] (w : ι → ℝ)

@[no_expose] def aggregateL :
    PolyHam n (LGerm (widen l J) S ℝ) →ₗ[ℝ] PolyHam n (LGerm l S ℝ) :=
  mapCoeff (AGerm.aggregateL J w (F := ℝ))

/-- Aggregate coefficientwise. -/
def aggregate (p : PolyHam n (LGerm (widen l J) S ℝ)) : PolyHam n (LGerm l S ℝ) :=
  aggregateL J w p

variable (p q : PolyHam n (LGerm (widen l J) S ℝ))

theorem aggregateL_apply : aggregateL J w p = p.aggregate J w := rfl

theorem coeff_aggregate (m) :
    (p.aggregate J w).coeff m = (p.coeff m).aggregate J w :=
  coeff_mapCoeff (AGerm.aggregateL J w (F := ℝ)) p m

theorem support_aggregate_subset : (p.aggregate J w).support ⊆ p.support :=
  support_mapCoeff (AGerm.aggregateL J w (F := ℝ)) p

theorem totalDegree_aggregate_le : (p.aggregate J w).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_aggregate_subset J w p)

theorem aggregate_monomial (m : Index n) (a : LGerm (widen l J) S ℝ) :
    aggregate J w (monomial m a) = monomial m (a.aggregate J w) :=
  mapCoeff_monomial (AGerm.aggregateL J w (F := ℝ)) m a

theorem aggregate_zero :
    aggregate J w (0 : PolyHam n (LGerm (widen l J) S ℝ)) = 0 :=
  map_zero (aggregateL (n := n) (l := l) (S := S) J w)

theorem aggregate_add :
    aggregate J w (p + q) = p.aggregate J w + q.aggregate J w :=
  map_add (aggregateL J w) p q

theorem aggregate_sub :
    aggregate J w (p - q) = p.aggregate J w - q.aggregate J w :=
  map_sub (aggregateL J w) p q

theorem aggregate_smul (a : LGerm l S ℝ) :
    aggregate J w (a.reidx (tendsto_widen_fst (J := J)) • p) = a • p.aggregate J w :=
  MvPolynomial.ext _ _ fun _ => by
    rw [coeff_aggregate, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, coeff_aggregate]
    exact AGerm.aggregate_mul_right _ _ _ _

theorem aggregate_scale (v : ι → ℝ) :
    p.aggregate J (v * w) = (AGerm.const v : LGerm l S ℝ) • p.aggregate J w :=
  MvPolynomial.ext _ _ fun _ => by
    rw [coeff_aggregate, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, coeff_aggregate]
    exact AGerm.aggregate_scale ..

theorem reidx_aggregate (h : Tendsto ρ u l) :
    (p.aggregate J w).reidx h =
      (p.reidx (tendsto_widen_map h)).aggregate (fun i => J (ρ i)) (fun i => w (ρ i)) :=
  MvPolynomial.ext _ _ fun _ => by
    rw [coeff_reidx, coeff_aggregate, coeff_aggregate, coeff_reidx, AGerm.reidx_aggregate]

end

/-! ## Point semantics -/

variable {d : ADom ι E}

/-- Evaluate at index and point, coefficientwise. -/
@[no_expose] def pt (i : ι) (x : E) :
    PolyHam n (AGerm d ℝ) →ₗ[ℝ] PolyHam n (AGerm (.point x) ℝ) :=
  mapCoeff (AGerm.pt i x)

variable (p q : PolyHam n (AGerm d ℝ))

section
variable (i : ι) (x : E)

theorem coeff_pt (m) : (pt i x p).coeff m = AGerm.pt i x (p.coeff m) :=
  coeff_mapCoeff (AGerm.pt i x (F := ℝ)) _ _

theorem pt_monomial (m : Index n) (a : AGerm d ℝ) :
    pt i x (monomial m a) = monomial m (AGerm.pt i x a) :=
  mapCoeff_monomial (AGerm.pt i x (F := ℝ)) m _

theorem pt_C (a : AGerm d ℝ) :
    pt i x (C a : PolyHam n _) = C (AGerm.pt i x a) :=
  pt_monomial i x 0 a

end

theorem pt_ext {p q : PolyHam n (AGerm d ℝ)}
    (h : ∀ᶠ z in d.filter, pt z.1 z.2 p = pt z.1 z.2 q) : p = q :=
  MvPolynomial.ext _ _ fun _ =>
    AGerm.pt_ext (h.mono fun _ hz => by rw [← coeff_pt, hz, coeff_pt])

theorem pt_reidx (h : Tendsto ρ u l) (p : PolyHam n (LGerm l S ℝ)) :
    ∀ᶠ z in (ADom.local u S).filter,
      pt z.1 z.2 (p.reidx h) = pt (ρ z.1) z.2 p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    exact (AGerm.pt_reidx h a).mono fun _ e => by
      rw [reidx_monomial, pt_monomial, pt_monomial, e]
  | add _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with z h₁ h₂
    rw [reidx_add, map_add, map_add, h₁, h₂]

theorem pt_aggregate (J : ι → Type) [∀ i, Fintype (J i)] (w : ι → ℝ)
    (p : PolyHam n (LGerm (widen l J) S ℝ)) :
    ∀ᶠ z in (ADom.local l S).filter,
      pt z.1 z.2 (p.aggregate J w) =
        w z.1 • ∑ j : J z.1, pt ⟨z.1, j⟩ z.2 p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m a =>
    exact (AGerm.pt_aggregate J w a).mono fun _ e => by
      simp only [aggregate_monomial, pt_monomial]
      rw [e, ← smul_monomial, map_sum]
  | add _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with z h₁ h₂
    simp only [aggregate_add, map_add, Finset.sum_add_distrib, smul_add, h₁, h₂]

theorem pt_mul :
    ∀ᶠ z in d.filter, pt z.1 z.2 (p * q) = pt z.1 z.2 p * pt z.1 z.2 q := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with z h₁ h₂
    rw [add_mul, map_add, map_add, h₁, h₂, add_mul]
  | monomial _ a =>
    induction q using MvPolynomial.induction_on' with
    | add _ _ h₁ h₂ =>
      filter_upwards [h₁, h₂] with z h₁ h₂
      rw [mul_add, map_add, map_add, h₁, h₂, mul_add]
    | monomial _ b =>
      exact (AGerm.pt_mul a b).mono fun _ e => by
        rw [monomial_mul_monomial, pt_monomial, pt_monomial, pt_monomial, e, monomial_mul_monomial]

theorem pt_smul (a : AGerm d ℝ) :
    ∀ᶠ z in d.filter, pt z.1 z.2 (a • p) = AGerm.pt z.1 z.2 a • pt z.1 z.2 p :=
  (pt_mul (C a) p).mono fun _ e => by
    rw [smul_eq_C_mul, e, pt_C, smul_eq_C_mul]

theorem pt_pderiv (i : ι) (x : E) (j : Axis n) :
    pt i x (pderiv j p) = pderiv j (pt i x p) := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]
  | monomial =>
    rw [pderiv_monomial, pt_monomial, pt_monomial, pderiv_monomial,
      ← nsmul_eq_mul', map_nsmul, nsmul_eq_mul']

private theorem pt_pbPair :
    ∀ᶠ z in d.filter,
      pt z.1 z.2 (∑ j, pbPair p q j) =
        ∑ j, pbPair (pt z.1 z.2 p) (pt z.1 z.2 q) j := by
  have e (j : Fin n) :
      ∀ᶠ z in d.filter, pt z.1 z.2 (pbPair p q j) =
        pbPair (pt z.1 z.2 p) (pt z.1 z.2 q) j := by
    filter_upwards [pt_mul (pderiv (.inl j) p) (pderiv (.inr j) q),
      pt_mul (pderiv (.inr j) p) (pderiv (.inl j) q)] with z h₁ h₂
    simp only [pbPair, map_sub, h₁, h₂, pt_pderiv]
  exact (eventually_all.mpr e).mono fun _ h =>
    (map_sum ..).trans (Finset.sum_congr rfl fun j _ => h j)

open Poisson in
theorem pt_pb (π : Tensor d) (p q : PolyHam n (AGerm d ℝ)) :
    letI := π.poisson
    ∀ᶠ z in d.filter,
      letI := (π.pt z.1 z.2).poisson
      pt z.1 z.2 (pb p q) = pb (pt z.1 z.2 p) (pt z.1 z.2 q) := by
  let := π.poisson
  induction p using MvPolynomial.induction_on' with
  | add _ _ h₁ h₂ =>
    filter_upwards [h₁, h₂] with z h₁ h₂
    let := (π.pt z.1 z.2).poisson
    rw [add_pb, map_add, map_add, h₁, h₂, add_pb]
  | monomial m a =>
    induction q using MvPolynomial.induction_on' with
    | add _ _ h₁ h₂ =>
      filter_upwards [h₁, h₂] with z h₁ h₂
      let := (π.pt z.1 z.2).poisson
      rw [pb_add, map_add, map_add, h₁, h₂, pb_add]
    | monomial j b =>
      filter_upwards [π.pt_pb a b, pt_pbPair (monomial m a) (monomial j b)] with z h e
      let := (π.pt z.1 z.2).poisson
      rw [pb_def, pb_def, map_add, e, pt_monomial, pt_monomial, pbBase_mono, pbBase_mono,
        pt_monomial]
      exact congrArg (fun c => monomial (m + j) c + _) h

end PolyHam
end OAI.MathematicalPhysics.NewtonianGravity.Three

/-! ## Scaling polynomial Hamiltonians by index scalars -/
namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter

variable {ι κ E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {d : ADom ι E} {l : Filter ι} {u : Filter κ} {ρ : κ → ι} {S : Set E}

namespace AGerm

variable {F R : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedCommRing R] [NormedAlgebra ℝ R]

theorem const_zero : const 0 = (0 : AGerm d F) := rfl

theorem const_one : const 1 = (1 : AGerm d R) := rfl

theorem const_add (a b : ι → F) : const (a + b) = (const a : AGerm d F) + const b :=
  rfl

theorem const_neg (a : ι → F) : const (-a) = -(const a : AGerm d F) :=
  rfl

theorem const_sub (a b : ι → F) : const (a - b) = (const a : AGerm d F) - const b :=
  rfl

theorem const_mul (a b : ι → R) : const (a * b) = (const a : AGerm d R) * const b :=
  rfl

theorem const_smul [Module R F] [IsBoundedSMul R F] [IsScalarTower ℝ R F]
    (r : ι → R) (a : ι → F) :
    (const (r • a) : AGerm d F) = (const r : AGerm d R) • const a :=
  rfl

theorem const_const_smul (r : ℝ) (a : ι → F) :
    const (r • a) = r • (const a : AGerm d F) :=
  rfl

theorem const_const (r : ℝ) : const (fun _ => r) = algebraMap ℝ (AGerm d ℝ) r :=
  rfl

theorem const_congr' {a b : ι → F} (h : ∀ᶠ z in d.filter, a z.1 = b z.1) :
    (const a : AGerm d F) = const b :=
  (const_rep a).eq (const_rep b) h

theorem const_congr {a b : ι → F} (h : a =ᶠ[l] b) :
    (const a : LGerm l S F) = const b :=
  const_congr' (ADom.tendsto_local_fst.eventually h)

end AGerm

open AGerm (const)

theorem Tensor.pb_const (π : Tensor d) (a : AGerm d ℝ) (r : ι → ℝ) :
    π.pb a (const r) = 0 := by
  rw [π.pb_eq, π.act_eq, π.ham_const, AGerm.dir_zero]

theorem Tensor.const_pb (π : Tensor d) (r : ι → ℝ) (a : AGerm d ℝ) :
    π.pb (const r) a = 0 := by
  rw [π.pb_eq, π.act_eq, AGerm.const_dir]

namespace PolyHam
open MvPolynomial

variable {n : ℕ} (r t : ι → ℝ) (H K : PolyHam n (AGerm d ℝ))

def scale (r : ι → ℝ) (H : PolyHam n (AGerm d ℝ)) : PolyHam n (AGerm d ℝ) :=
  (const r : AGerm d ℝ) • H

theorem zero_scale : H.scale 0 = 0 := by rw [scale, AGerm.const_zero, zero_smul]

theorem one_scale : H.scale 1 = H := by rw [scale, AGerm.const_one, one_smul]

theorem scale_zero : scale r (0 : PolyHam n (AGerm d ℝ)) = 0 := smul_zero _

theorem scale_add : scale r (H + K) = H.scale r + K.scale r := smul_add ..

theorem scale_neg : scale r (-H) = -(H.scale r) := smul_neg ..

theorem scale_sub : scale r (H - K) = H.scale r - K.scale r := smul_sub ..

theorem add_scale : H.scale (r + t) = H.scale r + H.scale t := by
  rw [scale, AGerm.const_add, add_smul]; rfl

theorem neg_scale : H.scale (-r) = -(H.scale r) := by
  rw [scale, AGerm.const_neg, neg_smul]; rfl

theorem sub_scale : H.scale (r - t) = H.scale r - H.scale t := by
  rw [scale, AGerm.const_sub, sub_smul]; rfl

theorem mul_scale : H.scale (r * t) = (H.scale t).scale r := by
  rw [scale, AGerm.const_mul, mul_smul]; rfl

theorem scale_const (c : ℝ) : H.scale (fun _ => c) = c • H := by
  rw [scale, AGerm.const_const, algebraMap_smul]

theorem totalDegree_scale_le : (H.scale r).totalDegree ≤ H.totalDegree :=
  totalDegree_smul_le ..

theorem coeff_scale (m) : (H.scale r).coeff m = const r * H.coeff m := by
  rw [scale, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]

theorem ncoeff_scale (s : (AGerm d ℝ)ˣ) (m) :
    ncoeff s m (H.scale r) = const r * ncoeff s m H :=
  map_smul ..

theorem scale_rat_smul (q : ℚ) : scale r (q • H) = q • H.scale r :=
  smul_comm ..

theorem scale_sum {A : Type} (s : Finset A) (p : A → PolyHam n (AGerm d ℝ)) :
    scale r (∑ i ∈ s, p i) = ∑ i ∈ s, (p i).scale r :=
  Finset.smul_sum

theorem scale_eq_C_mul : H.scale r = C (const r) * H :=
  smul_eq_C_mul ..

theorem pt_scale : ∀ᶠ z in d.filter,
    pt z.1 z.2 (H.scale r) = r z.1 • pt z.1 z.2 H := by
  filter_upwards [pt_smul H (const r), AGerm.pt_const (d := d) r] with z h e
  rw [scale, h, e, ← scale_const]
  rfl

theorem scale_congr (H : PolyHam n (LGerm l S ℝ)) {r t : ι → ℝ} (e : r =ᶠ[l] t) :
    H.scale r = H.scale t := by rw [scale, scale, AGerm.const_congr e]

theorem reidx_scale (h : Tendsto ρ u l) (r : ι → ℝ) (H : PolyHam n (LGerm l S ℝ)) :
    (H.scale r).reidx h = (H.reidx h).scale (r ∘ ρ) := by
  rw [scale, scale, reidx_smul, AGerm.reidx_const]

theorem scale_aggregate (J : ι → Type) [∀ i, Fintype (J i)] (w r : ι → ℝ)
    (H : PolyHam n (LGerm (widen l J) S ℝ)) :
    (H.aggregate J w).scale r = H.aggregate J (r * w) :=
  (aggregate_scale ..).symm

theorem aggregate_scale_fst (J : ι → Type) [∀ i, Fintype (J i)] (w r : ι → ℝ)
    (H : PolyHam n (LGerm (widen l J) S ℝ)) :
    (H.scale (r ∘ Sigma.fst)).aggregate J w = (H.aggregate J w).scale r := by
  rw [scale, ← AGerm.reidx_const (l := l) tendsto_widen_fst, aggregate_smul]
  rfl

open Poisson

theorem C_const_pb (π : Tensor d) (r : ι → ℝ) (H : PolyHam n (AGerm d ℝ)) :
    letI := π.poisson
    pb (C (const r)) H = 0 := by
  let := π.poisson
  induction H using induction_on' with
  | monomial m a =>
      have h : pb (const r) a = 0 := π.const_pb ..
      rw [pb_C_monomial, h, map_zero]
  | add _ _ h g => rw [pb_add, h, g, add_zero]

theorem scale_pb (π : Tensor d) (r : ι → ℝ) (H K : PolyHam n (AGerm d ℝ)) :
    letI := π.poisson
    pb (H.scale r) K = scale r (pb H K) := by
  let := π.poisson
  rw [scale_eq_C_mul, mul_pb, C_const_pb, zero_mul, add_zero, scale_eq_C_mul]

theorem pb_scale (π : Tensor d) (H : PolyHam n (AGerm d ℝ))
    (r : ι → ℝ) (K : PolyHam n (AGerm d ℝ)) :
    letI := π.poisson
    pb H (K.scale r) = scale r (pb H K) := by
  let := π.poisson
  rw [← pb_skew, scale_pb, ← scale_neg, pb_skew]

theorem pbIter_scale (π : Tensor d) (k : ℕ) (H : PolyHam n (AGerm d ℝ))
    (r : ι → ℝ) (K : PolyHam n (AGerm d ℝ)) :
    letI := π.poisson
    pbIter k H (K.scale r) = scale r (pbIter k H K) := by
  let := π.poisson
  induction k with
  | zero => rfl
  | succ k ih => rw [pbIter_succ, ih, pb_scale, pbIter_succ]

theorem pbExp_scale (π : Tensor d) (k : ℕ) (H : PolyHam n (AGerm d ℝ))
    (r : ι → ℝ) (K : PolyHam n (AGerm d ℝ)) :
    letI := π.poisson
    pbExp k H (K.scale r) = scale r (pbExp k H K) := by
  simp only [pbExp_def, pbIter_scale, scale_sum, scale_rat_smul]

end PolyHam
end OAI.MathematicalPhysics.NewtonianGravity.Three
