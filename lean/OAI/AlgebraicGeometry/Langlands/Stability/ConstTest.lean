module

public import OAI.AlgebraicGeometry.Langlands.Stability.Frobenius
public import OAI.AlgebraicGeometry.Langlands.Stability.Pigment

/-! Frobenius-cartesian from residue basis. -/

@[expose] public section
noncomputable section
namespace OAI.AlgebraicGeometry.Langlands.Stability

open IntermediateField Module

open Submodule

variable {K D r : Type} [NormedField K] [NormedField D] [IsUltrametricDist D]
  [NormedAlgebra K D] [Field r] [Algebra r D] {p : ℕ}

def Represents.copier (h : Represents r D) : Res D →+* D :=
  (algebraMap r D).comp (RingEquiv.ofBijective h.faint.reduce
    ⟨h.faint.reduce.injective,h.faint.rep.mp h⟩).symm

lemma Represents.copy (h : Represents r D) (t : r) :
    h.copier (h.faint.reduce t) = algebraMap r D t :=
  congrArg _ ((RingEquiv.ofBijective h.faint.reduce _).symm_apply_apply t)

variable {E : Type} [NormedField E] [IsUltrametricDist E] [NormedAlgebra E D]
    (hp : 0 < p) (g : Powers p E D)
include hp g

lemma coeff (h : Represents r D) (v : Res E) :
    ∃ c : E, algebraMap E D c = h.copier (algebraMap (Res E) (Res D) v) := by
  obtain ⟨x,hx⟩ := exists_lift v
  obtain ⟨y,hy⟩ := g.root x
  obtain ⟨a,ha⟩ := lifts_of_mem (show ‖y‖ ≤ 1 by
    by_contra! q
    have : 1 < ‖y‖ ^ p := one_lt_pow₀ q hp.ne'
    rw [← norm_pow,← hy,norm_algebraMap'] at this
    exact hx.le.not_gt this)
  have t := hx.map D
  rw [hy] at t
  rw [t.unique (ha.pow _), map_pow]
  exact g.power _

variable [FiniteDimensional E D]

lemma lifted_span (h : Represents r D) {ι : Type} [Fintype ι]
    (b : Basis ι (Res E) (Res D))
    (gen : adjoin E (Set.range (algebraMap r D)) = ⊤) :
    ⊤ ≤ span E (Set.range fun i => h.copier (b i)) := by
  let S := (algebraMap r D).range.toSubmonoid
  have e := Algebra.adjoin_eq_span E (S : Set D)
  change adjoin E (S : Set D) = ⊤ at gen
  rw [adjoin_eq_top_iff.mp gen, Submonoid.closure_eq] at e
  rw [show (⊤ : Submodule E D) = _ from e]
  rw [span_le]
  rintro _ ⟨t,rfl⟩
  rw [← h.copy, ← b.sum_repr (h.faint.reduce t), map_sum]
  apply sum_mem
  intro i _
  obtain ⟨c,hc⟩ := coeff hp g h (b.repr (h.faint.reduce t) i)
  rw [Algebra.smul_def,map_mul, ← hc,← Algebra.smul_def]
  exact smul_mem _ _ (subset_span ⟨i,rfl⟩)

omit g
lemma ftest_const (h : Represents r D)
    (gen : ∀ A : IntermediateField K D, (∀ t, algebraMap r D t ∈ A) → A = ⊤) :
    FTest p K D := by
  intro E _ _ _ _ _ _ g
  let A := adjoin E (Set.range (algebraMap r D))
  have eq : A = ⊤ := by
    have t := gen (A.restrictScalars K) fun x => subset_adjoin E _ ⟨x,rfl⟩
    refine top_unique fun x _ => ?_
    change x ∈ A.restrictScalars K
    rw [t]
    trivial
  have := finite_res E D
  let b := finBasis (Res E) (Res D)
  exact cartesian_of_residue b.linearIndependent (finrank_le_of_span_eq_top
    (top_unique (lifted_span hp g h b eq)))


lemma ftest_smaller (h : Represents r D) (B : IntermediateField K D)
    (sub : ∀ x, algebraMap r D x ∈ B)
    (gen : ∀ A : IntermediateField K D, (∀ t, algebraMap r D t ∈ A) → B ≤ A) :
    FTest p K B := by
  let : Algebra r B := ((algebraMap r D).codRestrict _ sub).toAlgebra
  have hb : Represents r B := ⟨h.1,fun x hx => h.2 x hx⟩
  refine ftest_const hp hb fun A ha => ?_
  have e := gen (A.map B.val) fun t => ⟨_,ha t,rfl⟩
  refine top_unique fun x _ => ?_
  obtain ⟨y,hy,q⟩ := e x.property
  exact (show y = x from Subtype.ext q) ▸ hy
omit hp

lemma red_const [Fact p.Prime] [IsAlgClosed K] [CharP K p]
    {k : Type} [Field k] [Algebra k K] [Algebra k D] [IsScalarTower k K D]
    {R : IntermediateField k D} (h : Represents R D) (fg : R.FG)
    (hd : Dense (adjoin K (R : Set D) : Set D)) :
    Dense {t : D | Reduces p t} := by
  let B := adjoin K (R : Set D)
  have f : B.FG := by
    obtain ⟨s,hs⟩ := fg
    refine ⟨s,le_antisymm ((adjoin_le_iff).mpr ?_) ((adjoin_le_iff).mpr ?_)⟩
    · intro x hx
      apply subset_adjoin
      rw [← hs]
      exact subset_adjoin _ _ hx
    · change R ≤ (adjoin K _).restrictScalars k
      rw [← hs]
      exact adjoin_le_iff.mpr (subset_adjoin _ _)
  apply dense_reduces hd f
  exact ftest_smaller (Fact.out (p := p.Prime)).pos h B
    (fun x => subset_adjoin _ _ x.property)
    (fun A w => adjoin_le_iff.mpr (fun x hx => w ⟨x,hx⟩))

end OAI.AlgebraicGeometry.Langlands.Stability
