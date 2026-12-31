module

public import OAI.AlgebraicGeometry.Langlands.Berk.ChartBasic
public import OAI.NumberTheory.Langlands.Study.StudyAlgebra
public import OAI.NumberTheory.Langlands.Study.Transport

/-! # The study of a curve chart -/

@[expose] public section

noncomputable section
open Topology Filter Set

namespace OAI.AlgebraicGeometry.Langlands.Berk

open NumberTheory.Langlands

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A : Type*} [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
  [Affinoid K A]

variable {x : Berk A} {y : BLine K} {f g : (A →ₐ[K] K) → K}

variable (K A) in
def evalAlg : Subalgebra K ((A →ₐ[K] K) → K) :=
  (AlgHom.pi id).range

/-- Uniform approximation by perfected fractions on a neighborhood. -/
def RegAt (x : Berk A) (f : (A →ₐ[K] K) → K) : Prop :=
  Study.ApproxAt (evalAlg K A) (x.cn K) f

def RegOn (S : Set (Berk A)) (f : (A →ₐ[K] K) → K) : Prop :=
  ∀ x ∈ S, RegAt x f

theorem RegAt.eval (a : A) : RegAt x (fun z : A →ₐ[K] K => z a) :=
  ⟨_, univ_mem, Study.PerfOn.approx (Study.perfOn_mem ⟨a, rfl⟩)⟩

theorem RegAt.congr (hf : RegAt x f) (h : f =ᶠ[x.cn K] g) : RegAt x g :=
  Study.ApproxAt.congr hf h

namespace Chart

variable (c : Chart K A)

def alg : Subalgebra K (K → K) :=
  (AlgHom.pi c.point).range

variable [IsAlgClosed K]

def study : Study K :=
  Study.ofAlgebra c.e.source c.alg c.e.open_source (by
    rintro y hy u ⟨a, rfl⟩
    exact ⟨_, (tendsto_eval_cn a).comp (c.tendsto_point hy)⟩)

theorem study_region : c.study.region = c.e.source := rfl

theorem regOn_eval (a : A) : c.study.RegOn c.e.source (fun z => c.point z a) :=
  Study.regOn_ofAlgebra_mem ⟨_, rfl⟩

theorem reg_iff (hy : y ∈ c.e.source) :
    RegAt (c.e y) f ↔ f ∘ c.point ∈ c.study.germ y := by
  unfold RegAt
  change _ ↔ (y ∈ c.e.source → Study.ApproxAt c.alg y.cn (f ∘ c.point))
  constructor
  · intro h _
    refine h.transport (c.tendsto_point hy) univ_mem ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact Study.PerfOn.approx (Study.perfOn_mem ⟨a, rfl⟩)
    · rintro _ ⟨a, rfl⟩
      exact ⟨‖a‖, fun z _ => (pt (c.point z)).le_norm a⟩
  · intro h
    have hx := c.e.map_source hy
    have ht := c.tendsto_coord hx
    rw [c.e.left_inv hy] at ht
    refine ((h hy).transport ht (c.target_cn hx) ?_ ?_).congr ?_
    · rintro _ ⟨a, rfl⟩
      refine (Study.perfOn_mem (A := evalAlg K A) (f := fun z => z a) ⟨a, rfl⟩).approx.congr ?_
      intro z hz
      change z a = c.point (c.coord z) a
      rw [c.point_coord hz]
    · rintro _ ⟨a, rfl⟩
      exact ⟨‖a‖, fun z _ => (pt (c.point _)).le_norm a⟩
    · filter_upwards [c.target_cn hx] with z hz
      simp [c.point_coord hz]

theorem regOn_of_regOn {T : Set (BLine K)} (ht : T ⊆ c.e.source)
    (hf : RegOn (c.e '' T) f) : c.study.RegOn T (f ∘ c.point) :=
  fun _ hy => (c.reg_iff (ht hy)).mp (hf _ (mem_image_of_mem _ hy))

end Chart

theorem RegAt.of_approx (h : ∀ ε : ℝ, 0 < ε →
    ∃ (g : (A →ₐ[K] K) → K) (m : ℕ) (a : A),
      (∀ z, g z ^ (ringExpChar K ^ m) = z a) ∧ ∀ z, dist (f z) (g z) ≤ ε) :
    RegAt x f := by
  refine ⟨_, univ_mem, fun ε hε => ?_⟩
  obtain ⟨g, m, a, hg, he⟩ := h ε hε
  refine ⟨g, ⟨m, (fun z => z a), ⟨a, rfl⟩, 1, one_mem _, 1, zero_lt_one, ?_⟩,
    fun z _ => he z⟩
  simp [hg]

theorem RegAt.comp [IsAlgClosed K] {B : Type*} [NormedCommRing B] [NormedAlgebra K B]
    [IsUltrametricDist B] [CompleteSpace B] [Affinoid K B] (g : A →ₐ[K] B)
    {x : Berk B} (hf : RegAt (map g x) f) :
    RegAt x (fun z => f (z.comp g)) := by
  refine Study.ApproxAt.transport hf (tendsto_comp_cn g x) univ_mem ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact Study.PerfOn.approx (Study.perfOn_mem ⟨g a, rfl⟩)
  · rintro _ ⟨a, rfl⟩
    exact ⟨‖a‖, fun z _ => (pt (z.comp g)).le_norm a⟩

end OAI.AlgebraicGeometry.Langlands.Berk
