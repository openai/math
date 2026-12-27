module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSDSpec.Trace.Template.Descend
import Mathlib.RingTheory.LocalRing.Module


@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open Filter Topology NumberField
open Function Set

open Matrix Module

namespace BSDSpec.Trace.Template

open BSD BSD.P7
open scoped Abelian

variable {ℓ : Nat.Primes} {Γ E : Type} [Algebra ℚ_[ℓ] ℂ]
  [Group Γ] [TopologicalSpace Γ] [Field E] [NumberField E] [Places E]

section Lattice

variable {A I X : Type} [CommRing A] [Fintype I] [DecidableEq I]

/-- Coordinates in an actual sample basis of a full lattice. -/
structure Grid (v : X → I → A) where
  mat : Matrix I I A
  det : mat.det ≠ 0
  coord : X → I → A
  eq (x) : mat *ᵥ coord x = v x
  pivot : I → X
  col (i j) : mat i j = v (pivot j) i

namespace Grid

variable {v : X → I → A}

omit [DecidableEq I] in
private lemma left {J : Type} [Fintype J]
    (h : ∀ y, (∀ x, y ⬝ᵥ v x = 0) → y = 0)
    {M : Matrix I J A} {c : X → J → A} (e : ∀ x, M *ᵥ c x = v x) :
    Injective M.vecMulLinear := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  change y ᵥ* M = 0 at hy
  apply h y
  intro x
  rw [← e, dotProduct_mulVec, hy, zero_dotProduct]

variable [IsDomain A]

theorem exists_grid [IsPrincipalIdealRing A] [IsLocalRing A]
    (h : ∀ y, (∀ x, y ⬝ᵥ v x = 0) → y = 0) :
    Nonempty (Grid v) := by
  let S := Submodule.span A (range v)
  let f (x : X) : S := ⟨v x,Submodule.subset_span (mem_range_self x)⟩
  have hf : Submodule.span A (range f) = ⊤ := by
    apply Submodule.map_injective_of_injective S.subtype_injective
    rw [Submodule.map_span, ← range_comp, Submodule.map_subtype_top]
    rfl
  have := Module.finitePresentation_of_finite A S
  obtain ⟨J,a,b,hb⟩ := exists_basis_of_span_of_flat f hf
  have : Finite J := Module.Finite.finite_basis b
  let := Fintype.ofFinite J
  let M : Matrix I J A := Matrix.of (fun i j => v (a j) i)
  let c (x) : J → A := b.repr (f x)
  have hc (x) : M *ᵥ c x = v x := by
    funext i
    have e := congrArg ((LinearMap.proj i).comp S.subtype) (b.sum_repr (f x))
    simp only [map_sum, map_smul, hb] at e
    change ∑ j, c x j * M i j = _ at e
    exact (dotProduct_comm _ _).trans e
  have lo := LinearMap.finrank_le_finrank_of_injective (left h hc)
  have hi := S.finrank_le
  rw [finrank_pi, finrank_pi] at lo
  rw [finrank_eq_card_basis b, finrank_pi] at hi
  let u : I ≃ J := Fintype.equivOfCardEq (lo.antisymm hi)
  let mat : Matrix I I A := Matrix.of (fun i j => M i (u j))
  let coord (x) := c x ∘ u
  have eq (x) : mat *ᵥ coord x = v x := by
    rw [← hc]
    funext i
    exact u.sum_comp (fun j => M i j * c x j)
  refine ⟨⟨mat, ?_, coord, eq, a ∘ u, fun _ _ => rfl⟩⟩
  intro he
  obtain ⟨y,hy,hy0⟩ := exists_vecMul_eq_zero_iff.mpr he
  exact hy ((injective_iff_map_eq_zero _).mp (left h eq) y hy0)

variable (b : Grid v)

lemma unique : Injective (b.mat.mulVec) := by
  intro y z eq
  by_contra h
  apply b.det
  exact exists_mulVec_eq_zero_iff.mp ⟨y-z, sub_ne_zero.mpr h, by rw [mulVec_sub, eq, sub_self]⟩

lemma coord_pivot (i) : b.coord (b.pivot i) = Pi.single i 1 := by
  apply b.unique
  rw [b.eq, mulVec_single, MulOpposite.op_one, one_smul]
  exact funext fun _ => (b.col _ _).symm

lemma continuous_coord [TopologicalSpace X] [TopologicalSpace A]
    [CompactSpace A] [T2Space A] [IsTopologicalRing A]
    (hv : Continuous v) : Continuous b.coord := by
  have h : Continuous (b.mat.mulVec) := continuous_const.matrix_mulVec continuous_id
  apply (h.isClosedEmbedding b.unique).isEmbedding.continuous_iff.mpr
  exact hv.congr fun x => (b.eq x).symm

end Grid
end Lattice

section Evaluation
omit [Places E]

variable (T : Template ℓ Γ E)

def eval (g : Γ) : Dual ℂ (translates T.c) :=
  (LinearMap.proj g).comp (translates T.c).subtype

lemma exists_eval_basis :
    ∃ (b : Basis (Fin T.rank) ℂ (Dual ℂ (translates T.c)))
      (z : Fin T.rank → Γ), ∀ j, T.eval (z j) = b j := by
  let := T.rank_finite
  have h : ⊤ ≤ Submodule.span ℂ (range T.eval) := by
    refine ge_of_eq (Submodule.span_eq_top_of_ne_zero ?_)
    intro f hf
    by_contra! he
    exact hf (Subtype.ext (funext fun g => he _ (mem_range_self g)))
  let b := Basis.ofSpan h
  let e := b.indexEquiv (Module.finBasis ℂ (translates T.c)).dualBasis
  choose z hz using fun j : Fin T.rank =>
    Basis.ofSpan_subset h (mem_range_self (f:=b) (e.symm j))
  exact ⟨b.reindex e,z,fun j => by rw [hz, Basis.reindex_apply]; rfl⟩

def eb := T.exists_eval_basis.choose
def point := T.exists_eval_basis.choose_spec.choose

lemma eb_eval (j) (f : translates T.c) : T.eb j f = f.1 (T.point j) :=
  DFunLike.congr_fun (T.exists_eval_basis.choose_spec.choose_spec j).symm _

def shift (h : Γ) : translates T.c :=
  ⟨fun g => T.c (h*g),Submodule.subset_span ⟨h,rfl⟩⟩

lemma dual_zero (L : Dual ℂ (translates T.c))
    (h : ∀ g, L (T.shift g) = 0) : L = 0 := by
  refine LinearMap.ext (fun f => ?_)
  rcases f with ⟨f,hf⟩
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨g,rfl⟩ := hf; exact h g
  | zero => change L 0 = 0; exact map_zero _
  | add f g hf hg ef eg =>
    change L (⟨f,hf⟩+⟨g,hg⟩) = 0
    rw [map_add, ef, eg]; exact zero_add _
  | smul c f hf ef =>
    change L (c • (⟨f,hf⟩: translates T.c)) = 0
    rw [map_smul, ef]
    exact smul_zero _

end Evaluation

namespace Native

variable {T : Template ℓ Γ E} {v : FPlace E} (d : Native T v)
local notation "A" => LocalInt v.Completion

/-- Evaluation coordinates of the row at h. -/
def raw (h : Γ) (j) := d.c (h * T.point j)

/-- Row as an element of the translate span. -/
def functionalRow (h : Γ) := (T.ιℓ d.t) • T.shift h

lemma func_eq (h k) : (d.functionalRow h).1 k = d.i (d.c (h*k)) :=
  (d.ic _).symm

lemma func_raw (h j) : T.eb j (d.functionalRow h) = d.i (d.raw h j) :=
  (T.eb_eval _ _).trans (d.func_eq ..)

lemma raw_grid : Nonempty (Grid d.raw) := by
  refine Grid.exists_grid (fun y hy => ?_)
  have e : ∑ j, d.i (y j) • T.eb j = 0 := by
    refine T.dual_zero _ (fun h => ?_)
    have he : (∑ j, d.i (y j) • T.eb j) (d.functionalRow h) = 0 := by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, func_raw, smul_eq_mul]
      exact (RingHom.map_dotProduct _ _ _).symm.trans (by rw [hy, map_zero])
    rw [functionalRow, map_smul, smul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left ((map_ne_zero _).mpr d.ne)
  exact funext fun j => d.inj
    ((Fintype.linearIndependent_iff.mp T.eb.linearIndependent _ e j).trans (map_zero _).symm)

/-- Chosen row lattice basis. -/
def sink : Grid d.raw := Classical.choice d.raw_grid

/-- Sink row coordinates. -/
def row := d.sink.coord

/-- Column stored at a source. -/
def col (g : Γ) (j) := d.c (g⁻¹ * d.sink.pivot j)

lemma row_pivot (j) : d.row (d.sink.pivot j) = Pi.single j 1 :=
  d.sink.coord_pivot j

lemma col_point (k j) : d.sink.mat k j = d.col (T.point k)⁻¹ j := by
  rw [Grid.col, raw, col, inv_inv, d.central]

lemma pairing (g h) : d.row h ⬝ᵥ d.col g = d.c (g⁻¹*h) := by
  have e (L : Dual ℂ (translates T.c)) :
      ∑ j, d.i (d.row h j) * L (d.functionalRow (d.sink.pivot j)) =
        L (d.functionalRow h) := by
    have e : ∑ j, d.i (d.row h j) • (Dual.eval ℂ _ (d.functionalRow (d.sink.pivot j))) =
        Dual.eval ℂ _ (d.functionalRow h) := by
      apply T.eb.ext
      intro k
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Dual.eval_apply, func_raw, smul_eq_mul]
      simp only [← d.sink.col k]
      have ek := congrFun (d.sink.eq h) k
      rw [← ek, mulVec, dotProduct_comm, RingHom.map_dotProduct]
      rfl
    have := DFunLike.congr_fun e L
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Dual.eval_apply, smul_eq_mul] using this
  specialize e (T.eval g⁻¹)
  apply d.inj
  rw [d.central _ h, ← d.func_eq, RingHom.map_dotProduct]
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro j _
  change d.i _ * d.i (d.col g j) = _ * (d.functionalRow _).1 _
  rw [func_eq, col, d.central g⁻¹]

lemma continuous_row [IsTopologicalGroup Γ] : Continuous d.row :=
  d.sink.continuous_coord (continuous_pi fun _ =>
    d.cont.comp (continuous_id.mul continuous_const))

/-- Independence of the row basis. -/
lemma col_separates (y) (h : ∀ g, d.col g ⬝ᵥ y = 0) : y = 0 := by
  apply d.sink.unique
  rw [mulVec_zero]
  funext k
  exact (congrArg (· ⬝ᵥ y) (funext (d.col_point k))).trans (h _)

/-- Each column is primitive. -/
lemma col_pick (g) : ∃ y, y ⬝ᵥ d.col g = 1 := by
  obtain ⟨h,u,e⟩ := d.unit
  refine ⟨(u⁻¹.val : A) • d.row (g*h), ?_⟩
  rw [smul_dotProduct, pairing, inv_mul_cancel_left, smul_eq_mul, ← e]
  exact u.inv_val

lemma row_unique {y z} (h : ∀ g, y ⬝ᵥ d.col g = z ⬝ᵥ d.col g) : y = z := by
  apply sub_eq_zero.mp (d.col_separates _ _)
  intro g
  rw [dotProduct_comm, sub_dotProduct, h, sub_self]

lemma row_mul (g h) :
    d.row (g*h) = ∑ j, d.row h j • d.row (g * d.sink.pivot j) := by
  apply d.row_unique
  intro x
  rw [pairing, ← mul_assoc]
  have t : x⁻¹*g = (g⁻¹*x)⁻¹ := by simp
  rw [t, sum_dotProduct]
  simp only [smul_dotProduct, pairing, ← mul_assoc, t]
  exact (d.pairing _ _).symm

lemma row_mul' (g h) :
    d.row (g*h) = ∑ j, d.row g j • d.row (d.sink.pivot j * h) := by
  apply d.row_unique
  intro x
  have e (y) : d.row (y*h) ⬝ᵥ d.col x = d.c ((x*h⁻¹)⁻¹*y) := by
    rw [pairing, ← mul_assoc, d.central, ← mul_assoc, _root_.mul_inv_rev, inv_inv]
  rw [e, ← d.pairing, sum_dotProduct]
  simp only [smul_dotProduct, e]
  rfl

end Native
end BSDSpec.Trace.Template

end OAI.NumberTheory.BirchSwinnertonDyer
