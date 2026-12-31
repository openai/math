module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith.Common
import Mathlib.Algebra.Module.Lattice
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Integral projection for the p-adic block

On an integral basis, the row given by a local embedding
factors through an integral split projection. The integral
multiplication matrices compress to the local block, even
over the limit locus. To see this:

* Write the image row as a frame on a lattice; choose a basis.
* Check the intertwining equation directly on columns. Because
  the coordinate matrix has a section, the action in these
  coordinates is again integral.
* The needed identities persist on the limit locus by continuity;
  no need to choose a net of preimages.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith
open NumberField Module

variable {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I]

local notation "ι" => algebraMap ℤ_[p] ℚ_[p]

section Span

variable {V : Type} [AddCommGroup V] [Module ℚ_[p] V]

-- Read columns of an integral matrix in a given list of vectors.
def col (v : I → V) (m : Matrix I J ℤ_[p]) (j : J) : V :=
  ∑ i, ι (m i j) • v i

lemma col_one [DecidableEq I] (v : I → V) : col (p := p) v 1 = v := by
  ext i
  simp [col, Matrix.one_apply]

lemma col_mul [Fintype J] {L : Type} (v : I → V)
    (m : Matrix I J ℤ_[p]) (n : Matrix J L ℤ_[p]) :
    col v (m * n) = col (col v m) n := by
  ext l
  simp only [col, Matrix.mul_apply, map_sum, map_mul, Finset.sum_smul, Finset.smul_sum,
    ← mul_smul]
  rw [Finset.sum_comm]
  simp_rw [mul_comm _ (ι (n _ l))]

lemma col_inj (v : I → V) (h : LinearIndependent ℚ_[p] v)
    {m n : Matrix I J ℤ_[p]} (e : col v m = col v n) : m = n := by
  ext i j
  apply IsFractionRing.injective _ ℚ_[p]
  apply sub_eq_zero.mp
  apply Fintype.linearIndependent_iff.mp h (fun i => ι (m i j) - ι (n i j)) _ i
  simp only [sub_smul, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun e j)

/-- Choose a basis such that the frame lies on an integral lattice
and gives a split projection to its coordinates. -/
lemma projection [Fintype J] [DecidableEq J] (v : I → V)
    (h : Submodule.span ℚ_[p] (Set.range v) = ⊤)
    (d : Module.finrank ℚ_[p] V = Fintype.card J) :
    ∃ (b : Basis J ℚ_[p] V) (π : Matrix J I ℤ_[p]) (σ : Matrix I J ℤ_[p]),
      col b π = v ∧ π * σ = 1 := by
  let : Module ℤ_[p] V := Module.compHom V ι
  have : IsScalarTower ℤ_[p] ℚ_[p] V := .of_algebraMap_smul (fun _ _ => rfl)
  let M := Submodule.span ℤ_[p] (Set.range v)
  have : M.IsLattice ℚ_[p] := by
    constructor
    · exact Submodule.fg_span (Set.finite_range _)
    · exact top_unique (h ▸ Submodule.span_mono (Submodule.subset_span))
  let c := Module.Free.chooseBasis ℤ_[p] M
  let β : Basis J ℤ_[p] M :=
    c.reindex (Fintype.equivOfCardEq
      ((finrank_eq_card_basis (c.extendOfIsLattice ℚ_[p])).symm.trans d))
  let b := β.extendOfIsLattice ℚ_[p]
  have eq i : b i = ↑(β i) := Basis.extendOfIsLattice_apply ..
  let u i : M := ⟨v i, Submodule.subset_span (Set.mem_range_self _)⟩
  let π := Matrix.of (fun j i => β.repr (u i) j)
  have recovers : col b π = v := by
    funext i
    simpa only [col, eq, map_sum] using!
      congrArg M.subtype (β.sum_repr (u i))
  have sec (j : J) : ∃ c : I → ℤ_[p], ∑ i, c i • v i = b j := by
    rw [eq]
    exact (Submodule.mem_span_range_iff_exists_fun _).mp (β j).property
  choose a ha using sec
  refine ⟨b, π, Matrix.of fun i j => a j i, recovers, ?_⟩
  apply col_inj _ b.linearIndependent
  rw [col_mul, recovers, col_one]
  exact funext ha

end Span

section Compress

variable {K : Type} [Field K] [Algebra ℚ_[p] K]

lemma col_smul (v : I → K) (a : K) (m : Matrix I J ℤ_[p]) :
    col (a • v) m = a • col v m := by
  funext j
  simp only [col, Pi.smul_apply, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _

/-- Compress multiplication, given an integral lift on columns. -/
lemma compress [Fintype J] [DecidableEq I]
    (b : Basis I ℚ_[p] K)
    (x : K) (m q : Matrix I J ℤ_[p]) (s : Matrix J I ℤ_[p]) (hq : q * s = 1)
    (h : col b m = x • col b q) :
    ∃ u : Matrix I I ℤ_[p],
      u.map ι = Algebra.leftMulMatrix b x ∧ m = u * q := by
  let u := m * s
  have e : col b u = x • (b : I → K) := by
    rw [col_mul, h, col_smul, ← col_mul, hq, col_one]
  refine ⟨u, ?_, col_inj _ b.linearIndependent ?_⟩
  · ext i j
    have t : x * b j = col b u j := congrFun e.symm j
    rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    change _ = b.repr (x * b j) i
    rw [t]
    simp [col, Finsupp.single_apply]
  · rw [col_mul, e, col_smul, h]

end Compress

variable {R : Type} [CommRing R]
    (K : IntermediateField ℚ_[p] (QpBar p))

lemma image_frame (s : Basis I ℤ R) (σ : R →+* QpBar p)
    (h : K.toSubmodule = Submodule.span ℚ_[p] (Set.range σ)) :
    ∃ f : R →+* K, (∀ r, (f r : QpBar p) = σ r) ∧
      Submodule.span ℚ_[p] (Set.range (f ∘ s)) = ⊤ := by
  let f := σ.codRestrict K fun r =>
    show σ r ∈ K.toSubmodule from h ▸ Submodule.subset_span (Set.mem_range_self _)
  refine ⟨f, fun _ => rfl, ?_⟩
  let W := Submodule.span ℚ_[p] (Set.range (f ∘ s))
  have inside : K.toSubmodule ≤ W.map K.val.toLinearMap := by
    rw [h]
    apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    refine ⟨f x, ?_, rfl⟩
    rw [← s.sum_repr x, map_sum]
    apply W.sum_mem
    intro i _
    rw [map_zsmul]
    apply zsmul_mem
    exact Submodule.subset_span ⟨i, rfl⟩
  apply top_unique
  intro x _
  obtain ⟨y, hy, e⟩ := inside (show (x : QpBar p) ∈ K.toSubmodule from x.2)
  exact (Subtype.ext e : y = x) ▸ hy

lemma col_frame {E : Type} [Field E] [NumberField E]
    (f : 𝓞 E →+* K) (x : 𝓞 E) :
    let s := RingOfIntegers.basis E
    col (f ∘ s) ((L x).map (Int.cast : ℤ → ℤ_[p])) = f x • (f ∘ s) := by
  intro s
  funext i
  have eq (j : Line E) : L x j i = s.repr (x * s i) j := by
    rw [L, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
    rfl
  simpa [col, eq, Int.cast_smul_eq_zsmul] using congrArg f (s.sum_repr (x * s i))

lemma col_closed [FiniteDimensional ℚ_[p] K] (v : I → K) (z : J → K) :
    IsClosed {x : QpBar p × Matrix I J ℤ_[p] | ∃ y : K, ↑y = x.1 ∧ col v x.2 = y • z} := by
  let S := {x : K × Matrix I J ℤ_[p] | col v x.2 = x.1 • z}
  have c : IsClosed S := by
    have cont : Continuous ι :=
      (show Isometry ι from fun _ _ => rfl).continuous
    apply isClosed_eq
    · exact continuous_pi fun j => continuous_finsetSum _ fun i _ =>
        (cont.comp (by fun_prop)).smul continuous_const
    · fun_prop
  let g : K × Matrix I J ℤ_[p] → QpBar p × Matrix I J ℤ_[p] :=
    Prod.map Subtype.val id
  have emb : Topology.IsClosedEmbedding g :=
    (K.toSubmodule.closed_of_finiteDimensional.isClosedEmbedding_subtypeVal).prodMap .id
  convert emb.isClosedMap S c using 1
  ext ⟨a, m⟩
  simp [S, g]

lemma pr_right {E : Type} [Field E] [NumberField E] [DecidableEq (Line E)] :
    ∃ i, pr ℤ_[p] E * i = (1 : Matrix (Line E) (Line E) ℤ_[p]) := by
  refine ⟨(pr ℤ_[p] E).transpose, ?_⟩
  ext i j
  simp [pr, Matrix.mul_apply, Matrix.one_apply, eq_comm]

public theorem pp : PPGoal := by
  intro E _ _ _ J _ _ _ p _ τ K _ he d
  let s := RingOfIntegers.basis E
  let t := τ.toRingHom.comp (algebraMap (𝓞 E) E)
  obtain ⟨f, hf, h⟩ := image_frame K s t he
  obtain ⟨b, π, r, e, right⟩ := projection (f ∘ s) h d
  refine ⟨π, b, ⟨⟨r, right⟩, ?_⟩, ?_⟩
  · intro z
    obtain ⟨u, -, hu⟩ := compress b (f z) (π * (L z).map (Int.cast : ℤ → ℤ_[p])) π r right (by
      rw [col_mul, e]
      exact col_frame K f z)
    exact ⟨u, hu⟩
  · intro y N hN
    let q := pr ℤ_[p] E
    have mem : ∃ v : K, ↑v = y ∧ col (f ∘ s) N = v • col (f ∘ s) q := by
      refine closure_minimal ?_ (col_closed K (f ∘ s) (col (f ∘ s) q)) hN
      rintro _ ⟨z, rfl⟩
      refine ⟨f z, hf z, ?_⟩
      rw [col_mul, ← col_smul]
      exact congrArg (col · q) (col_frame K f z)
    obtain ⟨v, rfl, hv⟩ := mem
    obtain ⟨i, hi⟩ : ∃ i : Matrix _ (Line E) ℤ_[p], q * i = 1 := pr_right
    have hr : π * q * (i * r) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc q, hi, Matrix.one_mul, right]
    obtain ⟨u, ex, hu⟩ := compress b v (π * N) _ _ hr (by rw [col_mul, col_mul, e, hv])
    exact ⟨v, u, rfl, ex, hu.trans (Matrix.mul_assoc _ _ _).symm⟩

end OAI.NumberTheory.Langlands.BlochKato.TP.Solo.Arith
