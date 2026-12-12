module

public import OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates.Cost
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv

/-!
# Algebraic load

For families: joint degree and affine height costs.
Adapted closely (including copying blocks, modified to separate height budget)
from OAI.NumberTheory.Transcendence.IteratedPeriods.N.Height.Basic.
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates

open OAI.NumberTheory.Transcendence Arith

variable {ι κ τ : Type*}

structure Load (x : ι → ℂ) (r a : ℝ) : Prop where
  finite : (Set.range x).Finite
  pos : 0 < jointDegree x
  degree : jointDegree x ≤ r
  height : affineHeight x ≤ a

namespace Load

variable {x : ι → ℂ} {r s a b : ℝ}

lemma jointDegree_coe (x : ι → qbar) :
    jointDegree (fun i => (x i : ℂ)) = jointDegree x :=
  jointDegree_map qbar.val x

lemma affineHeight_coe (x : ι → qbar) :
    affineHeight (fun i => (x i : ℂ)) = affineHeight x :=
  affineHeight_map qbar.val x

lemma of_coe {x : ι → qbar} (hx : (Set.range x).Finite)
    (h : jointDegree x ≤ r ∧ affineHeight x ≤ a) :
    Load (fun i => (x i : ℂ)) r a := by
  change Load (fun i => qbar.val (x i)) r a
  refine ⟨finiteRange_map hx _, ?_, ?_, ?_⟩
  · rw [jointDegree_map]
    exact jointDegree_pos hx
  · rw [jointDegree_map]; exact h.1
  · rw [affineHeight_map]; exact h.2

lemma mono (hx : Load x r a) (hd : r ≤ s) (hh : a ≤ b) : Load x s b :=
  { hx with degree := hx.degree.trans hd, height := hx.height.trans hh }

lemma one_le (hx : Load x r a) : 1 ≤ r := le_trans (by exact_mod_cast hx.pos) hx.degree

lemma nonneg (hx : Load x r a) : 0 ≤ r := zero_le_one.trans hx.one_le

lemma height_nonneg (hx : Load x r a) : 0 ≤ a := (affineHeight_nonneg _).trans hx.height

lemma alg (hx : Load x r a) (i) : IsAlgebraic ℚ (x i) :=
  (jointDegree_pos_iff_of_finite hx.finite).mp hx.pos i

lemma qbarLift (hx : Load x r a) :
    ∃ u : ι → qbar, x = (fun i => (u i : ℂ)) ∧ (Set.range u).Finite ∧
      jointDegree u ≤ r ∧ affineHeight u ≤ a := by
  let u (i) : qbar := ⟨x i, (hx.alg i).isIntegral⟩
  refine ⟨u, rfl, (finiteRange_map_iff qbar.val.injective).mp hx.finite, ?_⟩
  rw [← jointDegree_map qbar.val, ← affineHeight_map qbar.val]
  exact ⟨hx.degree,hx.height⟩

lemma zero : Load (0 : ι → ℂ) 1 0 := by
  have := of_coe (x := (0 : ι → qbar)) (r := 1) (a := 0) Set.finite_range_const (by norm_num)
  exact this

lemma one : Load (1 : ι → ℂ) 1 0 := by
  have := of_coe (x := (1 : ι → qbar)) (r := 1) (a := 0) Set.finite_range_const (by norm_num)
  exact this

lemma select (hx : Load x r a) {y : κ → ℂ} (h : ∀ i, y i = 0 ∨ y i ∈ Set.range x) :
    Load y r a := by
  obtain ⟨u, rfl, hu, hu'⟩ := hx.qbarLift
  have hv : ∀ i, ∃ a ∈ insert 0 (Set.range u), y i = (a : ℂ) := by
    intro i
    rcases h i with hi | ⟨j, hj⟩
    · exact ⟨0, .inl rfl, hi⟩
    · exact ⟨u j, .inr ⟨j, rfl⟩, hj.symm⟩
  choose v hv hw using hv
  rw [show y = (fun i => (v i : ℂ)) from funext hw]
  apply of_coe ((hu.insert 0).subset <| Set.range_subset_iff.mpr hv)
  exact ⟨(Nat.cast_le.mpr (jointDegree_le_allow_zero hu hv)).trans hu'.1,
         (affineHeight_le_allow_zero hu hv).trans hu'.2⟩

lemma comp (hx : Load x r a) (f : κ → ι) : Load (x ∘ f) r a :=
  hx.select fun i => .inr ⟨f i, rfl⟩

private lemma product_le (hx : Load x r a) :
    jointDegree x * affineHeight x ≤ r * a := by
  exact mul_le_mul hx.degree hx.height (affineHeight_nonneg _) hx.nonneg

lemma norm_le (hx : Load x r a) (i : ι) : ‖x i‖ ≤ Real.exp (r * a) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr hx.product_le)
  obtain ⟨u, rfl, hu, -⟩ := hx.qbarLift
  rw [jointDegree_coe, affineHeight_coe]
  exact Emb.abv_le_affineHeight ⟨none, qbar.val.toRingHom⟩ hu i

lemma le_norm (hx : Load x r a) {i : ι} (hi : x i ≠ 0) :
    Real.exp (-(r * a)) ≤ ‖x i‖ := by
  refine (Real.exp_le_exp.mpr (neg_le_neg hx.product_le)).trans ?_
  obtain ⟨u, rfl, hu, -⟩ := hx.qbarLift
  rw [jointDegree_coe, affineHeight_coe]
  exact Emb.le_abv_affineHeight ⟨none, qbar.val.toRingHom⟩ hu
    (i := i) (fun h => hi (congrArg Subtype.val h))

lemma neg (hx : Load x r a) : Load (-x) r a := by
  obtain ⟨u, rfl, hu, hu'⟩ := hx.qbarLift
  refine of_coe (finiteRange_map hu (-·)) ?_
  rw [affineHeight_neg hu]
  refine ⟨le_trans (Nat.cast_le.mpr (jointDegree_mono hu ?_)) hu'.1, hu'.2⟩
  exact fun i => neg_mem <| mem_jointField u i

private lemma splice {u : ι → qbar} {v : κ → qbar}
    (hu : (Set.range u).Finite) (hv : (Set.range v).Finite)
    (hr : jointDegree u ≤ r ∧ affineHeight u ≤ a)
    (hs : jointDegree v ≤ s ∧ affineHeight v ≤ b)
    {w : τ → qbar} (hw : (Set.range w).Finite)
    {c : ℝ} (h : affineHeight w ≤ c)
    (hm : ∀ K : IntermediateField ℚ qbar, (∀ i, u i ∈ K) → (∀ j, v j ∈ K) → ∀ k, w k ∈ K) :
    Load (fun k => (w k : ℂ)) (r * s) c := by
  apply of_coe hw
  refine ⟨le_trans ?_ (mul_le_mul hr.1 hs.1 (Nat.cast_nonneg _)
    ((Nat.cast_nonneg _).trans hr.1)), h⟩
  rw [← Nat.cast_mul, Nat.cast_le]
  apply le_trans _ (jointDegree_sumElim_le u v)
  exact jointDegree_mono (finiteRange_sumElim hu hv) (hm _
    (fun i => mem_jointField (Sum.elim u v) (.inl i))
    (fun j => mem_jointField (Sum.elim u v) (.inr j)))

lemma sumElim (hx : Load x r a) {y : κ → ℂ} (hy : Load y s b) :
    Load (Sum.elim x y) (r * s) (a + b) := by
  obtain ⟨u, rfl, hu, hr⟩ := hx.qbarLift
  obtain ⟨v, rfl, hv, hs⟩ := hy.qbarLift
  have h : Sum.elim (fun i => (u i : ℂ)) (fun j => (v j : ℂ)) =
      fun k => ((Sum.elim u v k : qbar) : ℂ) := by funext k; cases k <;> rfl
  rw [h]
  refine splice hu hv hr hs (finiteRange_sumElim hu hv)
    ((affineHeight_sumElim_le hu hv).trans (add_le_add hr.2 hs.2)) ?_
  rintro K f g (i | j)
  · exact f i
  · exact g j

lemma mul (hx : Load x r a) {y : ι → ℂ} (hy : Load y s b) : Load (x * y) (r * s) (a + b) := by
  obtain ⟨u, rfl, hu, hr⟩ := hx.qbarLift
  obtain ⟨v, rfl, hv, hs⟩ := hy.qbarLift
  exact splice hu hv hr hs (finiteRange_map₂ hu hv (· * ·))
    ((affineHeight_mul_le hu hv).trans (add_le_add hr.2 hs.2))
    (fun _ f g i => mul_mem (f i) (g i))

lemma add (hx : Load x r a) {y : ι → ℂ} (hy : Load y s b) : Load (x + y) (r * s) (1 + (a + b)) := by
  obtain ⟨u, rfl, hu, hr⟩ := hx.qbarLift
  obtain ⟨v, rfl, hv, hs⟩ := hy.qbarLift
  have : Real.log 2 ≤ 1 := by
    exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  exact splice hu hv hr hs (finiteRange_map₂ hu hv (· + ·))
    ((affineHeight_add_le hu hv).trans (add_le_add this (add_le_add hr.2 hs.2)))
    (fun _ f g i => add_mem (f i) (g i))

lemma sub (hx : Load x r a) {y : ι → ℂ} (hy : Load y s b) : Load (x - y) (r * s) (1 + (a + b)) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma single {z : ℂ} : Load (fun _ : Unit => z) r a ↔ Cost r a z := by
  refine ⟨fun h => ⟨(h.alg ()).isIntegral, ?_, h.height⟩, fun h =>
    ⟨Set.finite_range _, ?_, ?_, h.height⟩⟩
  · rw [← jointDegree_const_of_isAlgebraic (ι := Unit) (h.alg ())]
    exact h.degree
  · exact (jointDegree_pos_iff_of_finite (Set.finite_range _)).mpr
      fun _ => mem_algebraicClosure_iff.mp h.alg
  · rw [jointDegree_const_of_isAlgebraic (mem_algebraicClosure_iff.mp h.alg)]
    exact h.deg

lemma entry (hx : Load x r a) (i : ι) : Cost r a (x i) :=
  single.mp (hx.comp (fun _ => i))

lemma of_entries [Fintype ι] (hx : ∀ i, Cost r a (x i)) :
    Load x (r ^ Fintype.card ι) (Fintype.card ι * a) := by
  let u : ι → qbar := fun i => ⟨x i,(hx i).alg⟩
  apply of_coe (Set.finite_range u)
  constructor
  · refine (Nat.cast_le.mpr (jointDegree_le_prod _)).trans ?_
    rw [Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
    erw [← minpoly.algHom_eq _ qbar.val.injective (u i)]
    exact (hx i).deg
  · refine (affineHeight_le_sum _).trans ?_
    rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← height_map qbar.val]
    exact (hx i).height

end Load
end OAI.AlgebraicGeometry.ZilberPink.ReturnEstimates
