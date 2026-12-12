module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Transfer.Defs

/-!
# Topology and linear coordinates of momentum space

We use ordinary topology of a compact subspace of a product. Note that since the indexing
is uncountable, it's important not to rely on sequential compactness.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set Filter Topology
open scoped RealInnerProductSpace


instance : T2Space Momentum := inferInstanceAs (T2Space ↥(closure (range evalMomentum)))
instance : CompactSpace Momentum := isCompact_iff_compactSpace.mp isClosed_closure.isCompact

@[simp] lemma of_zero : of 0 = 0 := rfl

@[simp] lemma of_coord (x u : Plane) : (of x).coord u = ↑⟪u, x⟫ := rfl

@[simp high] lemma of_s (x : Plane) : (of x).s = (x 0 : EReal) := by
  simp [s, EuclideanSpace.inner_single_left]

@[simp high] lemma of_r (x : Plane) : (of x).r = (x 1 : EReal) := by
  simp [r, EuclideanSpace.inner_single_left]

@[simp] lemma zero_coord (u : Plane) : (0 : Momentum).coord u = 0 := by
  rw [← of_zero, of_coord, inner_zero_right, EReal.coe_zero]

@[simp] lemma zero_s : (0 : Momentum).s = 0 := zero_coord _
@[simp] lemma zero_r : (0 : Momentum).r = 0 := zero_coord _

@[ext] lemma ext {P Q : Momentum} (h : ∀ u, P.coord u = Q.coord u) : P = Q :=
  Subtype.ext (funext h)

@[fun_prop] lemma continuous_coord (u : Plane) : Continuous (fun P : Momentum => P.coord u) :=
  (continuous_apply u).comp continuous_subtype_val

@[fun_prop] lemma continuous_s : Continuous s := continuous_coord _
@[fun_prop] lemma continuous_r : Continuous r := continuous_coord _

@[fun_prop] lemma continuous_of : Continuous of :=
  (continuous_pi (fun _ => continuous_coe_real_ereal.comp
    (continuous_const.inner continuous_id))).subtype_mk _

lemma denseRange_of : DenseRange of := fun P => by
  apply closure_subtype.mpr
  change P.coord ∈ closure (coord '' range of)
  rw [← range_comp]
  exact P.2

lemma of_injective : Function.Injective of := by
  intro x y h
  have h0 := congrArg s h
  have h1 := congrArg r h
  simp only [of_s, of_r, EReal.coe_eq_coe_iff] at h0 h1
  ext i
  fin_cases i <;> assumption

@[simp] lemma coord_zero (P : Momentum) : P.coord 0 = 0 := by
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) continuous_const) ?_
  simp

lemma coord_neg (P : Momentum) (u : Plane) : P.coord (-u) = - P.coord u := by
  refine denseRange_of.induction_on P
    (isClosed_eq (continuous_coord _) (continuous_coord _).neg) ?_
  simp

lemma coord_smul (P : Momentum) (a : ℝ) (u : Plane) :
    P.coord (a • u) = a * P.coord u := by
  have c : Continuous fun Q : Momentum => (a : EReal) * Q.coord u :=
    continuous_iff_continuousAt.mpr fun _ =>
      EReal.Tendsto.const_mul ((continuous_coord u).tendsto _) (by simp) (by simp)
  refine denseRange_of.induction_on P (isClosed_eq (continuous_coord _) c) ?_
  simp [real_inner_smul_left]

/-- Separation by a coordinate threshold, with nonnegative threshold if one allows swapping
the points. -/
lemma exists_separating_cut {P Q : Momentum} (h : P ≠ Q) :
    ∃ (u : Plane) (b : ℝ), 0 ≤ b ∧
      ((P.coord u < b ∧ (b : EReal) < Q.coord u) ∨
       (Q.coord u < b ∧ (b : EReal) < P.coord u)) := by
  obtain ⟨u, hu⟩ : ∃ u, P.coord u < Q.coord u := by
    by_contra! hf
    refine h (ext fun u => le_antisymm ?_ (hf u))
    simpa only [coord_neg, EReal.neg_le_neg_iff] using hf (-u)
  obtain ⟨b, hp, hq⟩ := EReal.exists_between_coe_real hu
  rcases le_total 0 b with hb | hb
  · exact ⟨u, b, hb, Or.inl ⟨hp, hq⟩⟩
  · refine ⟨-u, -b, neg_nonneg.mpr hb, Or.inr ?_⟩
    simpa only [coord_neg, EReal.coe_neg, EReal.neg_lt_neg_iff] using And.intro hq hp

lemma isClosed_sumsTo :
    IsClosed {q : Momentum × Momentum × Momentum | q.1.SumsTo q.2.1 q.2.2} :=
  isClosed_closure

lemma sumsTo_of (x y : Plane) : (of x).SumsTo (of y) (of (x + y)) :=
  subset_closure ⟨(x,y), rfl⟩

variable {X Y Z : Momentum}

@[elab_as_elim] lemma SumsTo.induction {p : Momentum → Momentum → Momentum → Prop} (h : X.SumsTo Y Z)
    (hc : IsClosed {v : Momentum × Momentum × Momentum | p v.1 v.2.1 v.2.2})
    (hf : ∀ x y, p (of x) (of y) (of (x + y))) : p X Y Z := by
  refine closure_minimal ?_ hc h
  rintro _ ⟨⟨x,y⟩, rfl⟩
  exact hf x y

lemma SumsTo.symm (h : X.SumsTo Y Z) : Y.SumsTo X Z := by
  refine h.induction ?_ ?_
  · exact isClosed_sumsTo.preimage (by fun_prop :
      Continuous fun q : Momentum × Momentum × Momentum => (q.2.1, q.1, q.2.2))
  · exact fun x y => add_comm y x ▸ sumsTo_of y x

lemma SumsTo.coord_add (h : X.SumsTo Y Z) (u : Plane)
    (h₁ : X.coord u ≠ ⊤ ∨ Y.coord u ≠ ⊥) (h₂ : X.coord u ≠ ⊥ ∨ Y.coord u ≠ ⊤) :
    Z.coord u = X.coord u + Y.coord u := by
  have hc : ContinuousAt (fun z => z.1.coord u + z.2.1.coord u) (X, Y, Z) :=
    (EReal.continuousAt_add h₁ h₂).comp (by fun_prop : ContinuousAt
      (fun z => (z.1.coord u, z.2.1.coord u)) (X, Y, Z))
  refine tendsto_nhds_unique_of_frequently_eq
    (((continuous_coord u).comp (continuous_snd.comp continuous_snd)).tendsto _)
    hc ((mem_closure_iff_frequently.mp h).mono ?_)
  rintro _ ⟨_, rfl⟩
  simp [inner_add_right]

@[simp] lemma sumsTo_zero_right : X.SumsTo 0 Z ↔ Z = X := by
  constructor
  · intro h
    ext u
    simpa using h.coord_add u (by simp) (by simp)
  · rintro rfl
    refine denseRange_of.induction_on Z ?_ ?_
    · exact isClosed_sumsTo.preimage (by fun_prop :
        Continuous fun P : Momentum => (P, (0 : Momentum), P))
    · intro x
      simpa using sumsTo_of x 0

end OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum
