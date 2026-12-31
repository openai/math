module

public import OAI.Analysis.Langlands.PSquare
public import Mathlib.Analysis.InnerProductSpace.Basic
import OAI.Analysis.Langlands.Square.SquareDecomp

/-!
# Hybrid tensor comparisons

For P2 pairing and P3. We compare a rational algebraic tensor and
a completed tensor in some `PSquare`. If we interpret the vectors
instead in another inner-product space with control on distances,
the comparison transports with the corresponding bound. The inner-product
space hypothesis means no ambiguity about the projective norm on subspaces.
-/

public section

namespace OAI.Analysis.Langlands.Square

variable {E F : Type*} [AddCommGroup E] [Module ℚ E] [AddCommGroup F] [Module ℚ F]
  {H K K' : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
  [SeminormedAddCommGroup K] [SeminormedAddCommGroup K']

theorem mapP_rat_map (f : E →ₗ[ℚ] F) (g : F →+ H) (u : Square ℚ E) :
    mapP_rat ℝ g (map f u) = mapP_rat ℝ (g.comp f.toAddMonoidHom) u := by
  induction u using induction_on with
  | zero => simp
  | mul => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem map_mapP_rat [NormedSpace ℝ K] (f : E →+ H) (g : H →L[ℝ] K) (u : Square ℚ E) :
    PSquare.map g (mapP_rat ℝ f u) = mapP_rat ℝ (g.toLinearMap.toAddMonoidHom.comp f) u := by
  induction u using induction_on with
  | zero => simp
  | mul => simp
  | add _ _ ha hb => rw [map_add, map_add, map_add, ha, hb]

theorem mem_closure_range_mapP_rat [NormedSpace ℝ K]
    (f : E →+ K) (g : H →L[ℝ] K)
    (h : ∀ x, g x ∈ closure (Set.range f)) (t : PSquare ℝ H) :
    PSquare.map g t ∈ closure (Set.range (mapP_rat ℝ f)) := by
  induction t with
  | closed => exact isClosed_closure.preimage (PSquare.map g).continuous
  | add _ _ ha hb =>
      rw [map_add]
      exact (mapP_rat ℝ f).range.topologicalClosure.add_mem ha hb
  | mul x y =>
      rw [PSquare.map_mul]
      refine closure_minimal (s := Set.range f) (t := (PSquare.mul ℝ (g x)) ⁻¹' _)
        ?_ (isClosed_closure.preimage (PSquare.mul ℝ _).continuous) (h y)
      rintro _ ⟨a, rfl⟩
      rw [Set.mem_preimage, PSquare.mul_comm]
      refine closure_minimal (s := Set.range f) (t := (PSquare.mul ℝ (f a)) ⁻¹' _)
        ?_ (isClosed_closure.preimage (PSquare.mul ℝ _).continuous) (h x)
      rintro _ ⟨b, rfl⟩
      exact subset_closure ⟨mul ℚ a b, mapP_rat_mul ℝ f a b⟩

theorem denseRange_mapP_rat (f : E →+ H) (hf : DenseRange f) :
    DenseRange (mapP_rat ℝ f) := by
  intro t
  simpa using mem_closure_range_mapP_rat f (ContinuousLinearMap.id ℝ H) (fun x => hf x) t

variable [InnerProductSpace ℝ K] [NormedSpace ℝ K']

theorem norm_mapP_rat_le (f : E →+ K) (f' : E →+ K') {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖f' x‖ ^ 2 ≤ c * ‖f x‖ ^ 2) (u : Square ℚ E) :
    ‖mapP_rat ℝ f' u‖ ≤ c * ‖mapP_rat ℝ f u‖ := by
  let s := ‖mapP_rat ℝ f u‖
  suffices s ∈ {s | ‖mapP_rat ℝ f' u‖ ≤ c * s} from this
  apply closure_minimal (s := Set.Ioi s) _ (isClosed_le continuous_const (by fun_prop))
  · simp
  · intro a ha
    obtain ⟨n, r, x, he, hlt⟩ := exists_decomp_rat f u ha
    change ‖_‖ ≤ _
    rw [← he, map_sum]
    refine le_trans (norm_sum_le _ _) ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlt.le hc)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, norm_smul, mapP_rat_sq, mul_left_comm c]
    exact mul_le_mul_of_nonneg_left ((PSquare.norm_sq_le ..).trans (h _)) (norm_nonneg _)

theorem mapP_rat_coprod_sub (f : E →+ H) (g : F →+ H)
    (u : Square ℚ E) (v : Square ℚ F) :
    mapP_rat ℝ (f.coprod g)
      (map (LinearMap.inl ℚ E F) u - map (LinearMap.inr ℚ E F) v) =
      mapP_rat ℝ f u - mapP_rat ℝ g v := by
  have hl : (f.coprod g).comp (LinearMap.inl ℚ E F).toAddMonoidHom = f := by ext; simp
  have hr : (f.coprod g).comp (LinearMap.inr ℚ E F).toAddMonoidHom = g := by ext; simp
  rw [map_sub, mapP_rat_map, mapP_rat_map, hl, hr]

/-- Transport of hybrid tensor comparisons. -/
theorem compare (f : E →+ K) (f' : E →+ K')
    (g : H →L[ℝ] K) (g' : H →L[ℝ] K') {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x y, ‖f' x - g' y‖ ^ 2 ≤ c * ‖f x - g y‖ ^ 2)
    (u : Square ℚ E) (t : PSquare ℝ H) :
    ‖mapP_rat ℝ f' u - PSquare.map g' t‖ ≤ c * ‖mapP_rat ℝ f u - PSquare.map g t‖ := by
  let := NormedSpace.restrictScalars ℚ ℝ H
  refine (denseRange_mapP_rat (.id H) denseRange_id).induction_on t
    (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro v
  rw [map_mapP_rat, map_mapP_rat, ← mapP_rat_coprod_sub, ← mapP_rat_coprod_sub]
  refine norm_mapP_rat_le _ _ hc ?_ _
  rintro ⟨x, y⟩
  simpa using h x (-y)

end OAI.Analysis.Langlands.Square
