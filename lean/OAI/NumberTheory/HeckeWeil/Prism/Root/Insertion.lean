module

public import OAI.NumberTheory.HeckeWeil.Prism.Root.Scalar

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Prism.Insertion

open T MvPolynomial MeasureTheory

local notation "PairS" => Pair Site

variable {K : Type} [Field K] {T : Tariff K} [Quiet T] [SaleAPI]
variable [WidthRules] [Price.ScoreRules] [KernelAPI]
variable (P : Price Site T)
variable {D : Type} [CommRing D] [Algebra K D]
variable {Y I J : Type} [Fintype Y] [Fintype I] [Fintype J]

variable {H : Type} [Fintype H] [Nonempty H] [Nonempty J]
  {r : Y → PairS} {a : I → PairS} {A : I → Y → ℤ}
  (hreg : Regular r a A) (hf : Full r a A)
  (B : Y → ℤ) {b : J → PairS} (hb : Regular r b (fun _ => B))
  {g : PL Site} (h0 : env b 0 < g 0)
  {l : List PairS} (hl : ∀ d ∈ l, d.b < 0)
  {v : H → PairS} {c : PairS} (hv : TopTap v c)
  (he : g + hinges l ≤ env v)
  (htap : ∀ i, (tab P r (boxed a l) (fun ix => A ix.1)).Has
    (combo B X) (v i))

include hreg hf hb h0 hl hv he htap

lemma cost_insertion :
    cost P r (Sum.elim a b) (Sum.elim A (fun _ => B)) ≤
      cost P r a A + (↑(∫ p, (env b p - g p)⁺ ∂bose 0) : EReal) := by
  -- Extrude both models. Both costs go up by the same amount.
  have hf' : Full r (Sum.elim a b) (Sum.elim A (fun _ => B)) := by
    intro y
    obtain ⟨i, hi, hi'⟩ := hf y
    exact ⟨.inl i, hi, hi'⟩
  rw [← (EReal.addLECancellable_coe
      (Fintype.card Y * ∫ p, hinges l p ∂bose 0)).add_le_add_iff_right,
    add_right_comm (cost P r a A),
    ← cost_boxed P _ _ _ hreg hf hl, ← cost_boxed P _ _ _ (hreg.join hb) hf' hl]
  -- In the extruded system apply the scalar increment bound.
  have hb' (i) : Below (boxed b l i) c := by
    have h : env (boxed b l) 0 < env v 0 := by
      rw [env_boxed]
      exact (add_lt_add_left h0 (hinges l 0)).trans_le (he 0)
    have hi := (le_env (boxed b l) i 0).trans_lt h
    have hc := hv.near.self_of_nhds
    simp only [PL.sub_apply, Pair.pl_apply, Pair.apply_zero, sub_eq_zero] at hi hc
    exact .inr (hi.trans_eq hc)
  have hs := le_add_excess P _ _ (roots K K r) (boxed b l) hv hb' htap
  rw [model_addTaps P _ _ _ _ (fun _ => B) , tab_price, tab_price] at hs
  refine le_trans ?_ (hs.trans ?_)
  · -- The family of extruded taps of the joint model
    -- is just the union after extruding separately.
    apply cost_mono_reindex P
    rintro ⟨(i | j), x⟩
    · exact ⟨.inl (i, x), rfl, rfl⟩
    · exact ⟨.inr (j, x), rfl, rfl⟩
  · -- Compare the excesses, using domination of the
    -- would-be read (plus hinges) by the tap envelope.
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    refine integral_mono_of_nonneg (.of_forall (fun _ => posPart_nonneg _))
      (PL.integrable_excess h0 0) (.of_forall fun p => ?_)
    simp only [env_boxed, PL.add_apply]
    refine max_le_max ?_ le_rfl
    exact (sub_le_sub_left (he p) _).trans_eq (add_sub_add_right_eq_sub _ _ _)

/-- Transfer to actual systems: if all taps and rows of the model
are available on substitution, bound the actual increment. -/
lemma insertion (x : Bell P D)
    (z : Y → D) (w : Feat (D →ₗ[K] K))
    (hr : ∀ y, x.Has (z y) (r y))
    (ha : ∀ i, x.Has (combo (A i) z) (a i)) :
    (x * pipe P b (fun _ => combo B z)).eval w ≤
      x.eval w + (↑(∫ p, (env b p - g p)⁺ ∂bose 0) : EReal) := by
  have hc : AddLECancellable (cost P r a A) := by
    obtain ⟨_, h⟩ := exists_cost P hreg
    rw [h]
    exact EReal.addLECancellable_coe _
  rw [← hc.add_le_add_iff_right, add_right_comm (x.eval w), add_assoc]
  exact (incremental_cost r a A b (fun _ => B) x z hr ha w).trans
    (add_le_add_right (cost_insertion P hreg hf B hb h0 hl hv he htap) _)

end OAI.NumberTheory.HeckeWeil.Prism.Insertion
