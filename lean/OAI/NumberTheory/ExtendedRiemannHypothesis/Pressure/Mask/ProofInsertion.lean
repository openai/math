module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Pressure.Mask.ProofScalar

/-!
# Abstract insertion bound

We add a family of taps, all of one form, to a full regular
model, preserving regularity. After extrusion by a list of
shifts, we can instead add the family with all translates,
paying the same increment. By the scalar formula this increment
is bounded by the Bose integral of the excess over taps already
available for that form in the extruded model (under suitable
conditions on intercepts).

The intended application: we want excess only over some existing
read, which need not be by taps and need not be convex. We extrude
in order to convexify: the existing read plus the sum of hinges
will be majorized by a convex tap profile in the extruded model.
The excess over those taps is bounded by the one we wanted.
-/

public section

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup

variable {R K L X Y I J D : Type} [CommRing R] [Field K]
  [Fintype Y] [Finite I] [Finite J] [Nonempty J] [Finite D] [Nonempty D]
  (S : Setup R K) {r : Y → Pair} {a : I → Pair} {A : I → Y → R}
  (hreg : Regular r a A) (hf : Full r a A)
  (B : Y → R) {b : J → Pair} (hb : Regular r b (fun _ => B))
  {g : PL} (h0 : env b 0 < g 0)
  {l : List Pair} (hl : ∀ d ∈ l, d.b < 0)
  {v : D → Pair} {c : Pair} (hv : TopTap v c)
  (he : g + hinges l ≤ env v)
  (htap : ∀ i, (model r (boxed a l) (fun ix => A ix.1)).Taps
    (Signal.lin B Signal.var) (v i))

include hreg hf hb h0 hl hv he htap

lemma cost_insertion :
    S.cost r (Sum.elim a b) (Sum.elim A (fun _ => B)) ≤
      S.cost r a A + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  -- Extrude both models. Both costs go up by the same amount.
  have hf' : Full r (Sum.elim a b) (Sum.elim A (fun _ => B)) := by
    intro y
    obtain ⟨i, hi, hi'⟩ := hf y
    exact ⟨.inl i, hi, hi'⟩
  rw [← (EReal.addLECancellable_coe
      (Fintype.card Y * ∫ p, hinges l p ∂bose S.t)).add_le_add_iff_right,
    add_right_comm (S.cost r a A),
    ← S.cost_boxed _ _ _ hreg hf hl, ← S.cost_boxed _ _ _ (hreg.join hb) hf' hl]
  -- In the extruded system apply the scalar increment bound.
  have hb' (i) : Below (boxed b l i) c := by
    have h : env (boxed b l) 0 < env v 0 := by
      rw [env_boxed]
      exact (add_lt_add_left h0 (hinges l 0)).trans_le (he 0)
    have hi := (le_env (boxed b l) i 0).trans_lt h
    have hc := hv.near.self_of_nhds
    simp only [PL.sub_apply, Pair.pl_apply, Pair.apply_zero, sub_eq_zero] at hi hc
    exact .inr (hi.trans_eq hc)
  have hs := S.le_add_excess _ _ 1 (boxed b l) hv hb' htap
  rw [model_addTaps _ _ _ _ (fun _ => B)] at hs
  refine le_trans ?_ (hs.trans ?_)
  · -- The family of extruded taps of the joint model
    -- is just the union after extruding separately.
    apply S.cost_mono_reindex
    rintro ⟨(i | j), x⟩
    · exact ⟨.inl (i, x), rfl, rfl⟩
    · exact ⟨.inr (j, x), rfl, rfl⟩
  · -- Compare the excesses, using domination of the
    -- would-be read (plus hinges) by the tap envelope.
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    refine integral_mono_of_nonneg (.of_forall (fun _ => posPart_nonneg _))
      (PL.integrable_excess h0 S.t) (.of_forall fun p => ?_)
    simp only [env_boxed, PL.add_apply]
    refine max_le_max ?_ le_rfl
    exact (sub_le_sub_left (he p) _).trans_eq (add_sub_add_right_eq_sub _ _ _)

/-- Transfer to actual systems: if all taps and rows of the model
are available on substitution, bound the actual increment. -/
lemma insertion [Finite L] [Finite X] (T : Bose R L X)
    (z : Y → Signal R L X) (w : BoseWeight K L X)
    (hr : ∀ y, T.Taps (z y) (r y))
    (ha : ∀ i, T.Taps (Signal.lin (A i) z) (a i)) :
    (T.addTaps b (fun _ => Signal.lin B z)).press S.P S.t w ≤
      T.press S.P S.t w + (↑(∫ p, (env b p - g p)⁺ ∂bose S.t) : EReal) := by
  have hc : AddLECancellable (S.cost r a A) := by
    obtain ⟨_, h⟩ := S.exists_cost hreg
    rw [h]
    exact EReal.addLECancellable_coe _
  rw [← hc.add_le_add_iff_right, add_right_comm (T.press S.P S.t w), add_assoc]
  exact (S.increment r a A b (fun _ => B) T z w hr ha).trans
    (add_le_add_right (S.cost_insertion hreg hf B hb h0 hl hv he htap) _)

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
