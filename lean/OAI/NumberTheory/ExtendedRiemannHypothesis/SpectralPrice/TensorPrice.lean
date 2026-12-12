module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs
public import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Basic
import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum
import OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.BaseChange
import OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry

/-!
# From prices to spectral spaces

For any sites, `Price.toRates` turns a price with trivial absolute value
into compatible logarithmic spectral prices. The map `Price.toTensorPrice`
realizes the same conversion for fields that are not number fields,
including finite fields.

Both maps convert natural logarithms to binary logarithms and preserve
width, even when the width is zero.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open TensorPrice (Raw Obj)
open scoped Classical

variable {S K : Type} [Field K] {W : Finset S → ℝ}

variable (p : Price W (trivAV K))

/-- Descend evaluation along the quotient by format isomorphism
(with all zeros identified). -/
private def quoteVal : Obj K S → WithBot ℝ :=
  Quotient.lift (fun r => p.val r.lay r.val) (by
    intro r s h
    change Raw.Rel r s at h
    exact le_antisymm (p.val_le_of_res h.symm.res)
      (p.val_le_of_res h.res))

private lemma quoteVal_bot {x} : p.quoteVal x = ⊥ ↔ x = 0 := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact p.val_eq_bot.trans Raw.obj_zero.symm

private lemma quoteVal_res {x y : Obj K S} (h : x.Res y) :
    p.quoteVal y ≤ p.quoteVal x := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_le_of_res (Obj.res_obj.mp h)

private lemma quoteVal_mul (x y : Obj K S) :
    p.quoteVal (x * y) = p.quoteVal x + p.quoteVal y := by
  obtain ⟨_, rfl⟩ := x.exists_rep
  obtain ⟨_, rfl⟩ := y.exists_rep
  exact p.val_tmul ..

private lemma quoteVal_one : p.quoteVal 1 = 0 :=
  p.val_one (.subsingle S Unit)

private lemma quoteVal_label {I : Type} [Finite I] [Nonempty I]
    (g : I → S) (X : Type) [Finite X] [Nonempty X] :
    p.quoteVal (Raw.label K g X).obj =
      ↑(W (Set.finite_range g).toFinset * Real.log (Nat.card X)) := by
  let := Fintype.ofFinite I
  rw [show (Set.finite_range g).toFinset = Finset.univ.image g by ext; simp]
  exact p.val_shared g X

/-- The IsPoint case after normalizing by positive width. -/
private lemma quoteVal_point {s : Finset S} (hs : s.Nonempty) (hW : 0 < W s) :
    IsPoint (fun x => expBot (scaleBot (W s)⁻¹
      (p.quoteVal (Obj.map (Subtype.val : s → S) x)))) where
  nonneg _ := expBot_nonneg _
  zero := by rw [map_zero, p.quoteVal_bot.mpr rfl, scaleBot_bot, expBot_bot]
  one := by rw [map_one, p.quoteVal_one, scaleBot_zero, expBot_zero]
  res h := expBot_le_expBot.mpr <|
    scaleBot_mono (inv_nonneg.mpr hW.le) <| p.quoteVal_res (h.map _)
  mul _ _ := by rw [map_mul, p.quoteVal_mul, scaleBot_add, expBot_add]
  direct L t hr := by
    let M := L.map (Subtype.val : s → S)
    change expBot (scaleBot (W s)⁻¹ (p.val M (∑ j, t j))) =
      ∑ j, expBot (scaleBot (W s)⁻¹ (p.val M (t j)))
    have hm : M.supp ⊆ s := by
      unfold M
      rw [Layout.supp_map]
      rintro _ ⟨a, _, rfl⟩
      exact a.property
    have ht : IsBlock s M t :=
      fun a ha _ _ _ _ h h₁ h₂ =>
        hr ⟨a, ha⟩ _ _ _ _ h₁ h₂ (h ⟨a, ha⟩ rfl)
    rw [p.direct hs hm ht, expBot_soft hW.ne']

/-- At width zero, all nonzero tensors cost zero.
They are sandwiched between unit and full label. -/
private lemma quoteVal_zero {s : Finset S} (h : s.Nonempty → W s = 0)
    {x : Obj K s} (hx : x ≠ 0) :
    p.quoteVal (Obj.map (Subtype.val : s → S) x) = 0 := by
  let F := Obj.map (K := K) (Subtype.val : s → S)
  apply le_antisymm
  · by_cases hs : s.Nonempty
    · have := hs.to_subtype
      obtain ⟨r, rfl⟩ := x.exists_rep
      obtain ⟨i, _⟩ := r.exists_ne hx
      have : Nonempty r.X := ⟨i⟩
      have ef := (Raw.format id r (by simp)).map (Subtype.val : s → S)
      refine (p.quoteVal_res ef).trans ?_
      rw [← Raw.map_obj, Raw.map_label, Function.comp_id, p.quoteVal_label]
      simp [h hs]
    · have : Subsingleton (↥s) := ⟨fun a => (hs ⟨a, a.property⟩).elim⟩
      have e : (F 1).Res (F x) := (res_lone one_ne_zero x).map _
      simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e
  · have e : (F x).Res (F 1) := (Obj.Res.one hx).map _
    simpa only [map_one, p.quoteVal_one] using p.quoteVal_res e

private lemma quoteVal_isRates :
    IsRates (fun x => (p.quoteVal x).unbotD 0 / Real.log 2) := by
  intro s
  by_cases h : s.Nonempty ∧ 0 < W s
  · refine Or.inr ⟨⟨_, p.quoteVal_point h.1 h.2⟩, _, h.2, fun x => ?_⟩
    suffices ∀ y : WithBot ℝ, y.unbotD 0 / Real.log 2 =
        W s * Real.logb 2 (expBot (scaleBot (W s)⁻¹ y)) from this _
    intro y
    cases y with
    | bot =>
      change (0 : ℝ) / Real.log 2 = W s * Real.logb 2 0
      simp
    | coe y =>
      change y / Real.log 2 = W s * Real.logb 2 (Real.exp ((W s)⁻¹ * y))
      rw [Real.logb, Real.log_exp, ← mul_div_assoc, mul_inv_cancel_left₀ h.2.ne']
  · have hz : s.Nonempty → W s = 0 :=
      fun hs => le_antisymm (le_of_not_gt fun hw => h ⟨hs, hw⟩) (p.width_nonneg _ hs)
    refine Or.inl fun x => ?_
    dsimp only
    by_cases hx : x = 0
    · rw [hx, map_zero, p.quoteVal_bot.mpr rfl, WithBot.unbotD_bot, zero_div]
    · rw [p.quoteVal_zero hz hx]
      exact zero_div _

/-- A price with trivial absolute value gives compatible log-spectral prices. -/
public def toRates : Rates K S := ⟨_, p.quoteVal_isRates⟩

/-- Conversion of log-price. Both zero at zero. -/
public theorem toRates_apply {X : Type} [Finite X] (L : Layout S X) (t : X → K) :
    p.toRates (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _

/-- Agreement of width. -/
public theorem toRates_width {I : Type} [Finite I] [Nonempty I] (g : I → S) :
    p.toRates.width g = W (Set.finite_range g).toFinset := by
  change (p.quoteVal (Raw.label K g (Fin 2)).obj).unbotD 0 / Real.log 2 = _
  rw [p.quoteVal_label, WithBot.unbotD_coe, Nat.card_fin, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']

attribute [local instance] priceCorrespondence

/-- The tensor price corresponding to a price with trivial absolute value. -/
public def toTensorPrice (hn : ¬ NumberField K) : TensorPrice.Price K S :=
  ⟨_, PriceCorrespondence.price hn p.toRates⟩

/-- Conversion of log-price. Both zero at zero. -/
public theorem toTensorPrice_apply (hn : ¬ NumberField K) {X : Type} [Finite X]
    (L : Layout S X) (t : X → K) :
    p.toTensorPrice hn (Raw.of L t).obj = p.real L t / Real.log 2 := Eq.refl _

/-- Agreement of width. -/
public theorem toTensorPrice_width (hn : ¬ NumberField K) {I : Type}
    [Finite I] [Nonempty I] (g : I → S) :
    (p.toTensorPrice hn).width g = W (Set.finite_range g).toFinset :=
  p.toRates_width g

/-- Agreement of distance on the plane. -/
public theorem toTensorPrice_d (q : PlanePrice (trivAV K)) (hn : ¬ NumberField K) :
    (q.toTensorPrice hn).d = dist := by
  funext a b
  rw [TensorPrice.Price.d, Raw.edge_label]
  let f (i : Bool) := if i = true then b else a
  change (q.toTensorPrice hn).width f = _
  have e : (Set.finite_range f).toFinset = {a, b} := by
    ext
    simp [f, eq_comm]
  rw [q.toTensorPrice_width, e, Flat.Cap.width_pair]

end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
