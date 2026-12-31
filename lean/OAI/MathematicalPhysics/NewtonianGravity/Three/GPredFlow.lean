module

public import OAI.MathematicalPhysics.NewtonianGravity.Three.FlowSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Phase
public import OAI.MathematicalPhysics.NewtonianGravity.Three.Poly
import OAI.MathematicalPhysics.NewtonianGravity.NC.CLM
import OAI.MathematicalPhysics.NewtonianGravity.NC.Field
import OAI.MathematicalPhysics.NewtonianGravity.Three.GermFlow
import OAI.MathematicalPhysics.NewtonianGravity.NC.LateCore

/-!
# Prediction through composition, flows and phase evaluation

For flow exponentials of fields of small-power size, one can use
fixed-order Taylor sums of repeated directional derivatives.
-/

public section
noncomputable section

namespace OAI.MathematicalPhysics.NewtonianGravity.Three

open Filter NC

variable {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

variable [Coord E] [Coord F] [Coord G]

variable {κ : Type} {o : Outer κ} {ι : κ → Type} {C : ∀ k, Ctx (ι k)}
    {S : κ → Set E} {T : κ → Set F} {U : κ → Set G}
    {f : ∀ k, LMap (C k).l (S k) (T k)}

omit [CompleteSpace G] in
@[nc] theorem GCheap.pre {a : ∀ k, LGerm (C k).l (T k) G}
    (ha : GCheap o C a) (hf : GCheap o C (fun k => (f k).toG))
    (big : o.Big C) :
    GCheap o C (fun k => (a k).pre (f k)) := by
  refine of_compute big ?_ ?_
  · obtain ⟨d, h⟩ := ha.moderate
    exact ⟨d, h.mono fun k hk => hk.pre _⟩
  intro β R j x hx
  have hy : GCValid o C T R j (fun b => (f (j b).1).rep (j b).2 (x b)) := by
    refine ⟨hx.toValid, ?_, hf.compute hx⟩
    filter_upwards [hx.toValid.select, hx.lands] with k sel hx
    intro v hv
    obtain ⟨i, he, hi⟩ := sel (NeBot.mono inferInstance hv)
    have hl := (f k).rep_ok.lands hi hx
    refine (hl.congr ?_) v hv
    filter_upwards [he] with b hb
    rw [hb]
  have he := hx.rep_eq (Eventually.of_forall fun k => (a k).rep_ok.pre (f k).rep_ok)
  exact (ha.compute hy).congr (EventuallyEq.symm he)

theorem GCheap.comp {g : ∀ k, LMap (C k).l (T k) (U k)}
    (hg : GCheap o C (fun k => (g k).toG))
    (hf : GCheap o C (fun k => (f k).toG)) (big : o.Big C) :
    GCheap o C (fun k => ((g k).comp (f k)).toG) :=
  hg.pre hf big

theorem GCheap.flowExp {X : ∀ k, LGerm (C k).l (S k) E}
    (h : GCheap o C X) {p : ℝ} (hp : p < 0)
    (hX : ∀ᶠ k in o.l, GEst (fun i => (2 ^ (C k).n i : ℝ) ^ p) (X k))
    (big : o.Big C) :
    GCheap o C (fun k => (flowExp (X k)).val.toG) := by
  refine limit ⟨0, Eventually.of_forall fun k => ?_⟩ ?_ big
  · simp only [Real.rpow_zero]
    exact LMap.est _
  intro q
  obtain ⟨n, hn⟩ := exists_nat_gt (q / -p)
  have him : (n.succ : ℝ) * p ≤ -q := by
    have h := (div_lt_iff₀ (neg_pos.mpr hp)).mp hn
    rw [mul_neg] at h
    rw [Nat.cast_succ, add_mul, one_mul]
    exact ((add_lt_of_neg_right _ hp).trans ((neg_neg _).symm.trans_lt (neg_lt_neg h))).le
  refine ⟨fun k => ∑ i ∈ Finset.range (n + 1),
    (i.factorial : ℝ)⁻¹ • iterDir (X k) (.ident _) i, .sum (fun i hi => ?_) big, ?_⟩
  · clear hi
    refine const_smul ?_ (by nc) big
    induction i with
    | zero => exact ident big
    | succ _ ih => exact ih.dir h big
  filter_upwards [hX, big] with k hk hb
  let w (d : ℝ) (i : ι k) := (2 ^ (C k).n i : ℝ) ^ d
  have ht : Tendsto (w p) (C k).l (nhds 0) := by
    have h := tendsto_rpow_neg_atTop (neg_pos.mpr hp)
    rw [neg_neg] at h
    exact h.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp hb)
  have hc : GComplete (X k) := GSmall.complete ⟨_, ht, hk⟩
  rw [← congrArg LMap.toG (LMap.ident_comp _)]
  apply hc.taylor
  have he (m : ℕ) : GEst (w (m * p)) (iterDir (X k) (.ident _) m) := by
    induction m with
    | zero =>
      simp only [w, Nat.cast_zero, zero_mul, Real.rpow_zero]
      exact GEst.ident
    | succ m ih =>
      have he : w (m.succ * p) = w (m * p) * w p := by
        ext i
        simp only [w, Nat.cast_succ, add_mul, one_mul]
        exact Real.rpow_add (by positivity) _ _
      rw [he]
      exact ih.dir hk
  refine (he _).mono (Asymptotics.isBigO_of_le _ fun i => ?_)
  dsimp only [w]
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) him

end OAI.MathematicalPhysics.NewtonianGravity.Three

/-!
## Prediction through phase evaluation

With a cheap base tensor, offset unit and reciprocal,
prediction of coefficients implies prediction of Hamiltonian values and fields.
We use the product rule and simple formulas for the generators (base and axis),
rather than predicting the phase tensor directly.
-/

namespace OAI.MathematicalPhysics.NewtonianGravity.Three
open Filter NC

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Coord E]
    {κ : Type} {o : Outer κ} {ι : κ → Type} {C : ∀ k, Ctx (ι k)}
    {S : κ → Set E} {d : ℕ}
    {H : ∀ k, PolyHam d (LGerm (C k).l (S k) ℝ)}

/-- Induct up to eventual equality. Build monomials one variable at a time. -/
theorem PolyCheap.induction_mul_X
    {P : (∀ k, PolyHam d (LGerm (C k).l (S k) ℝ)) → Prop}
    (h : PolyCheap o C H) (big : o.Big C)
    (base : ∀ {a}, GCheap o C a → P (fun k => MvPolynomial.C (a k)))
    (add : ∀ {x y}, P x → P y → P (fun k => x k + y k))
    (mul_X : ∀ {x}, P x → ∀ i, P (fun k => x k * MvPolynomial.X i))
    (congr : ∀ {x y}, P x → (∀ᶠ k in o.l, x k = y k) → P y) : P H := by
  refine h.induction big ?_ add congr
  intro m a ha
  induction m using Finsupp.induction₂ with
  | zero => exact base ha
  | add_single i n m _ hn h =>
    clear hn
    induction n with
    | zero => simpa only [Finsupp.single_zero, add_zero]
    | succ n ih =>
      apply congr (mul_X ih i)
      exact Eventually.of_forall fun k => by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, Finsupp.single_add, add_assoc]

@[nc] theorem GCheap.offsets (big : o.Big C) :
    GCheap o C (fun k => (offsets : PhGerm _ (S k) d _)) :=
  (ident big).map (by nc) big

@[nc] theorem GCheap.zpos (i : Axis d) (big : o.Big C) :
    GCheap o C (fun k => (zpos i : PhGerm _ (S k) d ℝ)) := by
  refine (offsets big).map (fun _ _ _ => RunsR.clm fun x hx => ?_) big
  change RunsR _ _ (fun a => x a i)
  nc

variable [CompleteSpace E]

@[nc] theorem GCheap.onPh {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [Coord F]
    {a : ∀ k, LGerm (C k).l (S k) F}
    (ha : GCheap o C a) (d : ℕ) (big : o.Big C) :
    GCheap o C (fun k => (a k).onPh d) := by
  let p (k : κ) : LMap (C k).l (ph (S k) d) (S k) := .fst
  have hp : GCheap o C (fun k => (p k).toG) :=
    (ident big).map (L := fun _ => ContinuousLinearMap.fst ℝ E (Pairs d ℝ)) (by nc) big
  exact ha.pre hp big

open PolyHam

variable {π : ∀ k, Tensor (.local (C k).l (S k))} {s : ∀ k, (LGerm (C k).l (S k) ℝ)ˣ}

@[nc] theorem GCheap.xpos (hs : GCheap o C (fun k => (s k).val)) (i : Axis d)
    (big : o.Big C) : GCheap o C (fun k => xpos (s k) i) :=
  (hs.onPh _ big).mul (zpos i big) big

private theorem nc_vec (i : Axis d) : NCConst (i.vec : Pairs d ℝ) := by
  cases i <;> unfold Axis.vec <;> simp only [Axis.sign] <;> nc

@[nc] theorem GCheap.fieldPh
    (hπ : GCheap o C (fun k => (π k).tensor))
    (hs : GCheap o C (fun k => (s k).val))
    (hi : GCheap o C (fun k => (s k)⁻¹.val))
    (h : PolyCheap o C H) (big : o.Big C) :
    GCheap o C (fun k => fieldPh (π k) (s k) (H k)) := by
  refine (h.induction_mul_X (P := fun H =>
    GCheap o C (fun k => evalPh (s k) (H k)) ∧
    GCheap o C (fun k => PolyHam.fieldPh (π k) (s k) (H k))) big ?_ ?_ ?_ ?_).2
  · intro a ha
    simp only [fieldPh_def, evalPh_C, Tensor.ham_onPh]
    refine ⟨ha.onPh d big, ((hπ.ham ha big).onPh d big).pair ?_ big⟩
    exact (((hi.mul (hπ.pb hs ha big) big).neg big).onPh d big).smul (offsets big) big
  · intro x y hx hy
    simp only [map_add]
    exact ⟨hx.1.add hy.1 big, hx.2.add hy.2 big⟩
  · intro x hx i
    simp only [fieldPh_def, map_mul, evalPh_X, Tensor.ham_mul, Tensor.ham_xpos]
    have hz := hs.xpos i big
    refine ⟨hx.1.mul hz big, (hx.1.smul ?_ big).add (hz.smul hx.2 big) big⟩
    exact (zero big).pair
      ((hi.onPh d big).smul (const (.const (fun _ => nc_vec i) big) big) big) big
  · intro x y hx hxy
    exact ⟨hx.1.congr (hxy.mono fun k => congrArg _), hx.2.congr (hxy.mono fun k => congrArg _)⟩

end OAI.MathematicalPhysics.NewtonianGravity.Three
