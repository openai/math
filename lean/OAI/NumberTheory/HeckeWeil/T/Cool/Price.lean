module
public import OAI.NumberTheory.HeckeWeil.T.Cool.Limit

/-!
# Cold price rules from limit (based on OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Tangent)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.T

open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis (IsBlock soft)
open Filter
open scoped Classical

variable {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Field K]

variable {C : Tariff K}
variable {X Y : Type} [Finite X] [Finite Y]

namespace Cool

variable {R F : Type} [CommRing R] [Field F] {s : Side}

namespace Quench

variable (D : Quench R C F s) (P : Price E C)

open scoped OAI.NumberTheory.ExtendedRiemannHypothesis

variable (L : Layout E X) (T : X → R)

/-- Some zero-preserving lift. -/
def lift (x : F) := if x = 0 then 0 else (D.surj x).choose

@[simp] lemma j_lift (x : F) : D.j (D.lift x) = x := by
  unfold lift
  split
  · simp_all
  · exact (D.surj x).choose_spec

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Finite X] in
lemma lift_pure {f : X → F} (hf : L.Pure f) :
    ∃ g : X → R, L.Pure g ∧ D.j ∘ g = f := by
  obtain ⟨s, c, h, hat, hf⟩ := hf
  refine ⟨fun x => D.lift c * ∏ i ∈ s, D.lift (h i x),
    ⟨s, D.lift c, (fun i x => D.lift (h i x)), (fun i => (hat i).then_apply _), (fun _ => rfl)⟩,
    by ext; simp [hf]⟩

/-- Limit price on target field. -/
def val (f : X → F) := D.quoteLim P L (D.lift ∘ f)

lemma val_of_lift {f : X → F} (h : D.j ∘ T = f) : D.val P L f = D.quoteLim P L T :=
  D.descend P L (by ext; simp [← h])

lemma val_eq_bot {f : X → F} : D.val P L f = ⊥ ↔ f = 0 := by
  simp [val, eq_bot, Function.comp_def]

lemma val_zero : D.val P L 0 = ⊥ := D.val_eq_bot P L |>.mpr rfl

lemma val_tmul (M : Layout E Y) (U V) :
    D.val P (L.prod M) (tmul U V) = D.val P L U + D.val P M V := by
  rw [D.val_of_lift P _ (tmul (D.lift ∘ U) (D.lift ∘ V)) (by ext; simp), val, val]
  apply tendsto_nhds_unique_of_eventuallyEq (D.limit P _ _) ((D.limit P L _).add (D.limit P M _))
  refine Eventually.of_forall fun a => ?_
  have hi (T : X → R) (S : Y → R) : D.i ∘ tmul T S = tmul (D.i ∘ T) (D.i ∘ S) := by
    ext; simp
  simp only [rate, Layout.map_prod, hi, P.val_tmul, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]

variable {I : Type} [Fintype I]

lemma val_direct {z : Finset E} {U : I → X → F}
    (hs : z.Nonempty) (hL : L.supp ⊆ z) (hU : IsBlock z L U) :
    D.val P L (∑ i, U i) = soft (width z) (fun i => D.val P L (U i)) := by
  rw [D.val_of_lift P _ (∑ i, D.lift ∘ U i) (by ext; simp)]
  refine (D.sum P L hs hL _).2 ?_
  intro z hz i j x y he hx hy
  refine hU z hz i j x y he (fun h => hx ?_) (fun h => hy ?_) <;> simp [h, lift]

lemma val_smul (c : F) (U) :
    D.val P L (c • U) = (Tariff.cold F).scalar c + D.val P L U := by
  rw [D.val_of_lift P _ (D.lift c • (D.lift ∘ U)) (by ext; simp), val]
  have h := D.scalar (D.lift c)
  rw [j_lift] at h
  apply tendsto_nhds_unique_of_eventuallyEq (D.limit P _ _) (h.add (D.limit P _ _))
  refine Eventually.of_forall fun a => ?_
  have hi : D.i ∘ (D.lift c • (D.lift ∘ U)) = D.i (D.lift c) • (D.i ∘ (D.lift ∘ U)) := by
    ext; simp
  simp only [rate, hi, P.val_smul, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]

lemma val_mv {L : Layout E X} {M : Layout E Y}
    {A : Matrix Y X F} (ha : IsLocal L M A) (U) :
    D.val P M (mv A U) ≤ D.val P L U + (Tariff.cold F).feeOp A := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨g, hg, e⟩ := D.lift_pure _ ha
  have e' y x : D.j (g (y, x)) = A y x := congrFun e (y, x)
  have hc : (Tariff.cold F).mass (D.j ∘ g) ≤ (Tariff.cold F).feeOp A := by
    rw [e, Tariff.mass_eq, (Tariff.cold F).c_nonarch not_false, OAI.NumberTheory.ExtendedRiemannHypothesis.soft_zero]
    exact Finset.sup_le (fun i _ => (Tariff.cold F).le_feeOp ..)
  let W (y : Y) := ∑ x, g (y, x) * D.lift (U x)
  rw [D.val_of_lift P _ W (by ext; simp [W, e', mv_apply]), val]
  refine le_trans ?_ (add_le_add le_rfl hc)
  apply le_of_tendsto_of_tendsto (D.limit P _ _) ((D.limit P _ _).add (D.mass g))
  filter_upwards [s.pos] with a hpos
  dsimp only [rate]
  rw [← OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add]
  apply OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono (inv_pos.mpr hpos).le
  let B := Matrix.of fun y x => D.i (g (y, x))
  have hB : IsLocal L M B := hg.hom D.i
  rw [show D.i ∘ W = mv B (D.i ∘ (D.lift ∘ U)) by ext; simp [W, B, mv_apply]]
  exact (P.rules.val_mv (hB.map _) _).trans (add_le_add le_rfl (C.feeOp_bound B))

lemma move (M : Layout E Y) (a b : E) (U) :
    D.val P ((Layout.atom b X).prod M) U ≤
      D.val P ((Layout.atom a X).prod M) U + ↑(dist a b * Real.log (Nat.card X)) := by
  unfold val
  apply le_of_tendsto_of_tendsto (D.limit P _ _) ((D.limit P _ _).add tendsto_const_nhds)
  filter_upwards [s.pos] with t ht
  simp only [rate, Layout.map_prod, Layout.map_atom]
  refine (OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_mono (inv_pos.mpr ht).le (P.move _ (t • a) _ _)).trans ?_
  rw [OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_add, OAI.NumberTheory.ExtendedRiemannHypothesis.scaleBot_coe, dist_smul₀, Real.norm_eq_abs, abs_of_pos ht,
    mul_assoc, inv_mul_cancel_left₀ ht.ne']

/-- Cold price. -/
def cold : Price E (Tariff.cold F) where
  val L U := D.val P L U
  val_eq_bot := D.val_eq_bot P _
  val_tmul := D.val_tmul P
  val_smul := D.val_smul P
  val_mv ha U := by rw [← Tariff.feeOp]; exact D.val_mv P ha U
  direct hs hL hU := by
    rw [(Tariff.cold F).c_nonarch not_false, add_zero]
    exact D.val_direct P _ hs hL hU
  move := D.move P

/-- Quenched price is exact. -/
def ice : ExactPrice E F where
  toPrice := D.cold P
  hom _ _ _ hr := D.scale P _ _ hr
  transl L U e := by
    let Q := D.cold P
    have hs : L.view.Separates := fun _ _ => L.separate
    have h := Q.sc_transl not_false hs (.const 0) U e
    simp only [Price.sc_const, WithBot.coe_zero, add_zero, ← Layout.view_map,
      Q.rules.vval_view] at h
    exact h

end Quench
end Cool

end OAI.NumberTheory.HeckeWeil.T
