module

public import OAI.MathematicalPhysics.NewtonianGravity.NC.Vector
import OAI.MathematicalPhysics.NewtonianGravity.NC.CommonArith

/-!
# Products and arrays

Coordinate formulas for products (concatenation) and arrays (row-major),
and the resulting bounds on coordinate change of norm (`GoodDim`). Under the
dimension conditions, evaluating the pieces is equivalent to evaluating the
whole, even for arrays of varying length. In the latter case observe that a
computed coordinate's row and column indices also depend on the dimension,
so may be computed in mode `m` but not NC; for assembly, we use that this
still allows array access, since the length is polynomially bounded.
-/

@[expose] public section
noncomputable section
namespace OAI.MathematicalPhysics.NewtonianGravity.NC
open Filter
open scoped Topology

universe u v

variable {α : Type u} {C : Ctx α} {m : Mode}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [Coord X]
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Coord Y]
variable {E : α → Type} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, Coord (E a)]
variable {F : α → Type} [∀ a, NormedAddCommGroup (F a)]
  [∀ a, NormedSpace ℝ (F a)] [∀ a, Coord (F a)]
variable {ι : Type} [Fintype ι] {n : α → ℕ}

namespace Coord

/-! Coordinate layout -/

private theorem at_reorder {ι κ : Type} [Fintype ι] [Fintype κ]
    (u : ι ≃ κ) (x : ι → ℝ) (i : ι) :
    reorder u x (u i) = x i :=
  congrArg x (u.symm_apply_apply i)

private theorem e_prod (x : X × Y) (k : Fin (d X) ⊕ Fin (d Y)) :
    e (X × Y) x (finSumFinEquiv k) =
      Sum.elim (e X x.1) (e Y x.2) k :=
  at_reorder _ _ _

theorem e_prod_left (x : X × Y) (i : Fin (d X)) :
    e (X × Y) x (i.castAdd (d Y)) = e X x.1 i :=
  e_prod x (.inl i)

theorem e_prod_right (x : X × Y) (i : Fin (d Y)) :
    e (X × Y) x (i.natAdd (d X)) = e Y x.2 i :=
  e_prod x (.inr i)

private theorem right_bound {a b : ℕ} (i : Fin (a+b)) (h : ¬ i.val < a) :
    i.val - a < b := by omega

private theorem e_pair (x : X) (y : Y) (i : Fin (d X + d Y)) :
    e (X × Y) (x, y) i =
      if h : i.val < d X then e X x ⟨i.val, h⟩
      else e Y y ⟨i.val - d X, right_bound i h⟩ := by
  split
  · rename_i h
    exact e_prod_left (x, y) ⟨i.val, h⟩
  · rename_i h
    refine Eq.trans ?_ (e_prod_right (x, y) _)
    exact congrArg (e (X × Y) (x, y)) (Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt h)).symm)

theorem e_pi_row (x : ι → X) (i : ι) (j : Fin (d X)) :
    e (ι → X) x (rowIndex ι _ (i, j)) = e X (x i) j :=
  at_reorder (rowIndex ι (d X)) (fun p => e X (x p.1) p.2) (i, j)

theorem rowIndex_val (s : ℕ) (i : ι) (j : Fin s) :
    (rowIndex ι s (i, j)).val = j.val + s * (order ι i).val :=
  rfl

theorem rowIndex_fin_val (n s : ℕ) (i : Fin n) (j : Fin s) :
    (rowIndex (Fin n) s (i, j)).val = j.val + s * i.val := by
  rw [rowIndex_val, order_fin]
  rfl

theorem e_pi (x : ι → X) (k : Fin (Fintype.card ι * d X)) :
    e (ι → X) x k = e X (x ((order ι).symm k.divNat)) k.modNat := by
  refine .trans ?_ (e_pi_row x _ _)
  exact congrArg (e (ι → X) x) ((rowIndex ι (d X)).apply_symm_apply k).symm

/-! Operator norm bounds -/

private theorem forward_of {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ (x : X) i, ‖e X x i‖ ≤ r * ‖x‖) :
    forwardOp X ≤ r :=
  (e X).toContinuousLinearMap.opNorm_le_bound hr fun x =>
    (pi_norm_le_iff_of_nonneg (mul_nonneg hr (norm_nonneg _))).mpr (h x)

private theorem backward_of {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x : X, ‖x‖ ≤ r * ‖e X x‖) :
    backwardOp X ≤ r := by
  refine (e X).symm.toContinuousLinearMap.opNorm_le_bound hr fun x => ?_
  simpa only [(e X).apply_symm_apply] using! h ((e X).symm x)

private theorem forward_le {r s : ℝ} {x : X} (hr : forwardOp X ≤ r) (hs : ‖x‖ ≤ s)
    (i : Fin (d X)) : ‖e X x i‖ ≤ r * s :=
  (forward_norm_le x i).trans (mul_le_mul hr hs (norm_nonneg _) ((norm_nonneg _).trans hr))

private theorem backward_le {r s : ℝ} {x : X}
    (hr : backwardOp X ≤ r) (hs : 0 ≤ s)
    (h : ∀ i, ‖e X x i‖ ≤ s) :
    ‖x‖ ≤ r * s :=
  (backward_norm_le x).trans (mul_le_mul hr ((pi_norm_le_iff_of_nonneg hs).mpr h)
    (norm_nonneg _) ((norm_nonneg _).trans hr))

private theorem prod_forward : forwardOp (X × Y) ≤ max (forwardOp X) (forwardOp Y) := by
  refine forward_of (le_max_of_le_left (forwardOp_nonneg _)) fun x => Fin.addCases ?_ ?_
  · intro i
    rw [e_prod_left]
    exact forward_le (le_max_left ..) (le_max_left ..) i
  · intro i
    rw [e_prod_right]
    exact forward_le (le_max_right ..) (le_max_right ..) i

private theorem prod_backward : backwardOp (X × Y) ≤ max (backwardOp X) (backwardOp Y) := by
  refine backward_of (le_max_of_le_left (backwardOp_nonneg _)) fun x => max_le ?_ ?_
  · refine backward_le (le_max_left ..) (norm_nonneg _) fun i => ?_
    rw [← e_prod_left x]
    exact norm_le_pi_norm ..
  · refine backward_le (le_max_right ..) (norm_nonneg _) fun i => ?_
    rw [← e_prod_right x]
    exact norm_le_pi_norm ..

private theorem pi_forward : forwardOp (ι → X) ≤ forwardOp X := by
  refine forward_of (forwardOp_nonneg _) fun x k => ?_
  rw [e_pi]
  exact forward_le le_rfl (norm_le_pi_norm ..) _

private theorem pi_backward : backwardOp (ι → X) ≤ backwardOp X := by
  refine backward_of (backwardOp_nonneg _) fun x =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
      backward_le le_rfl (norm_nonneg _) fun j => ?_
  rw [← e_pi_row]
  exact norm_le_pi_norm ..

end Coord

namespace GoodDim

@[nc] theorem prod (hE : GoodDim m C E) (hF : GoodDim m C F) :
    GoodDim m C (fun a => E a × F a) :=
  ⟨hE.runs.add hF.runs, hE.poly.add hF.poly,
    (hE.forward.max hF.forward).mono (Eventually.of_forall fun _ => Coord.prod_forward),
    (hE.backward.max hF.backward).mono (Eventually.of_forall fun _ => Coord.prod_backward)⟩

private theorem piAux (hE : GoodDim m C E)
    (J : α → Type) [∀ a, Fintype (J a)]
    (hn : Runs m C (fun a => Fintype.card (J a)))
    (hp : C.Poly (fun a => Fintype.card (J a))) :
    GoodDim m C (fun a => J a → E a) :=
  ⟨hn.mul hE.runs, hp.mul hE.poly,
    hE.forward.mono (Eventually.of_forall fun _ => Coord.pi_forward),
    hE.backward.mono (Eventually.of_forall fun _ => Coord.pi_backward)⟩

@[nc] theorem piFin (hE : GoodDim m C E) (hn : Runs m C n) (hp : C.Poly n) :
    GoodDim m C (fun a => Fin (n a) → E a) := by
  apply hE.piAux
  · simpa only [Fintype.card_fin]
  · simpa only [Fintype.card_fin]

@[nc 1100] theorem pi (hE : GoodDim m C E) (ι : Type) [Fintype ι] :
    GoodDim m C (fun a => ι → E a) :=
  hE.piAux _ (.const _) (.const _)

end GoodDim

namespace RunsV

open Coord

private theorem coord_lift {β : Type v} {D : Ctx β} {p : β → α} {x : ∀ a, E a}
    (hx : RunsV m C x) (hE : GoodDim m C E) (he : Ext C D p)
    (i : ∀ b, Fin (d (E (p b)))) (hi : Runs m D (fun b => (i b).val)) :
    RunsR m D (fun b => e (E (p b)) (x (p b)) (i b)) :=
  (hx.lift he).coord (hE.lift he) i hi

@[nc] theorem pair {x : ∀ a, E a} {y : ∀ a, F a}
    (hx : RunsV m C x) (hy : RunsV m C y) (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => (x a, y a)) := by
  apply of_coord (hE.prod hF)
  intro _ D p he i hi
  simp only [e_pair]
  have hd := hE.runs.lift he
  refine RunsR.dite (hi.up.lt hd) ?_ ?_
  · have hs := Ext.pull D (Subtype.val (p := fun b => (i b).val < d (E (p b))))
    exact hx.coord_lift hE (he.trans hs) _ (hi.lift hs).up
  · have hs := Ext.pull D (Subtype.val (p := fun b => ¬ (i b).val < d (E (p b))))
    exact hy.coord_lift hF (he.trans hs) _ ((hi.up.sub hd).lift hs)

@[nc] theorem fst {x : ∀ a, E a × F a}
    (hx : RunsV m C x) (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => (x a).1) := by
  apply of_coord hE
  intro _ _ p he i hi
  simp only [← e_prod_left]
  exact hx.coord_lift (hE.prod hF) he _ hi.up

@[nc] theorem snd {x : ∀ a, E a × F a}
    (hx : RunsV m C x) (hE : GoodDim m C E) (hF : GoodDim m C F) :
    RunsV m C (fun a => (x a).2) := by
  apply of_coord hF
  intro _ _ p he i hi
  simp only [← e_prod_right]
  exact hx.coord_lift (hE.prod hF) he _ ((hE.runs.lift he).add hi.up)

section
variable {J : α → Type} [∀ a, Fintype (J a)] {x : ∀ a, J a → E a}

private theorem piAux (hE : GoodDim m C E)
    (hp : GoodDim m C (fun a => J a → E a))
    (hx : ∀ {β : Type u} {D : Ctx β} {p}, Ext C D p →
      ∀ i : ∀ b, Fin (Fintype.card (J (p b))), Runs m D (fun b => (i b).val) →
      RunsV m D (fun b => x (p b) ((order _).symm (i b)))) :
    RunsV m C x := by
  apply of_coord hp
  intro β D p he k hk
  change ∀ b, Fin (Fintype.card (J (p b)) * d (E (p b))) at k
  have hd := hE.lift he
  have hi := hx he (fun b => (k b).divNat) (hk.up.div hd.runs)
  simp only [e_pi]
  exact hi.coord hd _ (hk.up.mod hd.runs)

private theorem applyAux (hx : RunsV m C x) (hE : GoodDim m C E)
    (hp : GoodDim m C (fun a => J a → E a))
    (i : ∀ a, J a) (hi : Runs m C (fun a => (order _ (i a)).val)) :
    RunsV m C (fun a => x a (i a)) := by
  apply of_coord hE
  intro _ _ _ he k hk
  simp only [← e_pi_row]
  exact hx.coord_lift hp he _ (hk.up.add ((hE.runs.mul hi).lift he))

end

@[nc] theorem piFin {x : ∀ a, Fin (n a) → E a}
    (hn : Runs m C n) (hp : C.Poly n) (hx : EachFinV m C n x) (hE : GoodDim m C E) :
    RunsV m C (fun a i => x a i) := by
  apply piAux hE (hE.piFin hn hp)
  intro _ _ _ he i hi
  refine (hx.lift he).get (hn.lift he) (he.poly hp) _ ?_
  simp only [order_fin]
  exact hi

@[nc 30] theorem applyFin {x : ∀ a, Fin (n a) → E a}
    (hx : RunsV m C x) (hn : Runs m C n) (hp : C.Poly n)
    (i : ∀ a, Fin (n a)) (hi : Runs m C (fun a => (i a).val)) (hE : GoodDim m C E) :
    RunsV m C (fun a => x a (i a)) := by
  refine hx.applyAux hE (hE.piFin hn hp) i ?_
  simp only [order_fin]
  exact hi

@[nc 1100] theorem pi {x : ∀ a, ι → E a}
    (hx : ∀ i, RunsV m C (fun a => x a i)) (hE : GoodDim m C E) :
    RunsV m C (fun a i => x a i) := by
  apply piAux hE (hE.pi ι)
  intro _ _ p he i hi
  exact switch (x := fun b j => x (p b) ((order _).symm j))
    (fun j => (hx _).lift he) (i := i) hi

@[nc 40] theorem apply {x : ∀ a, ι → E a}
    (hx : RunsV m C x) (i : ι) (hE : GoodDim m C E) :
    RunsV m C (fun a => x a i) :=
  hx.applyAux hE (hE.pi ι) (fun _ => i) (.const _)

@[nc 35] theorem apply' [Encode ι] {x : ∀ a, ι → E a}
    (hx : RunsV m C x) {i : α → ι} (hi : Runs m C i) (hE : GoodDim m C E) :
    RunsV m C (fun a => x a (i a)) :=
  switch (fun j => hx.apply j hE) hi

@[nc] theorem coord_e {x : ∀ a, E a} (hx : RunsV m C x) (hE : GoodDim m C E) :
    RunsV m C (fun a => Coord.e (E a) (x a)) :=
  piFin hE.runs hE.poly ((runsV_iff_coord hE).mp hx).v (.const _)

@[nc] theorem coord_symm {x : ∀ a, Fin (Coord.d (E a)) → ℝ}
    (hx : RunsV m C x) (hE : GoodDim m C E) :
    RunsV m C (fun a => (Coord.e (E a)).symm (x a)) := by
  apply of_coord hE
  intro _ _ _ he i hi
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  exact (hx.lift he).applyFin (hE.runs.lift he) (he.poly hE.poly) i hi.up (.const _)

end RunsV

namespace RunsR

theorem pair {x : α → X} {y : α → Y}
    (hx : RunsR m C x) (hy : RunsR m C y) :
    RunsR m C (fun a => (x a, y a)) :=
  RunsV.pair hx hy (.const _) (.const _)

theorem fst {x : α → X × Y}
    (hx : RunsR m C x) :
    RunsR m C (fun a => (x a).1) :=
  RunsV.fst hx (.const _) (.const _)

theorem snd {x : α → X × Y}
    (hx : RunsR m C x) :
    RunsR m C (fun a => (x a).2) :=
  RunsV.snd hx (.const _) (.const _)

theorem pi {x : α → ι → X}
    (hx : ∀ i, RunsR m C (fun a => x a i)) :
    RunsR m C (fun a i => x a i) :=
  RunsV.pi hx (.const _)

theorem apply {x : α → ι → X}
    (hx : RunsR m C x) (i : ι) :
    RunsR m C (fun a => x a i) :=
  RunsV.apply hx i (.const _)

theorem apply' [Encode ι] {x : α → ι → X}
    (hx : RunsR m C x) {i : α → ι} (hi : Runs m C i) :
    RunsR m C (fun a => x a (i a)) :=
  RunsV.apply' hx hi (.const _)

theorem coord_e {x : α → X} (hx : RunsR m C x) :
    RunsR m C (fun a => Coord.e X (x a)) :=
  RunsV.coord_e hx (.const _)

theorem coord_symm {x : α → Fin (Coord.d X) → ℝ}
    (hx : RunsR m C x) :
    RunsR m C (fun a => (Coord.e X).symm (x a)) :=
  RunsV.coord_symm hx (.const _)

variable {p : ENNReal} [Fact (1 ≤ p)]

@[nc] theorem toLp_prod {x : α → X × Y} (hx : RunsR m C x) :
    RunsR m C (fun a => WithLp.toLp p (x a)) :=
  (runsR_ofEquiv (WithLp.prodContinuousLinearEquiv p ℝ X Y)).mpr hx

@[nc] theorem ofLp_prod {x : α → WithLp p (X × Y)} (hx : RunsR m C x) :
    RunsR m C (fun a => (x a).ofLp) :=
  (runsR_ofEquiv (WithLp.prodContinuousLinearEquiv p ℝ X Y)).mp hx

@[nc] theorem lp_fst {x : α → WithLp p (X × Y)} (hx : RunsR m C x) :
    RunsR m C (fun a => (x a).fst) :=
  hx.ofLp_prod.fst

@[nc] theorem lp_snd {x : α → WithLp p (X × Y)} (hx : RunsR m C x) :
    RunsR m C (fun a => (x a).snd) :=
  hx.ofLp_prod.snd

@[nc] theorem toLp_pi {x : α → ι → X} (hx : RunsR m C x) :
    RunsR m C (fun a => WithLp.toLp p (x a)) :=
  (runsR_ofEquiv (PiLp.continuousLinearEquiv p ℝ (fun _ : ι => X))).mpr hx

@[nc] theorem ofLp_pi {x : α → PiLp p (fun _ : ι => X)} (hx : RunsR m C x) :
    RunsR m C (fun a => (x a).ofLp) :=
  (runsR_ofEquiv (PiLp.continuousLinearEquiv p ℝ (fun _ : ι => X))).mp hx

end RunsR

omit [NormedSpace ℝ X] [Coord X] in
@[nc] theorem RunsR.norm_pi {x : α → ι → X}
    (hx : ∀ i, RunsR m C (fun a => ‖x a i‖)) :
    RunsR m C (fun a => ‖x a‖) := by
  classical
  simp only [Pi.norm_def]
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact RunsR.zero
  | insert i s _ ih =>
    simp only [Finset.sup_insert]
    exact (hx i).max ih

omit [NormedSpace ℝ X] [Coord X] [NormedSpace ℝ Y] [Coord Y] in
@[nc] theorem RunsR.norm_prod {x : α → X × Y}
    (hx : RunsR m C (fun a => ‖(x a).1‖)) (hy : RunsR m C (fun a => ‖(x a).2‖)) :
    RunsR m C (fun a => ‖x a‖) :=
  hx.max hy

theorem RunsR.norm_coord {x : α → X} (hx : RunsR m C x) :
    RunsR m C (fun a => ‖Coord.e X (x a)‖) :=
  RunsR.norm_pi fun i => (hx.coord i).real_norm

@[nc 1200] theorem RunsV.single [DecidableEq ι] {x : ∀ a, E a}
    (hx : RunsV m C x) (i : ι) (hE : GoodDim m C E) :
    RunsV m C (fun a => (Pi.single i (x a) : ι → E a)) := by
  apply RunsV.pi _ hE
  intro j
  simp only [Pi.single_apply]
  exact ite (.const _) hx .zero

@[nc 1100] theorem RunsV.single' [DecidableEq ι] [Encode ι] {x : ∀ a, E a}
    (hx : RunsV m C x) {i : α → ι} (hi : Runs m C i) (hE : GoodDim m C E) :
    RunsV m C (fun a => (Pi.single (i a) (x a) : ι → E a)) :=
  RunsV.switch (fun j => hx.single j hE) hi

@[nc] theorem RunsV.singleFin {x : ∀ a, E a}
    (hx : RunsV m C x) (hn : Runs m C n) (hp : C.Poly n)
    (i : ∀ a, Fin (n a)) (hi : Runs m C (fun a => (i a).val)) (hE : GoodDim m C E) :
    RunsV m C (fun a => (Pi.single (i a) (x a) : Fin (n a) → E a)) := by
  apply RunsV.piFin hn hp _ hE
  intro _ _ p he j hj
  simp only [Pi.single_apply, Fin.ext_iff]
  exact ite (hj.up.eq (hi.lift he)) (hx.lift he) .zero

theorem RunsR.single [DecidableEq ι] {x : α → X}
    (hx : RunsR m C x) (i : ι) :
    RunsR m C (fun a => (Pi.single i (x a) : ι → X)) :=
  hx.v.single i (.const _)

end OAI.MathematicalPhysics.NewtonianGravity.NC
