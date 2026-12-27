module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Basis
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Leg.LegXi
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Period
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Patch.Grid

/-! # Word coefficient insertion

At finite sensors, the modifications are given by grids of invertible
phase basis matrices. `basis` for pure coefficient modification;
`grid` includes signed leg twist.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense

open P2 P3 Patch

variable {R : Realization} {p : Nat.Primes} {I J : Type}

variable (S : Sense R p I)

def basis (x : Wrd I) : Grid I S.per x.ι :=
  fun i => (x.phaseAxis p S.n i).toUnit

/-- Leg twist: positive twist enlarges by dividing. -/
def legScale (l : I → Leg) : I → S.per.Lˣ :=
  fun i => (Leg.xiL p S.n (l i))⁻¹

def grid (x : Wrd I) (l : I → Leg) : Grid I S.per x.ι :=
  (S.basis x).scale (S.legScale l)

variable (x y : Wrd I) (i : I) (l k : I → Leg)

lemma basis_def : S.basis x i = (x.phaseAxis p S.n i).toUnit := rfl

lemma basis_unary (h : x.axes ⊆ {i}) :
    S.basis x i = (x.phaseEt p S.n Prod.snd).toUnit := by
  rw [basis_def, WW.phaseAxis_unary _ _ _ _ h]

lemma basis_ins (a : Letter) (c : ℝ) :
    S.basis (Wrd.ins a i c) i = (a.phaseEt p S.n c).toUnit := by
  rw [basis_def, WW.phaseAxis_ins]

lemma basis_of_not_mem (h : i ∉ x.axes) : S.basis x i = 1 := by
  rw [basis_def, WW.phaseAxis_of_not_mem _ _ _ _ h]; rfl

lemma unary_basis (h : x.axes ⊆ {i}) : (S.basis x).Unary i :=
  fun j hj => S.basis_of_not_mem x j fun h' => hj (h h')

lemma unary_basis_ins (a : Letter) (c : ℝ) : (S.basis (Wrd.ins a i c)).Unary i :=
  S.unary_basis _ _ (by simp)

@[simp] lemma basis_base (s : Shape) : S.basis (.base s) = 1 := rfl
@[simp] lemma basis_one : S.basis 1 = 1 := rfl
@[simp] lemma basis_mul : S.basis (x*y) = (S.basis x).tensor (S.basis y) := rfl

lemma basis_dual :
    (S.basis x.dual i).val = (((S.basis x i)⁻¹).val).transpose := by
  rw [basis_def, basis_def, WW.phaseAxis_dual]
  rfl
lemma basis_dual_inv :
    ((S.basis x.dual i)⁻¹).val = ((S.basis x i).val).transpose := by
  rw [basis_def, basis_def, WW.phaseAxis_dual]
  rfl

lemma built_basis : (S.basis x).Built := by
  induction x with
  | base => exact .one
  | ins a j c => exact .unary (S.unary_basis_ins j a c)
  | mul _ _ x y => exact x.tensor y

@[simp] lemma legScale_zero : S.legScale 0 = 1 := by
  funext j
  simp [legScale]
@[simp] lemma legScale_add : S.legScale (l+k) = S.legScale l * S.legScale k := by
  funext j
  simp [legScale]
  exact mul_comm ..
@[simp] lemma legScale_neg : S.legScale (-l) = (S.legScale l)⁻¹ := by
  funext j
  simp [legScale]

lemma legScale_def : S.legScale l i = (Leg.xiL p S.n (l i))⁻¹ := rfl

lemma legScale_of_zero (h : l i = 0) : S.legScale l i = 1 := by
  simp [legScale_def, h]

lemma incl_xiA (h : 0 ≤ l i) :
    S.per.incl (Leg.xiA p S.n (l i)) = ((S.legScale l i)⁻¹).val := by
  rw [legScale_def, inv_inv]
  exact Leg.incl_xiA _ _ h

lemma grid_val : (S.grid x l i).val = (S.legScale l i).val • (S.basis x i).val := rfl
lemma grid_inv :
    ((S.grid x l i)⁻¹).val = ((S.legScale l i)⁻¹).val • ((S.basis x i)⁻¹).val := rfl

@[simp] lemma grid_zero : S.grid x 0 = S.basis x := by
  rw [grid, legScale_zero, Grid.scale_one]

lemma grid_one : S.grid 1 l = Grid.line (S.legScale l) := rfl

lemma grid_add : S.grid x (l+k) = (S.grid x l).scale (S.legScale k) := by
  rw [grid, grid, add_comm, legScale_add, Grid.scale_scale]

lemma grid_mul_add :
    S.grid (x*y) (l+k) = (S.grid x l).tensor (S.grid y k) := by
  funext i; apply Units.ext
  rw [Grid.val_tensor, grid_val, grid_val, grid_val, legScale_add, Pi.mul_apply, Units.val_mul]
  ext
  exact mul_mul_mul_comm ..

lemma grid_mul :
    S.grid (x*y) l = (S.basis x).tensor (S.grid y l) := by
  simpa using (grid_mul_add S x y 0 l)

lemma grid_mul' :
    S.grid (x*y) l = (S.grid x l).tensor (S.basis y) := by
  simpa using (grid_mul_add S x y l 0)

lemma built_grid [Finite I] : (S.grid x l).Built :=
  (S.built_basis x).scale _

lemma grid_of_zero (h : l i = 0) : S.grid x l i = S.basis x i := by
  apply Units.ext
  rw [grid_val, S.legScale_of_zero _ _ h, Units.val_one, one_smul]

lemma grid_of_not_mem (h : i ∉ x.axes) (hl : l i = 0) : S.grid x l i = 1 :=
  (S.grid_of_zero _ _ _ hl).trans (S.basis_of_not_mem _ _ h)

lemma unary_grid (h : x.axes ⊆ {i}) (hl : ∀ j, j ≠ i → l j = 0) :
    (S.grid x l).Unary i :=
  (S.unary_basis x i h).scale (fun j hj => S.legScale_of_zero j _ (hl j hj))

lemma grid_congr (h : l i = k i) : S.grid x l i = S.grid x k i := by
  apply Units.ext
  rw [grid_val, grid_val, legScale_def, legScale_def, h]

variable {l k}

/-- Lattice inclusion. -/
lemma xi_smul_grid (h : l i ≤ k i) :
    S.per.incl (Leg.xiA p S.n (k i - l i)) • (S.grid x k i).val = (S.grid x l i).val := by
  rw [grid_val, grid_val, smul_smul, legScale_def, legScale_def,
    Leg.incl_xiA p S.n (sub_nonneg.mpr h), ← Units.val_mul, Leg.xiL_sub]
  congr 2
  rw [mul_comm, div_eq_mul_inv, inv_mul_cancel_left]

lemma xi_smul_grid_inv (h : l i ≤ k i) :
    S.per.incl (Leg.xiA p S.n (k i - l i)) • ((S.grid x l i)⁻¹).val =
      ((S.grid x k i)⁻¹).val := by
  rw [grid_inv, grid_inv, smul_smul, legScale_def, legScale_def,
    Leg.incl_xiA p S.n (sub_nonneg.mpr h), ← Units.val_mul, Leg.xiL_sub,
    inv_inv, inv_inv, div_mul_cancel]

lemma clears_grid (h : l ≤ k) {d} (hd : (S.grid x k).Clears d) :
    (S.grid x l).Clears d := by
  intro i
  rw [← S.xi_smul_grid x i (l := l) (k := k) (h i)]
  exact zero_add (d i) ▸ ((hd i).smul (.incl _) (l := 0))

lemma clears_grid_inv (h : l ≤ k) {d} (hd : Grid.Clears (S.grid x l)⁻¹ d) :
    Grid.Clears (S.grid x k)⁻¹ d := by
  intro i
  rw [Pi.inv_apply, ← S.xi_smul_grid_inv x i (l := l) (k := k) (h i)]
  exact zero_add (d i) ▸ ((hd i).smul (.incl _) (l := 0))

section
variable (B : AxBlock (Refinement.Axis 0) J)

lemma basis_reaxis {f : I → J} (hf : Function.Injective f) :
    (S.withB B).basis (x.reaxis f) (f i) = S.basis x i := by
  rw [basis_def, WW.phaseAxis_reaxis _ _ _ _ hf]
  rfl

lemma grid_reaxis {f : I → J} (hf : Function.Injective f) {k : J → Leg}
    (h : k (f i) = l i) :
    (S.withB B).grid (x.reaxis f) k (f i) = S.grid x l i := by
  apply Units.ext
  rw [grid_val, grid_val, legScale_def, basis_reaxis S x i B hf, h]
  rfl

lemma basis_reaxis_out {f : I → J} {j} (h : j ∉ Set.range f) :
    (S.withB B).basis (x.reaxis f) j = 1 := by
  apply basis_of_not_mem
  rw [WW.axes_reaxis]
  exact fun hj => h (Set.image_subset_range f _ hj)

lemma grid_reaxis_out {f : I → J} {j} (h : j ∉ Set.range f) {k : J → Leg} (hk : k j = 0) :
    (S.withB B).grid (x.reaxis f) k j = 1 :=
  (grid_of_zero _ _ _ _ hk).trans (S.basis_reaxis_out x B h)

end

variable (l) {m : ℕ} (h : m ≤ S.n)

open _root_.OAI.NumberTheory.BirchSwinnertonDyer.MeasureTheory.SimpleFunc (mapRingHom)

lemma reduce_basis :
    (S.basis x i).val.map (mapRingHom (WLoc.reduce h)) =
      ((S.withN m).basis x i).val :=
  congrArg MIso.val (x.phaseAxis_reduce p S.n i h)

lemma reduce_basis_inv :
    ((S.basis x i)⁻¹).val.map (mapRingHom (WLoc.reduce h)) =
      (((S.withN m).basis x i)⁻¹).val :=
  congrArg MIso.inv (x.phaseAxis_reduce p S.n i h)

lemma reduce_legScale :
    mapRingHom (WLoc.reduce h) (S.legScale l i).val =
      ((S.withN m).legScale l i).val :=
  Leg.reduce_xiL_inv _ _ h

lemma reduce_legScale_inv :
    mapRingHom (WLoc.reduce h) ((S.legScale l i)⁻¹).val =
      (((S.withN m).legScale l i)⁻¹).val := by
  rw [legScale_def, legScale_def, inv_inv, inv_inv]
  exact Leg.reduce_xiL _ _ h

lemma reduce_grid :
    (S.grid x l i).val.map (mapRingHom (WLoc.reduce h)) =
      ((S.withN m).grid x l i).val := by
  rw [grid_val, grid_val, ← S.reduce_basis x i h, ← S.reduce_legScale i l h]
  exact Matrix.map_smulₛₗ _ _ _ (fun _ => map_mul ..) _

lemma reduce_grid_inv :
    ((S.grid x l i)⁻¹).val.map (mapRingHom (WLoc.reduce h)) =
      (((S.withN m).grid x l i)⁻¹).val := by
  rw [grid_inv, grid_inv, ← S.reduce_basis_inv x i h, ← S.reduce_legScale_inv i l h]
  exact Matrix.map_smulₛₗ _ _ _ (fun _ => map_mul ..) _

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Sense
