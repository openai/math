module

public import OAI.NumberTheory.BSD.C02.Assign.CoreTrays
public import OAI.NumberTheory.BSD.C02.Assign.RowWeb
import OAI.NumberTheory.BSD.C02.Win.Matrix
import OAI.NumberTheory.BSD.C02.MatMore

/-!
# Components in a slot of copies

Here we do the internal row-matrix calculations:
* `Mat.pick`: select rows;
* `Mat.tile`: select one component among slot copies;
* `Change.mix` identities.

Used later for a realizer's groups of vectors.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.C02

open scoped Classical Kronecker

universe u
variable {I : Type u} {K : Type} [Field K] (a : Atmos I K)
variable (L : Slot)
variable {A B D : Row I}

namespace Mat

/-- Select the coordinates specified by `f`. -/
def pick (f : ∀ i, A i → B i) : Mat a A B :=
  ⟨fun i => (1 : Matrix _ _ K).submatrix (f i) id,
    0, a.weighM_one.submatrix _ _⟩

theorem pick_apply (f : ∀ i, A i → B i) (i : I) (j k) :
    pick a f i j k = if f i j = k then 1 else 0 :=
  by simp [pick, Matrix.one_apply]

theorem pick_mul_apply (f : ∀ i, A i → B i) (m : Mat a B D) (i : I) (j k) :
    (pick a f * m) i j k = m i (f i j) k := by
  simp [Matrix.mul_apply, pick_apply]

theorem pick_mul_pick (f : ∀ i, A i → B i) (g : ∀ i, B i → D i) :
    pick a f * pick a g = pick a (fun i j => g i (f i j)) := by
  ext i j k
  rw [pick_mul_apply]
  rfl

theorem pick_id : pick a (fun _ => id : ∀ i, A i → A i) = 1 := rfl

theorem fst_eq_pick (A B : Row I) : fst a A B = pick a (fun _ => Sum.inl) := by
  ext i j k
  rw [pick_apply]
  cases k with
  | inl k =>
    change (1 : Matrix _ _ K) j k = _
    simp [Matrix.one_apply, Slot.coe_add]
  | inr k =>
    change (0 : K) = _
    simp

theorem snd_eq_pick (A B : Row I) : snd a A B = pick a (fun _ => Sum.inr) := by
  ext i j k
  rw [pick_apply]
  cases k with
  | inl k =>
    change (0 : K) = _
    simp
  | inr k =>
    change (1 : Matrix _ _ K) j k = _
    simp [Matrix.one_apply, Slot.coe_add]

variable (A)

/-- Projection to a component. -/
abbrev tile (j : L) : Mat a A (L.row * A) :=
  pick a (fun _ k => (j,k))

theorem tile_mul_in (j k : L) :
    tile a L A j * (tile a L A k).transpose = if j = k then 1 else 0 := by
  ext i x y
  rw [pick_mul_apply]
  change tile a L A k i y (j,x) = _
  rw [pick_apply]
  simp only [Pi.mul_apply, Slot.coe_mul, Prod.mk.injEq]
  by_cases h : j = k
  · simp [h, Matrix.one_apply, eq_comm]
  · simp [h, Ne.symm h]

private theorem left_sum {J : Type} [Fintype J] (x : Mat a B A)
    (y : J → Mat a A D) :
    x * (∑ j, y j) = ∑ j, x * y j :=
  map_sum (show Mat a A D →+ Mat a B D from
    ⟨⟨(x * ·), mul_zero x⟩, mul_add x⟩) _ _

theorem tile_ext {x y : Mat a (L.row * A) B}
    (h : ∀ j, tile a L A j * x = tile a L A j * y) : x = y := by
  ext i ⟨j,k⟩ d
  have e := congrArg (fun z : Mat a A B => z i k d) (h j)
  rwa [pick_mul_apply, pick_mul_apply] at e

theorem sum_tile :
    ∑ j, (tile a L A j).transpose * tile a L A j = 1 := by
  apply tile_ext
  intro k
  rw [left_sum, mul_one]
  simp_rw [← Mat.mul_assoc, tile_mul_in]
  rw [Fintype.sum_eq_single k]
  · simp
  · intro j h
    rw [ite_eq_right (Ne.symm h), zero_mul]


theorem mul_pick_transpose_apply (m : Mat a D B) (f : ∀ i, A i → B i) (i j k) :
    (m * (pick a f).transpose) i j k = m i j (f i k) := by
  simp [transpose_apply, Matrix.mul_apply, pick_apply]

theorem tile_prod (j : L) (x : Mat a A B) :
    tile a L A j * kron (1 : Mat a L.row L.row) x = x * tile a L B j := by
  ext i b ⟨k,c⟩
  rw [pick_mul_apply, kron_apply, Matrix.kroneckerMap_apply, one_apply,
    Matrix.one_apply, Mat.mul_apply, Matrix.mul_apply]
  simp_rw [tile, pick_apply]
  simp only [Pi.mul_apply, Slot.coe_mul, Prod.mk.injEq]
  by_cases h : j = k <;> simp [h]

variable [CharZero K] [a.Air]

theorem tile_mix (g : L.GLQ) (j : L) :
    tile a L A j * (Change.mix a L A g).hom =
      ∑ k : L, Win.mat L.slots g j k • tile a L A k := by
  let m := tile a L A j * (Change.mix a L A g).hom
  have entry (k : L) :
      m * (tile a L A k).transpose = Win.mat L.slots g j k • (1 : Mat a A A) := by
    ext i b c
    unfold m
    rw [mul_pick_transpose_apply, pick_mul_apply]
    rw [smul_apply, Matrix.smul_apply, Rat.smul_def]
    rfl
  change m = _
  rw [← mul_one m, ← sum_tile _ L, left_sum]
  simp_rw [← Mat.mul_assoc, entry, Mat.smul_mul, Mat.one_mul]

end Mat

namespace Change

variable [CharZero K] [a.Air]

theorem ofGLQ_refl : ofGLQ a L (.refl ..) = refl a L.row := by
  apply Change.ext
  change Mat.ofRat a L L (Win.mat L.slots _) = _
  rw [Win.mat_refl]
  exact Mat.ofRat_one _ _

theorem ofGLQ_trans (g h : L.GLQ) :
    ofGLQ a L (g.trans h) = (ofGLQ a L g).trans (ofGLQ a L h) := by
  apply Change.ext
  change Mat.ofRat a L L (Win.mat L.slots (g.trans h)) = _
  rw [Win.mat_trans, Mat.ofRat_mul]
  rfl

theorem mix_refl (A : Row I) : mix a L A (.refl ..) = refl a (L.row * A) := by
  rw [mix, ofGLQ_refl, prod_refl]

theorem mix_trans (A : Row I) (g h : L.GLQ) :
    mix a L A (g.trans h) = (mix a L A g).trans (mix a L A h) := by
  unfold mix
  rw [ofGLQ_trans, ← prod_trans, trans_refl]

theorem mix_perm (p : A.Iso B) (g : L.GLQ) :
    (perm a (.prod (.refl L.row) p)).trans (mix a L B g) =
      (mix a L A g).trans (perm a (.prod (.refl L.row) p)) := by
  unfold mix
  rw [perm_prod, perm_refl, ← prod_trans, ← prod_trans]
  simp

omit [CharZero K] [a.Air] in
private theorem assoc_nat (g : Change a A A) (h : Change a B B) (k : Change a D D) :
    (perm a (Row.prodAssoc A B D)).trans (g.prod (h.prod k)) =
      ((g.prod h).prod k).trans (perm a (Row.prodAssoc A B D)) := by
  ext i ⟨x,y,z⟩ ⟨⟨u,v⟩,w⟩
  rw [trans_hom, trans_hom, perm_hom, Mat.mul_perm_apply, Mat.perm_mul_apply]
  exact (mul_assoc (g.hom i x u) (h.hom i y v) (k.hom i z w)).symm

theorem mix_assoc (A B : Row I) (g : L.GLQ) :
    (perm a (Row.prodAssoc L.row A B)).trans (mix a L (A*B) g) =
      ((mix a L A g).prod (refl a B)).trans (perm a (Row.prodAssoc L.row A B)) := by
  unfold mix
  rw [← prod_refl]
  exact assoc_nat _ _ _ _

omit [CharZero K] [a.Air] in
private theorem exch_nat (g : Change a A A) (h : Change a B B) (k : Change a D D) :
    (perm a (Row.prodExch A B D)).trans (h.prod (g.prod k)) =
      (g.prod (h.prod k)).trans (perm a (Row.prodExch A B D)) := by
  ext i ⟨y,x,z⟩ ⟨u,v,w⟩
  rw [trans_hom, trans_hom, perm_hom, Mat.mul_perm_apply, Mat.perm_mul_apply]
  exact mul_left_comm (h.hom i y v) (g.hom i x u) (k.hom i z w)

theorem mix_exch (A B : Row I) (g : L.GLQ) :
    (perm a (Row.prodExch B L.row A)).trans (mix a L (B*A) g) =
      ((refl a B).prod (mix a L A g)).trans (perm a (Row.prodExch B L.row A)) := by
  unfold mix
  rw [← prod_refl]
  exact exch_nat _ _ _ _

open HeckeWeil.G in
private theorem outer_entry (X Y : Slots) (g : X.GLQ) (x u : X) (y v : Y) :
    Win.mat (X.prod Y) (Win.outer X Y g) (x,y) (u,v) =
      if y = v then Win.mat X g x u else 0 := by
  rw [Win.mat_apply, Win.mat_apply]
  change g (fun i => (X.prod Y).only (u,v) 1 0 (i,y)) x = _
  by_cases h : y = v
  · subst y
    simp [Slots.only, Slots.prod, Slots.of]
    rfl
  · have e : (fun i => (X.prod Y).only (u,v) 1 0 (i,y)) = (0 : X → ℚ) := by
      funext i
      simp [Slots.only, Slots.prod, Slots.of, h]
    simp [e, h]

theorem ofGLQ_outer (M : Slot) (g : L.GLQ) :
    ofGLQ a (L*M) (Win.outer L.slots M.slots g) = mix a L M.row g := by
  ext i ⟨x,y⟩ ⟨u,v⟩
  change (Win.mat (L.slots.prod M.slots) _ (x,y) (u,v) : K) =
    (Win.mat L.slots g x u : K) * (1 : Matrix M M K) y v
  rw [outer_entry]
  by_cases e : y = v
  · subst v
    simp
  · simp [e]

theorem mix_fuse (M : Slot) (A : Row I) (g : L.GLQ) :
    (mix a L (M.row * A) g).trans (perm a (Row.prodAssoc L.row M.row A).symm) =
      (perm a (Row.prodAssoc L.row M.row A).symm).trans
        (mix a (L*M) A (Win.outer L.slots M.slots g)) := by
  conv_rhs => rw [mix]
  rw [ofGLQ_outer, perm_symm]
  let p := perm a (Row.prodAssoc L.row M.row A)
  rw [← refl_trans (mix a L (M.row * A) g), ← symm_trans p,
    trans_assoc (symm p) p, mix_assoc, trans_assoc, trans_assoc, trans_symm, trans_refl]

end Change
end OAI.NumberTheory.BSD.C02
