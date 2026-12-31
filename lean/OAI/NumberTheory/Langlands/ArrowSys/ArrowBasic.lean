module

public import Mathlib.Order.Hom.Lattice
public import OAI.NumberTheory.Langlands.ArrowSys.Pair

/-!
# Arrow calculus

Elementary rules for isomorphism transports, pairs and grades.
Meet and join via the two grades of a sheared pair.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.ArrowSys

open scoped Ac

section Order

variable {C : Ac} {P : C → Type _} [∀ X, PartialOrder (P X)]
variable (A : ArrowSys P) {X Y Z : C}

theorem neg_iff (x : P X) (y : P Y) (f : Mor X Y) :
    A.arr x (-f) y ↔ A.arr x f y :=
  ⟨fun h => neg_neg f ▸ A.arr_neg h, A.arr_neg⟩

include A in
theorem subsingleton_of_isZero (h : IsZeroA X) : Subsingleton (P X) :=
  ⟨fun x y => le_antisymm (A.arr_id.mp (by rw [h]; exact A.arr_zero x y))
    (A.arr_id.mp (by rw [h]; exact A.arr_zero y x))⟩

section Transport

variable (e : IsoA X Y)

theorem tr_arr (x : P X) (z : P Z) (f : Mor Y Z) :
    A.arr (A.tr e x) f z ↔ A.arr x (e.hom ≫ₐ f) z :=
  ⟨A.arr_seq (A.tr_hom e x), fun h => by simpa using A.arr_seq (A.tr_inv e x) h⟩

theorem arr_tr (x : P X) (z : P Z) (f : Mor Z Y) :
    A.arr z f (A.tr e x) ↔ A.arr z (f ≫ₐ e.inv) x :=
  ⟨fun h => A.arr_seq h (A.tr_inv e x), fun h => by simpa using A.arr_seq h (A.tr_hom e x)⟩

theorem tr_le (x : P X) (y : P Y) : A.tr e x ≤ y ↔ A.arr x e.hom y := by
  rw [← A.arr_id, A.tr_arr, Mor.seq_aid]

theorem le_tr (x : P X) (y : P Y) : y ≤ A.tr e x ↔ A.arr y e.inv x := by
  rw [← A.arr_id, A.arr_tr, Mor.aid_seq]

theorem tr_eq (x : P X) (y : P Y) :
    A.tr e x = y ↔ A.arr x e.hom y ∧ A.arr y e.inv x := by
  rw [le_antisymm_iff, tr_le, le_tr]

@[simp] theorem tr_le_tr (x x' : P X) :
    A.tr e x ≤ A.tr e x' ↔ x ≤ x' := by
  rw [tr_le, arr_tr, e.hom_inv, A.arr_id]

@[simp] theorem tr_refl (x : P X) : A.tr (.refl X) x = x :=
  (A.tr_eq ..).mpr ⟨A.refl x, A.refl x⟩

theorem tr_trans (d : IsoA Y Z) (x : P X) :
    A.tr (e.trans d) x = A.tr d (A.tr e x) :=
  (A.tr_eq ..).mpr
    ⟨A.arr_seq (A.tr_hom ..) (A.tr_hom ..), A.arr_seq (A.tr_inv ..) (A.tr_inv ..)⟩

@[simp] theorem tr_symm_tr (x : P X) : A.tr e.symm (A.tr e x) = x :=
  (A.tr_eq ..).mpr ⟨A.tr_inv .., A.tr_hom ..⟩

@[simp] theorem tr_tr_symm (y : P Y) : A.tr e (A.tr e.symm y) = y :=
  A.tr_symm_tr e.symm y

def trIso : P X ≃o P Y where
  toFun := A.tr e
  invFun := A.tr e.symm
  left_inv := A.tr_symm_tr e
  right_inv := A.tr_tr_symm e
  map_rel_iff' := A.tr_le_tr e _ _

end Transport

/-! ### Pair and grades -/

theorem le_pair (p : P (bip X Y)) (x : P X) (y : P Y) :
    p ≤ A.pair x y ↔ A.arr p bip.fst x ∧ A.arr p bip.snd y := by
  rw [← A.arr_id, arr_pair, Mor.aid_seq, Mor.aid_seq]

theorem pair_le (p : P (bip X Y)) (x : P X) (y : P Y) :
    A.pair x y ≤ p ↔ A.arr x bip.inl p ∧ A.arr y bip.inr p := by
  rw [← A.arr_id, pair_arr, Mor.seq_aid, Mor.seq_aid]

@[simp] theorem pair_le_pair (x x' : P X) (y y' : P Y) :
    A.pair x y ≤ A.pair x' y' ↔ x ≤ x' ∧ y ≤ y' := by
  rw [pair_le, arr_pair, arr_pair]
  simp [A.arr_id, A.arr_zero]

theorem fst_le (p : P (bip X Y)) (x : P X) :
    A.fst p ≤ x ↔ A.arr p bip.fst x := by
  rw [← A.arr_id, A.arr_fst, Mor.seq_aid]

theorem le_ker (p : P (bip X Y)) (y : P Y) :
    y ≤ A.ker p ↔ A.arr y bip.inr p := by
  rw [← A.arr_id, A.arr_ker, Mor.aid_seq]

theorem arr_proj (p : P (bip X Y)) : A.arr p bip.fst (A.fst p) :=
  (A.fst_le ..).mp le_rfl

theorem arr_fiber (p : P (bip X Y)) : A.arr (A.ker p) bip.inr p :=
  (A.le_ker ..).mp le_rfl

theorem fst_mono {p q : P (bip X Y)} (h : p ≤ q) : A.fst p ≤ A.fst q :=
  (A.fst_le ..).mpr (A.anti_left (A.arr_proj q) h)

theorem ker_mono {p q : P (bip X Y)} (h : p ≤ q) : A.ker p ≤ A.ker q :=
  (A.le_ker ..).mpr (A.mono_right (A.arr_fiber p) h)

@[simp] theorem fst_pair (x : P X) (y : P Y) : A.fst (A.pair x y) = x := by
  refine eq_of_forall_ge_iff fun z => ?_
  rw [fst_le, pair_arr]
  simp [A.arr_id, A.arr_zero]

@[simp] theorem ker_pair (x : P X) (y : P Y) : A.ker (A.pair x y) = y := by
  refine eq_of_forall_le_iff fun z => ?_
  rw [le_ker, arr_pair]
  simp [A.arr_id, A.arr_zero]

theorem tr_swap_pair (x : P X) (y : P Y) :
    A.tr (bip.swap ..) (A.pair x y) = A.pair y x := by
  rw [tr_eq]
  simp [bip.swap, arr_pair, A.pair_fst, A.pair_snd]

theorem tr_shear_le (x : P X) (f : Mor X Y) (y : P Y) :
    A.tr (bip.shear f) (A.pair x y) ≤ A.pair x y ↔ A.arr x f y := by
  rw [tr_le, arr_pair, bip.shear_hom_fst, bip.shear_hom_snd, and_iff_right (A.pair_fst ..),
    pair_arr]
  simp [Mor.seq_add, A.refl]

@[simp] theorem fst_tr_shear (p : P (bip X Y)) (f : Mor X Y) :
    A.fst (A.tr (bip.shear f) p) = A.fst p := by
  exact eq_of_forall_ge_iff fun _ => by rw [fst_le, fst_le, tr_arr, bip.shear_hom_fst]

@[simp] theorem ker_tr_shear (p : P (bip X Y)) (f : Mor X Y) :
    A.ker (A.tr (bip.shear f) p) = A.ker p := by
  refine eq_of_forall_le_iff fun _ => ?_
  rw [le_ker, le_ker, arr_tr]
  change A.arr _ (_ ≫ₐ (bip.shear (-f)).hom) _ ↔ _
  rw [bip.inr_shear_hom]

/-! ### Sums and intersections -/

theorem addImage_arr (x : P X) (f : Mor X Y) (y : P Y) (g : Mor Y Z) (z : P Z) :
    A.arr (A.addImage x f y) g z ↔ A.arr x (f ≫ₐ g) z ∧ A.arr y g z := by
  rw [addImage, A.arr_fst, tr_arr, pair_arr]
  simp [bip.swap, bip.shear_hom_snd_seq, Mor.seq_add]

theorem arr_restrict (x : P X) (f : Mor X Y) (y : P Y) (g : Mor Z X) (z : P Z) :
    A.arr z g (A.restrict x f y) ↔ A.arr z g x ∧ A.arr z (g ≫ₐ f) y := by
  rw [restrict, A.arr_ker, arr_tr, arr_pair]
  simp [bip.swap, bip.shear, Mor.seq_add, A.neg_iff]

theorem addImage_le (x : P X) (f : Mor X Y) (y z : P Y) :
    A.addImage x f y ≤ z ↔ A.arr x f z ∧ y ≤ z := by
  rw [← A.arr_id, addImage_arr, Mor.seq_aid, A.arr_id]

theorem le_restrict (x : P X) (f : Mor X Y) (y : P Y) (z : P X) :
    z ≤ A.restrict x f y ↔ z ≤ x ∧ A.arr z f y := by
  rw [← A.arr_id, arr_restrict, Mor.aid_seq, A.arr_id]

theorem addImage_id_le (x y z : P X) :
    A.addImage x (aid X) y ≤ z ↔ x ≤ z ∧ y ≤ z := by
  rw [addImage_le, A.arr_id]

theorem le_restrict_id (x y z : P X) :
    z ≤ A.restrict x (aid X) y ↔ z ≤ x ∧ z ≤ y := by
  rw [le_restrict, A.arr_id]

/-- Predicates automatically form a lattice. -/
@[instance_reducible]
def lattice (X) : Lattice (P X) where
  sup x y := A.addImage x (aid X) y
  le_sup_left x y := ((A.addImage_id_le x y _).mp le_rfl).1
  le_sup_right x y := ((A.addImage_id_le x y _).mp le_rfl).2
  sup_le _ _ _ h k := (A.addImage_id_le ..).mpr ⟨h, k⟩
  inf x y := A.restrict x (aid X) y
  inf_le_left x y := ((A.le_restrict_id x y _).mp le_rfl).1
  inf_le_right x y := ((A.le_restrict_id x y _).mp le_rfl).2
  le_inf _ _ _ h k := (A.le_restrict_id ..).mpr ⟨h, k⟩

end Order

variable {C : Ac} {P : C → Type _} [∀ X, Lattice (P X)]
variable (A : ArrowSys P) {X Y : C}

@[simp] theorem addImage_id (x y : P X) : A.addImage x (aid X) y = x ⊔ y :=
  eq_of_forall_ge_iff fun _ => by rw [addImage_id_le, sup_le_iff]

@[simp] theorem restrict_id (x y : P X) : A.restrict x (aid X) y = x ⊓ y :=
  eq_of_forall_le_iff fun _ => by rw [le_restrict_id, le_inf_iff]

theorem sup_arr (x x' : P X) (f : Mor X Y) (y : P Y) :
    A.arr (x ⊔ x') f y ↔ A.arr x f y ∧ A.arr x' f y := by
  rw [← A.addImage_id, addImage_arr, Mor.aid_seq]

theorem arr_inf (x : P X) (f : Mor X Y) (y y' : P Y) :
    A.arr x f (y ⊓ y') ↔ A.arr x f y ∧ A.arr x f y' := by
  rw [← A.restrict_id, arr_restrict, Mor.seq_aid]

theorem arr_sup_sup {x x' : P X} {f : Mor X Y} {y y' : P Y}
    (h : A.arr x f y) (k : A.arr x' f y') :
    A.arr (x ⊔ x') f (y ⊔ y') :=
  (A.sup_arr ..).mpr ⟨A.mono_right h le_sup_left, A.mono_right k le_sup_right⟩

theorem arr_inf_inf {x x' : P X} {f : Mor X Y} {y y' : P Y}
    (h : A.arr x f y) (k : A.arr x' f y') :
    A.arr (x ⊓ x') f (y ⊓ y') :=
  (A.arr_inf ..).mpr ⟨A.anti_left h inf_le_left, A.anti_left k inf_le_right⟩

theorem pair_sup (x x' : P X) (y y' : P Y) :
    A.pair (x ⊔ x') (y ⊔ y') = A.pair x y ⊔ A.pair x' y' := by
  refine eq_of_forall_ge_iff fun _ => ?_
  rw [sup_le_iff, pair_le, pair_le, pair_le, sup_arr, sup_arr]
  exact and_and_and_comm

theorem pair_inf (x x' : P X) (y y' : P Y) :
    A.pair (x ⊓ x') (y ⊓ y') = A.pair x y ⊓ A.pair x' y' := by
  refine eq_of_forall_le_iff fun _ => ?_
  rw [le_inf_iff, le_pair, le_pair, le_pair, arr_inf, arr_inf]
  exact and_and_and_comm

theorem tr_sup (e : IsoA X Y) (x x' : P X) :
    A.tr e (x ⊔ x') = A.tr e x ⊔ A.tr e x' :=
  (A.trIso e).map_sup ..

theorem tr_inf (e : IsoA X Y) (x x' : P X) :
    A.tr e (x ⊓ x') = A.tr e x ⊓ A.tr e x' :=
  (A.trIso e).map_inf ..

theorem fst_sup (p q : P (bip X Y)) : A.fst (p ⊔ q) = A.fst p ⊔ A.fst q :=
  eq_of_forall_ge_iff fun _ => by rw [sup_le_iff, fst_le, sup_arr, fst_le, fst_le]

theorem ker_inf (p q : P (bip X Y)) : A.ker (p ⊓ q) = A.ker p ⊓ A.ker q :=
  eq_of_forall_le_iff fun _ => by rw [le_inf_iff, le_ker, arr_inf, le_ker, le_ker]

end OAI.NumberTheory.Langlands.ArrowSys
