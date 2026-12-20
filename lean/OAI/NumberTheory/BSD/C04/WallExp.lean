module

public import OAI.NumberTheory.BSD.C04.ColSq
public import OAI.NumberTheory.BSD.C04.Herm.Pad
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Algebra.Order.Nonneg.Lattice
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.Order.Nonneg.Basic

/-! # Wall exponents

`WallExp ι R` is the type of finitely supported lists of *signed* thicknesses.
`WallPos ι R` is the nonnegative cone. Each exponent has a matrix weight.
Both types support zero-padding along embeddings of axes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD
variable {ι κ μ R : Type*}

/-- Finitely supported wall thicknesses, *signed*. -/
abbrev WallExp (ι : Type*) (R : Type*) [Zero R] := Wall ι →₀ R
/-- Nonnegative wall thicknesses. -/
abbrev WallPos (ι : Type*) (R : Type*) [Zero R] [Preorder R] :=
  {x : WallExp ι R // 0 ≤ x}

namespace WallExp

variable [AddCommMonoid R]

/-- Pad an exponent. -/
def pad (e : ι ↪ κ) : WallExp ι R →+ WallExp κ R :=
  Finsupp.embDomain.addMonoidHom (Wall.padEmb e)

theorem pad_def (e : ι ↪ κ) (x : WallExp ι R) :
    pad e x = Finsupp.embDomain (Wall.padEmb e) x :=
  rfl

@[simp] theorem pad_apply (e : ι ↪ κ) (x : WallExp ι R) (w : Wall ι) :
    pad e x (w.pad e) = x w := by
  rw [pad_def]
  exact Finsupp.embDomain_apply_self ..

theorem pad_of_notMem {e : ι ↪ κ} (x : WallExp ι R) {w : Wall κ}
    (h : w ∉ Set.range (Wall.padEmb e)) : pad e x w = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ h

@[simp] theorem pad_single (e : ι ↪ κ) (w : Wall ι) (s : R) :
    pad e (Finsupp.single w s) = Finsupp.single (w.pad e) s := by
  rw [pad_def, Finsupp.embDomain_single]; rfl

theorem pad_injective (e : ι ↪ κ) : Function.Injective (pad (R := R) e) :=
  Finsupp.embDomain_injective _

@[simp] theorem pad_refl (x : WallExp ι R) : pad (.refl ι) x = x := by
  ext w
  simpa only [Wall.pad_refl] using pad_apply (.refl ι) x w

@[simp] theorem pad_pad (e : ι ↪ κ) (f : κ ↪ μ) (x : WallExp ι R) :
    pad f (pad e x) = pad (e.trans f) x := by
  simp only [pad_def, ← Finsupp.embDomain_trans_apply]
  apply congrArg (fun g => Finsupp.embDomain g x)
  apply Function.Embedding.ext
  intro w
  exact Wall.pad_pad ..

@[simp] theorem pad_le_pad [Preorder R] (e : ι ↪ κ) (x y : WallExp ι R) :
    pad e x ≤ pad e y ↔ x ≤ y :=
  Finsupp.embDomain_le_embDomain_iff_le ..

@[simp] theorem pad_nonneg [Preorder R] (e : ι ↪ κ) (x : WallExp ι R) :
    0 ≤ pad e x ↔ 0 ≤ x := by
  simpa only [map_zero] using pad_le_pad e 0 x

theorem pad_sup [SemilatticeSup R] (e : ι ↪ κ) (x y : WallExp ι R) :
    pad e (x ⊔ y) = pad e x ⊔ pad e y := by
  ext w
  rw [Finsupp.sup_apply]
  by_cases h : w ∈ Set.range (Wall.padEmb e)
  · obtain ⟨w, rfl⟩ := h
    simp
  · simp [pad_of_notMem _ h]

theorem pad_inf [SemilatticeInf R] (e : ι ↪ κ) (x y : WallExp ι R) :
    pad e (x ⊓ y) = pad e x ⊓ pad e y := by
  ext w
  rw [Finsupp.inf_apply]
  by_cases h : w ∈ Set.range (Wall.padEmb e)
  · obtain ⟨w, rfl⟩ := h
    simp
  · simp [pad_of_notMem _ h]

end WallExp

namespace WallPos

variable [AddCommMonoid R] [Preorder R] [IsOrderedAddMonoid R]

def single (w : Wall ι) : {s : R // 0 ≤ s} →+ WallPos ι R where
  toFun s := ⟨Finsupp.single w s.val, Finsupp.single_nonneg.mpr s.property⟩
  map_zero' := Subtype.ext (Finsupp.single_zero _)
  map_add' _ _ := Subtype.ext (Finsupp.single_add ..)

@[simp] theorem single_val (w : Wall ι) (s : {s : R // 0 ≤ s}) :
    (single w s).val = Finsupp.single w s.val :=
  rfl

def pad (e : ι ↪ κ) : WallPos ι R →+ WallPos κ R where
  toFun x := ⟨WallExp.pad e x.val, (WallExp.pad_nonneg ..).mpr x.property⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add ..)

@[simp] theorem pad_val (e : ι ↪ κ) (x : WallPos ι R) :
    (pad e x).val = WallExp.pad e x.val :=
  rfl

@[simp] theorem pad_single (e : ι ↪ κ) (w : Wall ι) (s : {s : R // 0 ≤ s}) :
    pad e (single w s) = single (w.pad e) s :=
  Subtype.ext (WallExp.pad_single ..)

@[simp] theorem pad_refl (x : WallPos ι R) : pad (.refl ι) x = x :=
  Subtype.ext (WallExp.pad_refl _)

@[simp] theorem pad_pad (e : ι ↪ κ) (f : κ ↪ μ) (x : WallPos ι R) :
    pad f (pad e x) = pad (e.trans f) x :=
  Subtype.ext (WallExp.pad_pad ..)

theorem pad_injective (e : ι ↪ κ) : Function.Injective (pad (R := R) e) :=
  fun _ _ h => Subtype.ext (WallExp.pad_injective e (congrArg Subtype.val h))

@[simp] theorem pad_le_pad (e : ι ↪ κ) (x y : WallPos ι R) :
    pad e x ≤ pad e y ↔ x ≤ y :=
  WallExp.pad_le_pad ..

/-- Evaluate a coefficient. -/
def coeff (w : Wall ι) : WallPos ι R →+ {s : R // 0 ≤ s} where
  toFun x := ⟨x.val w, x.property w⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coeff_val (w : Wall ι) (x : WallPos ι R) :
    (coeff w x).val = x.val w :=
  rfl

theorem sum_single (x : WallPos ι R) :
    ∑ w ∈ x.val.support, single w (coeff w x) = x := by
  apply Subtype.ext
  change Nonneg.coeAddMonoidHom _ = _
  rw [map_sum]
  exact Finsupp.sum_single _

@[elab_as_elim]
theorem induction {P : WallPos ι R → Prop} (x : WallPos ι R)
    (zero : P 0)
    (single : ∀ w s, P (single w s))
    (add : ∀ x y, P x → P y → P (x + y)) : P x := by
  rw [← sum_single x]
  exact Finset.sum_induction _ P add zero fun w _ => single ..

end WallPos

section Weight
variable [CommRing R] [StarRing R] [TrivialStar R]

namespace WallExp

/-- Additive matrix weight. -/
def weight : WallExp ι R →+ Herm ι R :=
  Finsupp.weight fun w => w.sq R

@[simp] theorem weight_single (w : Wall ι) (s : R) :
    weight (Finsupp.single w s) = s • w.sq R :=
  Finsupp.weight_single ..

theorem weight_smul (s : R) (x : WallExp ι R) :
    weight (s • x) = s • weight x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
  | single w t =>
    rw [Finsupp.smul_single, weight_single, weight_single]
    exact mul_smul s t _

end WallExp

namespace WallPos

variable [Preorder R] [IsOrderedAddMonoid R]

/-- Additive matrix weight. -/
def weight : WallPos ι R →+ Herm ι R :=
  WallExp.weight.comp Nonneg.coeAddMonoidHom

theorem weight_eq (x : WallPos ι R) : weight x = WallExp.weight x.val := rfl

@[simp] theorem weight_single (w : Wall ι) (s : {s : R // 0 ≤ s}) :
    weight (single w s) = s.val • w.sq R :=
  WallExp.weight_single ..

end WallPos

end Weight

section
variable [CommRing R] [StarRing R] [TrivialStar R]

theorem WallExp.weight_pad (e : ι ↪ κ) (x : WallExp ι R) :
    weight (pad e x) = (weight x).pad e := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, Herm.pad_add, hx, hy]
  | single w s => rw [pad_single, weight_single, weight_single, Wall.sq_pad, Herm.pad_smul]

theorem WallPos.weight_pad [Preorder R] [IsOrderedAddMonoid R] (e : ι ↪ κ) (x : WallPos ι R) :
    weight (pad e x) = (weight x).pad e :=
  WallExp.weight_pad ..

variable [Finite ι] [PartialOrder R] [StarOrderedRing R]

theorem WallPos.weight_nonneg (x : WallPos ι R) : 0 ≤ weight x := by
  induction x using WallPos.induction with
  | zero => simp
  | add x y hx hy =>
    rw [map_add]
    exact add_nonneg hx hy
  | single w s =>
    rw [weight_single, Herm.nonneg_iff, Herm.mat_smul]
    exact (Herm.nonneg_iff.mp (w.sq_nonneg R)).smul s.property

theorem WallExp.weight_nonneg {x : WallExp ι R} (hx : 0 ≤ x) :
    0 ≤ weight x :=
  WallPos.weight_nonneg ⟨x, hx⟩

theorem WallExp.weight_mono :
    Monotone (weight (ι := ι) (R := R)) := by
  intro x y h
  rw [← sub_nonneg, ← map_sub]
  exact weight_nonneg (sub_nonneg.mpr h)

end

end OAI.NumberTheory.BSD
