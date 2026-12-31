module

public import OAI.NumberTheory.Langlands.DG.Cat
public import OAI.CategoryTheory.Langlands.Fidx
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Finite shifted sums in a dg category

Untwisted building block for `tw`. Matrix entries take their **source**
index first. A row labelled by X shifted s and column labelled by Y
shifted t contributes Hom(X,Y) to the total Hom; degrees in that entry
are lowered by t−s and entry differential gets sign (−1)^t.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG.tw

open CategoryTheory.Langlands

universe u v

/-- A finite family of shifted objects. -/
structure Frame (D : DGCat.{u}) where
  idx : Fidx
  term : idx → D.Obj
  shift : idx → ℤ

variable {D : DGCat.{u}}

/-- Raw matrices. -/
abbrev Mat (X Y : Frame D) :=
  ∀ i j, D.hom (X.term i) (Y.term j)

/-- Matrix homogeneity. -/
def MDeg {X Y : Frame D} (n : ℤ) (f : Mat X Y) : Prop :=
  ∀ i j, Deg (n + Y.shift j - X.shift i) (f i j)

/-- Matrix multiplication. -/
def mul {X Y Z : Frame D} (g : Mat Y Z) (f : Mat X Y) : Mat X Z :=
  fun i k => ∑ j, D.comp (g j k) (f i j)

/-- Identity matrix. Simpler to reason using entry lemmas below. -/
def ident (X : Frame D) : Mat X X := by
  classical
  exact fun i => Pi.single i (D.id _)

@[simp] theorem ident_diag (X : Frame D) (i) : ident X i i = D.id _ := by
  classical
  apply Pi.single_eq_same

theorem ident_off (X : Frame D) {i j} (h : i ≠ j) : ident X i j = 0 := by
  classical
  exact Pi.single_eq_of_ne h.symm _

/-- Entry differential. -/
def baseD {X Y : Frame D} : Mat X Y →ₗ[ℚ] Mat X Y where
  toFun f i j := sign (Y.shift j) • (D.hom _ _).d (f i j)
  map_add' _ _ := by funext i j; simp only [Pi.add_apply, map_add, smul_add]
  map_smul' r _ := by
    funext i j; simp only [Pi.smul_apply, map_smul, RingHom.id_apply]
    exact smul_comm _ _ _

variable {X Y Z W : Frame D} {f : Mat X Y}

theorem baseD_entry (f : Mat X Y) (i j) :
    baseD f i j = sign (Y.shift j) • (D.hom _ _).d (f i j) := rfl

@[simp] theorem baseD_baseD (f : Mat X Y) : baseD (baseD f) = 0 := by
  funext i j; rw [baseD_entry, baseD_entry, map_smul, Ch.dd, smul_zero, smul_zero]
  rfl

theorem MDeg.d {n} (h : MDeg n f) : MDeg (n+1) (baseD f) := by
  intro i j
  rw [baseD_entry, show n + 1 + _ - _ = (n + Y.shift j - X.shift i) + 1 by omega]
  exact (h _ _).d.smul _

theorem MDeg.mul {n m} {g : Mat Y Z} (hg : MDeg n g) (hf : MDeg m f) :
    MDeg (n+m) (tw.mul g f) := by
  intro i k
  exact (D.hom _ _).piece _ |>.sum_mem (fun j _ => by
    have h := D.comp_deg (hg j k) (hf i j)
    rw [show _ + _ = n + m + Z.shift k - X.shift i by omega] at h
    exact h)

theorem MDeg.ident (X : Frame D) : MDeg 0 (tw.ident X) := by
  intro i j; by_cases e : i = j
  · subst i; simp
  · rw [ident_off _ e]; exact Deg.zero _ _

theorem d_ident (X : Frame D) : baseD (ident X) = 0 := by
  funext i j; rw [baseD_entry]
  by_cases e : i = j
  · subst i; rw [ident_diag, D.d_id, smul_zero]; rfl
  · rw [ident_off _ e, map_zero, smul_zero]; rfl

@[simp] theorem ident_mul (f : Mat X Y) : mul (ident Y) f = f := by
  funext i k
  rw [mul, Finset.sum_eq_single k, ident_diag, D.id_comp]
  · intro j _ e; rw [ident_off _ e, map_zero]; rfl
  · simp

@[simp] theorem mul_ident (f : Mat X Y) : mul f (ident X) = f := by
  funext i k
  rw [mul, Finset.sum_eq_single i, ident_diag, D.comp_id]
  · intro j _ e; rw [ident_off _ e.symm, map_zero]
  · simp

theorem assoc (h : Mat Z W) (g : Mat Y Z) (f : Mat X Y) :
    mul (mul h g) f = mul h (mul g f) := by
  funext i l
  simp only [mul, map_sum, LinearMap.sum_apply, D.assoc]
  rw [Finset.sum_comm]

private theorem sign_weight (a b c : ℤ) :
    sign c * sign (a + c - b) = sign a * sign b := by
  rw [sub_eq_add_neg, sign_add, sign_add, sign_neg]
  rw [← mul_assoc, mul_comm (sign a), ← mul_assoc, sign_sq, one_mul]

theorem d_mul {m} {g : Mat Y Z} (hg : MDeg m g) (f : Mat X Y) :
    baseD (mul g f) = mul (baseD g) f + sign m • mul g (baseD f) := by
  funext i k
  simp only [Pi.add_apply, Pi.smul_apply, baseD_entry, mul,
    map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [D.d_comp _ (hg j k)]
  rw [smul_add, map_smul, LinearMap.smul_apply, smul_smul, sign_weight,
    map_smul, smul_smul]

def mulLin : Mat Y Z →ₗ[ℚ] Mat X Y →ₗ[ℚ] Mat X Z where
  toFun g :=
    { toFun := mul g
      map_add' := by
        intros; funext i k
        simp [mul, Finset.sum_add_distrib]
      map_smul' := by
        intros; funext i k
        simp [mul, Finset.smul_sum] }
  map_add' := by
    intros; refine LinearMap.ext (fun f => ?_); funext i k
    simp [mul, Finset.sum_add_distrib]
  map_smul' := by
    intros; refine LinearMap.ext (fun f => ?_); funext i k
    simp [mul, Finset.smul_sum]

def pi {ι : Type} [Fintype ι] (G : ι → Gr) : Gr where
  carrier := ∀ i, G i
  wt :=
    { toFun := fun x i => (G i).wt (x i)
      map_add' := fun _ _ => funext fun _ => map_add _ _ _
      map_smul' := fun _ _ => funext fun _ => map_smul _ _ _ }
  ind := by
    classical
    intro P p a x
    have : ∀ i (v : G i), P (Pi.single i v) := by
      intro i
      apply (G i).ind
      · intro n v h
        apply p n
        funext j
        change (G j).wt ((Pi.single i v : ∀ i, G i) j) = _
        by_cases e : j = i
        · subst j; simpa using h
        · simp [e]
      · intro v w hv hw
        rw [Pi.single_add]
        exact a _ _ hv hw
    have hs (s : Finset ι) : P (∑ i ∈ s, Pi.single i (x i)) := by
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty]; apply p 0; rw [map_zero, smul_zero]
      | insert _ _ h ih => rw [Finset.sum_insert h]; exact a _ _ (this _ _) ih
    have E : (∑ i, Pi.single i (x i)) = x := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro j _ h; exact Pi.single_eq_of_ne h.symm _
      · simp
    exact E ▸ hs Finset.univ

def regrade (G : Gr) (s : ℤ) : Gr where
  carrier := G
  wt := G.wt + (s : ℚ) • LinearMap.id
  ind := by
    intro P p a
    exact G.ind P (fun n v h => p (n+s) v (by simp [h, add_smul])) a

@[instance_reducible] def matGr (X Y : Frame D) : Gr :=
  let viaPi :=
    pi fun i => pi fun j => regrade (D.hom (X.term i) (Y.term j)) (X.shift i - Y.shift j)
  { carrier := Mat X Y
    wt := viaPi.wt
    ind := viaPi.ind }

theorem deg_iff {n} {f : Mat X Y} :
    @Deg (matGr X Y) n f ↔ MDeg n f := by
  refine funext_iff.trans (forall_congr' (fun i => funext_iff.trans (forall_congr' (fun j => ?_))))
  change (D.hom _ _).wt (f i j) + ((_ - _ : ℤ) : ℚ) • _ = _ ↔ _
  rw [← eq_sub_iff_add_eq]
  erw [← sub_smul]
  rw [← Int.cast_sub, show n - (X.shift i - Y.shift j) = n + Y.shift j - X.shift i by omega]
  exact Iff.rfl

/-- The dg category of finite families of shifted objects. -/
def seq (D : DGCat) : DGCat where
  Obj := Frame D
  hom X Y :=
    { toGr := matGr X Y
      d := baseD
      d_deg := fun h => deg_iff.mpr ((deg_iff.mp h).d)
      dd := baseD_baseD }
  id := ident
  id_deg _ := deg_iff.mpr (MDeg.ident _)
  d_id := d_ident
  comp := mulLin
  comp_deg hg hf := deg_iff.mpr ((deg_iff.mp hg).mul (deg_iff.mp hf))
  d_comp f hg := d_mul (deg_iff.mp hg) f
  id_comp := ident_mul
  comp_id := mul_ident
  assoc := assoc

end OAI.NumberTheory.Langlands.DG.tw
