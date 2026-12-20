module

public import OAI.NumberTheory.BSD.RADCOM.EC.Coord.WidthRank
import OAI.LinearAlgebra.TensorProduct.Induction
public import OAI.NumberTheory.BSD.RADCOM.KB
import OAI.NumberTheory.BSD.RADCOM.EC.Coord.Detect
import OAI.NumberTheory.BSD.RADCOM.EC.Width.Rename
import OAI.NumberTheory.BSD.RADCOM.EC.Ell.Const

/-!
# Künneth for width sections

On disjoint axes over KB, multiplication identifies the tensor product
of sections with the sections of the sum. We slice a section at point
samples on one factor, using finite-dimensionality and detection.
-/

public section
set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space
open scoped TensorProduct

private lemma interpolate {k : Type} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] {ι : Type*} (ev : ι → M →ₗ[k] k)
    (detect : ∀ x, (∀ i, ev i x = 0) → x = 0) :
    ∃ s : Finset ι, ∃ u : s → M, ∀ x : M, ∑ i : s, ev i x • u i = x := by
  classical
  let f (s : Finset ι) : M →ₗ[k] (s → k) :=
    LinearMap.pi (fun i : s => ev i)
  have mem (s : Finset ι) (x) : x ∈ (f s).ker ↔ ∀ i ∈ s, ev i x = 0 :=
    LinearMap.mem_ker.trans (funext_iff.trans Subtype.forall)
  obtain ⟨_, ⟨s,rfl⟩, h⟩ := WellFoundedLT.exists_minimal inferInstance
    (Set.range (fun s => (f s).ker)) ⟨_,∅,rfl⟩
  have hz : (f s).ker = ⊥ := by
    refine le_bot_iff.mp fun x hx => detect x (fun i => ?_)
    have le : (f s).ker ≤ (f (insert i s)).ker :=
      h ⟨_,rfl⟩ (fun y hy => (mem _ y).mpr fun j hj =>
        (mem _ y).mp hy j (Finset.mem_insert_of_mem hj))
    exact (mem _ x).mp (le hx) i (Finset.mem_insert_self ..)
  obtain ⟨g,hg⟩ := (f s).exists_leftInverse_of_injective hz
  refine ⟨s, fun i => g (Pi.single i 1), fun x => ?_⟩
  simp only [← map_smul, ← map_sum]
  refine (congrArg g ?_).trans (LinearMap.congr_fun hg x)
  funext j
  change _ = ev j x
  simp [Pi.single_apply]

namespace AG.Line

variable {k : Type} [Field k] {X : Space k} {L M : Line X}

private def ε (L : Line X) (p : X (LR.self k)) : L.sects →ₗ[k] k :=
  (Fn.eval p).toLinearMap.comp (L.sects.restrictScalars k).subtype

private lemma ε_inj (hX : X.Dense Set.univ) {s t : L.sects}
    (h : ∀ p, ε L p s = ε L p t) : s = t :=
  Subtype.ext (hX.sect_ext s.property t.property h)

private lemma ε_mul (s : L.sects) (t : M.sects) (p : X (LR.self k)) :
    ε (L+M) p (L.Γmul M s t) = ε L p s * ε M p t := rfl

private def slice (f : X ⟶ X) (h : L.pull f = M) : L.sects →ₗ[k] M.sects where
  toFun s := ⟨f.comap s.val, h ▸ L.comap_mem f s.property⟩
  map_add' _ _ := Subtype.ext (map_add f.comap _ _)
  map_smul' _ _ := Subtype.ext (map_smul f.comap _ _)

private lemma ε_slice (f : X ⟶ X) (h : L.pull f = M) (s : L.sects) (p) :
    ε M p (slice f h s) = ε L (f p) s := rfl

private lemma kunneth_aux (hX : X.Dense Set.univ) (L M : Line X)
    [FiniteDimensional k L.sects]
    (f g : X (LR.self k) → (X ⟶ X))
    (fg : ∀ x y, f y x = g x y) (same : ∀ x, f x x = x)
    (hf : ∀ y, (L + M).pull (f y) = L)
    (hg : ∀ x, (L + M).pull (g x) = M)
    (left : ∀ x y (s : L.sects), ε L (g x y) s = ε L x s)
    (right : ∀ x y (t : M.sects), ε M (g x y) t = ε M y t) :
    Function.Bijective (TensorProduct.lift (L.Γmul M)) := by
  obtain ⟨S,u,hu⟩ := interpolate (ε L)
    (fun s hs => ε_inj hX (fun p => by rw [hs, map_zero]))
  let inv (z : (L+M).sects) : L.sects ⊗[k] M.sects :=
    ∑ i : S, u i ⊗ₜ slice (g i) (hg i) z
  constructor
  · refine Function.LeftInverse.injective (g := inv) ?_
    intro v
    induction v using TensorProduct.inductionWithZero with
    | zero => simp [inv]
    | add x y hx hy =>
        refine Eq.trans ?_ (congrArg₂ (· + ·) hx hy)
        simp only [inv, map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
    | tmul s t =>
        have e (x) : slice (g x) (hg x) (L.Γmul M s t) = ε L x s • t := by
          refine ε_inj hX (fun y => ?_)
          rw [ε_slice, ε_mul, left, right, map_smul, smul_eq_mul]
        simp only [inv, TensorProduct.lift.tmul, e]
        simp only [← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul, hu]
  · intro z
    refine ⟨inv z, ε_inj hX fun y => ?_⟩
    have h := congrArg (ε L y) (hu (slice (f y) (hf y) z))
    simp only [map_sum, map_smul, ε_slice, same, fg, smul_eq_mul] at h
    simp only [inv, map_sum, TensorProduct.lift.tmul, ε_mul, ε_slice]
    refine Eq.trans ?_ h
    exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

open scoped Pointwise in
lemma sects_mul_of_kunneth (h : Function.Surjective (TensorProduct.lift (L.Γmul M))) :
    (L+M).sects.restrictScalars k =
      (L.sects.restrictScalars k) * (M.sects.restrictScalars k) := by
  refine le_antisymm ?_ (Submodule.mul_le.mpr (fun _ hs _ ht => mul_mem hs ht))
  have mem (v) : (TensorProduct.lift (L.Γmul M) v).val ∈
      L.sects.restrictScalars k * M.sects.restrictScalars k := by
    induction v using TensorProduct.inductionWithZero with
    | zero =>
        rw [map_zero]
        exact Submodule.zero_mem _
    | add _ _ hs ht =>
        rw [map_add]
        exact add_mem hs ht
    | tmul s t =>
        rw [TensorProduct.lift.tmul, Γmul_val]
        exact Submodule.mul_mem_mul s.property t.property
  intro x hx
  obtain ⟨v,hv⟩ := h ⟨x,hx⟩
  have := mem v
  rw [hv] at this
  exact this

end AG.Line

namespace Curve

variable (E : Curve) {ι : Type} (I : OptI KB) (c : ι → Color)

local notation "X" => E.powX KB c

open scoped Classical in
private def keep (S : Set ι) (x : X (LR.self KB)) : X ⟶ X :=
  Hom.pi fun i => if i ∈ S then E.axis KB c i
    else ((X).toPt ≫ ofValue x) ≫ E.axis KB c i

variable (S : Set ι) (x y : E.powX KB c (LR.self KB))

open scoped Classical in
private lemma keep_axis (i : ι) :
    E.keep c S x ≫ E.axis KB c i = if i ∈ S then E.axis KB c i
      else ((X).toPt ≫ ofValue x) ≫ E.axis KB c i := rfl

open scoped Classical in
private lemma keep_apply (i : ι) :
    E.keep c S x y i = if i ∈ S then y i else x i := by
  change (E.keep c S x ≫ E.axis KB c i) y = _
  rw [keep_axis]
  split
  · rfl
  · change value (ofValue x) i = _
    rw [value_ofValue]

variable {A B : HMat ι} {s t : Finset ι}

private lemma pull_keep (h : A.On s) (hs : ∀ i ∈ s, i ∈ S) :
    (E.width I c A).pull (E.keep c S x) = E.width I c A := by
  refine (E.width_pull_eq I c h (y := 𝟙 X) ?_).trans (Line.pull_id _)
  intro i hi
  rw [E.keep_axis, ite_eq_left (hs i hi), Category.id_comp]

private lemma pull_keep_zero (h : A.On s) (hs : ∀ i ∈ s, i ∉ S) :
    (E.width I c A).pull (E.keep c S x) = 0 := by
  rw [E.width_pull_eq I c h (y := (X).toPt ≫ ofValue x)]
  · rw [Line.pull_comp, width_point, Line.pull_zero]
  · intro i hi
    rw [E.keep_axis, ite_eq_right (hs i hi)]

variable [WidthRank]

/-- Multiplication is bijective on disjoint supports. -/
theorem kunneth_width (hA : A.On s) (hB : B.On t) (hd : Disjoint s t) :
    Function.Bijective (TensorProduct.lift ((E.width I c A).Γmul (E.width I c B))) := by
  classical
  have := WidthRank.finite E I c A
  apply Line.kunneth_aux (E.dense_powX_kb c) _ _ (E.keep c s)
    (E.keep c (s : Set ι)ᶜ)
  · intro x y
    funext i
    by_cases h : i ∈ s <;> simp [keep_apply, h]
  · intro x
    funext i
    simp [keep_apply]
  · intro y
    rw [Line.pull_add, E.pull_keep I c _ y hA (fun _ hi => hi),
      E.pull_keep_zero I c _ y hB, add_zero]
    exact fun _ ht hs => Finset.disjoint_left.mp hd hs ht
  · intro x
    have h : ∀ i ∈ t, i ∈ (s : Set ι)ᶜ :=
      fun _ ht hs => Finset.disjoint_left.mp hd hs ht
    rw [Line.pull_add, E.pull_keep I c _ x hB h, E.pull_keep_zero I c _ x hA, zero_add]
    exact fun _ hs hn => hn hs
  · intro x y z
    exact E.width_sect_apply I c hA z.property (fun i hi => by simp [keep_apply, hi])
  · intro x y z
    apply E.width_sect_apply I c hB z.property
    intro i hi
    rw [keep_apply, ite_eq_left]
    exact fun hs => Finset.disjoint_left.mp hd hs hi

open scoped Pointwise in
theorem sects_mul_width (hA : A.On s) (hB : B.On t) (hd : Disjoint s t) :
    (E.width I c A + E.width I c B).sects.restrictScalars KB =
      (E.width I c A).sects.restrictScalars KB * (E.width I c B).sects.restrictScalars KB :=
  Line.sects_mul_of_kunneth (E.kunneth_width I c hA hB hd).2

end Curve
end OAI.NumberTheory.BSD.RADCOM
