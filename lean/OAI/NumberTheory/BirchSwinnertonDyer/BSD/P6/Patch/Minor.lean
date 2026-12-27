module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! Determinant for rectangles, with noncanonical sign. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P6.Patch
open Matrix
open scoped Classical

variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

/-- Chosen orientation of a square pair. -/
def turnEquiv (h : Fintype.card I = Fintype.card J) : I ≃ J :=
  Fintype.equivOfCardEq h

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Determinant signed by a fixed arbitrary matching of row to column
indices. Even on an endomorphism, only agrees with `det` up to sign.
Defined as zero for nonsquare rectangles. -/
def turn (M : Matrix I J R) : R :=
  if h : Fintype.card I = Fintype.card J then
    (M.submatrix (turnEquiv h).symm id).det else 0

variable (M : Matrix I J R)

theorem turn_def [DecidableEq J] (h : Fintype.card I = Fintype.card J) :
    turn M = (M.submatrix (turnEquiv h).symm id).det := by
  rw [turn, _root_.dite_eq_left h]
  congr

theorem turn_zero_of_card (h : Fintype.card I ≠ Fintype.card J) :
    turn M = 0 := by rw [turn, _root_.dite_eq_right h]

theorem turn_def' [DecidableEq I] (h : Fintype.card I = Fintype.card J) :
    turn M = (M.submatrix id (turnEquiv h)).det := by
  rw [turn_def M h, ← det_submatrix_equiv_self (turnEquiv h)]
  simp

@[simp] theorem turn_map (f : R →+* S) : turn (M.map f) = f (turn M) := by
  by_cases h : Fintype.card I = Fintype.card J
  · rw [turn_def _ h, turn_def _ h, f.map_det]; rfl
  · rw [turn_zero_of_card _ h, turn_zero_of_card _ h, map_zero]

theorem turn_mul_right [DecidableEq J] (N : Matrix J J R) :
    turn (M * N) = turn M * N.det := by
  by_cases h : Fintype.card I = Fintype.card J
  · rw [turn_def _ h, turn_def _ h, submatrix_mul (e₂:=id) (he₂:=Function.bijective_id),
      submatrix_id_id, det_mul]
  · rw [turn_zero_of_card _ h, turn_zero_of_card _ h, zero_mul]

theorem turn_mul_left [DecidableEq I] (N : Matrix I I R) :
    turn (N * M) = N.det * turn M := by
  by_cases h : Fintype.card I = Fintype.card J
  · rw [turn_def' _ h, turn_def' _ h, submatrix_mul (e₂:=id) (he₂:=Function.bijective_id),
      submatrix_id_id, det_mul]
  · rw [turn_zero_of_card _ h, turn_zero_of_card _ h, mul_zero]

theorem turn_submatrix_sign [DecidableEq K] (e : K ≃ I) (f : K ≃ J) :
    ∃ s : ℤˣ, ∀ A : Matrix I J R, (A.submatrix e f).det = s.val * turn A := by
  have h := Fintype.card_congr (e.symm.trans f)
  let p : Equiv.Perm J := (f.symm.trans e).trans (turnEquiv h)
  refine ⟨p.sign, fun A => ?_⟩
  rw [turn_def A h, ← det_permute, ← det_submatrix_equiv_self f]
  congr 1
  ext; simp [p]

theorem turn_associated_submatrix [DecidableEq K] (e : K ≃ I) (f : K ≃ J) :
    Associated (turn M) (M.submatrix e f).det := by
  obtain ⟨s,H⟩ := turn_submatrix_sign (R:=R) e f
  exact ⟨Units.map (Int.castRingHom R).toMonoidHom s, by rw [H]; exact mul_comm _ _⟩

theorem turn_associated [DecidableEq I] (A : Matrix I I R) :
    Associated (turn A) A.det :=
  turn_associated_submatrix A (.refl _) (.refl _)

theorem turn_roles_sign (e : K ≃ I) (f : L ≃ J) :
    ∃ s : ℤˣ, ∀ A : Matrix I J R, turn (A.submatrix e f) = s.val * turn A := by
  by_cases h : Fintype.card K = Fintype.card L
  · obtain ⟨s,H⟩ := turn_submatrix_sign (R:=R) ((turnEquiv h).symm.trans e) f
    refine ⟨s, fun A => ?_⟩
    rw [turn_def _ h]
    exact H _
  · have h' : Fintype.card I ≠ Fintype.card J := by
      rwa [← Fintype.card_congr e, ← Fintype.card_congr f]
    refine ⟨1, fun A => ?_⟩
    rw [turn_zero_of_card _ h, turn_zero_of_card _ h', mul_zero]

theorem turn_roles (e : K ≃ I) (f : L ≃ J) :
    Associated (turn M) (turn (M.submatrix e f)) := by
  obtain ⟨s,H⟩ := turn_roles_sign (R:=R) e f
  exact ⟨Units.map (Int.castRingHom R).toMonoidHom s, by rw [H]; exact mul_comm _ _⟩

theorem turn_transpose : Associated (turn M) (turn Mᵀ) := by
  by_cases h : Fintype.card I = Fintype.card J
  · rw [turn_def Mᵀ h.symm, ← det_transpose]
    exact turn_associated_submatrix M (.refl I) (turnEquiv h.symm).symm
  · rw [turn_zero_of_card _ h, turn_zero_of_card _ (Ne.symm h)]

section Rows

theorem turn_eq_zero {a b : I} (hab : a ≠ b) (h : M a = M b) : turn M = 0 := by
  by_cases e : Fintype.card I = Fintype.card J
  · rw [turn_def' M e]
    exact det_zero_of_row_eq hab (by ext; simp [h])
  · exact turn_zero_of_card _ e

variable [DecidableEq I]

omit [Fintype I] [Fintype J] [CommRing R] in
private theorem sub_update (i : I) (x : J → R) (e : I ≃ J) :
    (M.updateRow i x).submatrix id e =
      (M.submatrix id e).updateRow i (x ∘ e) := by
  ext a
  by_cases h : a = i <;> simp [h]

theorem turn_updateRow_add (i : I) (x y : J → R) :
    turn (M.updateRow i (x+y)) =
      turn (M.updateRow i x) + turn (M.updateRow i y) := by
  by_cases e : Fintype.card I = Fintype.card J
  · simp only [turn_def' _ e, sub_update]
    exact det_updateRow_add _ _ (x ∘ turnEquiv e) (y ∘ turnEquiv e)
  · simp [turn_zero_of_card _ e]

theorem turn_updateRow_smul (i : I) (r : R) (x : J → R) :
    turn (M.updateRow i (r • x)) = r * turn (M.updateRow i x) := by
  by_cases e : Fintype.card I = Fintype.card J
  · simp only [turn_def' _ e, sub_update]
    exact det_updateRow_smul _ _ _ (x ∘ turnEquiv e)
  · simp [turn_zero_of_card _ e]

omit [Fintype J] in
/-- Multilinearity principle for a matrix expression tested modulo a submodule. -/
theorem spreadRows (s : Set (J → R)) (f : Matrix I J R → R) (v : Submodule R R)
    (add : ∀ (B : Matrix I J R) i x y, f (B.updateRow i (x+y)) =
      f (B.updateRow i x) + f (B.updateRow i y))
    (smul : ∀ (B : Matrix I J R) i (r : R) x, f (B.updateRow i (r • x)) =
      r * f (B.updateRow i x))
    (test : ∀ B, (∀ i, B i ∈ s) → f B ∈ v)
    (h : ∀ i, M i ∈ Submodule.span R s) :
    f M ∈ v := by
  suffices g : ∀ a : Finset I, (∀ i, i ∉ a → M i ∈ s) → f M ∈ v from g .univ (by simp)
  intro a
  induction a using Finset.induction_on generalizing M with
  | empty => simpa using test M
  | @insert i a _ ih =>
    intro k
    rw [← updateRow_eq_self M i]
    refine Submodule.span_induction (p:=fun x _ => f (M.updateRow i x) ∈ v)
      (fun x hx => ?_) ?_ ?_ ?_ (h i)
    · apply ih
      · intro j
        by_cases hj : j = i
        · subst j; simpa using (Submodule.subset_span (R:=R) hx)
        · simpa [hj] using h j
      · intro j hj
        by_cases he : j = i
        · subst j; simpa
        rw [updateRow_ne he]
        exact k j (by simp [he,hj])
    · have z := smul M i 0 0
      rw [zero_smul, zero_mul] at z
      rw [z]; exact v.zero_mem
    · intro _ _ _ _ hx hy
      rw [add]; exact v.add_mem hx hy
    · intro r _ _ hx
      rw [smul]; exact v.smul_mem r hx

end Rows

section Stacked

variable (F : Matrix K J R)

omit [Fintype I] [Fintype J] [Fintype K] [CommRing R] in
theorem stacked_updateRow [DecidableEq K] [DecidableEq (K ⊕ I)]
    (i : K) (x : J → R) :
    fromRows (F.updateRow i x) M = (fromRows F M).updateRow (.inl i) x := by
  ext k
  cases k with
  | inl k => by_cases h : k = i <;> simp [h]
  | inr k => simp

theorem stack_test (s : Set (J → R)) (v : Submodule R R)
    (test : ∀ X : Matrix K J R, (∀ i, X i ∈ s) → turn (fromRows X M) ∈ v)
    (h : ∀ i, F i ∈ Submodule.span R s) :
    turn (fromRows F M) ∈ v :=
  spreadRows F s (fun X => turn (fromRows X M)) v
    (by intros; simp [stacked_updateRow, turn_updateRow_add])
    (by intros; simp [stacked_updateRow, turn_updateRow_smul]) test h

/-- A Schur-complement identity in polynomial form. -/
theorem det_update_both [DecidableEq J] [DecidableEq K] (A : Matrix J J R) (B : Matrix K K R)
    (C : Matrix K J R) (V Y : Matrix J K R)
    (h : A * Y = V * B) :
    (B + C * Y).det * A.det = B.det * (A + V * C).det := by
  have E : fromBlocks 1 0 V 1 * (fromBlocks (B+C*Y) C 0 A * fromBlocks 1 0 (-Y) 1)
      = fromBlocks B C 0 (A + V*C) := by
    simp [fromBlocks_multiply, h, add_comm]
  simpa only [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one,
    mul_one, one_mul] using congrArg det E

theorem turn_update_both [DecidableEq K] (B : Matrix K K R)
    (C : Matrix K J R) (V : Matrix I K R) (Y : Matrix J K R)
    (h : M * Y = V * B) :
    (B + C * Y).det * turn M = B.det * turn (M + V * C) := by
  by_cases e : Fintype.card I = Fintype.card J
  · have s : M.submatrix (turnEquiv e).symm id * Y = V.submatrix (turnEquiv e).symm id * B :=
      congrArg (submatrix · (turnEquiv e).symm id) h
    rw [turn_def _ e, turn_def _ e]
    exact det_update_both _ _ _ (V.submatrix (turnEquiv e).symm id) _ s
  · simp [turn_zero_of_card _ e]

/-- Plücker exchange. -/
theorem turn_exchange [DecidableEq K] (G : Matrix K J R) (Y : Matrix J K R)
    (h : M * Y = 0) :
    turn (fromRows F M) * (G * Y).det = turn (fromRows G M) * (F * Y).det := by
  let V : Matrix (K ⊕ I) K R := fromRows 1 0
  have hv : fromRows F M + V * (G-F) = fromRows G M := by
    simp only [V, fromRows_mul]
    ext k
    cases k <;> simp
  have p := turn_update_both (fromRows F M) (F*Y) (G-F) V Y (by simp [V, fromRows_mul, h])
  rw [hv, Matrix.sub_mul, add_sub_cancel] at p
  rw [mul_comm, p, mul_comm]

end Stacked

theorem exists_turn_mul [DecidableEq I] :
    ∃ Y : Matrix J I R, M * Y = turn M • (1 : Matrix I I R) := by
  by_cases h : Fintype.card I = Fintype.card J
  · let A := M.submatrix id (turnEquiv h)
    let Y := A.adjugate.submatrix (turnEquiv h).symm id
    refine ⟨Y, ?_⟩
    have p := submatrix_mul_equiv M Y id (turnEquiv h) id
    have hy : Y.submatrix (turnEquiv h) id = A.adjugate := by simp [Y]
    rw [hy, submatrix_id_id] at p
    rw [← p, turn_def' M h]
    exact mul_adjugate A
  · exact ⟨0, by simp [turn_zero_of_card _ h]⟩

theorem exists_stack_mul [DecidableEq K] (F : Matrix K J R) :
    ∃ Y : Matrix J K R, M * Y = 0 ∧ F * Y = turn (fromRows F M) • (1 : Matrix K K R) := by
  let V : Matrix (K ⊕ I) K R := fromRows 1 0
  obtain ⟨Z,h⟩ := exists_turn_mul (fromRows F M)
  have p := congrArg (· * V) h
  rw [Matrix.mul_assoc, Matrix.smul_mul, Matrix.one_mul, fromRows_mul] at p
  refine ⟨Z * V, ?_, ?_⟩
  · ext a b; simpa [V] using congrArg (fun A => A (.inr a) b) p
  · ext a b; exact congrArg (fun A => A (.inl a) b) p

end BSD.P6.Patch

/-! The maximal-column minor ideal.
A form of Laplace expansion, triangular block multiplicativity,
and a determinantal test of divisibility via factorizations.
-/

namespace BSD.P6.Patch
open Matrix
open scoped Classical

variable {I J K L : Type*} {R S : Type*} [CommRing R] [CommRing S]

/-- The ideal generated by the maximal-column minors. -/
def minorIdeal [Fintype J] (D : Matrix I J R) : Ideal R :=
  Ideal.span (Set.range fun f : J → I => (D.submatrix f id).det)

variable [Fintype J] (D : Matrix I J R)

theorem minorIdeal_le [a : DecidableEq J] {v : Ideal R} :
    minorIdeal D ≤ v ↔ ∀ f : J → I, (D.submatrix f id).det ∈ v := by
  rw [Subsingleton.elim a (Classical.typeDecidableEq J)]
  rw [minorIdeal, Ideal.span_le, Set.range_subset_iff]
  rfl

theorem minor_mem [DecidableEq J] (f : J → I) :
    (D.submatrix f id).det ∈ minorIdeal D :=
  (minorIdeal_le D).mp le_rfl f

theorem minorIdeal_map (f : R →+* S) :
    minorIdeal (D.map f) = (minorIdeal D).map f := by
  rw [minorIdeal, minorIdeal, Ideal.map_span, ← Set.range_comp]
  congr 2
  funext
  rw [Function.comp_apply, f.map_det]
  rfl

theorem minorIdeal_span (E : Matrix K J R)
    (h : ∀ i, D i ∈ Submodule.span R (Set.range fun k => E k)) :
    minorIdeal D ≤ minorIdeal E := by
  rw [minorIdeal_le]
  intro f
  refine spreadRows (D.submatrix f id) _ det _
    det_updateRow_add ?_ ?_ (fun j => h (f j))
  · exact det_updateRow_smul
  · intro B hB
    choose g hg using hB
    have : B = E.submatrix g id := by ext i; rw [← hg i]; rfl
    rw [this]
    exact minor_mem E g

theorem minorIdeal_mul [Fintype I] (X : Matrix K I R) :
    minorIdeal (X * D) ≤ minorIdeal D := by
  apply minorIdeal_span
  intro i
  rw [show (X * D) i = ∑ a, X i a • D a by ext; simp [Matrix.mul_apply]]
  exact Submodule.sum_mem _ (fun a _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨a,rfl⟩))

section Completion

private theorem extendLeft [Fintype I] [Fintype K]
    (h : Fintype.card I = Fintype.card J + Fintype.card K)
    {f : J → I} (hf : Function.Injective f) :
    ∃ e : J ⊕ K ≃ I, ∀ j, e (.inl j) = f j := by
  let u := Equiv.ofInjective f hf
  let v := Equiv.sumCompl (· ∈ Set.range f)
  have eq : Fintype.card K = Fintype.card {i // i ∉ Set.range f} := by
    have : Fintype.card {i // i ∈ Set.range f} = _ := (Fintype.card_congr u).symm
    rw [← Fintype.card_congr v, Fintype.card_sum, this] at h
    omega
  exact ⟨(Equiv.sumCongr u (Fintype.equivOfCardEq eq)).trans v, fun _ => rfl⟩

variable [Fintype I] [Fintype K]

/-- A column completion using coordinate vectors. -/
private theorem unitCompletion (e : K ⊕ J ≃ I) :
    Associated
      (turn (fromRows ((1 : Matrix I I R).submatrix (fun k => e (.inl k)) id) Dᵀ))
      ((D.submatrix (fun j => e (.inr j)) id).det) := by
  refine (turn_associated_submatrix _ (.refl _) e).trans (Associated.of_eq ?_)
  let b := D.submatrix (fun k => e (.inl k)) id
  let c := D.submatrix (fun j => e (.inr j)) id
  trans (fromBlocks 1 0 bᵀ cᵀ).det
  · congr 1; ext x y; cases x <;> cases y <;> simp [b,c,Matrix.one_apply]
  rw [det_fromBlocks_zero₁₂, det_one, one_mul, det_transpose]

private theorem span_basis (x : I → R) :
    x ∈ Submodule.span R (Set.range (fun i => (1 : Matrix I I R) i)) := by
  rw [show x = ∑ i, x i • (1 : Matrix I I R) i by ext; simp [Matrix.one_apply]]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i,rfl⟩))

theorem completion_mem (F : Matrix K I R) :
    turn (fromRows F Dᵀ) ∈ minorIdeal D := by
  by_cases h : Fintype.card (K ⊕ J) = Fintype.card I
  swap
  · rw [turn_zero_of_card _ h]
    exact Ideal.zero_mem _
  rw [Fintype.card_sum] at h
  refine stack_test Dᵀ F _ _ ?_ (fun _ => span_basis _)
  intro B hB
  choose f hf using hB
  by_cases g : Function.Injective f
  · obtain ⟨e,he⟩ := extendLeft h.symm g
    rw [show B = (1 : Matrix I I R).submatrix (fun k => e (.inl k)) id by
      ext k; rw [← hf k]; simp [he]; rfl]
    exact Ideal.mem_of_dvd _ (unitCompletion D e).symm.dvd (minor_mem D _)
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp g
    rw [turn_eq_zero _ (fun h => hne (Sum.inl.inj h)) (by
      ext; simp only [fromRows_apply_inl]; rw [← hf i, ← hf j, hij])]
    exact Ideal.zero_mem _

theorem minorIdeal_le_iff_stack (h : Fintype.card I = Fintype.card K + Fintype.card J)
    (v : Ideal R) :
    minorIdeal D ≤ v ↔ ∀ F : Matrix K I R, turn (fromRows F Dᵀ) ∈ v := by
  refine ⟨fun p F => p (completion_mem _ _), fun p => (minorIdeal_le _).mpr (fun f => ?_)⟩
  by_cases g : Function.Injective f
  · rw [add_comm] at h
    obtain ⟨d,hd⟩ := extendLeft h g
    let e := (Equiv.sumComm ..).trans d
    rw [show f = (fun j => e (.inr j)) from funext fun j => (hd j).symm]
    exact Ideal.mem_of_dvd _ (unitCompletion D e).dvd (p _)
  · obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp g
    rw [det_zero_of_row_eq hne (by ext; simp [hij])]
    exact Ideal.zero_mem _

end Completion

theorem minorIdeal_more_left [Fintype K] (X : Matrix I K R) :
    minorIdeal (fromCols X D) ≤ minorIdeal D := by
  rw [minorIdeal_le]
  intro f
  let B := D.submatrix f id
  let F := X.submatrix f id
  let C := fromCols F B
  rw [show (fromCols X D).submatrix f id = C by ext i j; cases j <;> rfl]
  have s : minorIdeal B ≤ minorIdeal D :=
    minorIdeal_span _ _ (fun i => Submodule.subset_span ⟨f i,rfl⟩)
  rw [← det_transpose]
  exact s (Ideal.mem_of_dvd _ (turn_associated _).dvd (by
    rw [show Cᵀ = fromRows Fᵀ Bᵀ from transpose_fromCols ..]
    exact completion_mem _ _))

theorem minorIdeal_submatrix_le [Fintype L] (f : K → I) (e : L ≃ J) :
    minorIdeal (D.submatrix f e) ≤ minorIdeal D := by
  rw [minorIdeal_le]
  intro g
  rw [← det_submatrix_equiv_self e.symm,
    show ((D.submatrix f e).submatrix g id).submatrix e.symm e.symm =
      D.submatrix (f ∘ g ∘ e.symm) id by ext; simp]
  exact minor_mem D _

theorem minorIdeal_submatrix [Fintype L] (f : K ≃ I) (e : L ≃ J) :
    minorIdeal (D.submatrix f e) = minorIdeal D := by
  apply le_antisymm (minorIdeal_submatrix_le D f e)
  convert minorIdeal_submatrix_le (D.submatrix f e) f.symm e.symm using 1
  simp

theorem minorIdeal_more_right [Fintype K] (X : Matrix I K R) :
    minorIdeal (fromCols D X) ≤ minorIdeal D := by
  rw [← minorIdeal_submatrix _ (.refl I) (Equiv.sumComm ..)]
  convert minorIdeal_more_left D X using 2
  ext i j
  cases j <;> rfl

theorem det_mem_minor [DecidableEq J] (T : Matrix J J R) : T.det ∈ minorIdeal T :=
  minor_mem T id

open scoped Pointwise in
theorem minorIdeal_right_mul [a : DecidableEq J] (T : Matrix J J R) :
    minorIdeal (D*T) = minorIdeal D * Ideal.span {T.det} := by
  rw [minorIdeal, minorIdeal, Ideal.span_mul_span,
    show (T.det) = @Matrix.det J (fun i j => Classical.propDecidable (i=j)) _ _ _ T by congr]
  let : DecidableEq J := fun i j => Classical.propDecidable (i=j)
  have H (f : J → I) : ((D*T).submatrix f id).det = (D.submatrix f id).det * T.det := det_mul _ _
  congr 1
  ext x
  constructor
  · rintro ⟨f,rfl⟩
    exact ⟨_,⟨f,rfl⟩,_,rfl,(H f).symm⟩
  · rintro ⟨_,⟨f,rfl⟩,_,rfl,rfl⟩
    exact ⟨f,H f⟩

variable [Fintype K]

theorem minorIdeal_pad [DecidableEq K] :
    minorIdeal (fromBlocks D 0 0 (1 : Matrix K K R)) = minorIdeal D := by
  apply le_antisymm
  · rw [← fromCols_fromRows_eq_fromBlocks]
    refine (minorIdeal_more_right _ _).trans (minorIdeal_span _ _ ?_)
    rintro (i|k)
    · exact Submodule.subset_span ⟨i,rfl⟩
    · exact Submodule.zero_mem _
  · rw [minorIdeal_le]
    intro f
    have h := minor_mem (fromBlocks D 0 0 (1 : Matrix K K R)) (Sum.map f id)
    have h' : (fromBlocks D 0 0 (1 : Matrix K K R)).submatrix (Sum.map f id) id =
        fromBlocks (D.submatrix f id) 0 0 (1 : Matrix K K R) := by
      ext i j; cases i <;> cases j <;> rfl
    rwa [h', det_fromBlocks_zero₂₁, det_one, mul_one] at h

/-- Fitting ideal after adjoining equations and variables squarely. -/
theorem minorIdeal_blocks [DecidableEq K] (X : Matrix K J R) (T : Matrix K K R) :
    minorIdeal (fromBlocks D 0 X T) = minorIdeal D * Ideal.span {T.det} := by
  rw [show fromBlocks D 0 X T = fromBlocks D 0 0 1 * fromBlocks 1 0 X T by
    simp [fromBlocks_multiply]]
  rw [minorIdeal_right_mul, minorIdeal_pad, det_fromBlocks_zero₁₂, det_one, one_mul]

/-- Matrix comparison criterion. If solutions of D inject to solutions
of E via X, witnessing identities in the row spans suffice for the reverse
minor-ideal inclusion. -/
theorem minorIdeal_of_factor [Fintype I] [DecidableEq J]
    (E : Matrix L K R) (X : Matrix K J R) (Y : Matrix J K R)
    (h : ∃ A : Matrix L I R, E * X = A * D) (k : ∃ B : Matrix J I R, 1 - Y * X = B * D) :
    minorIdeal E ≤ minorIdeal D := by
  obtain ⟨A,h⟩ := h
  obtain ⟨B,k⟩ := k
  calc
    _ = minorIdeal (fromBlocks E 0 (-Y) 1 * fromBlocks 1 X 0 1) := by
      rw [minorIdeal_right_mul, minorIdeal_blocks, det_fromBlocks_zero₂₁]
      simp
    _ ≤ minorIdeal (fromRows A B * D) := by
      rw [fromBlocks_multiply, ← fromCols_fromRows_eq_fromBlocks, fromRows_mul, ← h, ← k]
      simp [sub_eq_neg_add, -fromCols_fromRows_eq_fromBlocks]
      exact minorIdeal_more_left _ _
    _ ≤ _ := minorIdeal_mul _ _

end BSD.P6.Patch

end OAI.NumberTheory.BirchSwinnertonDyer
