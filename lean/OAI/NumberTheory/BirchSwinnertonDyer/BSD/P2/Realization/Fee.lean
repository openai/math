module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.Split
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.CoreEq
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Masks.Transfer
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization.RealTrained

/-!
# Mask splitting theorem

Combine local split transfer and reconstruction via global obstruction.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
open P4.Masks

lemma maskSplit (R : Realization) [R.World] (x : ℝ) (s : PencilSlot)
    {I : Type} [Fintype I] {T : Table s.P s.a I} (hs : s.P.Fit)
    {A c} (h : T.Pays A c) :
    R.JetSplit x ((T.deck s).job Aᶜ) ((T.deck s).job A) c := by
  exact fun n _ => (transfer (R.trained x n) s hs h).symm


variable (R : Realization) [R.World] (x : ℝ) (s : PencilSlot)
variable {I I' : Type} [Fintype I] [Fintype I']
variable {T : Table s.P s.a I} {T' : Table s.P s.a I'}

lemma mask_admits_of_pays_aux (hs : s.P.Fit) {c} {A} (h : T.Pays A c) :
    (R.mask x s T A).Admits c := by
  rw [R.mask_eq]
  exact (R.maskSplit x s hs h).admits

variable (hs : s.P.Fit) (hT : T.Valid)
include hs hT

lemma mask_factors (A : Set I) :
    R.JetFactors x (R.mask x s T A) ((T.deck s).job Aᶜ) ((T.deck s).job A) := by
  rw [R.mask_eq]
  obtain ⟨_,h⟩ := hT
  exact (R.maskSplit x s hs (h.pays A)).factors

lemma mask_plays (m : ℕ) [NeZero m] :
    (T.deck s).Plays (R.stage x m) (fun A => R.perform x m (R.mask x s T A)) :=
  fun A => R.mask_factors x s hs hT A m

lemma mask_univ_aux : R.mask x s T Set.univ = 1 := by
  apply R.perform_ext
  intro m hm
  rw [map_one]
  exact (R.mask_plays x s hs hT m).univ

lemma mask_union_aux {A B : Set I} (h : Disjoint A B) :
    R.mask x s T (A ∪ B) = R.mask x s T A + R.mask x s T B := by
  apply R.perform_ext
  intro m hm
  rw [map_add]
  exact (R.mask_plays x s hs hT m).union h

lemma mask_mul_zero_aux (hT' : T'.Valid) {A : Set I} {B : Set I'}
    (h : ∀ i ∈ A, ∃ j ∉ B, T.pt i = T'.pt j ∧ T.dep i ≤ T'.dep j) :
    R.mask x s T A * R.mask x s T' B = 0 := by
  apply R.perform_ext
  intro m hm
  rw [map_mul, map_zero]
  apply (R.mask_plays x s hs hT m).mul_zero (R.mask_plays x s hs hT' m)
  intro i hi
  obtain ⟨j,hj,e,d⟩ := h i hi
  exact ⟨j,hj,congrArg (fun z => (⟨s,z⟩ : JetIndex)) e, d⟩

omit hs hT in
lemma tidy_mask_aux {ι : Type} {b : Log.Budget ι} (x : ι → ℝ)
    {J : ι → Type} [∀ i, Fintype (J i)] (v : ι → PencilSlot) (hv : ∀ i, (v i).P.Fit)
    {U : ∀ i, Table (v i).P (v i).a (J i)} {p : ι → Pole} {A : ∀ i, Set (J i)}
    (h : ∀ i, (U i).Pays (A i) (p i)) (hp : P3.WidthOK b p) :
    P3.TidyMotion R.plot b (fun i => R.mask (x i) (v i) (U i) (A i)) := by
  simp_rw [R.mask_eq]
  exact JetSplit.tidy (fun i => R.maskSplit (x i) (v i) (hv i) (h i)) hp

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Realization
