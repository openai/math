module
public import OAI.NumberTheory.RankCircuits.Rectangle.Standard
public import OAI.NumberTheory.RankCircuits.Glaze.Scope
public import OAI.NumberTheory.EllipticRank.Oscillator.Share

@[expose] public section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits

theorem Glaze.swap_finset {I : Type*} (s t : Finset I) (h : s.card = t.card) :
    ∃ σ : Equiv.Perm I, ∀ i, σ i ∈ t ↔ i ∈ s := by
  let e : s ≃ t := Fintype.equivOfCardEq (by simpa)
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair Subtype.val (Subtype.val ∘ e)
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨σ,fun i => ⟨fun hi => ?_,fun hi => ?_⟩⟩
  · obtain ⟨j,hj⟩ := e.surjective ⟨_,hi⟩
    have : σ j = σ i := (hσ j).trans (congrArg Subtype.val hj)
    rw [← σ.injective this]; exact j.2
  · have hj : σ i = e ⟨i,hi⟩ := hσ ⟨i,hi⟩
    rw [hj]; exact (e _).2

namespace Glaze
namespace Film
variable {I : Type}

def mask (s : Finset I) : Matrix I I ℝ :=
  Matrix.diagonal (fun i => if i ∈ s then 1 else 0)

def spin (σ : Equiv.Perm I) : Matrix I I ℝ :=
  Matrix.of fun i j => if σ i = j then 1 else 0

variable [Fintype I]

lemma mask_guard (s : Finset I) : Guard 0 (mask s) :=
  Guard.diagonal _ le_rfl (by intro; split <;> simp)

lemma spin_guard (σ : Equiv.Perm I) : Guard 0 (spin σ) := by
  apply Guard.iff.mpr
  intro i
  rw [Finset.sum_eq_single (σ i)]
  · simp [spin,weight]
  · intro j _ h; simp [spin,h.symm]
  · simp

lemma read (s : Finset I) (M : Matrix I I ℝ) (i j) : (mask s * M) i j = if i ∈ s then M i j else 0 := by
  by_cases h : i ∈ s <;> simp [mask,Matrix.diagonal_mul,h]

lemma move (σ : Equiv.Perm I) (M : Matrix I I ℝ) (i j) : (spin σ * M) i j = M (σ i) j := by
  simp [spin,Matrix.mul_apply]

lemma exchange (s t : Finset I) (h : s.card = t.card) :
    ∃ F G : Matrix I I ℝ, Guard 0 F ∧ Guard 0 G ∧ mask s = F * (mask t * G) := by
  obtain ⟨σ,g⟩ := Glaze.swap_finset s t h
  refine ⟨_,_,spin_guard σ,spin_guard σ.symm,?_⟩
  ext i j
  rw [move,read]
  simp only [g]
  simp [mask, Matrix.diagonal_apply, spin]
  split_ifs <;> rfl

end Film
end Glaze
namespace Square.Params
open NSA HFinset Glaze

set_option synthInstance.maxSize 4096

variable (z : Params)

@[internal] def shutter (s : HFinset z.coords) : z.realGrid := ★(Glaze.Film.mask s)

lemma coords_nonempty : Nonempty z.coords := by zstd z; infer_instance

theorem shutter_scoped (s) : z.Scoped 0 (z.shutter s) := by
  zstd z
  exact Glaze.Film.mask_guard s

theorem shutter_fix (s) (M : z.realGrid) (h : ∀ i j, i ∉ s → M i j = 0) :
    z.shutter s * M = M := by
  zstd z with h
  ext i j; rw [Film.read]; split
  · rfl
  · exact (h i j ‹_›).symm

theorem shutter_univ : z.shutter (univ _) = 1 := by
  zstd z
  ext i j
  simp [Film.mask,Matrix.diagonal_apply,Matrix.one_apply]

theorem shutter_idem (s) : z.shutter s * z.shutter s = z.shutter s := by
  zstd z
  ext i j; rw [Film.read]; split
  · rfl
  · simp [Film.mask,Matrix.diagonal_apply, ‹¬ i ∈ s›]

theorem shutter_disjoint (s t) (h : Separate s t) :
    z.shutter s * z.shutter t = 0 ∧ z.shutter (s ∪ t) = z.shutter s + z.shutter t := by
  zstd z with h
  constructor
  · ext i j; rw [Film.read]; split
    · simp [Film.mask,Matrix.diagonal_apply, Finset.disjoint_left.mp h ‹i ∈ s›]
    · rfl
  · ext i j
    by_cases e : i ∈ s
    · simp [Film.mask, Matrix.diagonal_apply,e,Finset.disjoint_left.mp h e]
    · simp [Film.mask, Matrix.diagonal_apply,e]
      split_ifs <;> rfl

theorem shutter_exchange (s t : HFinset z.coords) (h : card s = card t) :
    ∃ F G, z.Scoped 0 F ∧ z.Scoped 0 G ∧ z.shutter s = F * (z.shutter t * G) := by
  zstd z with h; exact Glaze.Film.exchange _ _ h

end Square.Params
end OAI.NumberTheory.RankCircuits
