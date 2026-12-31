module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Obs
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Cage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Owes.OwesBasic
import OAI.NumberTheory.Langlands.Profile.Weight
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Closure properties of observations
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource

open Arith Filter
open scoped Ac

variable {G : Type} [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} {k : KernelSource R G} {l : Filter (Profile G)} {w : ℝ}

namespace Obs

variable {X Y : R.C} {S S' : Sb X} {U U' : Sb ((k.T w).obj ⊗ₒ X)}

theorem filter_mono (h : k.Obs l w S U) {l' : Filter (Profile G)} (hl : l' ≤ l) :
    k.Obs l' w S U :=
  { h with owes := fun ε he => (h.owes ε he).filter_mono hl }

theorem mono (h : k.Obs l w S U) (hs : S ≤ S') : k.Obs l w S' U :=
  { h with owes := fun ε he => (h.owes ε he).mono fun _ h =>
      h.mono (k.cage_mono _ _ hs) le_rfl }

theorem shrink (h : k.Obs l w S U) (hu : U' ≤ U) (hn : NeutralObj U'.obj) :
    k.Obs l w S U' :=
  ⟨h.tape, h.ambient, hn, fun ε he => (h.owes ε he).mono fun f h' =>
    h'.shrink f.moment_nonneg h.neutral hu⟩

theorem of_eventually (ht : (k.T w).Neutral) (hx : NeutralObj X)
    (hu : NeutralObj U.obj) (h : ∀ᶠ f in l, U ≤ k.cage w f S) :
    k.Obs l w S U :=
  ⟨ht, hx, hu, fun _ he => h.mono fun f hf =>
    (Owes.of_le hf).mono le_rfl (mul_nonneg f.mass_nonneg he.le)⟩

theorem bot (ht : (k.T w).Neutral) (hx : NeutralObj X) :
    k.Obs l w (⊥ : Sb X) ⊥ :=
  of_eventually ht hx (.bot _) (.of_forall fun _ => bot_le)

variable [R.NeutralTensor]

theorem cylinder (ht : (k.T w).Neutral) (hx : NeutralObj X) (hs : NeutralObj S.obj) :
    k.Obs l w S ((tLeft (k.T w).obj).sub S) :=
  of_eventually ht hx (hs.tLeft ht.obj) (.of_forall fun _ => le_sup_right)

theorem top (ht : (k.T w).Neutral) (hx : NeutralObj X) :
    k.Obs l w (⊤ : Sb X) ⊤ := by
  rw [← (tLeft (k.T w).obj).sub_top (X := X)]
  exact cylinder ht hx hx.top

theorem whole (h : k.Obs l w S U) : NeutralObj ((k.T w).obj ⊗ₒ X) :=
  h.tape.obj.tensor h.ambient

theorem sup (h : k.Obs l w S U) (h' : k.Obs l w S' U') :
    k.Obs l w (S ⊔ S') (U ⊔ U') := by
  refine ⟨h.tape, h.ambient, h.neutral.sup h'.neutral h.whole, fun ε he => ?_⟩
  filter_upwards [h.owes _ (half_pos he), h'.owes _ (half_pos he)] with f hf hf'
  have := hf.sup hf' f.moment_nonneg (h.neutral.inf h'.neutral h.whole)
  rw [← mul_add, add_halves] at this
  exact this.mono (sup_le (k.cage_mono _ _ le_sup_left) (k.cage_mono _ _ le_sup_right)) le_rfl

theorem inf (h : k.Obs l w S U) (h' : k.Obs l w S' U') :
    k.Obs l w (S ⊓ S') (U ⊓ U') := by
  refine ⟨h.tape, h.ambient, h.neutral.inf h'.neutral h.whole, fun ε he => ?_⟩
  filter_upwards [h.owes _ (half_pos he), h'.owes _ (half_pos he)] with f hf hf'
  have := hf.inf hf' f.moment_nonneg (h.neutral.sup h'.neutral h.whole)
  rwa [← mul_add, add_halves, ← k.cage_inf] at this

theorem push (h : k.Obs l w S U) (hy : NeutralObj Y) (g : Mor X Y) :
    k.Obs l w (g.push S) (((k.T w).obj ◁ₐ g).push U) := by
  have hy' := h.tape.obj.tensor hy
  refine ⟨h.tape, hy, h.neutral.push hy' _, fun ε he => ?_⟩
  filter_upwards [h.owes ε he] with f hf
  have hn := h.neutral.inf (h.whole.ker hy' ((k.T w).obj ◁ₐ g)) h.whole
  exact (hf.push _ f.moment_nonneg hn).mono (k.push_cage_le ..) le_rfl

theorem pull (h : k.Obs l w S U) (hy : NeutralObj Y) (g : Mor Y X) :
    k.Obs l w (g.pull S) (((k.T w).obj ◁ₐ g).pull U) := by
  refine ⟨h.tape, hy, h.neutral.pull h.whole (h.tape.obj.tensor hy) _, fun ε he => ?_⟩
  filter_upwards [h.owes ε he] with f hf
  rw [k.cage_pull]
  exact hf.pull _ f.moment_nonneg h.neutral

protected theorem tRight (h : k.Obs l w S U) (hy : NeutralObj Y) :
    k.Obs l w ((tRight Y).sub S)
      ((tAssoc _ _ _).hom.push ((tRight Y).sub U)) := by
  refine ⟨h.tape, h.ambient.tensor hy,
    (h.neutral.tRight hy).push_of_monic (tAssoc _ _ _).hom_monic, fun ε he => ?_⟩
  obtain ⟨d, hd, hd'⟩ : ∃ d > (0 : ℝ), d * R.rk Y ≤ ε := by
    rcases (R.rk_nonneg Y).eq_or_lt with hr | hr
    · exact ⟨ε, he, by simpa [← hr] using he.le⟩
    · exact ⟨_, div_pos he hr, (div_mul_cancel₀ ε hr.ne').le⟩
  filter_upwards [h.owes _ hd] with f hf
  rw [k.cage_tRight]
  refine ((hf.tRight hy).push_of_monic (tAssoc ..).hom_monic).mono le_rfl ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hd' f.mass_nonneg

end Obs
end OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
