module

public import OAI.NumberTheory.Langlands.BlochKato.Section.Framer
public import OAI.NumberTheory.Langlands.BlochKato.Section.External
import Mathlib.Basic.ENNReal.BigOperators

/-!
# External coefficient frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.Section

open ArithmeticIntersections.Packet

variable {D : DivSys} {F : Fam D} {ι : Type} [Fintype ι]

lemma Gap.size_blend {L : Type*} [CompleteLattice L] (g : Gap L)
    (A : CellFrame L ι) (f : ι → L) :
    g (A.blend f) ⊥ = ∑ i, g (f i ⊓ A.cell i) ⊥ := by
  let u i := f i ⊓ A.cell i
  change g (⨆ i, u i) ⊥ = ∑ i, g (u i) ⊥
  suffices ∀ s : Finset ι, g (s.sup u) ⊥ = ∑ i ∈ s, g (u i) ⊥ by
    simpa [Finset.sup_eq_iSup] using this Finset.univ
  classical
  intro s; induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    have h : u i ⊓ s.sup u = ⊥ := by
      refine bot_unique ((inf_le_inf inf_le_right ?_).trans_eq ((inf_comm _ _).trans (A.other_inf i)))
      exact Finset.sup_le fun j hj => inf_le_right.trans (A.cell_le_other (ne_of_mem_of_not_mem hj hi))
    rw [Finset.sup_insert, Finset.sum_insert hi, ← g.add le_sup_right bot_le,
      g.sup, ← g.inf, h, ih]

variable [Scene F]
variable {E : Type} [CompleteLattice E] [Ranked E] [MulAction Sym E]

namespace External

structure Standard (E : Type) [CompleteLattice E] [Ranked E] [MulAction Sym E] : Prop where
  bot : rk (⊥ : E) = 0
  top : rk (⊤ : E) = 1
  focused (x : E) : ∃ s, Local s ∧ Supports s x

variable (X : External F E) (A : CellFrame E ι)

lemma Standard.nonneg (h : Standard E) (x : E) : 0 ≤ rk x := h.bot ▸ rk_mono bot_le

lemma Standard.rk_sum (h : Standard E) :
    ∑ i, rk (A.cell i) = 1 := by
  suffices ∀ s : Finset ι, ∑ i ∈ s, rk (A.cell i) = rk (s.sup A.cell) by
    rw [this, A.full, h.top]
  classical
  intro s; induction s using Finset.induction with
  | empty => simp [h.bot]
  | @insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sum_insert hi, ih, ← rk_sup_add_rk_inf]
    rw [(A.indep Finset.univ (Finset.subset_univ s) (Finset.mem_univ i) hi).eq_bot, h.bot, add_zero]

lemma ell_blend (w) {f : ι → F} (hf : ∀ i, F.Small (f i))
    (h : ∀ i, Apart (f i) (A.cell i)) :
    F.ell w ((A.map X.inc).blend f) ⊥ =
      ∑ i, ENNReal.ofReal (rk (A.cell i)) * F.ell w (f i) ⊥ := by
  rw [Gap.size_blend]
  exact Finset.sum_congr rfl fun i _ => X.length w (hf i) (h i)

lemma framed_of_apart (h : Standard E) {x} (hx : F.Small x)
    (ha : ∀ i, Apart x (A.cell i)) : (A.map X.inc).Framed x := by
  have hl : (A.map X.inc).blend (fun _ => x) ≤ x :=
    (A.map X.inc).blend_le.mpr fun _ => inf_le_left
  refine le_antisymm hl (F.reflect fun w => ?_)
  have he := X.ell_blend A w (fun _ => hx) ha
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => h.nonneg _),
    h.rk_sum, ENNReal.ofReal_one, one_mul] at he
  exact (ENNReal.add_left_inj (hx.finite w ⊥).ne).mp (by
    simpa [he] using (F.ell w).add hl bot_le)

lemma Standard.apart_scalar (h : Standard E) (d) (x : E) : Apart (F.scalar d) x := by
  obtain ⟨s,hs,hx⟩ := h.focused x
  exact ⟨∅,s,by simp [Local],hs,fun g _ => smul_scalar F g d,hx,by simp⟩

/-- Regard a decomposition of the coefficients as a frame of section families. -/
def framer (h : Standard E) : Framer F ι where
  toCellFrame := A.map X.inc
  cut p _ := X.cut p _
  scalar d := X.framed_of_apart A h (F.small_scalar _) fun _ => h.apart_scalar d _

end External
end OAI.NumberTheory.Langlands.BlochKato.Section
