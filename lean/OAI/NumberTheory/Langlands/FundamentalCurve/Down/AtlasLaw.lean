module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atlas
import OAI.NumberTheory.Langlands.Sb.SbPair

/-! Law of an Atlas: consistency, independence of disjoint slots. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Var Spindle MeasureTheory Set Function
open scoped Ac

variable {M : ModeAlg} {Λ I J K : Type}
    [Fintype I] [Fintype J] [Fintype K]

theorem patch {f : I ↪ J} {g : J ↪ K} {h : I ↪ K}
    (e : ∀ i, g (f i) = h i) (E : Set (Ward M Λ I)) :
    Ward.pull g ⁻¹' (Ward.pull f ⁻¹' E) = Ward.pull h ⁻¹' E := by
  ext w
  rw [mem_preimage,mem_preimage,Ward.pull_pull,show f.trans g = h by ext; apply e]
  rfl

theorem patch_patch {L : Type} [Fintype L]
    {f : I ↪ J} {g : J ↪ K} {f' : I ↪ L} {g' : L ↪ K}
    (e : ∀ i, g (f i) = g' (f' i)) (E : Set (Ward M Λ I)) :
    Ward.pull g ⁻¹' (Ward.pull f ⁻¹' E) = Ward.pull g' ⁻¹' (Ward.pull f' ⁻¹' E) :=
  (patch (h := f'.trans g') e E).trans (patch (fun _ => rfl) E).symm

namespace Atlas

variable [MeasurableSpace Λ] {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] {X : C}
    {a : Atlas M Λ X}

def Index.perm (i : Index I) (j : Index J) (e : I ≃ J) : i.w.pos ≃ j.w.pos :=
  i.e.symm.trans (e.trans j.e)

lemma atIndex_cell (i : Index I) {E} (he : MeasurableSet E) :
    (a.atIndex i).cell E = (a.n i.w).cell (Ward.pull i.e.toEmbedding ⁻¹' E) :=
  Meter.cell_map _ he

theorem Coherent.index_perm (h : a.Coherent) (i : Index I) (j : Index J)
    (e : I ≃ J) {E} (he : MeasurableSet E) :
    (a.atIndex j).cell (Ward.pull e.toEmbedding ⁻¹' E) =
      (Tree.reindex (i.perm j e) X).hom.push ((a.atIndex i).cell E) := by
  rw [atIndex_cell _ (Ward.meas_pull _ he), atIndex_cell _ he, ← h.perm _ (Ward.meas_pull _ he)]
  apply congrArg
  apply patch_patch
  simp [Index.perm]

theorem Coherent.index_left (h : a.Coherent) (i : Index I) (j : Index J)
    {E} (he : MeasurableSet E) :
    (a.atIndex (i.pair j)).cell (Ward.pull .inl ⁻¹' E) =
      (tRight (j.w.eval X)).sub ((a.atIndex i).cell E) := by
  rw [atIndex_cell _ (Ward.meas_pull _ he), atIndex_cell _ he,
    ← h.left _ _ (Ward.meas_pull _ he)]
  apply congrArg
  apply patch_patch
  intro x
  rfl

theorem Woven.index_right (h : a.Woven) (i : Index I) (j : Index J)
    {E} (he : MeasurableSet E) :
    (a.atIndex (i.pair j)).cell (Ward.pull .inr ⁻¹' E) =
      (tLeft (i.w.eval X)).sub ((a.atIndex j).cell E) := by
  rw [atIndex_cell _ (Ward.meas_pull _ he), atIndex_cell _ he,
    ← h.right _ _ (Ward.meas_pull _ he)]
  apply congrArg
  apply patch_patch
  intro x
  rfl

theorem Coherent.mp_perm (h : a.Coherent) (i : Index I) (j : Index J) (e : I ≃ J) :
    MeasurePreserving (Ward.pull e.toEmbedding) (a.atIndex j).measure (a.atIndex i).measure := by
  refine ⟨Ward.meas_pull _,?_⟩
  ext E hE
  rw [Measure.map_apply (Ward.meas_pull _) hE,
    Meter.measure_apply _ (Ward.meas_pull _ hE), Meter.measure_apply _ hE,
    h.index_perm i j e hE, Sb.rk_bot, Sb.rk_bot, Sb.rk_eq, Sb.rk_eq,
    (len C).sb_push_monic (IsoA.hom_monic _)]

theorem Coherent.mu (h : a.Coherent) [Nonempty I] (i : Index I) :
    (a.atIndex i).measure = a.law I := by
  have m := (h.mp_perm (index I) i (.refl _)).map_eq
  rwa [show Ward.pull (Equiv.refl I).toEmbedding = (id : Ward M Λ I → _) from
    funext Ward.pull_id, Measure.map_id] at m

theorem Flush.law [Finite Λ] {τ : Λ → Gram.Triple} (hτ : Measurable τ)
    (h : a.Flush τ) (I) [Fintype I] [Nonempty I] :
    Ward.Flush τ (a.law I) :=
  (h _).perm hτ (index I).e
    ⟨Ward.meas_pull _, (Meter.measure_map _ _ _).symm⟩

variable [TensorMeasured C] [Nonempty I] [Nonempty J] [Nonempty K]

theorem len_eval (hx : len C X = 1) (w : Tree) : len C (w.eval X) = 1 := by
  induction w with
  | leaf => exact hx
  | pair w v a b => exact (len_tObj _ _).trans (by rw [a,b,mul_one])

theorem Coherent.prob (h : a.Coherent) (I) [Fintype I] [Nonempty I] :
    IsProbabilityMeasure (a.law I) :=
  ⟨by simp [law, Meter.measure_univ, Sb.rk_bot, len_eval h.size]⟩

namespace Woven

variable (h : a.Woven)
include h

theorem joint (I J) [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] :
    MeasurePreserving (fun w => (Ward.pull .inl w, Ward.pull .inr w))
      (a.law (I ⊕ J)) ((a.law I).prod (a.law J)) := by
  let i := index I
  let j := index J
  rw [← h.mu (i.pair j), ← h.mu i, ← h.mu j]
  refine ⟨(Ward.meas_pull _).prodMk (Ward.meas_pull _),?_⟩
  refine (Measure.prod_eq (fun s t hs ht => ?_)).symm
  rw [Measure.map_apply ((Ward.meas_pull _).prodMk (Ward.meas_pull _)) (hs.prod ht)]
  change (a.atIndex (i.pair j)).measure
    ((Ward.pull .inl ⁻¹' s) ∩ (Ward.pull .inr ⁻¹' t)) = _
  rw [Meter.measure_apply _ ((Ward.meas_pull _ hs).inter (Ward.meas_pull _ ht)),
    Meter.cell_inter _ (Ward.meas_pull _ hs) (Ward.meas_pull _ ht),
    h.index_left _ _ hs, h.index_right _ _ ht,
    Sb.rk_cyl_inf, Meter.measure_apply _ hs, Meter.measure_apply _ ht]
  simp only [Sb.rk_bot, sub_zero]
  rw [ENNReal.ofReal_mul]
  simpa only [Sb.rk_bot] using rk_mono (bot_le (a := (a.atIndex i).cell s))

theorem mp (e : I ↪ J) :
    MeasurePreserving (Ward.pull e) (a.law J) (a.law I) := by
  classical
  by_cases hs : Surjective e
  · exact h.mp_perm (index I) (index J) (Equiv.ofBijective e ⟨e.injective,hs⟩)
  let W := {j // j ∉ range e}
  let : Nonempty W := (not_forall.mp hs).elim (fun j hj => ⟨⟨j,hj⟩⟩)
  let f : I ⊕ W ≃ J :=
    ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl W)).trans
      (Equiv.sumCompl (· ∈ range e))
  have left : MeasurePreserving (Ward.pull (.inl : I ↪ I ⊕ W)) (a.law _) (a.law _) := by
    have := h.prob W
    exact measurePreserving_fst.comp (h.joint I W)
  have right : MeasurePreserving (Ward.pull f.toEmbedding) (a.law _) (a.law _) :=
    h.mp_perm (index _) (index _) _
  convert left.comp right using 1
  ext w : 1
  rw [comp_apply,Ward.pull_pull]
  rfl

theorem independent (e : I ↪ K) (f : J ↪ K) (d : Disjoint (range e) (range f)) :
    MeasurePreserving (fun w => (Ward.pull e w, Ward.pull f w))
      (a.law K) ((a.law I).prod (a.law J)) := by
  let g : I ⊕ J ↪ K :=
    ⟨Sum.elim e f, Sum.elim_injective.mpr
      ⟨e.injective,f.injective,fun x y h => Set.disjoint_left.mp d ⟨x,h⟩ ⟨y,rfl⟩⟩⟩
  convert (h.joint I J).comp (h.mp g) using 1
  funext w
  simp only [comp_apply,Ward.pull_pull]
  rfl

end Woven
end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Down
