module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Fitting
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events.Closed

/-!
# Screening by stable rank and separation of events
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events

open _root_.OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter Topology
attribute [-simp] End.one_def End.mul_def

variable {C : Type*} [Category* C] [Abelian C] [Length C] {X Y : C}

open Set TopologicalSpace
open scoped RankMetric

variable {P : Type*} [TopologicalSpace P] [MeasurableSpace P] [BorelSpace P]
  [CompactSpace P] [MetrizableSpace P]
  {E : Events P (End X)} {F : Events P (End Y)}

theorem intertwines_of_local {f : X ⟶ Y} (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive)
    (h : ∀ x y : P, x ≠ y → ∃ s t, IsOpen s ∧ x ∈ s ∧ IsOpen t ∧ y ∈ t ∧
      (E.obj s).push f ≤ F.obj tᶜ) : E.Intertwines F f := by
  refine hE.intertwines_of_closed fun s hs ↦ (hF.le_obj_iff_open hs.measurableSet).mpr ?_
  intro t ht hst
  have localize (y : ↥(tᶜ)) : ∃ v : Set P, IsOpen v ∧ y.val ∈ v ∧
      (E.obj s).push f ≤ F.obj vᶜ := by
    choose U V ho hx hv hy hle using fun x : s ↦
      h x.val y.val (ne_of_mem_of_not_mem (hst x.2) y.2)
    obtain ⟨a, ha⟩ := hs.isCompact.elim_finite_subcover U ho
      (fun x hx' ↦ mem_iUnion.mpr ⟨⟨x, hx'⟩, hx _⟩)
    have openU := isOpen_biUnion fun i (_ : i ∈ a) ↦ ho i
    have openV := isOpen_biInter_finset fun i (_ : i ∈ a) ↦ hv i
    refine ⟨_, openV, mem_iInter₂.mpr fun i _ ↦ hy i, ?_⟩
    rw [Subobject.push_le_iff_le_pull]
    apply (E.obj_mono ha openU.measurableSet).trans
    rw [E.obj_biUnion_finset a (fun i _ ↦ (ho i).measurableSet)]
    refine Finset.sup_le fun i hi ↦ Subobject.push_le_iff_le_pull.mp ((hle i).trans ?_)
    exact F.obj_mono (compl_subset_compl.mpr (iInter₂_subset i hi)) openV.measurableSet.compl
  choose V hv hy hle using localize
  obtain ⟨a, ha⟩ := ht.isClosed_compl.isCompact.elim_finite_subcover V hv
    (fun y hy' ↦ mem_iUnion.mpr ⟨⟨y, hy'⟩, hy _⟩)
  apply le_trans _ (F.obj_mono (compl_subset_comm.mp ha) ht.measurableSet)
  simp only [compl_iUnion]
  rw [F.obj_biInter_finset a (fun i _ ↦ (hv i).measurableSet.compl)]
  exact Finset.le_inf fun i _ ↦ hle i

variable [Length.Complete C]

/-- Event excludes recurrent summand, mutually. -/
def Screens (E : Events P (End X)) (s : Set P) (x : End X) : Prop :=
  E.obj s ≤ stableKer x ∧ stableIm x ≤ E.obj sᶜ

omit [TopologicalSpace P] [BorelSpace P] [CompactSpace P] [MetrizableSpace P] in
lemma screens_iff {s : Set P} (hs : MeasurableSet s) (x : End X) :
    E.Screens s x ↔ live x * E s = 0 ∧ E s * live x = 0 := by
  rw [Screens, E.obj_compl hs, obj, ← kernel_live, ← image_live,
    Subobject.image_le_kernel_iff, Subobject.image_le_kernel_iff,
    ← End.coeHom_mul, ← End.coeHom_mul, ← End.coeHom_zero,
    End.coeHom_injective.eq_iff, End.coeHom_injective.eq_iff]
  rfl

theorem intertwines_of_screens {f : X ⟶ Y}
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive)
    (h : ∀ p q : P, p ≠ q → ∃ s t x y, IsOpen s ∧ p ∈ s ∧ IsOpen t ∧ q ∈ t ∧
      E.Screens s x ∧ F.Screens t (1-y) ∧ x.coeHom ≫ f = f ≫ y.coeHom) :
    E.Intertwines F f := by
  refine intertwines_of_local hE hF fun p q ne ↦ ?_
  obtain ⟨s,t,x,y,hs,hp,ht,hq,hx,hy,h⟩ := h p q ne
  exact ⟨s,t,hs,hp,ht,hq,
    (Subobject.push_mono _ hx.1).trans ((stableKer_push_le h).trans
      ((stableKer_le_stableIm_one_sub y).trans hy.2))⟩

theorem eq_of_screens {F : Events P (End X)}
    (hE : E.IsCountablyAdditive) (hF : F.IsCountablyAdditive)
    (h : ∀ p q : P, p ≠ q → ∃ s t x, IsOpen s ∧ p ∈ s ∧ IsOpen t ∧ q ∈ t ∧
      E.Screens s x ∧ F.Screens t (1-x)) : E = F := by
  have : E.Intertwines F (𝟙 X) := intertwines_of_screens hE hF (fun p q ne ↦ by
    obtain ⟨s,t,x,a,b,c,d,e,f⟩ := h p q ne
    exact ⟨s,t,x,x,a,b,c,d,e,f,by simp⟩)
  exact Events.ext fun s _ ↦ End.coeHom_injective (by simpa using this s)

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Events
