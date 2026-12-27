module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Slot.SlotAug
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.FormalGlobal

/-!
# Regular slots

Regularity if and only if each sublist slot has no negative
cohomology (in fact, vanishing in degree -1 suffices).
For regular slots the augmentation is a quasi-isomorphism, and
taking global sections yields a comparison of the slot on the global
diagram with the global diagram of the ordinary quotient.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits

universe w w' v u

namespace BSD.SharedCat

open HomologicalComplex Functor

namespace Slot

variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
  {C : Type*} [Category* C]
  (p : Cut T) (ps qs : List (Cut T))


open scoped List

section
variable [Preadditive C] [HasFiniteBiproducts C] (X : T ⥤ C)

/-- Composition. -/
def appendObj :
    (slotObj (ps ++ qs)).obj X ≅ (slot ps).obj ((slotObj qs).obj X) :=
  (single₀ _ X).symm ≪≫ appendIso ps qs _ ≪≫ (slot ps).mapIso (single₀ qs X)

lemma appendObj_hom :
    (appendObj ps qs X).hom =
      (single₀ _ X).inv ≫ (appendIso ps qs _).hom ≫ (slot ps).map (single₀ qs X).hom := rfl

@[reassoc]
lemma res_appendObj :
    resObj (ps ++ qs) X ≫ (appendObj ps qs X).hom =
      resObj qs X ≫ res ps _ := by
  rw [← res_single₀,Category.assoc,appendObj_hom,Iso.hom_inv_id_assoc,res_appendIso_assoc,
    ← res_naturality,res_single₀_assoc]

variable {X} in
@[reassoc]
lemma appendObj_naturality {Y : T ⥤ C} (a : X ⟶ Y) :
    (slotObj (ps ++ qs)).map a ≫ (appendObj ps qs Y).hom =
      (appendObj ps qs X).hom ≫ (slot ps).map ((slotObj qs).map a) := by
  rw [← cancel_epi (single₀ _ X).hom,← single₀_naturality_assoc,
    appendObj_hom, Iso.hom_inv_id_assoc, appendIso_naturality_assoc,
    appendObj_hom, Category.assoc, Iso.hom_inv_id_assoc, Category.assoc,
    ← (slot ps).map_comp, ← (slot ps).map_comp, single₀_naturality]

variable {ps qs}

/-- Permutation on objects. -/
def permObj (h : ps ~ qs) :
    slotObj ps (C := C) ≅ slotObj qs :=
  (slotFormal ps).single₀Act.symm ≪≫ isoWhiskerLeft _ (perm h) ≪≫
    (slotFormal qs).single₀Act

@[reassoc]
lemma res_permObj (h : ps ~ qs) :
    resObj ps X ≫ (permObj h).hom.app X = resObj qs X := by
  change _ ≫ (single₀ ps X).inv ≫ (perm h).hom.app _ ≫ (single₀ qs X).hom = _
  rw [← res_single₀,Category.assoc,Iso.hom_inv_id_assoc,res_perm_assoc,res_single₀]

end

variable [Abelian C] [HasFiniteBiproducts C]

open _root_.CochainComplex CochainComplex

section
variable (R : ChDiagram T C) (t : T)

lemma mono_inc (n : ℤ) (h : (((slot [p]).obj R).obj t).ExactAt (n-1)) :
    Mono (QSlot.inc (R ⋙ homologyFunctor C (.up ℤ) n) p t) :=
  (les p R t).mono_f n ((exactAt_iff_isZero_homology ..).mp h)

lemma isGE_one (n : ℤ)
    (ht : (R.obj t).IsGE n)
    (hs : (R.obj (t - p.val)).IsGE n)
    (hm : Mono (QSlot.inc (R ⋙ homologyFunctor C (.up ℤ) n) p t)) :
    (((slot [p]).obj R).obj t).IsGE n := by
  rw [isGE_iff]
  intro i hi
  have hb := (isGE_iff _ _).mp ht i hi
  by_cases h : i + 1 = n
  · subst n
    rw [exactAt_iff_isZero_homology]
    refine ((les p R t).isZero₃_iff i).mpr ⟨?_, hm⟩
    exact ⟨fun _ _ _ => ((exactAt_iff_isZero_homology ..).mp hb).eq_of_src ..⟩
  exact (les p R t).exactAt₃ i hb ((isGE_iff _ _).mp hs _ (by omega))

end

section
variable (X : T ⥤ C)

lemma reg_of_exactAt
    (h : ∀ t, (((slotObj (p :: ps)).obj X).obj t).ExactAt (-1)) :
    QSlot.Reg (QSlot X ps) p := by
  refine QSlot.Reg.of_iso ?_ (quotientIso ps X)
  exact fun t => mono_inc p _ t 0
    ((exactAt_iff_of_quasiIsoAt ((appendObj [p] ps X).app t).hom (-1)).mp (h t))

lemma isGE_obj (h : QSlot.Regular X ps) (t) :
    (((slotObj ps).obj X).obj t).IsGE 0 := by
  induction ps generalizing t with
  | nil =>
      exact isGE_of_iso (show ((HomologicalComplex.single C (.up ℤ) 0).obj (X.obj t)) ≅ _
        from (asIso (resObj [] X)).app t) 0
  | cons p ps ih =>
      have := isGE_one p ((slotObj ps).obj X) t 0 (ih h.tail t) (ih h.tail _)
        (h.head.of_iso (quotientIso ps X).symm t)
      exact isGE_of_iso ((appendObj [p] ps X).app t).symm 0

lemma quasiIso_augment (h : QSlot.Regular X ps) (t) :
    QuasiIso ((augment ps X).app t) :=
  (quasiIso_augment_iff ..).mpr (isGE_obj ps X h t)

lemma regular_iff_exactAt :
    QSlot.Regular X ps ↔ ∀ qs, qs <+ ps →
      ∀ t, (((slotObj qs).obj X).obj t).ExactAt (-1) := by
  constructor
  · intro h qs hq t
    exact (isGE_iff _ _).mp (isGE_obj qs X (h.subperm hq.subperm) t) _ (by decide)
  · rintro h p qs ⟨rs,e,hr⟩
    exact reg_of_exactAt p qs X fun t =>
      (exactAt_iff_of_quasiIsoAt (((permObj e).app X).app t).hom (-1)).mp (h rs hr t)

lemma regular_iff :
    QSlot.Regular X ps ↔ ∀ qs, qs <+ ps →
      ∀ t, (((slotObj qs).obj X).obj t).IsGE 0 :=
  ⟨fun h qs hq => isGE_obj qs X (h.subperm hq.subperm),
    fun h => (regular_iff_exactAt ..).mpr fun qs hq t =>
      (isGE_iff _ _).mp (h qs hq t) _ (by decide)⟩

lemma regular_single_iff :
    QSlot.Regular X ps ↔ ∀ qs, qs <+ ps →
      ∀ t, (((slot qs).obj (X ⋙ HomologicalComplex.single C _ 0)).obj t).IsGE 0 := by
  rw [regular_iff]
  apply forall_congr'; intro qs
  apply forall_congr'; intro _
  apply forall_congr'; intro t
  exact ⟨fun _ => isGE_of_iso ((single₀ qs X).symm.app t) 0,
    fun _ => isGE_of_iso ((single₀ qs X).app t) 0⟩

lemma dqRel_obj (h : QSlot.Regular X ps) :
    DQRel ((slotObj ps).obj X)
      (QSlot X ps ⋙ HomologicalComplex.single C _ 0) :=
  .step _ (quasiIso_augment ps X h)

end

variable {I : Type*} [LinearOrder I] [Finite I]
  [HasFiniteBiproducts (Chart I ⥤ C)]
  (X : T ⥤ Chart I ⥤ C)

/-- Global augmentation into global complex on the ordinary quotient. -/
def globalAugment :
    (slot ps).obj ((globalComplex T I).obj X) ⟶
      (globalComplex T I).obj (QSlot X ps) :=
  (overObj ps X).inv ≫ (globalTotal T I).map (augment ps X) ≫
    (Global.single₀ (QSlot X ps)).hom

@[reassoc]
lemma overObj_globalAugment :
    (overObj ps X).hom ≫ globalAugment ps X =
      (globalTotal T I).map (augment ps X) ≫
        (Global.single₀ (QSlot X ps)).hom := by
  rw [globalAugment,Iso.hom_inv_id_assoc]

@[reassoc]
lemma res_globalAugment :
    res ps _ ≫ globalAugment ps X = (globalComplex T I).map (QSlot.π X ps) := by
  rw [← cancel_epi (Global.single₀ X).hom,← resObj_overObj_assoc,overObj_globalAugment,
    ← Functor.map_comp_assoc,resObj_augment,Global.single₀_naturality]

variable {X} in
@[reassoc]
lemma globalAugment_naturality {Y : T ⥤ Chart I ⥤ C} (a : X ⟶ Y) :
    (slot ps).map ((globalComplex T I).map a) ≫ globalAugment ps Y =
      globalAugment ps X ≫ (globalComplex T I).map (QSlot.map ps a) := by
  rw [← cancel_epi (overObj ps X).hom,← overObj_naturality_assoc,overObj_globalAugment,
    ← Functor.map_comp_assoc, augment_naturality,Functor.map_comp,Category.assoc,
    Global.single₀_naturality,overObj_globalAugment_assoc]

lemma quasiIso_globalAugment (t)
    (h : (((slotObj ps).obj X).obj t).IsGE 0) :
    QuasiIso ((globalAugment ps X).app t) := by
  have := Global.quasiIso (augment ps X) t ((quasiIso_augment_iff ..).mpr h)
  rw [globalAugment,NatTrans.comp_app,NatTrans.comp_app]
  infer_instance

lemma globalQuotient (h : QSlot.Regular X ps) :
    DQRel ((slot ps).obj ((globalComplex T I).obj X))
      ((globalComplex T I).obj (QSlot X ps)) :=
  .step _ (fun t => quasiIso_globalAugment ps X t (isGE_obj ps X h t))

lemma killed_slot (R : ChDiagram T C) (h : QSlot.Killed R p) :
    QSlot.Killed ((slot ps).obj R) p := by
  intro t
  ext n
  change (((slotFormal ps).act.obj R).map (up p t)).f n = 0
  apply Formal.π_ext; intro q i _
  rw [(slotFormal ps).map_π,h.eq_zero,zero_f,comp_zero,zero_comp]
  rw [add_right_comm,sub_add_cancel]

omit [HasFiniteBiproducts (Chart I ⥤ C)] in
lemma killed_global (h : QSlot.Killed X p) :
    QSlot.Killed ((globalComplex T I).obj X) p :=
  fun t => (congrArg (cech I).cochainFunctor.map (h t)).trans ((cech I).cochainFunctor.map_zero ..)

/-- If an increase kills a regular quotient, it kills (termwise,
in an equivalent model) the global slot of any longer list. -/
lemma killed_model (h : QSlot.Regular X ps) (hp : QSlot.Killed (QSlot X ps) p)
    (hs : ps <+~ qs) :
    ∃ R, DQRel ((slot qs).obj ((globalComplex T I).obj X)) R ∧ QSlot.Killed R p := by
  obtain ⟨_,e,s⟩ := List.subperm_iff.mp hs
  obtain ⟨ls,s⟩ := s.exists_perm_append
  refine ⟨_, ?_, killed_slot p ls _ (killed_global p _ hp)⟩
  exact (DQRel.iso ((perm (e.symm.trans (s.trans List.perm_append_comm))).app _ ≪≫
    appendIso _ _ _)).trans (dqRel ls (globalQuotient ps X h))

end Slot
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
