module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.SlotDefs
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotExact
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.SlotBounds

/-!
# Basic KSlot API for frames
-/
public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter

namespace BSD.P2
open SharedCat
attribute [local instance] Abelian.hasFiniteBiproducts
open scoped List

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]
variable {ps qs : List (Cut T)} {d : T} {b : ℤ} {R S : ChDiagram T C}

namespace KSlot

noncomputable def nil (R : ChDiagram T C) : KSlot R [] ≅ R := by
  exact Slot.nil.app R

noncomputable def perm (R : ChDiagram T C) (h : ps ~ qs) :
    KSlot R ps ≅ KSlot R qs := by
  exact (Slot.perm h).app R

noncomputable def append (R : ChDiagram T C) (ps qs : List (Cut T)) :
    KSlot R (ps ++ qs) ≅ KSlot (KSlot R qs) ps := by
  exact Slot.appendIso ps qs R

theorem dqrel (h : DQRel R S) (ps : List (Cut T)) :
    DQRel (KSlot R ps) (KSlot S ps) := by
  exact Slot.dqRel ps h

theorem lowerCorners
    (h : Corners ps d (fun x => (R.obj x).IsGE b)) :
    ((KSlot R ps).obj d).IsGE (b - ps.length) := by
  exact Slot.isGE ps R d b (fun qs hs => h qs hs.subperm)

theorem upperCorners
    (h : Corners ps d (fun x => (R.obj x).IsLE b)) :
    ((KSlot R ps).obj d).IsLE b := by
  exact Slot.isLE ps R d b (fun qs hs => h qs hs.subperm)

theorem acyclicCorners
    (h : Corners ps d (fun x => (R.obj x).Acyclic)) :
    ((KSlot R ps).obj d).Acyclic := by
  exact Slot.acyclic ps R d (fun qs hs => h qs hs.subperm)

theorem acyclic_cons_iff (p : Cut T) :
    ((KSlot R (p :: ps)).obj d).Acyclic ↔
      QuasiIso ((KSlot R ps).map
        (homOfLE (show d - p.val ≤ d from sub_le_self d p.property))) := by
  exact Slot.acyclic_cons_iff p ps R d

theorem cons_quasiIso {p : Cut T} (h : SlotAcyclic R (p :: ps))
    {x y : T} (hxy : x + p.val = y) (f : x ⟶ y) :
    QuasiIso ((KSlot R ps).map f) := by
  have hx : x = y - p.val := by rw [← hxy]; simp
  subst x
  exact (acyclic_cons_iff p).mp (h y)

end KSlot

theorem SlotAcyclic.subperm (h : SlotAcyclic R ps) (hq : ps <+~ qs) :
    SlotAcyclic R qs := by
  obtain ⟨_,p,s⟩ := List.subperm_iff.mp hq
  obtain ⟨ls,s⟩ := s.exists_perm_append
  intro t i
  let e := ((KSlot.perm R (p.symm.trans (s.trans List.perm_append_comm))) ≪≫
    KSlot.append _ _ _).app t
  exact (exactAt_iff_of_quasiIsoAt e.hom i).mpr
    (KSlot.acyclicCorners (fun _ _ => h _) i)

lemma SlotNonneg.perm (h : SlotNonneg R ps) (e : ps ~ qs) : SlotNonneg R qs := by
  intro t
  have := h t
  exact CochainComplex.isGE_of_iso ((KSlot.perm R e).app t) 0

lemma Clean.of_sublist (h : ∀ qs, qs <+ ps → SlotNonneg R qs) : Clean R ps := by
  rintro _ ⟨_,p,s⟩
  exact (h _ s).perm p

lemma slotNonneg_nil :
    SlotNonneg R [] ↔ ∀ d, (R.obj d).IsGE 0 := by
  constructor <;> intro h d <;> have := h d
  · exact CochainComplex.isGE_of_iso ((KSlot.nil R).app d) 0
  · exact CochainComplex.isGE_of_iso ((KSlot.nil R).symm.app d) 0

lemma Clean.nil (h : ∀ d, (R.obj d).IsGE 0) : Clean R [] :=
  of_sublist (by simpa using slotNonneg_nil.mpr h)

lemma Clean.single {p} (h : ∀ d, (R.obj d).IsGE 0) (hp : SlotNonneg R [p]) :
    Clean R [p] :=
  of_sublist (by simp [List.sublist_cons_iff,slotNonneg_nil,h,hp])

lemma Clean.pair {p q} (h : ∀ d, (R.obj d).IsGE 0) (hp : SlotNonneg R [p])
    (hq : SlotNonneg R [q]) (hpq : SlotNonneg R [p,q]) : Clean R [p,q] :=
  of_sublist (by
    simp [List.sublist_cons_iff]
    rintro _ ((rfl|rfl)|⟨_,rfl,rfl|rfl⟩)
    · exact slotNonneg_nil.mpr h
    · exact hq
    · exact hp
    · exact hpq)

end BSD.P2

end OAI.NumberTheory.BirchSwinnertonDyer
