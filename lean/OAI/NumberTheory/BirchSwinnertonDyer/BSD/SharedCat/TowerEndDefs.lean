module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlotBasic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.Algebra.Ring.Pi
public import Mathlib.Algebra.Ring.Subring.Defs

/-! # Compatible endomorphisms along towers of slots

`TowerEnd F ps` acts on slots where each direction in `ps` is nilpotent.
In particular on each level of the tower along `ps`, and determined there.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open CategoryTheory CategoryTheory.Limits
namespace BSD.SharedCat

open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G : T ⥤ C} {ps qs rs ss : List (Cut T)} {p q : Cut T} {n m : ℕ}

namespace QSlot


/-- A cut whose increase is nilpotent. -/
def Nil [HasZeroMorphisms C] (F : T ⥤ C) (p : Cut T) : Prop :=
  ∃ n : ℕ, Killed F (n • p)

/-- Cuts at one level of a tower. -/
def level (ps : List (Cut T)) (n : ℕ) : List (Cut T) :=
  ps.map (n • ·)

lemma level_singleton (p : Cut T) (n : ℕ) : level [p] n = [n • p] := rfl

variable [HasZeroMorphisms C]

lemma Killed.nil (h : Killed F p) : Nil F p :=
  ⟨1, by simpa⟩

lemma Nil.of_epi (h : Nil F p) (f : F ⟶ G) [∀ x, Epi (f.app x)] : Nil G p :=
  h.imp fun _ h => h.of_epi f

lemma Nil.mono (h : Nil F p) (hp : p ≤ q) : Nil F q :=
  h.imp fun _ h => h.mono (nsmul_le_nsmul_right hp _)

variable [HasCokernels C]

/-- Slot `qs` is live for tower `ps`. -/
def Live (F : T ⥤ C) (ps qs : List (Cut T)) : Prop :=
  ∀ p ∈ ps, Nil (QSlot F qs) p

/-- Slot `qs` restricts from slot `ps` (hypothesis in `res`). -/
abbrev Restr (F : T ⥤ C) (ps qs : List (Cut T)) : Prop :=
  ∀ p ∈ ps, Killed (QSlot F qs) p

lemma Restr.refl (F : T ⥤ C) (ps : List (Cut T)) : Restr F ps ps :=
  killed_of_subset F (fun _ hp => hp)


lemma Restr.trans (h : Restr F ps qs) (h' : Restr F qs rs) : Restr F ps rs :=
  fun _ hp => (h _ hp).res h'

lemma Restr.live (h : Restr F ps qs) : Live F ps qs :=
  fun _ hp => (h _ hp).nil

lemma Live.of_subset (F : T ⥤ C) (h : ps ⊆ qs) : Live F ps qs :=
  Restr.live (killed_of_subset F h)

lemma Live.refl (F : T ⥤ C) (ps : List (Cut T)) : Live F ps ps :=
  Restr.live (.refl F ps)

lemma Live.res (h : Live F ps qs) (h' : Restr F qs rs) : Live F ps rs :=
  fun _ hp => (h _ hp).of_epi (QSlot.res F _ _ h')

lemma Live.subset (h : Live F ps qs) (h' : rs ⊆ ps) : Live F rs qs :=
  fun _ hp => h _ (h' hp)

lemma Live.single (h : Nil (QSlot F qs) p) : Live F [p] qs := by
  simpa [Live]

lemma Restr.level (F : T ⥤ C) (ps : List (Cut T)) (h : n ≤ m) :
    Restr F (level ps m) (level ps n) := by
  simp only [Restr, QSlot.level, List.mem_map]
  rintro _ ⟨p, hp, rfl⟩
  exact (killed F <| List.mem_map.mpr ⟨p, hp, rfl⟩).mono
    (nsmul_le_nsmul_left (show 0 ≤ p from p.2) h)

lemma Live.level (F : T ⥤ C) (ps : List (Cut T)) (n : ℕ) :
    Live F ps (level ps n) :=
  fun p hp => ⟨n, killed F <| List.mem_map.mpr ⟨p, hp, rfl⟩⟩

lemma Live.exists_level (h : Live F ps qs) : ∃ n : ℕ, Restr F (QSlot.level ps n) qs := by
  induction ps with
  | nil => exact ⟨0, by simp [QSlot.level, Restr]⟩
  | cons p ps ih =>
    obtain ⟨n, hn⟩ := ih (h.subset (by simp))
    obtain ⟨m, hm⟩ := h p (by simp)
    refine ⟨max m n, ?_⟩
    intro r hr
    change r ∈ _ :: _ at hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hm.mono (nsmul_le_nsmul_left p.2 <| le_max_left _ _)
    · exact (Restr.level F ps (le_max_right m _)).trans hn _ hr

end QSlot

open QSlot
variable [Preadditive C] [HasCokernels C]

namespace TowerEnd

def subring (F : T ⥤ C) (ps : List (Cut T)) :
    Subring ((q : {qs // Live F ps qs}) → End (QSlot F q)) where
  carrier := { a | ∀ qs rs hq hr h,
    a ⟨qs, hq⟩ ≫ res F _ _ h = res F qs rs h ≫ a ⟨rs, hr⟩ }
  zero_mem' _ _ _ _ _ := by erw [Pi.zero_apply, Pi.zero_apply, zero_comp, comp_zero]
  one_mem' _ _ _ _ _ := by simp


  add_mem' {a b} ha hb qs rs hq hr h := by
    erw [Pi.add_apply, Pi.add_apply, Preadditive.add_comp, Preadditive.comp_add,
        ha qs rs hq hr h, hb qs rs hq hr h]
  neg_mem' {a} ha qs rs hq hr h := by
    erw [Pi.neg_apply, Pi.neg_apply, Preadditive.neg_comp, Preadditive.comp_neg,
        ha qs rs hq hr h]
  mul_mem' {a b} ha hb qs rs hq hr h := by
    simp only [Pi.mul_apply, End.mul_def, Category.assoc]
    rw [ha qs rs hq hr h, ← Category.assoc, hb qs rs hq hr h, Category.assoc]
end TowerEnd

/-- Compatible system of endomorphisms of slots along the tower `ps`. -/
def TowerEnd (F : T ⥤ C) (ps : List (Cut T)) : Type _ :=
  ↥(TowerEnd.subring F ps)
  deriving Ring

namespace TowerEnd

/-- Constructor from a system. -/
def mk (a : (qs : List (Cut T)) → Live F ps qs → End (QSlot F qs))
    (h : ∀ qs rs hq hr h, a qs hq ≫ res F _ _ h = res F qs rs h ≫ a rs hr) :
    TowerEnd F ps :=
  ⟨fun q => a q q.2, h⟩

/-- Action on a live slot. -/
def slot (qs : List (Cut T)) (h : Live F ps qs) :
    TowerEnd F ps →+* End (QSlot F qs) :=
  (Pi.evalRingHom (fun q : {qs // Live F ps qs} => End (QSlot F q)) ⟨qs, h⟩).comp (subring F ps).subtype


@[simp] lemma slot_mk (a : (qs : List (Cut T)) → Live F ps qs → End (QSlot F qs))
    (h) (qs : List (Cut T)) (hq : Live F ps qs) :
    slot qs hq (mk a h) = a qs hq := rfl

@[reassoc] lemma res_slot (a : TowerEnd F ps) (qs rs : List (Cut T)) (hq) (h : Restr F qs rs) :
    res F qs rs h ≫ slot rs (hq.res h) a = slot qs hq a ≫ res F qs rs h :=
  (a.2 ..).symm

/-- Action at a grade. -/
def app (qs : List (Cut T)) (h : Live F ps qs) (x : T) :
    TowerEnd F ps →+* End ((QSlot F qs).obj x) where
  toFun a := (slot qs h a).app x
  map_zero' := by rw [_root_.map_zero]; rfl
  map_one' := by rw [map_one]; rfl
  map_add' _ _ := by rw [map_add]; rfl
  map_mul' _ _ := by rw [map_mul]; rfl

lemma slot_app (a : TowerEnd F ps) (qs : List (Cut T)) (h) (x : T) :
    (slot qs h a).app x = app qs h x a := rfl

@[reassoc] lemma res_app (a : TowerEnd F ps) (qs rs : List (Cut T)) (hq) (h : Restr F qs rs)
    (x : T) :
    (res F qs rs h).app x ≫ app rs (hq.res h) x a = app qs hq x a ≫ (res F qs rs h).app x :=
  NatTrans.congr_app (res_slot a qs rs hq h) x


@[reassoc] lemma naturality (a : TowerEnd F ps) (qs : List (Cut T)) (h : Live F ps qs)
    {x y : T} (f : x ⟶ y) :
    (QSlot F qs).map f ≫ app qs h y a = app qs h x a ≫ (QSlot F qs).map f :=
  (slot qs h a).naturality f

variable {a b : TowerEnd F ps}

lemma slot_eq_of_res (hq : Live F ps qs) (h : Restr F qs rs)
    (e : slot qs hq a = slot qs hq b) :
    slot rs (hq.res h) a = slot rs (hq.res h) b := by
  apply (cancel_epi (res F _ _ h)).mp
  rw [res_slot _ _ _ hq, res_slot _ _ _ hq, e]

lemma slot_ext (e : ∀ qs h, slot qs h a = slot qs h b) : a = b :=
  Subtype.ext (funext fun q => e q q.2)

/-- Action at a level. -/
abbrev atLevel (n : ℕ) : TowerEnd F ps →+* End (QSlot F (level ps n)) :=
  slot _ (.level F ps n)

@[ext] lemma ext (e : ∀ n : ℕ, atLevel n a = atLevel n b) : a = b := by
  refine slot_ext fun qs h => ?_
  obtain ⟨n, hn⟩ := h.exists_level
  exact slot_eq_of_res _ hn (e n)

/-- Change list of cuts. -/
def restrict (h : ∀ rs, Live F qs rs → Live F ps rs) :
    TowerEnd F ps →+* TowerEnd F qs where
  toFun a := mk (fun rs hr => slot rs (h rs hr) a) fun _ _ hr _ h' =>
    (res_slot a _ _ (h _ hr) h').symm
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl


@[simp] lemma slot_restrict (h : ∀ rs, Live F qs rs → Live F ps rs)
    (a : TowerEnd F ps) (rs : List (Cut T)) (hr) :
    slot rs hr (restrict h a) = slot rs (h rs hr) a := rfl

/-- Extend list of cuts, restricting action to fewer slots. -/
abbrev widen (h : ps ⊆ qs) : TowerEnd F ps →+* TowerEnd F qs :=
  restrict fun _ hr => hr.subset h

/-- Tower actions commute on all common slots. -/
def Comm (a : TowerEnd F ps) (b : TowerEnd F qs) : Prop :=
  ∀ rs hp hq, Commute (slot rs hp a) (slot rs hq b)

lemma comm_iff (a b : TowerEnd F ps) : Comm a b ↔ Commute a b := by
  constructor
  · intro h
    refine slot_ext fun qs hp => ?_
    rw [map_mul, map_mul]
    exact h qs hp hp
  · intro h qs hp _
    have := congrArg (slot qs hp) h.eq
    rwa [map_mul, map_mul] at this

lemma comm_iff_append (a : TowerEnd F ps) (b : TowerEnd F qs) :
    Comm a b ↔ Commute (widen (List.subset_append_left ps qs) a)
      (widen (List.subset_append_right ps qs) b) := by
  rw [← comm_iff]
  constructor
  · intro h rs _ _
    exact h rs _ _
  · intro h rs hp hq
    have hr : Live F (ps ++ qs) rs := fun p h => (List.mem_append.mp h).elim (hp p) (hq p)
    exact h rs hr hr


end TowerEnd
end BSD.SharedCat

end OAI.NumberTheory.BirchSwinnertonDyer
