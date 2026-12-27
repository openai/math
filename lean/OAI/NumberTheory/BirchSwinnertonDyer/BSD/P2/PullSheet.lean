module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.PtLift
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.Compare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2

open _root_.CategoryTheory CategoryTheory Limits SharedCat

variable {I : Type*} [Finite I] [LinearOrder I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {U : Type*} [AddCommGroup U] [Preorder U] [IsOrderedAddMonoid U]
variable {C D : Type*} [Category* C] [Category* D]
variable {X X' : Sh I T C} {Y Y' : Sh I U C} {τ σ : TMap T U}

/-- Comparison everywhere by pullback (stronger than a transaction). -/
structure PullSheet (τ : TMap T U) (X : Sh I T C) (Y : Sh I U C) where
  iso : X ≅ τ.functor ⋙ Y

namespace PullSheet

variable (s : PullSheet τ X Y)

def pre (i : X' ≅ X) : PullSheet τ X' Y :=
  ⟨i ≪≫ s.iso⟩

def post (i : Y ≅ Y') : PullSheet τ X Y' :=
  ⟨s.iso ≪≫ Functor.isoWhiskerLeft τ.functor i⟩

def push (F : C ⥤ D) :
    PullSheet τ ((Sh.push F).obj X) ((Sh.push F).obj Y) :=
  ⟨(Sh.push F).mapIso s.iso⟩

variable [Abelian C]

/-- Isomorphism on sections. -/
def app (d : T) : (Γ X).obj d ≅ (Γ Y).obj (τ d) :=
  (Γiso s.iso).app d

include s in
theorem conc_iff (d : T) : Concentrated X d ↔ Concentrated Y (τ d) := by
  change _ ↔ Concentrated (τ.functor ⋙ Y) d
  exact ⟨fun h => h.of_iso s.iso, fun h => Concentrated.of_iso h s.iso.symm⟩


omit [LinearOrder I] in
@[reassoc]
theorem naturality {d e : T} (h : d ≤ e) :
    (Γ X).map (homOfLE h) ≫ (s.app e).hom =
      (s.app d).hom ≫ (Γ Y).map (homOfLE (τ.monotone h)) :=
  (Γiso s.iso).hom.naturality (homOfLE h)

def txn : Txn (𝟭 C) τ X Y where
  app := s.app
  naturality := s.naturality
  conc := (s.conc_iff _).mp

section
variable [HasVectors C]

def pt (x : Pt X) : Pt Y :=
  ⟨τ x.deg,x.val.ap (s.app x.deg).hom⟩

omit [LinearOrder I] in
@[simp] theorem deg_pt (x : Pt X) : (s.pt x).deg = τ x.deg := rfl

omit [LinearOrder I] in
@[simp] theorem val_pt (x : Pt X) :
    (s.pt x).val = x.val.ap (s.app x.deg).hom := rfl

local instance : Vec.Push (𝟭 C) := Vec.pushId C

@[simp] theorem txn_pt (x : Pt X) : s.txn.pt x = s.pt x := by
  dsimp [Txn.pt, Txn.vec]
  rw [Vec.push_id]
  rfl

theorem pt_mono : Monotone s.pt := by
  rw [show s.pt = s.txn.pt from (funext s.txn_pt).symm]
  exact s.txn.pt_mono


omit [LinearOrder I]

theorem le_of_pt_le {x y : Pt X} (h : s.pt x ≤ s.pt y) (hd : x.deg ≤ y.deg) :
    x ≤ y := by
  refine ⟨hd,?_⟩
  have k := Pt.val_ap_of_le h
  simp only [val_pt, deg_pt] at k
  rw [← Vec.ap_comp, ← s.naturality hd, Vec.ap_comp] at k
  simpa using congrArg (Vec.ap (s.app _).inv) k

theorem surj (d : T) (y : Pt Y) (h : y.deg = τ d) :
    ∃ x, s.pt x = y ∧ x.deg = d := by
  obtain ⟨e,w⟩ := y
  change e = _ at h; subst e
  exact ⟨⟨d,w.ap (s.app d).inv⟩, Pt.mk_eq_mk.mpr (by simp),rfl⟩

theorem pt_pre (i : X' ≅ X) (x : Pt X') :
    (s.pre i).pt x = s.pt (x.ap i.hom) := by
  simp [pt, app, pre, Pt.ap]

theorem pt_post (i : Y ≅ Y') (x : Pt X) :
    (s.post i).pt x = (s.pt x).ap i.hom := by
  simp [pt, app, post, Pt.ap]
  rfl

end


/-- Compatibility of pull sheets with ordinary morphisms. -/
def NatRel (s' : PullSheet τ X' Y') (f : X ⟶ X') (g : Y ⟶ Y') : Prop :=
  f ≫ s'.iso.hom = s.iso.hom ≫ Functor.whiskerLeft τ.functor g

variable {s} {s' : PullSheet τ X' Y'} {f : X ⟶ X'} {g : Y ⟶ Y'}

theorem NatRel.txn (h : s.NatRel s' f g) : s.txn.NatRel s'.txn f g := by
  intro d
  have e := congrArg (fun k => (Γmap k).app d) h
  rw [Γmap_comp, Γmap_comp] at e
  exact e

theorem NatRel.pt [HasVectors C] (h : s.NatRel s' f g) (x : Pt X) :
    (s.pt x).ap g = s'.pt (x.ap f) := by
  let := Vec.pushId C
  rw [← txn_pt, ← txn_pt]
  exact h.txn.pt x

open QSlot
variable (s)

/-- Pullback for quotient slots. -/
def qslot (ps : List (Cut T)) :
    PullSheet τ (QSlot X ps) (QSlot Y (ps.map τ.cut)) :=
  ⟨QSlot.mapIso ps s.iso ≪≫ QSlot.reindex Y ps τ⟩

omit [Finite I] [LinearOrder I] in
theorem rel_π (ps : List (Cut T)) : s.NatRel (s.qslot ps) (π X ps) (π Y _) := by
  unfold NatRel qslot
  simp


def qslotTo {ps : List (Cut T)} {qs : List (Cut U)} (e : (ps.map τ.cut).Perm qs) :
    PullSheet τ (QSlot X ps) (QSlot Y qs) :=
  (s.qslot ps).post (QSlot.perm Y e)

omit [Finite I] [LinearOrder I] in
theorem rel_qslotTo {ps : List (Cut T)} {qs : List (Cut U)} (e : (ps.map τ.cut).Perm qs) :
    s.NatRel (s.qslotTo e) (π X ps) (π Y qs) := by
  unfold NatRel qslotTo post
  simp only [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  rw [← Category.assoc, s.rel_π, Category.assoc,
    ← Functor.whiskerLeft_comp]
  rw [QSlot.perm, QSlot.resIso, π_res]

theorem flow [HasVectors C] {A B : Type}
    [AddCommGroup A] [PartialOrder A] [AddCommGroup B] [PartialOrder B]
    {r : RayData I A T} {t : RayData I B U}
    (rays : τ.Rays r t) : Pt.Flow r t s.pt :=
  ⟨s.pt_mono,τ,rays,fun _ => rfl⟩

/-! ### Conjugation along slices -/

variable [HasVectors C]

omit [LinearOrder I] in
theorem realizes_sat {R : Pt Y → Pt Y' → Prop}
    (t : PullSheet σ X' Y') {d : T} (h : Sat X X' d)
    (sq : ∀ x, R (s.pt x) (t.pt (h.pt x))) (a : T) :
    Sat.Realizes R (τ a) (σ (a + d)) := by
  refine ⟨(s.app a).inv ≫ h.Γ.app _ _ le_rfl ≫ (t.app _).hom, fun v => ?_⟩
  have k := sq ⟨a, v.ap (s.app a).inv⟩
  simpa [pt, Sat.pt, Vec.ap_comp] using k

variable {J : Type*} [Finite J] [LinearOrder J]
variable {A : Type*} [AddCommGroup A] [Preorder A] [IsOrderedAddMonoid A]
variable {B : Type*} [AddCommGroup B] [Preorder B] [IsOrderedAddMonoid B]
variable [Abelian D] [HasVectors D] {X₂ : Sh J A D} {Y₂ : Sh J B D}
variable {τ₂ : TMap A B}

theorem realizes_txn {R : Pt Y → Pt Y₂ → Prop}
    {F : C ⥤ D} [Vec.Push F] {φ : TMap T A}
    (t : PullSheet τ₂ X₂ Y₂) (S : Txn F φ X X₂)
    (sq : ∀ x, R (s.pt x) (t.pt (S.pt x))) (d : T) :
    Txn.Realizes F R (τ d) (τ₂ (φ d)) := by
  refine ⟨fun c => (t.conc_iff _).mp (S.conc ((s.conc_iff _).mpr c)),
    F.mapIso (s.app d).symm ≪≫ S.app d ≪≫ t.app _, fun v => ?_⟩
  have k := sq ⟨d, v.ap (s.app d).inv⟩
  simpa [pt, Txn.pt, Txn.vec, Vec.ap_comp, Vec.push_ap] using k


variable {K : Type*} [Finite K] [LinearOrder K]
variable {A' : Type*} [AddCommGroup A'] [Preorder A'] [IsOrderedAddMonoid A']
variable {B' : Type*} [AddCommGroup B'] [Preorder B'] [IsOrderedAddMonoid B']
variable {E : Type*} [Category* E] [Abelian E] [HasVectors E]
variable {X₃ : Sh K A' E} {Y₃ : Sh K B' E} {τ₃ : TMap A' B'}

theorem realizes_stack {R : Pt Y → Pt Y₂ → Pt Y₃ → Prop}
    {μ : BiAdd C D E} [Vec.Prod μ] {φ : TMap₂ T A A'}
    (t : PullSheet τ₂ X₂ Y₂) (u : PullSheet τ₃ X₃ Y₃) (S : Stack μ φ X X₂ X₃)
    (sq : ∀ x y, R (s.pt x) (t.pt y) (u.pt (S.pt x y))) (d : T) (e : A) :
    Stack.Realizes μ R (τ d) (τ₂ e) (τ₃ (φ d e)) := by
  let j : μ.obj _ _ ≅ _ := ⟨μ.map (s.app d).inv (t.app e).inv,
    μ.map (s.app d).hom (t.app e).hom, by simp [BiAdd.comp_map], by simp [BiAdd.comp_map]⟩
  refine ⟨fun c c' => (u.conc_iff _).mp
      (S.conc ((s.conc_iff _).mpr c) ((t.conc_iff _).mpr c')),
    j ≪≫ S.app d e ≪≫ u.app _, fun v w => ?_⟩
  have k := sq ⟨d, v.ap (s.app d).inv⟩ ⟨e, w.ap (t.app e).inv⟩
  simpa [j, pt, Stack.pt, Stack.vec, Vec.ap_comp, Vec.prod_ap] using k

end PullSheet
end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2
