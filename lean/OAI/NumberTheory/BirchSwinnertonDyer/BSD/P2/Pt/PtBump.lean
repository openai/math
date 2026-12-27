module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.PtLemmas
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Push
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.QSlot.QDetect

/-! # Cancelling shifts on points -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pt
open SharedCat _root_.CategoryTheory CategoryTheory
open scoped SharedCat.Cut
variable {I : Type*} [Finite I]
variable {T : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable {C : Type*} [Category* C] [Abelian C] [HasVectors C]
variable {X Y : Sh I T C} {v w : Pt X}
variable {d : T} {p q : Cut T}

/-- Shift a point. -/
abbrev bump (v : Pt X) (p : Cut T) : Pt X :=
  v.raise (le_add_of_nonneg_right p.2)

lemma le_bump (v : Pt X) (p) : v ≤ v.bump p := v.le_raise _

lemma bump_pt (f : Sat X Y d) (v p) : (f.pt v).bump p = f.pt (v.bump p) :=
  eq_of_common (le_bump _ _) (f.pt_mono (le_bump _ _)) (add_right_comm v.deg d p.val)

lemma bump_add (v : Pt X) (p q) : v.bump (p+q) = (v.bump p).bump q :=
  eq_of_common (le_bump _ _) ((le_bump ..).trans (le_bump ..)) (add_assoc v.deg p.val q.val).symm

lemma reg_bump (r : QSlot.Reg X p) (h : v.bump p = w.bump p) : v = w := by
  have e : v.deg = w.deg := add_right_cancel (congrArg deg h)
  exact eq_of_le (le_of_reg r e.le (le_bump v p) (by rw [h]; exact le_bump ..)
    (by rw [h]; exact le_rfl)) e

private lemma mono_trailer {A B D : Chart I ⥤ C} (a : A ⟶ B) (b : A ⟶ D)
    (i : D ⟶ B) [Mono i] (e : b ≫ i = a)
    {v w : Vec ((sections I C).obj A)}
    (h : v.ap ((sections I C).map a) = w.ap ((sections I C).map a)) :
    v.ap ((sections I C).map b) = w.ap ((sections I C).map b) := by
  rw [← e, CategoryTheory.Functor.map_comp, Vec.ap_comp, Vec.ap_comp] at h
  exact Vec.ap_injective _ h

lemma bump_of_trailing {f : X ⟶ X} (h : v.ap f = w.ap f)
    (e : ∀ t, ∃ i : X.obj (t+p.val) ≅ X.obj t,
      f.app t = X.map (homOfLE (le_add_of_nonneg_right p.2)) ≫ i.hom) :
    v.bump p = w.bump p := by
  have eq : v.deg = w.deg := without_expected_type congrArg deg h
  rcases v with ⟨t,v⟩
  rcases w with ⟨u,w⟩
  cases eq
  obtain ⟨i,he⟩ := e t
  exact mk_eq_mk.mpr (mono_trailer _ _ _ he.symm (mk_eq_mk.mp h))

lemma res_of_bump {s : Cut T} (e : p+q=s)
    (r : QSlot.Reg X q)
    (k : QSlot.Restr X [s] [p])
    {v w : Pt (QSlot X [s])} (h : v.bump q = w.bump q) :
    v.ap (QSlot.res _ _ _ k) = w.ap (QSlot.res _ _ _ k) := by
  subst s
  rw [QSlot.res_head k le_self_add]
  have eq : v.deg = w.deg := add_right_cancel (congrArg deg h)
  rcases v with ⟨t,v⟩
  rcases w with ⟨u,w⟩
  cases eq
  have := r.mono_tailTo (p:=p) (x:=t) le_rfl le_rfl le_rfl le_rfl
  exact mk_eq_mk.mpr (mono_trailer _ _ _ (QSlot.shrink_tailTo X le_self_add le_rfl t _ le_rfl)
    (mk_eq_mk.mp h))

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P2.Pt
