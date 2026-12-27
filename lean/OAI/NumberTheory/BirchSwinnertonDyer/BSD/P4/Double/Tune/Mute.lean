module
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.DoubleSharp
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.QuotConc

/-!
# Quiet = zero modulo a cut

We use this language with a leg cut q, regular, and another
leg cut r which acts invertibly modulo q.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
open _root_.CategoryTheory CategoryTheory Limits P2 SharedCat

open QSlot
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T] [Category* C]
variable {F G : T ⥤ C} {x y d : T} {Z Z' : C}

def Quiet (F : T ⥤ C) (q : Cut T) (f : Z ⟶ F.obj x) : Prop :=
  ∃ g, g ≫ inc F q x = f

variable {q r : Cut T}

namespace Quiet
variable {f g : Z ⟶ F.obj x}


lemma pre (hf : Quiet F q f) (g : Z' ⟶ Z) : Quiet F q (g ≫ f) :=
  let ⟨a,ha⟩ := hf
  ⟨g ≫ a, by rw [Category.assoc,ha]⟩

lemma post (hf : Quiet F q f) (s : Sat F G d) (h : x + d ≤ y) :
    Quiet G q (f ≫ s.app x y h) := by
  obtain ⟨a,rfl⟩ := hf
  have l : x - q + d ≤ y - q := by rw [sub_add_eq_add_sub]; gcongr
  exact ⟨a ≫ s.app _ _ l, by rw [Category.assoc,Category.assoc,s.post,s.pre]⟩

lemma sub [Preadditive C] (hf : Quiet F q f) (hg : Quiet F q g) : Quiet F q (f - g) :=
  let ⟨a,ha⟩ := hf
  let ⟨b,hb⟩ := hg
  ⟨a-b, by rw [Preadditive.sub_comp,ha,hb]⟩

lemma of_inc (h : x + q ≤ y) (l : x ≤ y) : Quiet F q (F.map (homOfLE l)) :=
  ⟨F.map (homOfLE (le_sub_iff_add_le.mpr h)),(F.map_comp ..).symm⟩

lemma factor (hf : Quiet F q f) (h : x ≤ y + q) (l : y ≤ x) :
    ∃ g, g ≫ F.map (homOfLE l) = f :=
  let ⟨a,e⟩ := hf
  ⟨a ≫ F.map (homOfLE (sub_le_iff_le_add.mpr h)), by
    rw [Category.assoc, ← Functor.map_comp]; exact e⟩


lemma via_shift {f : Z ⟶ G.obj x} {s : Sat F G 0} {t : Sat G F q}
    (h : s.InvertedBy t) (reg : Reg G q) :
    (∃ g, g ≫ s.app x x (add_zero x).le = f) ↔ Quiet F q (f ≫ t.app x (x+q) le_rfl) := by
  constructor
  · rintro ⟨g,rfl⟩
    rw [Category.assoc,h.left_app]
    exact (of_inc le_rfl _).pre _
  · intro hf
    obtain ⟨g,e⟩ := hf.factor le_rfl (le_add_of_nonneg_right q.2)
    have reg : Reg G h.symm.cost :=
      Eq.mpr (congrArg (Reg G) (Subtype.ext (add_zero _))) reg
    have := h.symm.mono_app reg (x := x) le_rfl le_rfl
    exact ⟨g, by rw [← cancel_mono (t.app x _ le_rfl), Category.assoc,h.left_app,e]⟩

end Quiet


variable {I : Type*} [Finite I] [LinearOrder I] [Abelian C]
variable {X Y : Sh I T C}

abbrev modCut (X : Sh I T C) (q : Cut T) (x : T) :=
  (Γmap (π X [q])).app x


lemma quiet_iff {f : Z ⟶ (Γ X).obj x} (reg : Reg X q) :
    Quiet (Γ X) q f ↔ f ≫ modCut X q x = 0 := by
  obtain e := reg.exact_sections x
  constructor
  · rintro ⟨g,rfl⟩
    rw [Category.assoc,e.zero,comp_zero]
  · intro hf
    have := reg.sections x
    exact ⟨_,e.lift_f f hf⟩


structure Clean (X : Sh I T C) (q r : Cut T) : Prop where
  reg : Reg X q
  clear (x : T) : IsIso (inc (QSlot X [q]) r x)


variable {s : Sat X Y 0}

abbrev play (s : Sat X Y 0) (x : T) :=
  s.Γ.app x x (add_zero x).le

omit [LinearOrder I] in
lemma play_mod (s : Sat X Y 0) :
    play s x ≫ modCut Y q x = modCut X q x ≫ play (s.qslot [q]) x :=
  ((sections I C).map_comp ..).symm.trans
    ((congrArg (sections I C).map (s.π_qslot ..)).symm.trans ((sections I C).map_comp ..))

namespace Clean
variable {t : Sat Y X r} (hx : Clean X q r) (hy : Clean Y q r) (h : s.InvertedBy t)
include hx hy h

omit [LinearOrder I] in
lemma iso : IsIso (play (s.qslot [q]) x) := by
  have i := h.qslot [q]
  have e : i.cost = r := Subtype.ext (zero_add _)
  have reg : Reg (QSlot X [q]) i.cost := by
    rw [e]
    intro y
    have := hx.clear y
    infer_instance
  have := i.iso_app (add_zero x).le (add_zero x).ge reg (by rw [e]; exact hy.clear _)
  exact (sections I C).map_isIso _


lemma reflect {f : Z ⟶ (Γ X).obj x}
    (hf : Quiet (Γ Y) q (f ≫ play s x)) : Quiet (Γ X) q f := by
  have := hx.iso (x := x) hy h
  rw [quiet_iff hy.reg,Category.assoc,play_mod,← Category.assoc] at hf
  rwa [quiet_iff hx.reg, ← cancel_mono (play (s.qslot [q]) x), zero_comp]

end Clean

omit [LinearOrder I] in
lemma via_gain (h : s.Gains q) (f : Z ⟶ (Γ Y).obj x) :
    Quiet (Γ Y) q f ↔ ∃ g, g ≫ play s x = f := by
  obtain ⟨a,b,i,rfl⟩ := h
  have i : a.Γ.InvertedBy b.Γ := i.map _
  have l : x + -q.val = x - q := (sub_eq_add_neg ..).symm
  have := i.iso_app_zero (neg_add_cancel _).le l.le l.ge
  have eq : a.Γ.app _ _ l.le ≫ inc (Γ Y) q x =
      play (a.relax (neg_nonpos.mpr q.2)) x := a.Γ.post l.le _
  rw [← eq]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g ≫ inv (a.Γ.app _ _ l.le), by rw [Category.assoc,IsIso.inv_hom_id_assoc]⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,Category.assoc ..⟩

end OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Double.Tune
