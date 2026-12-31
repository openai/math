module

public import OAI.NumberTheory.Langlands.RawPP.Free
public import OAI.NumberTheory.Langlands.CutsModel

/-!
# Cospans: pp pairs as bundled syntax

Operations on pp pairs, with evaluation rules.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} {X X' Y Z : C}

/-- A pp pair on X presented by a cospan of arrows out of X and out of Z. -/
structure Cospan (X : C) where
  Y : C
  Z : C
  f : Mor X Y
  g : Mor Z Y

namespace Cospan

/-- The pp pair presented by `f,g`. -/
def of (f : Mor X Y) (g : Mor Z Y) : Cospan X :=
  ⟨Y, Z, f, g⟩

/-- Its interpretation in a given system: preimage under f of the range of g. -/
def eval (p : Cospan X) (S : RawPP C) : S.pred X :=
  S.ppair p.f p.g

theorem eval_of (f : Mor X Y) (g : Mor Z Y) (S : RawPP C) :
    (of f g).eval S = S.ppair f g := rfl

theorem presented (p : Cospan X) (S : RawPP C) : S.Presented (p.eval S) :=
  S.presented_ppair _ _

def push {D : Ac} (F : AF C D) (p : Cospan X) : Cospan (F X) :=
  of (F.map p.f) (F.map p.g)

/-- Combined map for a presentation (with positive signs). -/
def matrix (p : Cospan X) : Mor (bip X p.Z) p.Y :=
  desc p.f p.g

def range (f : Mor Y X) : Cospan X := of (aid X) f

def top (X : C) : Cospan X := range (aid X)

def bot (X : C) : Cospan X := range (0 : Mor X X)

def inf (p q : Cospan X) : Cospan X :=
  of (lift p.f q.f) (bip.map p.g q.g)

def pre (h : Mor X' X) (p : Cospan X) : Cospan X' :=
  of (h ≫ₐ p.f) p.g

/-- Augment the constraint by h. -/
def aug (h : Mor X X') (p : Cospan X) :
    Mor (bip X p.Z) (bip p.Y X') :=
  lift p.matrix (fst ≫ₐ h)

def map (h : Mor X X') (p : Cospan X) : Cospan X' :=
  of inr (p.aug h)

/-- Intersect with the kernel of h. -/
def kernel (h : Mor X X') (p : Cospan X) : Cospan X :=
  of (lift p.f h) (p.g ≫ₐ inl)

def sup (p q : Cospan X) : Cospan X :=
  map (desc (aid X) (aid X)) ((p.pre fst).inf (q.pre snd))

end Cospan

namespace RawPP

variable {S T : RawPP C}

@[simp] theorem Hom.app_eval (h : S.Hom T) (p : Cospan X) :
    h (p.eval S) = p.eval T :=
  h.app_ppair ..

theorem presented_iff {p : S.pred X} :
    S.Presented p ↔ ∃ a : Cospan X, a.eval S = p := by
  constructor
  · rintro ⟨_,_,f,g,rfl⟩; exact ⟨.of f g,rfl⟩
  · rintro ⟨a,rfl⟩; exact a.presented _

theorem Free.exists_eval (hs : S.Free) (p : S.pred X) :
    ∃ a : Cospan X, a.eval S = p :=
  presented_iff.mp (hs p)

namespace Model

variable (M : S.Model)

@[pp_chase] theorem mem_ppair (f : Mor X Y) (g : Mor Z Y) (x) :
    M.mem (S.ppair f g) x ↔ ∃ z, M.act g z = M.act f x := by
  simp [ppair, mem_map]

theorem mem_eval (p : Cospan X) (x) :
    M.mem (p.eval S) x ↔ ∃ z, M.act p.g z = M.act p.f x :=
  M.mem_ppair ..

theorem mem_eval_iff (p : Cospan X) (x) :
    M.mem (p.eval S) x ↔ ∃ z, M.act p.matrix (M.pair x z) = 0 := by
  simp only [mem_eval, Cospan.matrix, pp_chase]
  constructor
  · rintro ⟨z,hz⟩; exact ⟨-z, by simp [hz]⟩
  · rintro ⟨z,hz⟩; exact ⟨-z, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩

end Model
end RawPP

namespace Cospan

variable (S : PP C)

theorem eval_range (f : Mor Y X) :
    (range f).eval S = S.map f ⊤ := by
  simp [range, eval_of, pp_chase]

theorem eval_top (X : C) : (top X).eval S = ⊤ := by
  simp [top, eval_range, pp_chase]

theorem eval_bot (X : C) : (bot X).eval S = ⊥ := by
  simp [bot, eval_range, pp_chase, eq_comm (a := (0 : S.model.El X))]

theorem eval_pre (p : Cospan X) (h : Mor X' X) :
    (p.pre h).eval S = S.pre h (p.eval S) := by
  rw [pre, eval_of]
  simp [pp_chase, RawPP.Model.mem_eval]

theorem eval_inf (p q : Cospan X) :
    (p.inf q).eval S = p.eval S ⊓ q.eval S := by
  rw [inf, eval_of]
  simp [pp_chase, RawPP.Model.mem_eval]

theorem eval_kernel (p : Cospan X) (h : Mor X X') :
    (p.kernel h).eval S = p.eval S ⊓ S.pre h ⊥ := by
  rw [kernel, eval_of]
  simp [pp_chase, RawPP.Model.mem_eval, eq_comm (a := (0 : S.model.El X'))]

theorem eval_map (p : Cospan X) (h : Mor X X') :
    (p.map h).eval S = S.map h (p.eval S) := by
  rw [map, eval_of]
  simp [aug, pp_chase, RawPP.Model.mem_eval_iff]

theorem eval_sup (p q : Cospan X) :
    (p.sup q).eval S = p.eval S ⊔ q.eval S := by
  rw [sup, eval_map, eval_inf, eval_pre, eval_pre]
  simp [pp_chase, and_assoc]

end Cospan

end OAI.NumberTheory.Langlands
