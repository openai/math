module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Sh.Sh
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.SheafSplit
import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Descent

/-! # Local vanishing of classes and split-point calculation -/

public section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open CategoryTheory Site Function

variable {S : Site} {X : Spc}

lemma Coeff.split_enter (A : Coeff X) (p : S.Pt X) (h : p.Split) (i : ℕ) :
    Bijective (A.enter S i) := by
  let f := (A.unit S).H i
  have hl := ((A.unit S).local_iff S).mp (A.local_unit S) p i
  have e : f.stalk S p.x ∘ (A.H i).η S p.x =
      ((A.derived S).H i).η S p.x ∘ A.enter S i :=
    funext (f.stalk_germ (.self S p.x))
  exact ((((A.derived S).H i).split_η p h).of_comp_iff' _).mp
    (e ▸ hl.comp ((A.H i).split_η p h))

lemma Psh.pos_germ (A : Psh X) (p : S.Pt X) (i : ℕ) :
    Subsingleton (((A.one.derived S).H (i+1)).stalk S p.x) := by
  have hl := ((A.one.unit S).local_iff S).mp (A.one.local_unit S) p (i+1)
  constructor
  intro x y
  obtain ⟨z, hz⟩ := hl.surjective (x-y)
  apply sub_eq_zero.mp
  rw [← hz]
  obtain ⟨M, a, rfl⟩ := (A.one.H (i+1)).exists_germ z
  have : a = 0 := by
    change @Eq ((Cx.one (A.val M.u)).H (i+1)) _ _
    exact Subsingleton.elim ..
  rw [this, map_zero, map_zero]

lemma Psh.local_zero (A : Psh X) (p : S.Pt X) (i : ℕ) (x : A.H S (i+1)) :
    ∃ N : S.Nhd p.x, A.pullH S N.u _ x = 0 :=
  (((A.one.derived S).H (i+1)).η_eq_zero S p.x x).mp ((Psh.pos_germ A p i).allEq ..)

lemma Psh.split_vanish (A : Psh X) (p : S.Pt X) (h : p.Split) (i : ℕ) :
    Subsingleton (A.H S (i+1)) :=
  ⟨fun _ _ => (((A.one.derived S).H (i+1)).split_η p h).1 ((Psh.pos_germ A p i).allEq ..)⟩

lemma Sh.local_zero (F : Sh S X) (p : S.Pt X) (i : ℕ) (x : F.H (i+1)) :
    ∃ N : S.Nhd p.x, F.pullH N.u _ x = 0 :=
  F.psh.local_zero p i x

lemma Sh.split_vanish (F : Sh S X) (p : S.Pt X) (h : p.Split) (i : ℕ) :
    Subsingleton (F.H (i+1)) :=
  F.psh.split_vanish p h i

end OAI.AlgebraicGeometry.Langlands.EtaleTheory
