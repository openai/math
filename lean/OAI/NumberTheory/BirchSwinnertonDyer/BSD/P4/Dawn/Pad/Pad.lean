module
import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Sat.Snip
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.Abelian
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SharedCat.StdD
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact


namespace OAI.NumberTheory.BirchSwinnertonDyer

namespace BSD.P4.Dawn.Pad
open _root_.CategoryTheory CategoryTheory Limits
open SharedCat QSlot
open scoped Cut

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C]

/-- A degree-`d` operation simulating the identity wherever affordable.
We only use post-increase when actually affordable, not equality of two such
operations on different costs. -/
def Allows (F : T ⥤ C) (d : T) : Prop :=
  ∃ f : Sat F F d, f.Agrees (.id F)

variable {F G : T ⥤ C} {a b d : T} {p g r : Cut T}

omit [Abelian C] in
lemma Allows.of_iso (h : Allows F d) (i : F ≅ G) : Allows G d := by
  obtain ⟨t,h⟩ := h
  refine ⟨(t.prepend i.inv).append i.hom, fun x y he ek => ?_⟩
  rw [Sat.append_app, Sat.prepend_app, h x y he ek, Sat.id_app, Sat.id_app,
    ← i.inv.naturality, Category.assoc]
  simp

lemma Allows.only
    (w : Regular F [g,p]) (k : Killed (QSlot F [g,p]) r) :
    Allows (QSlot F [p]) ((r : T)-g) := by
  have w' : Regular F [p,g] := w.subperm (List.Perm.swap ..).subperm
  have k' : Killed (QSlot F [p,g]) r :=
    k.res (killed_of_subset _ (List.Perm.swap ..).subset)
  have : Sat.Credit (QSlot F [p]) ((r : T)-g-0) := by simpa using Sat.Credit.of_pair w' k'
  exact ⟨_, this.agrees _⟩

lemma Allows.cuts
    (h : Allows (QSlot F [p]) d) (qs : List (Cut T)) :
    Allows (QSlot (QSlot F qs) [p]) d := by
  apply of_iso _ (appendIso F [p] qs)
  obtain ⟨_,h⟩ := h
  have e : Restr F [p] ([p] ++ qs) := killed_of_subset _ (by simp)
  have := h.descend e e
  rw [Sat.descend_id] at this
  exact ⟨_, this⟩

end BSD.P4.Dawn.Pad

namespace BSD.P4.Dawn.Pad

open SharedCat QSlot
open _root_.CategoryTheory CategoryTheory Limits Pretriangulated
open scoped Cut

open _root_.HomologicalComplex HomologicalComplex DerivedCategory

variable {T C : Type*} [AddCommGroup T] [Preorder T] [IsOrderedAddMonoid T]
variable [Category* C] [Abelian C] [HasDerivedCategory C]
variable {F : T ⥤ CochainComplex C ℤ} {a b c d : T} {p g r : Cut T}

lemma killed {X : CochainComplex C ℤ} (h : X.Acyclic) : IsZero (Q.obj X) := by
  have : QuasiIso (0 : X ⟶ X) := by
    constructor; intro i
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (h i).isZero_homology.isIso (h i).isZero_homology _
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (Q.map (0 : X ⟶ X))]
  simp

lemma pos (le : a ≤ b) (u : a ≤ c) (v : c + d ≤ b)
    (h : Reg F p) (w : Allows (QSlot F [p]) d)
    (hb : (F.obj (b - p)).Acyclic) (hc : (F.obj c).Acyclic) :
    Q.map (F.map (homOfLE le)) = 0 := by
  obtain ⟨s, hs⟩ := w
  have eq :
      (QSlot F [p]).map (homOfLE u) ≫ s.app c b v =
        (QSlot F [p]).map (homOfLE le) := by
    rw [s.pre]
    exact (hs a b _ (by simpa)).trans (Sat.id_app ..)
  have : IsIso (Q.map ((π F [p]).app b)) :=
    (Triangle.isZero₁_iff_isIso₂ _ (triangleOfSES_distinguished (h.ses_app b).shortExact)).mp (killed hb)
  rw [← cancel_mono (Q.map ((π F [p]).app b)), zero_comp, ← Q.map_comp, (π F [p]).naturality]

  rw [← eq, ← (π F [p]).naturality_assoc, Q.map_comp, (killed hc).eq_of_tgt (Q.map (F.map (homOfLE u))) 0, zero_comp]

noncomputable def link (h : Reg F p) (a : T) :
    Q.obj ((QSlot F [p]).obj (a+p)) ⟶
      (shiftFunctor (DerivedCategory C) (1 : ℤ)).obj (Q.obj (F.obj a)) :=
  triangleOfSESδ (h.ses_app' (x := a) le_rfl le_rfl).shortExact

lemma link_iso (h : Reg F p) (ha : (F.obj (a+p)).Acyclic) : IsIso (link h a) :=
  (Triangle.isZero₂_iff_isIso₃ _
    (triangleOfSES_distinguished (h.ses_app' (x := a) le_rfl le_rfl).shortExact)).mp (killed ha)

lemma link_nat (h : Reg F p) (le : a ≤ b) :
    link h a ≫
        (shiftFunctor (DerivedCategory C) (1 : ℤ)).map (Q.map (F.map (homOfLE le))) =
      Q.map ((QSlot F [p]).map (homOfLE (add_le_add_left le p))) ≫ link h b :=
  triangleOfSESδ_naturality (h.ses_app' (x := a) le_rfl le_rfl).shortExact
    (h.ses_app' (x := b) le_rfl le_rfl).shortExact
    (ShortComplex.homMk (F.map (homOfLE le)) (F.map (homOfLE (add_le_add_left le p)))
      ((QSlot F [p]).map (homOfLE (add_le_add_left le p)))
      ((F.map_comp ..).symm.trans (F.map_comp (homOfLE (le_add_of_nonneg_right p.property))
        (homOfLE (add_le_add_left le p))))
      ((π F [p]).naturality _))

lemma neg (le : a ≤ b) (u : a + d ≤ c) (v : c ≤ b)
    (h : Reg F p) (w : Allows (QSlot F [p]) d)
    (ha : (F.obj (a + p)).Acyclic) (hc : (F.obj c).Acyclic) :
    Q.map (F.map (homOfLE le)) = 0 := by
  obtain ⟨s, hs⟩ := w
  have u' : a + p + d ≤ c + p := by rw [add_right_comm]; gcongr
  have eq :
      s.app (a+p) (c+p) u' ≫ (QSlot F [p]).map (homOfLE (add_le_add_left v p)) =
        (QSlot F [p]).map (homOfLE (add_le_add_left le p)) := by
    rw [s.post]
    exact (hs _ _ _ (by rw [add_zero]; gcongr)).trans (Sat.id_app ..)
  have := link_iso h ha
  apply (shiftFunctor (DerivedCategory C) (1 : ℤ)).map_injective
  rw [Functor.map_zero, ← cancel_epi (link h a), comp_zero, link_nat, ← eq, Q.map_comp,
    Category.assoc, ← link_nat h v, (killed hc).eq_of_src (Q.map (F.map (homOfLE v))) 0,
    Functor.map_zero, comp_zero, comp_zero]


omit [HasDerivedCategory C] in
/-- Positive leaf: final twist misses leaf;
retreat by a leaf pin, or advance from the initial twist by the guard seam,
and the leaf is null (width zero). -/
public lemma positive (le : a ≤ b) (v : a + r ≤ b)
    (w : Regular F [g,p]) (k : Killed (QSlot F [g,p]) r)
    (hb : (F.obj (b - p)).Acyclic)
    (hc : (F.obj (a + g)).Acyclic) :
    locD.map (F.map (homOfLE le)) = 0 := by
  let := HasDerivedCategory.standard C
  exact pos le (le_add_of_nonneg_right g.property)
    (by rwa [add_assoc, add_sub_cancel]) (w.reg (by simp)) (Allows.only w k) hb hc

omit [HasDerivedCategory C] in
/-- Negative leaf: initial twist misses leaf;
advance by a leaf pin, or retreat from final twist by the guard seam,
and the leaf is null. Further cuts allowed: acyclicity required even
with these cuts, as well as pin-regularity. -/
public lemma negative (qs : List (Cut T)) (le : a ≤ b) (u : a + r ≤ b)
    (w : Regular F [g,p]) (k : Killed (QSlot F [g,p]) r)
    (h : Reg (QSlot F qs) p)
    (ha : ((QSlot F qs).obj (a+p)).Acyclic)
    (hc : ((QSlot F qs).obj (b-g)).Acyclic) :
    locD.map ((QSlot F qs).map (homOfLE le)) = 0 := by
  let := HasDerivedCategory.standard C
  exact neg le (by rw [← add_sub_assoc]; gcongr) (sub_le_self _ g.property)
    h ((Allows.only w k).cuts qs) ha hc

end BSD.P4.Dawn.Pad

end OAI.NumberTheory.BirchSwinnertonDyer
