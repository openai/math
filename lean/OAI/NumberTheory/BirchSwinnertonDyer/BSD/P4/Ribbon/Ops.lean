module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SpectatorMove
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Generators
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P4.Ribbon.Over

/-!
# Exterior formulas for ribbon operations

For wires, switches, resets, coefficient maps and Betti comparison.
Proofs here purely algebraic consequences of exteriority for a few
generators.
-/

public section

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory

namespace BSD.P4.Ribbon
open P2

variable {C : Context} {X Y X' Y' X'' Y'' : Ribbon} {D D' : C.R.Rect}
  {v : Place ℚ} {s : Set ℝ}

namespace More

variable {h : More C X D Y}

theorem Moves.comp_same_right {h' : More C X' D' Y'} {h'' : More C X'' D' Y''}
    {m : X.wide C ⟶ X'.wide C} {n : Y.wide C ⟶ Y'.wide C}
    {m' : X'.wide C ⟶ X''.wide C} {n' : Y'.wide C ⟶ Y''.wide C}
    {le : D ≤ D'}
    (w : h.Moves h' (Box.inc C.specs le) m n)
    (w' : h'.Moves h'' (𝟙 _) m' n')
    (om : m.Over (C.inBlock (X.axes C ∪ X'.axes C)))
    (d : Disjoint (X.axes C) D'.live) :
    h.Moves h'' (Box.inc C.specs le) (m ≫ m') (n ≫ n') := by
  rw [← Category.comp_id (Box.inc ..)]
  exact w.comp w' (by simpa using h.canMove_inc h' le d) om
    (by rw [Set.union_self]; exact h'.over_specs.id)
    (by rw [Set.union_self]; exact d.union_left h'.disjoint)

variable {h' : More C X' D Y'} {h'' : More C X'' D Y''}

theorem Moves.of_comp_right
    {m : X.wide C ⟶ X'.wide C} {n : Y.wide C ⟶ Y'.wide C}
    {m' : X'.wide C ⟶ X''.wide C} {n' : Y'.wide C ⟶ Y''.wide C}
    [Mono n']
    (w' : h'.Moves h'' (𝟙 _) m' n')
    (w : h.Moves h'' (𝟙 _) (m ≫ m') (n ≫ n'))
    (om : m.Over (C.inBlock (X.axes C ∪ X'.axes C))) :
    h.Moves h' (𝟙 _) m n := by
  obtain ⟨p,hp⟩ := h.canMove_id.wide h' m
  exact ((cancel_mono n').mp ((hp.comp_same w' om).unique w)) ▸ hp

theorem BMoves.of_comp_right
    {m : (X.wide C).band v ⟶ (X'.wide C).band v} {n : (Y.wide C).band v ⟶ (Y'.wide C).band v}
    {m' : (X'.wide C).band v ⟶ (X''.wide C).band v} {n' : (Y'.wide C).band v ⟶ (Y''.wide C).band v}
    [Mono n']
    (w' : h'.BMoves h'' (𝟙 _) m' n')
    (w : h.BMoves h'' (𝟙 _) (m ≫ m') (n ≫ n'))
    (om : m.Over (C.inBlock (X.axes C ∪ X'.axes C))) :
    h.BMoves h' (𝟙 _) m n := by
  obtain ⟨p,hp⟩ := h.canMove_id.band h' m
  exact ((cancel_mono n').mp ((hp.comp_same w' om).unique w)) ▸ hp

end More

theorem More.switchFee (h : More C X D Y) (h' : More C X' D' Y') :
    Y.switchFee Y' = X.switchFee X' := by
  rw [Ribbon.switchFee,h.star,h'.star,h.coeff]

namespace Switch

theorem more (w : Switch X X') (h : More C X D Y) (h' : More C X' D' Y')
    (le : D ≤ D') : Switch Y Y' where
  star := by rw [h.star,h'.star]; exact w.star
  base := h.base_le h' w.base le
  coeff := by rw [h.star,h'.star,h.coeff,h'.coeff]; exact w.coeff

theorem crop (w : Switch Y Y') (C s) : Switch (Y.crop C s) (Y'.crop C s) :=
  ⟨w.star,base_crop_le w.base C s,w.coeff⟩

theorem moves_same (w : Switch X X') (h : More C X D Y) (h' : More C X' D Y') :
    h.Moves h' (𝟙 _) (res C X X') (res C Y Y') := by
  simpa using w.moves h h' le_rfl (h.crossed h')

theorem moves_crop (w : Switch Y Y') (hy : Y.Valid C) (hy' : Y'.Valid C)
    (hs : (Y.star.face : Set ℝ) ⊆ s) (hs' : (Y'.star.face : Set ℝ) ⊆ s) :
    (hy.more hs).Moves (hy'.more hs') (Box.inc C.specs (fringe_le hy hy' w.base s))
      (res C _ _) (res C _ _) :=
  (w.crop ..).moves _ _ _ (crop_crossed hs hs' C)

end Switch

namespace Restrict

theorem moves (r : Restrict X X') (h : More C X D Y) (h' : More C X' D' Y')
    (le : D ≤ D') (d : Disjoint (X.axes C ∪ X'.axes C) (D.live ∪ D'.live)) :
    h.Moves h' (Box.inc C.specs le) (res C X X') (res C Y Y') :=
  r.switch.moves h h' le d

theorem moves_same (r : Restrict X X') (h : More C X D Y) (h' : More C X' D Y') :
    h.Moves h' (𝟙 _) (res C X X') (res C Y Y') := r.switch.moves_same h h'

end Restrict

namespace Reset

theorem restrict_le (r : Reset X X' v) (h : X.width ≤ X'.width) : Restrict X X' := by
  refine ⟨r.star.le, by rw [r.star], r.coeff, fun i => ?_⟩
  rw [r.shift]
  exact le_add_of_nonneg_right (smul_nonneg (sub_nonneg.mpr (h i)) (Pole.atBase_nonneg _))

/-- A reset is refined by a pair of forward resets to a common enlargement. -/
theorem common_more (r : Reset X X' v) (h : More C X D Y) :
    ∃ Z W, More C Z D W ∧ Reset X Z v ∧ Reset X' Z v ∧ Restrict X Z ∧ Restrict X' Z := by
  let b := X.width ⊔ X'.width
  have hb i (hi : i ∉ X.leaves) : b i = X.width i := by
    simp [b,width,r.fixed i hi]
  have hb' i (hi : i ∉ X.star.face) := hb i (fun hj => hi (X.mem_leaves.mp hj).1)
  have hz : (X.reset v b).Valid C := h.src.reset v b hb'
  have m := hz.addMore h.plain (h.disjoint.mono_left (live_reset _ _ _ hb').le)
  have rz := Reset.reset X v b hb
  have rz' := r.symm.trans rz
  exact ⟨_,_,m,rz,rz',rz.restrict_le (by rw [width_reset]; exact le_sup_left),
    rz'.restrict_le (by rw [width_reset]; exact le_sup_right)⟩

theorem moves (r : Reset X X' v) (h : More C X D Y) (h' : More C X' D Y') :
    h.Moves h' (𝟙 _) (res C X X') (res C Y Y') := by
  obtain ⟨Z,W,m,-,rz,p,q⟩ := r.common_more h
  have := (rz.more h' m).isIso h'.tgt m.tgt
  refine (q.moves_same h' m).of_comp_right ?_ (r.over h.src h'.src)
  rw [(r.link h.src h'.src).comp (rz.link h'.src m.src),
    ((r.more h h').link h.tgt h'.tgt).comp ((rz.more h' m).link h'.tgt m.tgt)]
  exact p.moves_same h m

theorem moves_eq (r : Reset X X' v) (h : More C X D Y) (h' : More C X' D' Y') (e : D = D') :
    h.Moves h' (Box.inc C.specs e.le) (res C X X') (res C Y Y') := by
  subst D'
  rw [Box.inc_id]
  exact r.moves h h'

theorem moves_crop (r : Reset Y Y' v) (hy : Y.Valid C) (hy' : Y'.Valid C)
    (hs : (Y.star.face : Set ℝ) ⊆ s) (hs' : (Y'.star.face : Set ℝ) ⊆ s) :
    (hy.more hs).Moves (hy'.more hs') (Box.inc C.specs (r.fringe hy hy' hs).le)
      (res C _ _) (res C _ _) :=
  (r.crop ..).moves_eq _ _ (r.fringe hy hy' hs)

end Reset

namespace More
variable (h : More C X D Y)
include h

theorem prim (A c) : More C (X.prim A c) D (Y.prim A c) := h.tag _

theorem betti (A) : More C (X.betti A) D (Y.betti A) := h.tag _

theorem unary_arrow {x y : Wrd Unit} {f} (w : Wrd.Unary x y f)
    (e : x.coeff.IsEquivariant y.coeff f) :
    (h.tag x).Moves (h.tag y) (𝟙 _)
      (arrow C (X.tag x) (X.tag y) f) (arrow C (Y.tag x) (Y.tag y) f) := by
  rw [← paint_eq_arrow (X := X.tag x) (Y := X.tag y) rfl e,
      ← paint_eq_arrow (X := Y.tag x) (Y := Y.tag y) rfl e]
  exact h.unary_paint w

theorem unary {x y : Wrd Unit} (w : Wrd.Unary x y (align _ _))
    (e : x.coeff.IsEquivariant y.coeff (align _ _)) :
    (h.tag x).Moves (h.tag y) (𝟙 _) (res C _ _) (res C _ _) := h.unary_arrow w e

theorem primary_arrow {A B : Primary} (f : A.obj ⟶ B.obj) (c) :
    (h.prim A c).Moves (h.prim B c) (𝟙 _)
      (arrow C _ _ f.matrix) (arrow C _ _ f.matrix) :=
  h.unary_arrow (.primary f c) f.isEquivariant

theorem base_arrow {a b : Shape} (f : Matrix b a ℤ) :
    (h.tag (.base a)).Moves (h.tag (.base b)) (𝟙 _) (arrow C _ _ f) (arrow C _ _ f) :=
  h.unary_arrow (.base f) fun _ _ => (Matrix.one_mul _).trans (Matrix.mul_one _).symm

variable {A : Primary}

theorem ktrivial (k : A.obj.KTrivial) (a b) :
    (h.prim A a).Moves (h.prim A b) (𝟙 _) (res C _ _) (res C _ _) :=
  h.unary (.kTrivial k k a b _) (by
    change A.obj.IsEquivariant A.obj (align _ _)
    rw [align_self]; exact Coeff.Hom.isEquivariant (𝟙 A.obj))

theorem ktrivial_switch (h' : More C X' D' Y')
    (le : X.star ≤ X'.star) (base : X.base ≤ X'.base)
    (i : D ≤ D') (d : Disjoint (X.axes C ∪ X'.axes C) (D.live ∪ D'.live))
    (k : A.obj.KTrivial) (a b) :
    (h.prim A a).Moves (h'.prim A b) (Box.inc C.specs i) (res C _ _) (res C _ _) := by
  obtain ⟨c,hc⟩ := (h'.src.arithmetic.switch_eventually le a).exists
  have p := Switch.primary le base hc A
  have q := p.more (h.prim A a) (h'.prim A c) i
  rw [← (primary_link h.src h'.src le base hc A).comp (ktrivial_link h'.src k c b),
      ← (q.link (h.tgt.tag _) (h'.tgt.tag _)).comp (ktrivial_link h'.tgt k c b)]
  exact (p.moves _ _ i d).comp_same_right (h'.ktrivial k c b)
    (primary_over h.src h'.src le base hc A)
    (d.mono Set.subset_union_left Set.subset_union_right)

theorem betti_switch (h' : More C X' D' Y')
    (le : X.star ≤ X'.star) (base : X.base ≤ X'.base)
    (i : D ≤ D') (d : Disjoint (X.axes C ∪ X'.axes C) (D.live ∪ D'.live)) (A) :
    (h.betti A).Moves (h'.betti A) (Box.inc C.specs i) (res C _ _) (res C _ _) :=
  h.ktrivial_switch h' le base i d A.kTrivial_template 0 0

theorem betti_arrow (A B : Coeff) {f : Matrix B.ι A.ι ℤ} (e : B.conj * f = f * A.conj) :
    (h.betti A).Moves (h.betti B) (𝟙 _) (arrow C _ _ f) (arrow C _ _ f) :=
  h.unary_arrow (.kTrivial (A := .template A) (B := .template B)
    A.kTrivial_template B.kTrivial_template 0 0 f)
    (A.kTrivial_template.isEquivariant B.kTrivial_template e)

theorem bettiRow (A i) :
    (h.betti A).Moves (h.tag 1) (𝟙 _) (bettiRow C X A i) (bettiRow C Y A i) :=
  h.unary_paint (.kOut (A := .template A) A.kTrivial_template 0 .one _)

theorem bettiCol (A i) :
    (h.tag 1).Moves (h.betti A) (𝟙 _) (bettiCol C X A i) (bettiCol C Y A i) :=
  h.unary_paint (.kIn (B := .template A) A.kTrivial_template 0 .one _)

theorem bettiIn (A : Primary) (c) :
    (h.betti A.obj).BMoves (h.prim A c) (𝟙 _) (bres C _ _) (bres C _ _) := by
  have := (bettiOut_link h.tgt A c).isIso (bettiIn_link h.tgt A c)
  refine (h.bettiOut A c).of_comp_right ?_
    ((bettiIn_over h.src A c).mono (C.inBlock_mono Set.subset_union_left))
  rw [(bettiIn_link h.src A c).cancel (bettiOut_link h.src A c),
    (bettiIn_link h.tgt A c).cancel (bettiOut_link h.tgt A c)]
  exact (h.betti A.obj).moves_id.band _

theorem betaRow (A c i) :
    (h.prim A c).BMoves (h.tag 1) (𝟙 _) (betaRow C X A c i) (betaRow C Y A c i) :=
  (h.bettiOut A c).comp_same ((h.bettiRow A.obj i).band _)
    ((bettiOut_over h.src A c).mono (C.inBlock_mono Set.subset_union_left))

theorem betaCol (A c i) :
    (h.tag 1).BMoves (h.prim A c) (𝟙 _) (betaCol C X A c i) (betaCol C Y A c i) :=
  ((h.bettiCol A.obj i).band _).comp_same (h.bettiIn A c)
    (((bettiCol_over h.src A.obj i).localMap _).mono (C.inBlock_mono Set.subset_union_left))

end More
end BSD.P4.Ribbon

end OAI.NumberTheory.BirchSwinnertonDyer
