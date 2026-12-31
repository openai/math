module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tilt
public import OAI.NumberTheory.Langlands.DG.Graph.Dap

/-! # Zero-fill preserves tilt -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rime

open LatticeModifications PIT Chord _root_.CategoryTheory Limits DG Graph

variable {G H : Graph} {D : Type} [AddCommGroup D] {eff : D → Prop}
  (d : G.Dap H)

/-- Box a partial map with the identity on yaws. -/
@[instance_reducible]
def yaw (eff : D → Prop) : (G.box (relief eff)).Dap (H.box (relief eff)) where
  ok v := d.ok v.1
  has
    | .horizontal e _ => d.has e
    | .vertical _ _ => True
  obj v h := (d.obj v.1 h, v.2)
  map
    | .horizontal e a, h, u, v => .horizontal (d.map e h u v) a
    | .vertical _ e, _, _, _ => .vertical _ e

-- Control unfolding of DG object projections
set_option backward.isDefEq.lazyProjDelta false

variable {C : DGCat.{0}} [Stable C] {S : Streak C}
  {u : Tilt eff} {X : (H.box (relief eff)).Rep C.Obj}

local notation "F" => yaw d eff
local notation "Y" => Dap.fill (yaw d eff) X

open scoped ZeroObject

private lemma zero (v) (h : ¬(F).ok v) : IsZero ((Y).obj v) := by
  rw [show (Y).obj v = 0 from dite_eq_right h]
  exact isZero_zero _

variable (c : u.Coaching X (S.on X))

open Classical in
private def point (t : I) (v) :
    (S.obj t).h.obj ((Y).obj v) ≅ (Y).obj ((u.turn G t).obj v) :=
  if a : (F).ok v then
    (S.obj t).h.mapIso ((F).iso X v a) ≪≫
    Rep.isoAt (c.app t) ((F).obj v a) ≪≫ ((F).iso X ((u.turn G t).obj v) a).symm
  else
    ((S.obj t).h.map_isZero (zero (X := X) d v a)).iso (zero d ((u.turn G t).obj v) a)

set_option backward.isDefEq.respectTransparency.types false in
private lemma square (t) (v) (a : (F).ok v) :
    (point d c t v).hom ≫ ((F).iso X ((u.turn G t).obj v) a).hom =
      (S.obj t).h.map ((F).iso X v a).hom ≫ (c.app t).hom.app ((F).obj v a) := by
  rw [point, dite_eq_left a]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  erw [Iso.inv_hom_id, Category.comp_id]
  rfl

private lemma natural (t) {v w} (e : (G.box (relief eff)).edge v w) :
    (S.obj t).h.map ((Y).map e) ≫ (point d c t w).hom =
      (point d c t v).hom ≫ (Y).map ((u.turn G t).map e) := by
  have ok : (F).has ((u.turn G t).map e) ↔ (F).has e := by cases e <;> rfl
  by_cases h : (F).ok v ∧ (F).ok w ∧ (F).has e
  · obtain ⟨a,b,h⟩ := h
    have m : (F).map ((u.turn G t).map e) (ok.mpr h) a b =
        (u.turn H t).map ((F).map e h a b) := by cases e <;> rfl
    apply (cancel_mono ((F).iso X ((u.turn G t).obj w) b).hom).mp

    erw [Category.assoc, square, Category.assoc (point d c t v).hom, (F).nat X _ (ok.mpr h) a b,
      m, ← Category.assoc, ← Functor.map_comp, (F).nat X e h a b, Functor.map_comp,
      ← Category.assoc (point d c t v).hom, square, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) ((c.app t).hom.naturality ((F).map e h a b))
  · have z : (Y).map e = 0 := dite_eq_right h
    have z' : (Y).map ((u.turn G t).map e) = 0 :=
      dite_eq_right fun k => h ⟨k.1,k.2.1,ok.mp k.2.2⟩
    rw [z,z',Functor.map_zero,zero_comp,Limits.comp_zero]

private lemma segment (s : Seg) (v) :
    ((underlying C C).map (S.seg s)).app ((Y).obj v) ≫ (point d c s.r v).hom =
      (point d c s.l v).hom ≫ (Y).map (u.edge G s v) := by
  by_cases a : (F).ok v
  · apply (cancel_mono ((F).iso X ((u.turn G s.r).obj v) a).hom).mp
    erw [Category.assoc, square, Category.assoc (point d c s.l v).hom,
      (F).nat X (u.edge G s v) trivial a a,
      ← Category.assoc (point d c s.l v).hom, square,
      ← Category.assoc]
    erw [← ((underlying C C).map (S.seg s)).naturality ((F).iso X v a).hom]
    erw [Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (c.nat s ((F).obj v a))
  · exact (zero d ((u.turn G s.r).obj v) a).eq_of_tgt _ _

lemma fill (h : u.Guides S X) : u.Guides S Y := by
  obtain ⟨k⟩ := h
  exact ⟨⟨fun t => Rep.isoMk (point d k t) (natural d k t), segment d k⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Cart.Rime
