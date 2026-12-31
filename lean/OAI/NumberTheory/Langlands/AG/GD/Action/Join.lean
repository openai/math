module

public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.Space.Wide

/-! # Joins of GD actions -/
@[expose] public section
namespace OAI.NumberTheory.Langlands.AG.GD.Action
open _root_.CategoryTheory Space

variable {k : Type} [CommRing k] {X Y X' Y' Z Z' : Space k} {G : GD X} {H : GD X'}

section
variable {ι : Type} {Y Y' : ι → Space k} {f : ∀ i, Y i ⟶ X} {g : ∀ i, Y' i ⟶ X'}
    (p : ∀ i, G.Action (f i)) (q : ∀ i, H.Action (g i))

def bunch : G.Action (wide.π f) where
  act a y e :=
    ⟨_,fun i => (p i).act a (y.val i) (e.trans (y.over i).symm),fun i => (p i).app_act ..⟩
  app_act _ _ _ := rfl
  act_map φ a y e := WidePoint.ext (G.tgt.naturality _ _)
    (funext fun i => (p i).act_map φ a _ (e.trans (y.over i).symm))
  act_id x y e := WidePoint.ext ((G.tgt_id _).trans (((G.src_id _).symm.trans e)))
    (funext fun i => (p i).act_id x _ (e.trans (y.over i).symm))
  act_comp _ _ y h e := WidePoint.ext (G.tgt_comp ..)
    (funext fun i => (p i).act_comp _ _ _ h (e.trans (y.over i).symm))

lemma bunch_proj (i) : (bunch p).Equivariant (p i) (refl G) (wide.proj f i) :=
  ⟨fun y => y.over _,fun _ _ _ => rfl⟩


variable {p q} {s : X ⟶ X'} {u : Map G H s}

lemma bunch_map {t : ∀ i, Y i ⟶ Y' i} (h : ∀ i, (p i).Equivariant (q i) u (t i))
    {e} : (bunch p).Equivariant (bunch q) u (wide.map f g s t e) where
  over _ := rfl
  act _ y e := WidePoint.ext (u.tgt _).symm
    (funext fun i => (h i).act _ _ (e.trans (y.over i).symm))

end

variable {f : Y ⟶ X} {g : Z ⟶ Y}
    (p : G.Action f) (q : p.gd.Action g)

def join : G.Action (g ≫ f) where
  act a z e := q.act ⟨(a,g.app z),e⟩ z rfl
  app_act _ _ _ := (congrArg f.app (q.app_act ..)).trans (p.app_act ..)
  act_map φ a z e := by
    refine Eq.trans ?_ (q.act_map φ ⟨(a,g.app z),e⟩ z rfl)
    exact q.act_congr (Subtype.ext (Prod.ext rfl (g.naturality φ z))) rfl
  act_id x z e := by
    obtain rfl := (G.src_id _).symm.trans e
    exact q.act_id (g.app z) z rfl
  act_comp a b z h e := by
    let c : p.gd.arr _ := ⟨(a,g.app z),e⟩
    let w := q.act c z rfl
    have k : g.app w = p.gd.tgt.app c := q.app_act ..
    let d : p.gd.arr _ := ⟨(b,g.app w), by rw [k]; exact h.symm.trans (p.app_act ..).symm⟩
    exact q.act_comp c d z k.symm rfl


lemma join_proj : (p.join q).Equivariant p (refl G) g :=
  ⟨fun _ => rfl,fun _ _ _ => q.app_act ..⟩

def joinMap : Map (p.join q).gd q.gd (𝟙 Z) where
  arr := pb.lift (p.join_proj q).map.arr (p.join q).gd.src rfl
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

variable {p q} {s : X ⟶ X'} {t : Y ⟶ Y'} {v : Z ⟶ Z'}
    {f' : Y' ⟶ X'} {g' : Z' ⟶ Y'} {u : Map G H s}
    {p' : H.Action f'} {q' : p'.gd.Action g'}

lemma Equivariant.join (e : p.Equivariant p' u t) (d : q.Equivariant q' e.map v) :
    (p.join q).Equivariant (p'.join q') u v where
  over _ := (congrArg f'.app (d.over _)).trans (e.over _)
  act a z h := by
    refine (d.act ⟨(a,g.app z),h⟩ z rfl).trans ?_
    exact q'.act_congr (Subtype.ext (Prod.ext rfl (d.over z).symm)) rfl

end OAI.NumberTheory.Langlands.AG.GD.Action
