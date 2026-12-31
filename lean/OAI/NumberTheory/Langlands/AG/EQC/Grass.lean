module

public import OAI.NumberTheory.Langlands.AG.EQC.Tensor
public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.Grass.Kernel

/-!
# Groupoid action on quotient Grassmannians
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.AG.EQC

open CategoryTheory Grass

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
variable {A B : CommAlgCat.{0} k} {M : EQC G} {r : ℕ}

namespace GrassAct

variable {x y z : Grass M.val r A} {a b : G.arr A}

structure Rel (a : G.arr A) (x y : Grass M.val r A) : Prop where
  edge : G.Edge a x.base y.base
  ker : spanMap (M.act edge) x.pt.kernel = y.pt.kernel

lemma Rel.unique (h : Rel a x y) (g : Rel a x z) : y = z := by
  rcases y with ⟨y,p⟩
  rcases z with ⟨z,q⟩
  obtain rfl : y = z := h.edge.tgt.symm.trans g.edge.tgt
  exact congrArg _ (QuotientPoint.ext (h.ker.symm.trans g.ker))

def act (a : G.arr A) (x : Grass M.val r A)
    (e : G.src.app a = x.base) : Grass M.val r A :=
  ⟨G.tgt.app a, x.pt.map (IsBC.equiv (M.actEquiv (a:=a) ⟨e,rfl⟩))⟩

lemma rel_act {e} : Rel a x (act a x e) := ⟨⟨e,rfl⟩, rfl⟩


lemma rel_id : Rel (G.id.app x.base) x x := by
  refine ⟨G.edge_id _, ?_⟩
  have e : M.act (G.edge_id x.base) = LinearMap.id :=
    LinearMap.ext (M.act_id)
  rw [e, spanMap_id]

lemma Rel.comp (h : Rel a x y) (g : Rel b y z) :
    Rel (G.comp a b (h.edge.link g.edge)) x z := by
  refine ⟨h.edge.comp g.edge, ?_⟩
  have e : (M.act g.edge).comp (M.act h.edge) = M.act (h.edge.comp g.edge) :=
    LinearMap.ext (M.act_act _ _ _ rfl)
  rw [← e, spanMap_comp, h.ker, g.ker]

lemma Rel.map (h : Rel a x y) (φ : A ⟶ B) :
    Rel (G.arr.map φ a) ((Grass M.val r).map φ x) ((Grass M.val r).map φ y) := by
  refine ⟨h.edge.map φ, ?_⟩
  let f := M.val.mapL φ (rfl (a:=X.map φ x.base))
  let g := M.val.mapL φ (rfl (a:=X.map φ y.base))
  have e : g.comp (M.act h.edge) = (M.act (h.edge.map φ)).comp f :=
    LinearMap.ext (M.map_act φ _ _ rfl rfl rfl)
  change spanMap (M.act (h.edge.map φ)) (spanMap f x.pt.kernel) = spanMap g y.pt.kernel
  rw [← spanMap_comp, ← e, spanMap_comp, h.ker]


end GrassAct

open GrassAct

def grassAction (M : EQC G) (r : ℕ) : G.Action (π M.val r) where
  act := GrassAct.act
  app_act _ _ _ := rfl
  act_map _ _ _ _ := rel_act.unique (rel_act.map _)
  act_id x t e := by
    obtain rfl : x = t.base := (G.src_id _).symm.trans e
    exact rel_act.unique rel_id
  act_comp _ _ _ _ _ := rel_act.unique (rel_act.comp rel_act)

abbrev grassGD (M : EQC G) (r : ℕ) := (M.grassAction r).gd
abbrev grassMap (M : EQC G) (r : ℕ) := (M.grassAction r).map
abbrev grassMid (M : EQC G) (r : ℕ) := (pull (M.grassMap r)).obj M

variable {x y z : Grass M.val r A} {a b : (M.grassGD r).arr A}

lemma grass_ker (h : (M.grassGD r).Edge a x y) :
    x.pt.kernel.map ((M.grassMid r).act h) = y.pt.kernel := by
  erw [← spanMap_eq_map]
  obtain ⟨rfl,rfl⟩ := h
  rfl

lemma grass_mem (h : (M.grassGD r).Edge a x y) :
    x.pt.kernel ≤ y.pt.kernel.comap ((M.grassMid r).act h) :=
  Submodule.map_le_iff_le_comap.mp (grass_ker h).le


def grassK (M : EQC G) (r : ℕ) : EQC (M.grassGD r) where
  val := K M.val r
  act h := ((M.grassMid r).act h).restrict (grass_mem h)
  act_bij {A x y} _ h := by
    constructor
    · exact fun u v e => Subtype.ext (((M.grassMid r).act_bij h).1 (congrArg Subtype.val e))
    · rintro ⟨w,hw⟩
      obtain ⟨u,hu,he⟩ := (grass_ker h).symm.le hw
      exact ⟨⟨u,hu⟩, Subtype.ext he⟩
  act_act h g k e v := Subtype.ext ((M.grassMid r).act_act h g k e v.val)
  map_act φ h g hx hy e v := Subtype.ext ((M.grassMid r).map_act φ h g hx hy e v.val)



set_option backward.isDefEq.respectTransparency.types false in
def grassQ (M : EQC G) (r : ℕ) : EQC (M.grassGD r) where
  val := Q M.val r
  act h := Submodule.mapQ _ _ _ (grass_mem h)
  act_bij h :=
    (Submodule.Quotient.equiv _ _ ((M.grassMid r).actEquiv h) (grass_ker h)).bijective
  act_act {A x y z a b c} h g k e v := by
    obtain ⟨u,rfl⟩ := x.pt.kernel.mkQ_surjective v
    exact congrArg z.pt.kernel.mkQ ((M.grassMid r).act_act h g k e u)
  map_act {A B x y x' y' a b} φ h g hx hy e v := by
    obtain ⟨u,rfl⟩ := x.pt.kernel.mkQ_surjective v
    exact congrArg y'.pt.kernel.mkQ ((M.grassMid r).map_act φ h g hx hy e u)

def grassIncl (M : EQC G) (r : ℕ) : M.grassK r ⟶ M.grassMid r :=
  ⟨ι M.val r, fun _ _ => rfl⟩

def grassProj (M : EQC G) (r : ℕ) : M.grassMid r ⟶ M.grassQ r :=
  ⟨q M.val r, fun _ _ => rfl⟩

end OAI.NumberTheory.Langlands.AG.EQC
