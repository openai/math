module

public import OAI.NumberTheory.Langlands.AG.EQC.Grass
public import OAI.NumberTheory.Langlands.AG.Grass.Lift

import OAI.NumberTheory.Langlands.AG.EQC.Dual

/-! # Mapping into action GD, and the Grass case -/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.AG
open CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}

namespace GD.Action
variable {π : Z ⟶ X}

/-- Equivariance in terms of GD edges, for maps into an action. -/
structure Motion (p : G.Action π) (t : Y ⟶ Z) (u : Map H G (t ≫ π)) : Prop where
  act : ∀ {A} {x y : Y A} {a} (h : H.Edge a x y),
    p.act (u.arr.app a) (t.app x) (h.push u).src = t.app y

variable {p : G.Action π} {t : Y ⟶ Z} {u : Map H G (t ≫ π)}

def Motion.map (m : p.Motion t u) : Map H p.gd t where
  arr := Space.pb.lift u.arr (H.src ≫ t) (by ext A a; exact u.src a)
  src _ := rfl
  tgt _ := m.act ⟨rfl,rfl⟩
  comp _ _ _ := Subtype.ext (Prod.ext (u.comp ..) (congrArg t.app (H.src_comp ..)))

lemma Motion.trans (m : p.Motion t u) : m.map.trans p.map = u := rfl

end GD.Action

namespace EQC
open Grass

variable {M : EQC G} {r : ℕ} {t : Y ⟶ Grass M.val r} {u : GD.Map H G (t ≫ π _ _)}
  {N : EQC H}

/-- If two equivariant quotient maps match by an iso downstairs,
that iso is itself equivariant. -/
lemma quotient_iso {L P N : EQC H} (p : L ⟶ P) (hp : QC.Surjective p.hom)
    (v : L ⟶ N) (i : P.val ≅ N.val) (e : p.hom ≫ i.hom = v.hom) :
    ∃ j : P ≅ N, j.hom.hom = i.hom := by
  have eq {A} (x : Y A) (m) : i.hom.app x (p.hom.app x m) = v.hom.app x m :=
    congrArg (fun f => f.app x m) e
  let f : P ⟶ N := ⟨i.hom, by
    intro A x y a h m
    obtain ⟨m,rfl⟩ := hp x m
    rw [← p.app_act,eq,eq,v.app_act]⟩
  have : IsIso ((forget H).map f) := inferInstanceAs (IsIso i.hom)
  have : IsIso f := isIso_of_reflects_iso f (forget H)
  exact ⟨asIso f,rfl⟩

lemma grass_motion (v : (pull u).obj M ⟶ N)
    (i : (QC.pull t).obj (Q M.val r) ≅ N.val)
    (e : (QC.pull t).map (q _ _) ≫ i.hom = v.hom) :
    (M.grassAction r).Motion t u := by
  have ker {A} (x : Y A) (m) :
      m ∈ (t.app x).pt.kernel ↔ v.hom.app x m = 0 := by
    rw [← e]
    change _ ↔ QC.appEquiv i x ((t.app x).pt.kernel.mkQ m) = 0
    erw [LinearEquiv.map_eq_zero_iff]
    exact (Submodule.Quotient.mk_eq_zero _).symm
  constructor
  intro A x y a h
  refine (GrassAct.rel_act (x:=t.app x) (e:=(h.push u).src)).unique ⟨h.push u,?_⟩
  have k (m) : M.act (h.push u) m ∈ (t.app y).pt.kernel ↔ m ∈ (t.app x).pt.kernel := by
    refine (ker y _).trans (Iff.trans ?_ (ker x m).symm)
    change v.hom.app y (((pull u).obj M).act h m) = 0 ↔ _
    erw [v.app_act]
    exact (N.actEquiv h).map_eq_zero_iff
  rw [spanMap_eq_map]
  ext m
  constructor
  · rintro ⟨m,hm,rfl⟩
    exact (k m).mpr hm
  · intro hm
    obtain ⟨m,rfl⟩ := (M.act_bij (h.push u)).2 m
    exact ⟨m,(k m).mp hm,rfl⟩


lemma grass_motion_iso (v : (pull u).obj M ⟶ N)
    (i : (QC.pull t).obj (Q M.val r) ≅ N.val)
    (e : (QC.pull t).map (q _ _) ≫ i.hom = v.hom) :
    ∃ j : (pull (grass_motion v i e).map).obj (M.grassQ r) ≅ N, j.hom.hom = i.hom :=
  quotient_iso ((pull (grass_motion v i e).map).map (M.grassProj r))
    (by intro _ y; exact surjective_q M.val r (t.app y)) v i e

variable {f : Y ⟶ X}

lemma grass_motion_lift (u : GD.Map H G f) (hN : N.val.HasRank r)
    (v : (pull u).obj M ⟶ N) (hv : QC.Surjective v.hom) :
    (M.grassAction r).Motion (lift f M.val hN v.hom hv) u :=
  grass_motion v _ (liftIso_hom ..)

end EQC
end OAI.NumberTheory.Langlands.AG
