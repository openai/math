module

public import OAI.NumberTheory.Langlands.AG.Bend.Space
public import OAI.NumberTheory.Langlands.AG.EStamp
public import OAI.NumberTheory.Langlands.AG.GD.Action
public import OAI.NumberTheory.Langlands.AG.GD.GDRestrict

/-!
# Equivariant deformation
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.AG

namespace Bend

open Space

variable {k : Type} [Field k]
variable {X Y : Space k} {A B : CommAlgCat.{0} k}

variable {G : GD X} {H : GD Y} (s : EStamp G)

abbrev V := D s.stamp
abbrev W := Z s.stamp

variable {a : G.arr A}

lemma act_atForm {x y : X A} (h : G.Edge a x y) :
    s.L.dual.sheaf.act h (atForm s.stamp x) = atForm s.stamp y := by
  apply QC.happ_ext (E := s.L.val.bund) (N := QC.unit X)
  intro m
  obtain ⟨n, rfl⟩ := (s.L.sheaf.act_bij h).2 m
  exact (EQC.happ_act s.L.bund (EQC.unit G) h (atForm s.stamp x) n).trans
    (s.e.app_act h n).symm

def act (a : G.arr A) (v : V s A) (h : G.src.app a = x _ v) : V s A :=
  let e : G.Edge a (x _ v) (G.tgt.app a) := ⟨h, rfl⟩
  mk _ (G.tgt.app a) (t _ v) (s.L.dual.sheaf.act e (w _ v))
    (((map_smul _ (t _ v) (w _ v)).symm.trans (congrArg (s.L.dual.sheaf.act e) (law _ v))).trans
      (act_atForm s e))

lemma act_eq {u v : V s A} (e : G.Edge a (x _ u) (x _ v)) (et : t _ u = t _ v)
    (ew : s.L.dual.sheaf.act e (w _ u) = w _ v) : act s a u e.src = v := by
  rcases v with ⟨⟨⟨x,t⟩,w⟩,_⟩
  have ex : G.tgt.app a = x := e.tgt
  change _ = t at et
  subst x t
  exact Subtype.ext (congrArg (Sigma.mk _) ew)

def action : G.Action (root s.stamp) where
  act := act s
  app_act _ _ _ := rfl
  act_map φ a u h :=
    let e : G.Edge a (x _ u) (G.tgt.app a) := ⟨h, rfl⟩
    act_eq s (e.map φ) rfl
      (s.L.dual.sheaf.map_act φ e _ rfl rfl rfl (w _ u)).symm
  act_id y u h := by
    simp only [GD.src_id] at h
    subst y
    exact act_eq s (G.edge_id _) rfl (s.L.dual.sheaf.act_id _)
  act_comp a b u h ha :=
    let e : G.Edge a (x _ u) (G.tgt.app a) := ⟨ha, rfl⟩
    let f : G.Edge b (G.tgt.app a) (G.tgt.app b) := ⟨h.symm, rfl⟩
    act_eq s (e.comp f) rfl
      (s.L.dual.sheaf.act_act e f _ rfl (w _ u)).symm

abbrev GDV := (action s).gd

def pole : EStamp (GDV s) where
  L := s.L.pull (action s).map
  e := ⟨(stamp s.stamp).e, by
    rintro A u v a ⟨rfl, rfl⟩ n
    exact EQC.happ_act s.L.bund (EQC.unit G)
      (show G.Edge a.val.1 _ _ from ⟨a.property, rfl⟩) (w _ a.val.2) n⟩

/-- Map to the action groupoid for equivariant morphism. -/
def frame {f : Y ⟶ X} (m : H.Map G f) (v : Y ⟶ V s) (ef : v ≫ root _ = f)
    (eqv : ∀ {A} (a : H.arr A) h,
      act s (m.arr.app a) (v.app (H.src.app a)) h = v.app (H.tgt.app a)) :
    H.Map (GDV s) v where
  arr := pb.lift m.arr (H.src ≫ v) (by ext; rw [Category.assoc, ef]; exact m.src _)
  src _ := rfl
  tgt a := eqv a (by subst f; exact m.src a)
  comp a _ _ := Subtype.ext (Prod.ext (m.comp ..)
    (congrArg v.app (H.src_comp a _ _)))

def atEnd : G.Map (GDV s) (one s.stamp) :=
  frame s (GD.refl G) _ rfl fun _ _ => act_eq s ⟨rfl, rfl⟩ rfl (act_atForm s _)

lemma pull_atEnd : (pole s).pull (atEnd s) = s := rfl

abbrev GDW := (GDV s).restrict (start s.stamp).ι
abbrev atStart : (GDW s).Map (GDV s) (start s.stamp).ι := (GDV s).restrictMap _
abbrev initial := (pole s).pull (atStart s)

end Bend
end OAI.NumberTheory.Langlands.AG
