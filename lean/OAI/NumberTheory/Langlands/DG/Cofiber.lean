module

public import OAI.NumberTheory.Langlands.DG.StrictProject
public import OAI.NumberTheory.Langlands.DG.ArrowDiag
public import OAI.NumberTheory.Langlands.DG.Tri
public import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.TriCat.TriAPI

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

/-! Strict cofiber via strict reflection in the subcategory of arrows with source zero. -/

namespace arrow

open CategoryTheory Limits Diag

variable {D : DGCat}

namespace Proj

abbrev S := vert D (K := arrow) false
abbrev T := vert D (K := arrow) true

def StrictLocal (w : Diag arrow D) : Prop := D.id (w.ob false) = 0

variable {x w : Diag arrow D}

theorem StrictLocal.zero_in (h : StrictLocal w)
    {A} (p : D.hom A (w.ob false)) : p = 0 := by
  rw [← D.id_comp p,h,map_zero]
  rfl

theorem StrictLocal.zero_out (h : StrictLocal w)
    {A} (p : D.hom (w.ob false) A) : p = 0 := by
  rw [← D.comp_id p,h,map_zero]

theorem StrictLocal.ext (h : StrictLocal w) {p q : (arrow ⤇ D).hom x w}
    (pt : T.map p = T.map q)
    (pe : eval p gen = eval q gen) : p = q :=
  arrowGraph.hom_ext (pair ((h.zero_in _).trans (h.zero_in _).symm) pt)
    (by rintro _ _ ⟨⟩; exact pe)

theorem StrictLocal.inj (h : StrictLocal x) (w : Diag arrow D) :
    Function.Injective (T.map (X := x) (Y := w)) :=
  fun _ _ e => arrowGraph.hom_ext
    (pair ((h.zero_out _).trans (h.zero_out _).symm) e)
    (by rintro _ _ ⟨⟩; exact (h.zero_out _).trans (h.zero_out _).symm)

theorem surj (x w : Diag arrow D) :
    Function.Surjective (T.map (X := x) (Y := w)) := by
  intro g
  induction g using Gr.induction with
  | add _ _ a b =>
    obtain ⟨p,rfl⟩ := a
    obtain ⟨q,rfl⟩ := b
    exact ⟨p+q,map_add ..⟩
  | pure n g hg =>
    obtain ⟨p,-,hp,-⟩ := arrowGraph.exists_hom (f := x) (g := w) n (pair 0 g) (fun _ => 0)
      (pair (Deg.zero _ _) hg) (fun _ => Deg.zero _ _)
    exact ⟨p,hp true⟩

variable (c : D.Cone x.arrZ) (Z : D.Obj)

abbrev out : Diag arrow D :=
  mkZ (0 : D.Z Z c.obj)

theorem exists_unit :
    ∃ u : (arrow ⤇ D).Z x (out c Z), T.zmap u = c.i ∧ eval u.1 gen = c.j := by
  let b : ∀ {i j}, ArrowEdge i j → D.hom (x.ob i) ((out c Z).ob j) :=
    by rintro _ _ ⟨⟩; exact c.j
  obtain ⟨u,h,e⟩ := arrowGraph.exists_z (f := x) (g := out c Z)
    (pair 0 c.i) b (by rintro _ _ ⟨⟩; exact c.j_deg) (by
      rintro _ _ ⟨⟩
      change (D.hom _ _).d c.j = _ - D.comp _ 0
      rw [map_zero,sub_zero]
      exact c.d_j)
  exact ⟨u,h true,e ArrowEdge.gen⟩

def unit := (exists_unit c Z).choose

theorem unit_t : T.zmap (unit c Z) = c.i := (exists_unit c Z).choose_spec.1

abbrev pre (p : (arrow ⤇ D).hom (out c Z) w) :=
  (arrow ⤇ D).comp p (unit c Z).val

theorem pre_t (p : (arrow ⤇ D).hom (out c Z) w) :
    T.map (pre c Z p) = D.comp (T.map p) c.i.val := by
  rw [pre,T.map_comp]
  exact congrArg _ (congrArg Subtype.val (unit_t c Z))

variable (h : StrictLocal (out c Z))
include h

theorem pre_e (p : (arrow ⤇ D).hom (out c Z) w) :
    eval (pre c Z p) gen = D.comp (T.map p) c.j := by
  rw [pre,eval_comp_arrow p (unit c Z).2.1 arrow_gen,
    h.zero_in ((vert D (K := arrow) false).map (unit c Z).1),map_zero,smul_zero,zero_add]
  exact congrArg _ (exists_unit c Z).choose_spec.2

def rebuild (p : (arrow ⤇ D).hom x w) :=
  D.comp (T.map p) c.p + D.comp (eval p gen) c.q

theorem rebuilt (p : (arrow ⤇ D).hom (out c Z) w) :
    rebuild c (pre c Z p) = T.map p := by
  rw [rebuild,pre_t,pre_e c Z h,D.assoc,D.assoc,← map_add,c.total,D.comp_id]

theorem bijective (l : StrictLocal w) : Function.Bijective (pre (w := w) c Z) := by
  constructor
  · intro p q e
    exact h.inj w (by rw [← rebuilt c Z h p,e,rebuilt c Z h])
  · intro p
    obtain ⟨q,e⟩ := surj (out c Z) w (rebuild c p)
    refine ⟨q,l.ext ?_ ?_⟩
    · rw [pre_t,e,rebuild,map_add,LinearMap.add_apply,D.assoc,D.assoc,
        c.pi,c.qi,D.comp_id,map_zero,add_zero]
    · rw [pre_e c Z h,e,rebuild,map_add,LinearMap.add_apply,D.assoc,D.assoc,
        c.pj,c.qj,map_zero,D.comp_id,zero_add]

end Proj

open Proj

def Local (x : Diag arrow D) : Prop := IsZero (x.ob false)

theorem projection (D : DGCat) [Stable D] :
    ∃ p : (arrow ⤇ D).Projection, ∀ x, Local (p.obj x) ∧
      D.Tri x.arr (atV (p.η x) true) := by
  obtain ⟨Z,z⟩ := Stable.zero (C := D)
  let p : (arrow ⤇ D).Projection :=
    { obj := fun x => out (D.cone x.arrZ) Z
      unit := fun _ => unit _ _
      bijective := fun _ _ => bijective _ _ z z }
  refine ⟨p,fun x => ⟨?_,?_⟩⟩
  · have t : D.zid Z = 0 := Subtype.ext z
    change IsZero Z
    rw [IsZero.iff_id_eq_zero,← D.π_zid,t,map_zero]
  · change D.Tri x.arr (D.π (T.zmap (unit (D.cone x.arrZ) Z)))
    rw [unit_t]
    exact DGCat.Cone.tri _

end arrow

namespace arrow

-- Reduces defeq cost for projections at this concrete shape
set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory Limits

variable (D : DGCat) [Stable D]

def projector : (arrow ⤇ D).Projection := (projection D).choose
@[instance_reducible]
def reflect : Strict (arrow ⤇ D) (arrow ⤇ D) := (projector D).strict

/-- Reflect an arrow into the full subcategory of arrows with source zero. -/
def η (x : Diag arrow D) : x ⟶ (reflect D).obj x := (projector D).η x

theorem nat_η {x y : Diag arrow D} (f : x ⟶ y) :
    f ≫ η D y = η D x ≫ (reflect D).h.map f :=
  (projector D).nat f

abbrev cod : Strict (arrow ⤇ D) D := vert D true

/-- Cofiber, as a strict functor. -/
@[instance_reducible]
def cofiber : Strict (arrow ⤇ D) D := (cod D).comp (reflect D)

def inc : (cod D).Trans (cofiber D) where
  app x := (cod D).zmap ((projector D).unit x)
  nat {_ _} f := ((cod D).map_comp _ _).symm.trans
    ((congrArg (cod D).map ((projector D).naturality f).symm).trans ((cod D).map_comp ..))

def ι : (cod D).h ⟶ (cofiber D).h := (inc D).h

variable {D} {x y : Diag arrow D}

theorem ι_app (x : Diag arrow D) :
    (ι D).app x = atV (η D x) true := rfl

theorem cofiber_tri (x : Diag arrow D) :
    D.triCat.tri x.arr ((ι D).app x) :=
  ((projection D).choose_spec x).2

theorem reflect_local (x : Diag arrow D) : Local ((reflect D).obj x) :=
  ((projection D).choose_spec x).1

theorem Local.iso (h : Local x) : IsIso ((ι D).app x) :=
  (cofiber_tri x).iso₂ h

theorem Local.iso_η (h : Local x) : IsIso (η D x) := by
  refine arrow.isIso ?_ h.iso
  unfold Local at h
  let a := h.iso (reflect_local x)
  rw [h.eq_of_src (atV (η D x) false) a.hom]
  infer_instance

theorem Local.universal (h : Local y) (x : Diag arrow D) :
    Function.Bijective (fun v : (reflect D).obj x ⟶ y => η D x ≫ v) :=
  (projector D).universal x y h.iso_η

theorem reflect_η (x : Diag arrow D) :
    (reflect D).h.map (η D x) = η D _ :=
  (projector D).map_η x

theorem cofiber_η (x : Diag arrow D) : IsIso ((cofiber D).h.map (η D x)) := by
  erw [cofiber,Strict.comp_h_map,reflect_η]
  exact (reflect_local x).iso

theorem map_η {E : TriCat} {H : (arrow ⤇ D).triCat ⥤ E}
    (h : TriCat.Exact H) (z : ∀ y : Diag arrow D, IsIso y.arr → IsZero (H.obj y))
    (x : Diag arrow D) : IsIso (H.map (η D x)) := by
  obtain ⟨y,_,t⟩ := (arrow ⤇ D).triCat.cone (η D x)
  exact (h t).iso₁ (z y ((cofiber_tri y).iso₁
    (((cofiber D).exact t).iso₁_iff.mp (cofiber_η x))))

private theorem compareAux {A E : Type*} [Category* A] [Category* E]
    (R : A ⥤ A) (u : ∀ x, x ⟶ R.obj x)
    (nat : ∀ {x y} (f : x ⟶ y), f ≫ u y = u x ≫ R.map f)
    (F G H : A ⥤ E) (α : F ⟶ G) (β : F ⟶ H)
    (i : ∀ x, IsIso (α.app (R.obj x))) (j : ∀ x, IsIso (β.app (R.obj x)))
    (g : ∀ x, IsIso (G.map (u x))) (h : ∀ x, IsIso (H.map (u x))) :
    ∃ e : G ≅ H, ∀ x, α.app x ≫ e.hom.app x = β.app x := by
  let b (P : A ⥤ E) (t : F ⟶ P)
      (i : ∀ x, IsIso (t.app (R.obj x))) (g : ∀ x, IsIso (P.map (u x))) :
      ∃ e : P ≅ R ⋙ F, ∀ x, t.app x ≫ e.hom.app x = F.map (u x) := by

    let a : P ≅ R ⋙ P := NatIso.ofComponents (fun x => (show P.obj x ≅ P.obj (R.obj x) from asIso (P.map (u x)))) (by
      intro x y f
      change P.map f ≫ P.map (u y) = P.map (u x) ≫ P.map (R.map f)
      rw [← P.map_comp,nat,P.map_comp])
    let b : R ⋙ F ≅ R ⋙ P := NatIso.ofComponents
      (fun x => (show F.obj (R.obj x) ≅ P.obj (R.obj x) from asIso (t.app (R.obj x)))) (fun f => t.naturality (R.map f))
    refine ⟨a ≪≫ b.symm,fun x => ?_⟩
    change t.app x ≫ P.map (u x) ≫ inv (t.app (R.obj x)) = _
    rw [← NatTrans.naturality_assoc,IsIso.hom_inv_id,Category.comp_id]
  obtain ⟨a,ha⟩ := b G α i g
  obtain ⟨b,hb⟩ := b H β j h
  refine ⟨a ≪≫ b.symm,fun x => ?_⟩
  change _ ≫ a.hom.app x ≫ b.inv.app x = _
  rw [← Category.assoc,ha,← hb, Category.assoc,b.hom_inv_id_app,Category.comp_id]

theorem compare {E : TriCat} {F : D.triCat ⥤ E} {H : (arrow ⤇ D).triCat ⥤ E}
    (f : TriCat.Exact F) (h : TriCat.Exact H)
    (α : (cod D).h ⋙ F ⟶ H)
    (t : ∀ x : Diag arrow D, E.tri (F.map x.arr) (α.app x)) :
    ∃ e : (cofiber D).h ⋙ F ≅ H,
      ∀ x, F.map ((ι D).app x) ≫ e.hom.app x = α.app x := by

  exact compareAux (reflect D).h (η D) (nat_η D) _ _ _
    (Functor.whiskerRight (ι D) F) α
    (fun x => (f (cofiber_tri _)).iso₂ (f.isZero (reflect_local x)))
    (fun x => (t _).iso₂ (f.isZero (reflect_local x)))
    (fun x => by have := cofiber_η x; exact F.map_isIso ((cofiber D).h.map (η D x)))
    (map_η h (fun y i => (t y).iso₁_iff.mp (F.map_isIso y.arr)))

end arrow
end OAI.NumberTheory.Langlands.DG
