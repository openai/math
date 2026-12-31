module

public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cosimp
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Cx.Edge

/-! # Relative coaugmentation criterion -/

@[expose] public section

noncomputable section

namespace OAI.AlgebraicGeometry.Langlands.EtaleTheory

open Cx Function

namespace Cx

/-- Acyclic by ordinary exactness, incl. degree zero. -/
structure PureRow (A : Cx) : Prop where
  zero (x) : A.d 0 x = 0 → x = 0
  succ (n x) : A.d (n+1) x = 0 → ∃ y, A.d n y = x

lemma pureRow_iff (A : Cx) : PureRow A ↔ A.Acyclic := by
  constructor
  · intro h n
    refine ⟨fun x y => sub_eq_zero.mp ?_⟩
    generalize x-y = z
    induction z using Cx.induction with
    | cls a ha =>
      cases n with
      | zero => obtain rfl := h.zero _ ha; apply cls_zero
      | succ n => obtain ⟨_,rfl⟩ := h.succ _ _ ha; apply cls_d
  · intro h
    exact ⟨fun x hx => A.eq_zero_of_cls ((h _).allEq (A.cls x hx) 0),
      fun n x hx => A.exact_of_cls ((h _).allEq (A.cls x hx) 0)⟩

/-- Termwise surjective with acyclic kernel. -/
structure Hom.ClearRow {A B : Cx} (f : A.Hom B) : Prop where
  surj (n) : Surjective (f.f n)
  zero (x) : f.f 0 x = 0 → A.d 0 x = 0 → x = 0
  succ (n x) : f.f (n+1) x = 0 → A.d (n+1) x = 0 →
    ∃ y, f.f n y = 0 ∧ A.d n y = x

end Cx

namespace CoAb

/-- All levels complex. -/
def trail (A : CoAb) : Cx := ⟨A.X,A.alt,A.alt_alt⟩

def trailMap (A B : CoAb) (f : ∀ n, A.X n →+ B.X n)
    (h : ∀ {m n} (α : Δ m n) x, B.map α (f m x) = f n (A.map α x)) :
    A.trail.Hom B.trail := ⟨f,A.alt_naturality B f h⟩

lemma pure_aug {A : CoAb} (h : PureRow A.trail) : A.aug.QI := by
  apply Cx.qi_augment
  · apply (injective_iff_map_eq_zero _).mpr
    exact fun x e => h.zero _ ((A.alt_zero x).trans e)
  · intro x hx
    obtain ⟨y,hy⟩ := h.succ 0 x hx
    exact ⟨y,(A.alt_zero y).symm.trans hy⟩
  · exact fun i x => h.succ (i+1) x

end CoAb

namespace CoCx.Hom

variable {A B C D : CoCx} (f : A.Hom B)

def trail (j : ℕ) :=
  (A.row j).trailMap (B.row j) (fun n => (f.hom n).f j) (fun α => f.comm α j)

/-- Edge map on coaugmentations. -/
def startEdge := Edge.mk _ _ (f.hom 0)

def totalEdge := Edge.mk _ _ f.total

def stairEdge : f.startEdge.Map f.totalEdge := ⟨A.aug,B.aug,f.total_aug⟩

lemma stair_iff (g : C.Hom D) (u : A.Hom C) (v : B.Hom D)
    (h : ∀ n i x, (g.hom n).f i ((u.hom n).f i x) = (v.hom n).f i ((f.hom n).f i x))
    (a : ∀ n, (u.hom n).QI)
    (b : ∀ n, (v.hom n).QI) : f.stairEdge.Q ↔ g.stairEdge.Q := by
  let s : f.startEdge.Map g.startEdge := ⟨_,_,h 0⟩
  let t : f.totalEdge.Map g.totalEdge :=
    ⟨u.total,v.total,fun i x => funext fun k => h _ _ (x k)⟩
  exact Edge.Comm.iff (s:=s) (t:=t) ⟨u.total_aug,v.total_aug⟩ (Edge.Map.qi (a 0) (b 0))
    (Edge.Map.qi (u.total_qi fun _ => a _) (v.total_qi fun _ => b _))

def web : CoCx where
  c n := (f.hom n).kerCx
  map {m n} α := {
    f i := (((A.map α).f i).domRestrict _).codRestrict _ (by
      intro x
      change (f.hom n).f i ((A.map α).f i x.val) = 0
      rw [← f.comm, show (f.hom m).f i x.val = 0 from x.2,map_zero])
    comm _ _ := Subtype.ext ((A.map α).comm ..)
  }
  map_id _ _ _ := Subtype.ext (A.map_id ..)
  map_comp _ _ _ _ := Subtype.ext (A.map_comp ..)

def webIn : f.web.Hom A where
  hom n := (f.hom n).kerIncl
  comm _ _ _ := rfl

lemma web_ses (h : ∀ n i, Surjective ((f.hom (n+1)).f i)) :
    SES f.webIn.total f.total := by
  refine Bix.total_ses (fun n i => ⟨fun _ _ => Subtype.ext,fun x => ⟨?_,?_⟩,h n i⟩)
  · exact fun hx => ⟨⟨x,hx⟩,rfl⟩
  · rintro ⟨x,rfl⟩; exact x.2

lemma clear_aug (j) (h : (f.trail j).ClearRow) : (f.web.row j).aug.QI := by
  apply CoAb.pure_aug
  refine ⟨fun x hx => ?_,fun n x hx => ?_⟩
  · refine Subtype.ext (h.zero _ x.2 ?_)
    have e := (f.webIn.trail j).comm 0 x
    rw [hx,map_zero] at e
    exact e
  · have e := (f.webIn.trail j).comm _ x
    rw [hx,map_zero] at e
    obtain ⟨y,hy,w⟩ := h.succ n _ x.2 e
    exact ⟨⟨y,hy⟩,Subtype.ext (((f.webIn.trail j).comm n ⟨y,hy⟩).symm.trans w)⟩

lemma stair_q (h : ∀ j, (f.trail j).ClearRow) : f.stairEdge.Q := by
  have s := f.web_ses fun _ i => (h i).surj _
  apply Edge.Map.q_of_ker (fun i => (h i).surj 0) (fun i => (s i).surj)
  let k : f.web.total.Hom f.totalEdge.ker := {
    f i := (f.webIn.total.f i).codRestrict _ (fun x => s.comp x)
    comm _ _ := Subtype.ext (f.webIn.total.comm ..)
  }
  have hk : k.QI := by
    apply Cx.Hom.qi_of_bijective
    intro i
    refine ⟨fun _ _ e => (s i).inj (congrArg Subtype.val e),fun x => ?_⟩
    obtain ⟨y,hy⟩ := ((s i).exact x.val).mp x.2
    exact ⟨y,Subtype.ext hy⟩
  have e : f.stairEdge.ker = k.comp f.web.aug := by
    apply Cx.Hom.ext
    funext i
    exact AddMonoidHom.ext fun x => Subtype.ext (f.webIn.total_aug i x).symm
  rw [e]
  exact hk.comp (f.web.aug_qi fun j => f.clear_aug j (h j))

end CoCx.Hom
end OAI.AlgebraicGeometry.Langlands.EtaleTheory
