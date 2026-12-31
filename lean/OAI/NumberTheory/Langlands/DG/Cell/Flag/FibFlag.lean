module

public import OAI.NumberTheory.Langlands.DG.Weak
public import OAI.NumberTheory.Langlands.DG.Restrict
public import OAI.NumberTheory.Langlands.DG.DuoInject

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.DG

namespace Cell

open Shape

variable {K : Shape}


open CategoryTheory Diag

variable {L : Shape} {C : DGCat} {D : DGCat} {F : Strict C D}
  {r : L.Hom K}

/-- A based isomorphism with chosen cycle. -/
structure Flag (C : DGCat) where
  src : C.Obj
  tgt : C.Obj
  u : C.Z src tgt
  iso : IsIso (C.π u)

namespace Flag

theorem ext {A B : Flag C} (s : A.src = B.src) (t : A.tgt = B.tgt) (e : A.u ≍ B.u) :
    A = B := by
  cases A; cases B
  cases s; cases t; cases e
  rfl

theorem u_heq {A B : Flag C} (e : A = B) : A.u ≍ B.u := by cases e; rfl

def refl (x : C.Obj) : Flag C :=
  ⟨x,x,C.zid x,show IsIso (𝟙 x) by infer_instance⟩

def go (F : Strict C D) (A : Flag C) : Flag D :=
  ⟨F.obj A.src,F.obj A.tgt,F.zmap A.u,by
    rw [← F.h_map_π]; have := A.iso; infer_instance⟩

theorem go_go {E : DGCat} (G : Strict D E) (F : Strict C D) (A : Flag C) :
    go G (go F A) = go (G.comp F) A := rfl

def Lifts (F : Strict C D) : Prop :=
  ∀ x (B : Flag D), F.obj x = B.src → ∃ A : Flag C, A.src = x ∧ go F A = B

theorem lifts (h : F.Fib) : Lifts F := by
  rintro x ⟨_,y,v,hv⟩ rfl
  obtain ⟨z,u,hu,e,t⟩ := h.lift v hv
  exact ⟨⟨x,z,u,hu⟩,rfl,ext rfl e t⟩

theorem fib (s : ∀ X Y, Function.Surjective (@F.map X Y)) (h : Lifts F) : F.Fib := by
  refine ⟨s, ?_⟩
  intro x y v hv
  obtain ⟨A,rfl,e⟩ := h x ⟨_,y,v,hv⟩ rfl
  exact ⟨A.tgt,A.u,A.iso,congrArg tgt e,u_heq e⟩

def atPt (A : Flag (K ⤇ C)) (i : K.Obj) : Flag C := go (vert C i) A

theorem at_post (F : Strict C D) (A : Flag (K ⤇ C)) (i) :
    atPt (go (F.post K) A) i = go F (atPt A i) := by
  rw [atPt,atPt,go_go,go_go,F.vert_post]

theorem at_pull (r : L.Hom K) (A : Flag (K ⤇ C)) (i) :
    atPt (go (r.pull C) A) i = atPt A (r.obj i) := by
  rw [atPt,go_go,r.vert_pull]
  rfl

theorem realize_at {x} (A : Flag C) (s : x = A.src) :
    ∃ (v : C.Z x A.tgt) (i : IsIso (C.π v)), mk x A.tgt v i = A := by
  subst x
  exact ⟨A.u,A.iso,rfl⟩

theorem extend_at {I J : Type} (r : I → J) (m : Function.Injective r)
    (h : F.Fib) (z : J → C.Obj) (A : I → Flag C) (B : J → Flag D)
    (a : ∀ i, z (r i) = (A i).src) (b : ∀ j, F.obj (z j) = (B j).src)
    (w : ∀ i, go F (A i) = B (r i)) :

    ∃ (x : J → C.Obj) (v : ∀ j, C.Z (z j) (x j)) (u : ∀ j, IsIso (C.π (v j))),
      (∀ i, mk _ _ (v (r i)) (u _) = A i) ∧
      (∀ j, go F (mk _ _ (v j) (u _)) = B j) := by
  let S j := { T : Flag C // T.src = z j ∧ go F T = B j }
  have hn j : Nonempty (S j) := by
    obtain ⟨T,hT⟩ := lifts h (z j) (B j) (b j)
    exact ⟨⟨T,hT⟩⟩
  obtain ⟨y,ey⟩ := section_extend m S (fun i => ⟨A i,(a i).symm,w i⟩)
  choose v u e using fun j => realize_at (y j).1 (y j).2.1.symm
  exact ⟨_,v,u,fun i => (e _).trans (congrArg Subtype.val (ey i)),
    fun j => by rw [e]; exact (y j).2.2⟩

def Diamond (r : L.Hom K) (F : Strict C D) : Prop :=
  ∀ (g : Diag K C) (A : Flag (L ⤇ C)) (B : Flag (K ⤇ D)),
    (r.pull C).obj g = A.src → (F.post K).obj g = B.src →
    go (F.post L) A = go (r.pull D) B →
    ∃ T : Flag (K ⤇ C), g = T.src ∧ go (r.pull C) T = A ∧ go (F.post K) T = B

end Flag

end Cell
end OAI.NumberTheory.Langlands.DG
