module
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Laws
public import OAI.NumberTheory.BSD.RADCOM.C06.Frame.Raw
public import OAI.NumberTheory.BSD.RADCOM.Cat.FullScale

@[expose] public section
namespace OAI.NumberTheory.BSD.RADCOM.SF

open Sheet

def Apart (i j : Set Pos) : Prop :=
  ∀ ⦃x⦄, x ∈ i → ∀ ⦃y⦄, y ∈ j → x.kind ≠ y.kind

variable {i j i' j' : Set Pos} {x y : Pos}

lemma Apart.symm (h : Apart i j) : Apart j i := fun _ hx _ hy => (h hy hx).symm

lemma Apart.mono (h : Apart i j) (a : i' ⊆ i) (b : j' ⊆ j) : Apart i' j' :=
  fun _ hx _ hy => h (a hx) (b hy)

lemma Apart.disjoint (h : Apart i j) : Disjoint i j :=
  Set.disjoint_left.mpr fun _ hi hj => h hi hj rfl

lemma Apart.disj (h : Apart i j) {p q : Finset Pos} (hp : (↑p : Set Pos) ⊆ i)
    (hq : (↑q : Set Pos) ⊆ j) : Disjoint p q :=
  Finset.disjoint_left.mpr fun _ hi hj => h (hp hi) (hq hj) rfl

lemma Apart.sw (h : Apart i j) (s : Sw (i ∪ j) x y) : Sw i x y ∨ Sw j x y := by
  rcases s with ⟨a|a,b|b,k⟩
  · exact .inl ⟨a,b,k⟩
  · exact (h a b k).elim
  · exact (h.symm a b k).elim
  · exact .inr ⟨a,b,k⟩

lemma Apart.add (h : Apart i j) {u v} (hu : Good i u) (hv : Good j v) :
    Good (i ∪ j) (u + v) := by
  obtain ⟨p,hp,hu⟩ := hu
  obtain ⟨q,hq,hv⟩ := hv
  exact (hu.add hv (h.disj hp hq)).good (by rw [Finset.coe_union]; exact Set.union_subset_union hp hq)

lemma apart_cloud {c d : Set ℕ} (h : Disjoint c d) : Apart (cloud c) (cloud d) := by
  intro x hx y hy k
  apply Set.disjoint_left.mp h hx
  rwa [Pos.copy_eq k]

namespace Frame
section
variable {T : Tower} {C : Sheet} [C.Linear KB] [C.Tensor] [C.Length]

structure Join (i j : Set Pos) (A B P : Frame T C) : Prop where
  apart : Apart i j
  left : A.Ready i
  right : B.Ready j
  ready : P.Ready (i ∪ j)
  obj {u v} : Good i u → Good j v → P.obj (u+v) = A.obj u * B.obj v
  map {u v u' v' s t} :
    Good i u → Good j v → Good i u' → Good j v' →
    s ∈ T.H (u'-u) → t ∈ T.H (v'-v) →
    P.map (u+v) (u'+v') (s*t) = A.map u u' s * B.map v v' t
  sw_left {x y : Pos} {u v} : Sw i x y → Good i u → Good j v →
    P.sw x y (u+v) = A.sw x y u * (B.obj v).id
  sw_right {x y : Pos} {u v} : Sw j x y → Good i u → Good j v →
    P.sw x y (u+v) = (A.obj u).id * B.sw x y v

variable {A B P : Frame T C}

lemma Join.mono (h : Join i j A B P) (a : i' ⊆ i) (b : j' ⊆ j) :
    Join i' j' A B P where
  apart := h.apart.mono a b
  left := h.left.mono a
  right := h.right.mono b
  ready := h.ready.mono (Set.union_subset_union a b)
  obj u v := h.obj (u.mono a) (v.mono b)
  map u v u' v' := h.map (u.mono a) (v.mono b) (u'.mono a) (v'.mono b)
  sw_left s u v := h.sw_left (s.mono a) (u.mono a) (v.mono b)
  sw_right s u v := h.sw_right (s.mono b) (u.mono a) (v.mono b)

lemma Join.obj_zero (h : Join i j A B P) : P.obj 0 = A.obj 0 * B.obj 0 := by
  simpa using h.obj .zero .zero

omit [C.Tensor] in
/-- Rank and gap conditions for the initial ready frame.
Diagonal test on single-kind patterns suffices. -/
structure Initial (i : Set Pos) (F : Frame T C) : Prop where
  ready : F.Ready i
  one : F.r 0 = 1
  diag (k : ℕ × Color) {p : Finset Pos} {A : HMat ℕ} :
    (↑p : Set Pos) ⊆ i → (∀ x ∈ p, x.kind = k) →
    A.PD (marks p) → A.Diagonal →
    F.r (A - base p) = ∏ x ∈ p, (A.diagonal x.b + A.diagonal x.a)
  gaps : ∃ δ, 0 < δ ∧ Gaps F.r i δ

end

/-- External products, functoriality and seed existence. -/
class JoinLaws (T : Tower) (C : Sheet) [C.Linear KB] [C.Tensor] [C.Length] : Prop where
  join {i j : Set Pos} {A B : Frame T C} :
    Apart i j → A.Ready i → B.Ready j → ∃ P, Join i j A B P
  weave {i j : Set Pos} {A B P A' B' P' : Frame T C} {S U : C.Ob} {f g} :
    Join i j A B P → Join i j A' B' P' →
    (A.tensor S).Ent i A' f → (B.tensor U).Ent j B' g →
    (P.tensor (S * U)).Ent (i ∪ j) P' (f * g ⊚ ((A.obj 0).id * (B.obj 0).swap S * U.id))
  initial : Seed T C → ∃ F : Frame T C, Initial (cloud {0}) F

class JoinTheory : Prop where
  build [UPTheory] (T : Tower) [T.Laws] (C : Sheet)
    [C.Ab] [C.Linear KB] [C.Tensor] [C.Rectangle] [C.Compatible KB] [C.Biexact]
    [C.Length] [C.ProductLength] [C.Complete] [C.FullScale] [C.Sat]
    [Laws T C] : JoinLaws T C

end Frame
end OAI.NumberTheory.BSD.RADCOM.SF
