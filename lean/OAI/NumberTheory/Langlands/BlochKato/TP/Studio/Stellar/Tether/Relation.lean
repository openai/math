module

public import Mathlib.Algebra.Exact.Basic

/-!
# Diagrams of linear relations

Generic chases for the relation part of the Catalyst argument.
Only subtraction and exactness needed here.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.TP.Studio

namespace Stellar

open Function

/-- An additive relation on P and X equipped with designated parts ("dot"). -/
structure Tether where
  P : Type
  X : Type
  [pg : AddCommGroup P]
  [xg : AddCommGroup X]
  dotP : P → Prop
  dotX : X → Prop
  link : P → X → Prop
  sub {a b c d} : link a b → link c d → link (a-c) (b-d)

namespace Tether

attribute [instance] pg xg

def Good (S : Tether) := ∀ ⦃a b⦄, S.link a b → S.dotP a ∧ S.dotX b

def Joint (S : Tether) := ∀ ⦃a b⦄, S.link a b → (a = 0 ↔ b = 0)

structure Cover (S : Tether) : Prop where
  p : ∀ a, S.dotP a → ∃ b, S.link a b
  x : ∀ b, S.dotX b → ∃ a, S.link a b

def Iso (S : Tether) := S.Joint ∧ S.Cover

lemma Joint.eq {S : Tether} (h : S.Joint) {a b c d} (h1 : S.link a b) (h2 : S.link c d) :
    a = c ↔ b = d := by
  simpa only [sub_eq_zero] using h (S.sub h1 h2)

/-- Compatibility with the dot parts (including lifting when in the range). -/
structure Net {A B : Type} [Zero A] [Zero B] (s : A → Prop) (t : B → Prop) (f : A → B) : Prop where
  zero : f 0 = 0
  maps {a} : s a → t (f a)
  lift {b} : t b → (∃ a, f a = b) → ∃ a, s a ∧ f a = b

structure Edge (S T : Tether) where
  p : S.P → T.P
  x : S.X → T.X
  pnet : Net S.dotP T.dotP p
  xnet : Net S.dotX T.dotX x
  send {a b} : S.link a b → T.link (p a) (x b)

private lemma Net.kernel {A B : Type} [Zero A] [Zero B] {s t} {f : A → B}
    (h : Net s t f) (hi : Injective f) {a} : f a = 0 ↔ a = 0 := by
  rw [← h.zero, hi.eq_iff]

def refl (S : Tether) : S.Edge S where
  p := id
  x := id
  pnet := ⟨rfl, id, fun h _ => ⟨_,h,rfl⟩⟩
  xnet := ⟨rfl, id, fun h _ => ⟨_,h,rfl⟩⟩
  send h := h

namespace Edge

variable {S T U : Tether}

/-- Onto on both sides. -/
def Onto (f : S.Edge T) := Surjective f.p ∧ Surjective f.x

/-- Surjective on the relation. -/
def Back (f : S.Edge T) :=
  ∀ ⦃a b⦄, T.link a b → ∃ c d, S.link c d ∧ f.p c = a ∧ f.x d = b

/-- Images of dot elements covered. -/
structure Hit (f : S.Edge T) : Prop where
  p : ∀ a, S.dotP a → ∃ b, T.link (f.p a) b
  x : ∀ b, S.dotX b → ∃ a, T.link a (f.x b)

theorem hit (f : S.Edge T) (h : S.Cover) : f.Hit where
  p a ha := by
    obtain ⟨_,k⟩ := h.p a ha
    exact ⟨_,f.send k⟩
  x b hb := by
    obtain ⟨_,k⟩ := h.x b hb
    exact ⟨_,f.send k⟩

theorem hit_through (f : S.Edge U) (i : S.Edge T) (j : T.Edge U)
    (hp : ∀ a, f.p a = j.p (i.p a)) (hx : ∀ b, f.x b = j.x (i.x b))
    (h : T.Cover) : f.Hit where
  p a ha := by rw [hp]; exact (j.hit h).p _ (i.pnet.maps ha)
  x b hb := by rw [hx]; exact (j.hit h).x _ (i.xnet.maps hb)

theorem cover (f : S.Edge T) (he : f.Onto) (h : S.Cover) : T.Cover where
  p a ha := by
    obtain ⟨c,hc,rfl⟩ := f.pnet.lift ha (he.1 _)
    exact (f.hit h).p c hc
  x b hb := by
    obtain ⟨d,hd,rfl⟩ := f.xnet.lift hb (he.2 _)
    exact (f.hit h).x d hd

theorem iso_iff (f : S.Edge T) (hr : f.Back) (hp : Bijective f.p) (hx : Bijective f.x) :
    S.Iso ↔ T.Iso := by
  constructor
  · rintro ⟨u,v⟩
    refine ⟨?_, f.cover ⟨hp.2,hx.2⟩ v⟩
    intro a b h
    obtain ⟨_,_,k,rfl,rfl⟩ := hr h
    rw [f.pnet.kernel hp.1, f.xnet.kernel hx.1]
    exact u k
  · rintro ⟨u,v⟩
    refine ⟨?_,?_,?_⟩
    · intro a b h
      rw [← f.pnet.kernel hp.1, ← f.xnet.kernel hx.1]
      exact u (f.send h)
    · intro a ha
      obtain ⟨_,k⟩ := v.p _ (f.pnet.maps ha)
      obtain ⟨_,_,g,e,_⟩ := hr k
      rw [← hp.1 e]
      exact ⟨_,g⟩
    · intro b hb
      obtain ⟨_,k⟩ := v.x _ (f.xnet.maps hb)
      obtain ⟨_,_,g,_,e⟩ := hr k
      rw [← hx.1 e]
      exact ⟨_,g⟩

variable {M S' M' : Tether}

def ExactPair (i : S.Edge M) (q : M.Edge T) : Prop :=
  Exact i.p q.p ∧ Exact i.x q.x

/--
Suppose we have a commuting diagram with exact rows on P and on X:

    S  → M  → T
    ↓    ↓    =
    S' → M' → T

If M' is joint, dot elements are hit on the left, and the upper right arrow
is surjective on links, then T is joint.
-/
theorem descend (i : S.Edge M) (q : M.Edge T) (f : S.Edge S') (g : M.Edge M')
    (i' : S'.Edge M') (q' : M'.Edge T)
    (ip : ∀ a, g.p (i.p a) = i'.p (f.p a))
    (ix : ∀ b, g.x (i.x b) = i'.x (f.x b))
    (qp : ∀ a, q.p a = q'.p (g.p a))
    (qx : ∀ b, q.x b = q'.x (g.x b))
    (ex : i.ExactPair q) (ex' : i'.ExactPair q')
    (gd : M.Good) (lift : q.Back) (joint : M'.Joint) (got : f.Hit) :
    T.Joint := by
  intro u v huv
  obtain ⟨a,b,h,rfl,rfl⟩ := lift huv
  obtain ⟨ha,hb⟩ := gd h
  constructor
  · intro e
    obtain ⟨c,hc,rfl⟩ := i.pnet.lift ha ((ex.1 _).mp e)
    obtain ⟨d,hd⟩ := got.p c hc
    rw [qx, (joint.eq (g.send h) (i'.send hd)).mp (ip c)]
    exact (ex'.2 _).mpr ⟨d,rfl⟩
  · intro e
    obtain ⟨d,hd,rfl⟩ := i.xnet.lift hb ((ex.2 _).mp e)
    obtain ⟨c,hc⟩ := got.x d hd
    rw [qp, (joint.eq (g.send h) (i'.send hc)).mpr (ix d)]
    exact (ex'.1 _).mpr ⟨c,rfl⟩

theorem cokernel (i : S.Edge M) (q : M.Edge T) (ex : i.ExactPair q)
    (gd : M.Good) (lift : q.Back) (onto : q.Onto) (m : M.Iso) (s : S.Cover) :
    T.Iso :=
  ⟨descend i q (refl S) (refl M) i q
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    ex ex gd lift m.1 ((refl S).hit s), q.cover onto m.2⟩

end Edge
end Tether
end Stellar

end OAI.NumberTheory.Langlands.BlochKato.TP.Studio
