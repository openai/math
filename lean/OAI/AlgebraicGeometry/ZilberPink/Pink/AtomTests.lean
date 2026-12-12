module

public import OAI.AlgebraicGeometry.ZilberPink.Pink.RelativeKernel
public import OAI.AlgebraicGeometry.ZilberPink.Pink.PrimeSeed
public import OAI.AlgebraicGeometry.ZilberPink.Pink.Shear

/-!
# Testing by atoms
-/

@[expose] public section
noncomputable section

namespace OAI.AlgebraicGeometry.ZilberPink.Pink

open OAI.NumberTheory.Transcendence Groups Matrix Set PointedDomain Hodge

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Availability of a class of target seats as in `Atoms`. -/
structure AtomFamily (P : PointedDomain → Prop) : Prop where
  prime (m) : m.Prime → P m
  jac (S : Shear) : ∃ m, P m ∧ S.Realized m
  pair {m n} : P m → P n → P (m.pair n)

variable {m : PointedDomain} {P : PointedDomain → Prop} {x : m.dom} {X : m.P.lie}

/-- A direction in every relative negative MT kernel. -/
def Mute (P : PointedDomain → Prop) (x : m.dom) (X : m.P.lie) :=
  ∀ n, P n → ∀ y, X ∈ (m.h x).hush (n.h y)

lemma Mute.unipRad (h : Mute P x X) (p : AtomFamily P) (b : X ∈ black x) :
    X ∈ m.P.unipRad.skin := by
  apply (m.h x).adj.internal.mem_of_proj
  intro i
  by_cases z : i = (0,0)
  · rw [(m.h x).adj.internal.proj_eq_zero_of_mem_part b (by simp [z])]
    exact zero_mem _
  by_contra w
  obtain ⟨n,f,r,e,t⟩ := (m.D.varnish x.val).detect_prime (m.D.frost x.val) z
    ((m.h x).adj.internal.proj_mem i X) w
  have q (s) : n.h n.pt s = f (m.h x s) := by rw [e]; rfl
  have k : f.d.toLinearMap X = 0 :=
    (m.h x).hush_ker _ f q (h n (p.prime _ r) n.pt)
  exact t (((m.h x).adj.internal.proj_natural (n.h n.pt).adj.internal
    ((m.h x).map_adj_piece f _ q) i X).symm.trans (by rw [k,map_zero]))

/-- Kill all nonzero directions / no relative kernel. -/
def Test (P : PointedDomain → Prop) :=
  ∀ m : PointedDomain, ∀ x, ∃ n, P n ∧ ∃ y, (m.h x).hush (n.h y) = ⊥

lemma AtomFamily.test (p : AtomFamily P) (e : ∃ m, P m)
    (k : ∀ m : PointedDomain, ∀ x X, Mute P x X → X ∈ m.P.unipRad.skin → X = 0) : Test P := by
  intro m x
  obtain ⟨b,v⟩ := e
  obtain ⟨_,⟨n,r,y,rfl⟩,u⟩ := wellFounded_lt.has_min
    {L | ∃ n, P n ∧ ∃ y, (m.h x).hush (n.h y) = L} ⟨_,b,v,b.pt,rfl⟩
  refine ⟨n,r,y,bot_unique ?_⟩
  intro X hx
  have h : Mute P x X := by
    intro a t z
    let w := pairPt y z
    have s := (m.h x).hush_mono _ _ _ ((n.left a).hue w)
    have l := u _ ⟨_,p.pair r t,w,rfl⟩
    exact (m.h x).hush_mono _ _ _ ((n.right a).hue w)
      ((s.eq_of_not_lt l).ge hx)
  exact k m x X h (h.unipRad p ((m.h x).hush_tone _ hx).2)

lemma Test.pair {Q : PointedDomain → Prop} (t : Test P) (a : PointedDomain) (h : ∀ m, P m → Q (m.pair a)) :
    Test Q := by
  intro m x
  obtain ⟨n,r,y,w⟩ := t m x
  exact ⟨_, h n r, pairPt y a.pt, bot_unique
    (((m.h x).hush_mono _ _ _ ((n.left a).hue (pairPt y a.pt))).trans w.le)⟩
