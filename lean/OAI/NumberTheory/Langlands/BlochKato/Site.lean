module

public import OAI.NumberTheory.Langlands.BlochKato.Kit

/-!
# Ordinary sites in the P9 workshop

For each slot, a localized interaction geometry. Placement realizes
local references as points in the corresponding room (when the slot
has positive mass). For the remote sites, we can also characterize
the range of this realization: pool points satisfying support and
parallelism.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open Section ArithmeticIntersections.Packet Mark Lab EN

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]

namespace Cart

variable (C : Cart F) (R : Scope F.Generic F.Model)

/-- Local heat line. -/
@[expose] def bar (s : Set Wire) (a : ℝ) : R.Room := R.sun (C.amb.line s a).val

/-- Room points parallel to the register heat. -/
@[expose] def Level (s : Set Wire) (y : R.Room) : Prop :=
  ∀ a, pairing y (C.bar R s a) + pairing y (C.bar R s (-a)) = 0

/-- Local geometry, interaction and placement realization. -/
structure Site where
  H : Geo finiteKit
  J : Interaction C.X H
  hall {A : Lab finiteKit} : Place A → State H A → R.Room

instance : Nonempty (C.Site R) := ⟨⟨C.X,.id _,fun _ _ => 0⟩⟩

namespace Site

variable {C R} (S : C.Site R)

structure Realizes : Prop where
  value {A : Lab finiteKit} (p : Place A) (x y) : R.J (C.draw p x) (S.hall p y) = S.J x y
  dist {A : Lab finiteKit} (p : Place A) (y z) : dist (S.hall p y) (S.hall p z) = dist y z
  zero {A : Lab finiteKit} (p : Place A) : S.hall p 0 = 0
  on {A : Lab finiteKit} (p : Place A) (y) : On p.wires (S.hall p y)
  level {A : Lab finiteKit} (p : Place A) (y) : C.Level R p.wires (S.hall p y)
  rank {A : Lab finiteKit} (p : Place A) (y) : rk (S.hall p y) = 0
  tone {A : Lab finiteKit} (p : Place A) (t : Tone A) :
    S.hall p (t.state S.H) = R.sun (C.draw p (t.state C.X))
  sends {A : Lab finiteKit} {p q : Place A} {c : Circuit} (h : p.Sends q c) (y) :
    c • S.hall p y = S.hall q y
  push {A A' : Lab finiteKit} (p : Place A') (e : Gate A A') (y) :
    S.hall p (push e y) = S.hall (p.trans e.toEquiv.symm) y

structure Sound : Prop where
  law : S.J.Law
  swap : Swap S.H

structure Covers (P : R.Pool) : Prop extends S.Realizes, S.Sound where
  mem {A : Lab finiteKit} (p : Place A) (y) : S.hall p y ∈ P.set
  tens {A A' : Lab finiteKit} (p : Place A) (q : Place A') (h) (x y) :
    S.hall (p.prod q h) (x ⊗ₑ y) = P.tensor (S.hall p x) (S.hall q y)
  surj {A : Lab finiteKit} (p : Place A) {y} :
    y ∈ P.set → Holds p.wires y → C.Level R p.wires y → ∃ z, S.hall p z = y

/-- Required on an ordinary slot, even of mass zero. -/
structure Works {i} {d} (T : C.Site (F.axisScope d F.free i)) : Prop extends T.Sound where
  pos (hd : 0 ≤ d) (h : 0 < B.D.deg d i) : T.Realizes

end Site

end Cart

namespace Kit

variable (K : Kit F)

/-- Ordinary sites. -/
def site (i d) : K.toCart.Site (F.axisScope d F.free i) := Classical.epsilon Cart.Site.Works

/-- Remote sites. -/
def farSite (i p) : K.toCart.Site (F.farScope i p) :=
  Classical.epsilon fun S => S.Covers (K.small i p)

theorem site_works (i d) (h : ∃ S : K.toCart.Site (F.axisScope d F.free i), S.Works) :
    (K.site i d).Works := Classical.epsilon_spec h

theorem farSite_covers (i p)
    (h : ∃ S : K.toCart.Site (F.farScope i p), S.Covers (K.small i p)) :
    (K.farSite i p).Covers (K.small i p) := Classical.epsilon_spec h

@[expose] section

abbrev H (i d) := (K.site i d).H

abbrev J (i d) : Interaction K.X (K.H i d) := (K.site i d).J

abbrev remote : Remote B K.X where
  finite := K.finite
  H i p := (K.farSite i p).H
  J i p := (K.farSite i p).J

abbrev hall (i d) {A : Lab finiteKit} (w : Place A) :
    State (K.H i d) A → (F.axisScope d F.free i).Room :=
  (K.site i d).hall w

abbrev far (i p) {A : Lab finiteKit} (w : Place A) :
    State (K.remote.H i p) A → (F.farScope i p).Room :=
  (K.farSite i p).hall w

end

/-- Site constructor theorem. -/
class SiteAPI : Prop where
  exists_site {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
      {B : Surface G} {F : Fam B.D} [Scene F] [Gates F]
      {K : Kit F} (h : K.Basic) :
    (∀ i d, (K.site i d).Works) ∧ (∀ i p, (K.farSite i p).Covers (K.small i p))

variable {K} [SiteAPI]

theorem Basic.site (h : K.Basic) : ∀ i d, (K.site i d).Works :=
  (SiteAPI.exists_site h).1

theorem Basic.far (h : K.Basic) : ∀ i p, (K.farSite i p).Covers (K.small i p) :=
  (SiteAPI.exists_site h).2

end Kit

end OAI.NumberTheory.Langlands.BlochKato
