module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air.Torque
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Rudder
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core

/-!
# Propulsion criterion along a clearance edge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air

open LatticeModifications Pair Illum Emission Supply DG Aero _root_.CategoryTheory PIT

variable [Serre.Available.{0}] [Db.Law]
    {F : Type} [Field F] [NumberField F]
    {g : Config F} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Evaluators K]

variable {A : Air g K} {e : A.Spool} {M : Type} {w : Coord g}
    {Y X : Galaxy g K} {q p : Pole g K}
    {b : Spark g} {a : Pilot q p} {s : Droit}

set_option backward.isDefEq.lazyProjDelta false


abbrev dialed (b : Spark g) (w : Coord g) (t : Fare g) :=
  channel b w (t.card.g + 1)

abbrev jump (A : Air g K) :=
  (A.f.years MainIdx).next mainU A.mode

private lemma unturn {m n l : A.Logs}
    {P : Portrait A M m w} {Q : Portrait A M n w} {R : Portrait A M l w}
    {u : A.DX m w ⟶ A.DX n w} {v : A.DY m w ⟶ A.DY n w}
    {u' : A.DX n w ⟶ A.DX l w} {v' : A.DY n w ⟶ A.DY l w}
    {u₂ : A.DX m w ⟶ A.DX l w} {v₂ : A.DY m w ⟶ A.DY l w}
    {c : Channel}
    (x : u ≫ u' = u₂) (y : v ≫ v' = v₂)
    (ix : IsIso u') (iy : IsIso v')
    (a : Turnover e c P R u₂ v₂) (b : Turnover e c Q R u' v') :
    Turnover e c P Q u v := by
  simpa only [← x,← y,Category.assoc,IsIso.hom_inv_id,Category.comp_id] using a.seq b.turn

namespace Broker.Sextant

variable {br : A.Broker b a M} (k : br.Sextant)
    {r u : Rig A.gov} {w' : Coord g}

abbrev Lights (t : Fare g) (w z : Coord g) (r : Rig A.gov) (P : Portrait A M r.m w) :=
  k.Allows t w z r.d r.m P.meal

/-- Can transfer between clearance seats in common basin z',
where buyer already has clearance in campaign z.
(Usually z=z'; except for initial leg, z=w.)
-/
def Propels (e : A.Spool) : Prop :=
  ∀ ⦃t w w' z z' r r' P P'⦄, k.Lights t w z r P → k.Lights t w' z' r' P' →
    Cruise a.v z' w r → w ≤ w' → z ≤ z' → Raise r r' →
    Turnover e (dialed b w t) P P'
      (A.jump w.lhs r.m w'.lhs r'.m) (A.jump w.rhs r.m w'.rhs r'.m)

variable {k} {z : Coord g} {t : Fare g}

variable [CoreLaw] {f : Fuel} (h : A.gov.Crosswind A.D f a.v)
    (inert : A.f.W.Inert)
    (hw : lot b a w) (hz : lot b a z) (le : w ≤ z)
    (price : t.OK a.v br.pr z) (offer : k.Offers)
include h inert hw hz le price offer

private lemma lights (ok : Cruise a.v z w r) : ∃ P, k.Lights t w z r P := by
  obtain ⟨meal,s⟩ := offer.supply
    ⟨hw,hz,le,price,ok.under,ok.visible,ok.tempo,ok.ok⟩
  obtain ⟨x⟩ := (CoreLaw.day inert (ok.age h hz ⟨_,hw.lefts⟩ w.left.1) A.mode).find
  obtain ⟨y⟩ := (CoreLaw.day inert (ok.age h hz ⟨_,hw.rights⟩ w.right.1) A.mode).find
  exact ⟨⟨⟨x⟩,⟨y⟩,meal⟩,s⟩

variable [Theme.GrowLaw] (go : k.Propels e)
include go

variable {i j : A.Pad}

/-- Across one line splash. -/
private lemma stride {m}
    {P : Portrait A M i.data w} {P' : Portrait A M j.data w}
    {z₀}
    (s : Splash a.v z w i m j) (le' : z₀ ≤ z)
    (p : k.Lights t w z₀ (lone i) P) (p' : k.Lights t w z (lone j) P') :
    Turnover e (dialed b w t) P P'
      (A.gov.line A.D a.v (w.x.palette mainU) (z.xy.palette mainU) i j)
      (A.gov.line A.D a.v (w.y.palette mainU) (z.xy.palette mainU) i j) := by
  obtain ⟨Q,q⟩ := lights h inert hw hz le price offer s.mid
  have nx : w.x.shape.Nonempty := ⟨_,hw.lefts⟩
  have ny : w.y.shape.Nonempty := ⟨_,hw.rights⟩
  exact unturn (s.up h hz le nx w.left.1) (s.up h hz le ny w.right.1)
    (s.right.up_iso h hz s.mid s.r nx w.left.1) (s.right.up_iso h hz s.mid s.r ny w.right.1)
    (go p q s.left le_rfl le' s.l) (go p' q s.right le_rfl le_rfl s.r)

/-- Combined path. -/
lemma ride {P : Portrait A M i.data w} {P' : Portrait A M j.data z}
    (mi : Mast A.gov a.v w i) (mj : Mast A.gov a.v z j)
    (p : k.Lights t w w (lone i) P) (p' : k.Lights t z z (lone j) P') :
    Turnover e (dialed b w t) P P'
      (ascX a.v w z i j) (ascY a.v w z i j) := by
  obtain ⟨m,l,n,s,u⟩ := flotilla h hw hz le mi mj
  obtain ⟨Q,q⟩ := lights h inert hw hz le price offer s.right
  obtain ⟨R,r⟩ := lights h inert hw hz le price offer u.right
  have walk := (stride h inert hw hz le price offer go s le p q).seq
    (stride h inert hw hz le price offer go u le_rfl q r)
  erw [s.twice h hz u le ⟨_,hw.lefts⟩ w.left.1, s.twice h hz u le ⟨_,hw.rights⟩ w.right.1] at walk
  exact walk.seq (go r p' u.right le le_rfl (raise_self _))

end Broker.Sextant
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Windrose.Air
