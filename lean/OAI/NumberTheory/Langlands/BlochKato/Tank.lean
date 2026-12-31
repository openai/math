module

public import OAI.NumberTheory.Langlands.Permit
public import OAI.NumberTheory.Langlands.BlochKato.Insertion
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Passive.Family
public import OAI.NumberTheory.Langlands.EN.ReadingDefs

/-!
# Mixed catalysts

Remote entries have larger mirror geometries (one for each prime).
A sensor lives in this space; we use the metric projection back to
the small space **after** warming and cooling sensor catalysts.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato

open EN Lab GaloisReciprocity.Passive

/-- Along the endpoint opposite the reading, in the splitting chosen by
the piece. -/
def exhaustDir (X : Geo finiteKit) {A D : Lab finiteKit} (g : Piece A D) :
    Tits (State X A) :=
  Classical.epsilon fun ξ => ∀ t : ℝ, 0 ≤ t → ξ.ray 0 t = readLine X g (-t)

/-- Warm along g and cool back along its chosen splitting. -/
def roundtrip {X : Geo finiteKit} {A D : Lab finiteKit}
    (g : Piece A D) (t : ℝ) (x : State X A) : State X A :=
  (exhaustDir X g).ray (heat g x t) t

namespace Remote

open GaloisReciprocity

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
variable {B : Surface G} {X : Geo finiteKit} (R : Remote B X)

structure Tank (i : Bool) where
  big (p : B.Bad) : Geo finiteKit
  inlay (p : B.Bad) {A} : State (R.H i p) A → State (big p) A
  project (p : B.Bad) {A} : State (big p) A → State (R.H i p) A
  fuel (p : B.Bad) : Passive.Family (big p)
def fillSide (i : Bool) {A} (z : (p : B.Bad) → State (R.H i p) A) : R.Refs A :=
  fun j => if h : i = j then h ▸ z else 0

@[simp] theorem fillSide_own (i : Bool) {A} (z : (p : B.Bad) → State (R.H i p) A) :
    R.fillSide i z i = z := by simp [fillSide]

@[simp] theorem fillSide_off (i : Bool) {A} (z : (p : B.Bad) → State (R.H i p) A) :
    R.fillSide i z (!i) = 0 := by simp [fillSide]

namespace Tank

variable {R} {i} (V : R.Tank i)

/-- Price is evaluated at this point after mixed insertion. -/
def returnTrip (Y Z : ALab finiteKit) {A D : Lab finiteKit}
    (g : Piece (A.prod (Y.prod Z).lab) D) (t : ℝ) (z : R.Refs A) :
    R.Refs (A.prod (Y.prod Z).lab) :=
  R.fillSide i fun p =>
    V.project p <| roundtrip g t <|
      V.inlay p (z i p) ⊗ₑ (V.fuel p Y ⊗ₑ (0 : State (V.big p) Z.lab))

/-- Sensor amount. -/
structure Stocked (ℓ k : ℕ) (T : ℝ) : Prop where
  ok (p : B.Bad) : FamilyOK p.val.val ℓ k T (V.fuel p)

end Tank
end Remote


/-- The second copy minus the first; complement first. -/
def backwash (Y : ALab finiteKit) : Piece (Y.lab.prod Y.lab) Y.lab where
  rest := Y.lab
  coord := ⟨⟨fun p => ((p.2 : Y) - p.1, p.1),
    fun p => (p.2,(p.1 : Y)+p.2),
    fun p => by simp,
    fun p => by simp⟩,trivial⟩

namespace Engine

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {C : Reel K} {k : ℕ} {B : Surface (C.G k)}
  (E : Engine B) {ℓ : Nat.Primes}

/-- Two tests with each masked pulse. The first projects the catalyst as
is. The second inserts two copies and projects after warming and cooling
the catalysts along the full difference register. -/
structure Refuels (D : ℕ → C.Encoder ℓ) (ρ : ℕ → ℝ) (L : ℝ)
    {i} (V : E.remote.Tank i) : Prop where
  single {Y Z : ALab finiteKit} (hy : WordFree ℓ.val k Y) (nontriv : 1 < Nat.card Z)
      {N} {p : Pulse (C.G k) (C.A k) Y Z}
      (hp : p.Eligible (D N) i (ρ N * L)) :
    E.face p.age Z.lab ≤ E.priceMask (C.stencil k) p
      (E.remote.fillSide i fun s => V.project s (V.fuel s Y))
  twin {Y Z : ALab finiteKit} (hy : WordFree ℓ.val k Y) (nontriv : 1 < Nat.card Z)
      {N} {p : Pulse (C.G k) (C.A k) Y Z}
      (hp : p.Eligible (D N) i (ρ N * L))
      {z : E.remote.Refs Y.lab} (hz : E.remote.OneSide i z)
      {t : ℝ} (ht : 0 ≤ t) :
    let s := (C.stencil k).ink B p.mask
    E.priceMask (C.stencil k) p z + E.face p.age Z.lab ≤
      E.pay ⟨s.product s,
        V.returnTrip Y Z (backwash (Y.prod Z)) t (E.remote.tens (A' := Z.lab) z 0)⟩

end Engine
end OAI.NumberTheory.Langlands.BlochKato
