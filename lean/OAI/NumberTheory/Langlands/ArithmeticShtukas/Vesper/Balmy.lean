module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper

/-!
Era eligibility by the ability to repack endpoint guests in climate.
The compact trap alphabet is indexed by annuli alone (no schedules,
no slots). This matters when an angle such as a lag runs after the
annulus: one stationary compact set then suffices.

`Balmy` will usually be used with `Terrain.Fits f`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
open LatticeModifications FieldSetup Scope.Quake

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
open Filter _root_.Topology Supply

/-- Compact rack depending only on annuli. -/
structure Rack (p : Nat.Primes) where
  set (a b : Display.Band (chart p)) : Set (Cyc.Pt p)
  compact (a b) : IsCompact (set a b)
  lies (a b) : ∀ z ∈ set a b, (chart p).val z ∈ Set.Ioc a.c a.C

variable {I : Type} (U : UFrame I) (f : Face) (v : I → Vesper l y)

abbrev Ends := ∀ i, (v i).a.End
abbrev Reach := (i : I) → (v i).a.End → Venue l y → Prop

def Racked (z : Ends v) : Prop :=
  ∃ R : Rack p, ∀ᶠ i in U.f, (z i).val ∈ R.set (v i).a (v i).b

/-- Actual end terrains. -/
def floors (w : I → Venue l y) (i : I) : Terrain l y :=
  (v i).atVenue (w i)

def Stays (z : Ends v) (w : I → Venue l y) : Prop :=
  ∀ᶠ i in U.f, (v i).Guest (z i).val f.slots (w i)

structure Welcomes (z : Ends v) (w : I → Venue l y) (t : Terrain l y) : Prop where
  stays : Stays U f v z w
  climate : Terrain.Climate U f (floors v w) t

variable (fits : Terrain l y → Prop)

structure Delight (P : Reach v) : Prop where
  tunes : ∀ s ∈ f.slots, ∀ᶠ i in U.f, (v i).Tunes s
  trap {J : Type} {V : UFrame J} (e : V.Reindex U)
    (z : Ends (v ∘ e)) :
    Racked V _ z → ∃ w t, Welcomes V f _ z w t ∧ fits t ∧
      ∀ᶠ j in V.f, P (e j) (z j) (w j)

abbrev Balmy : Prop :=
  Delight U f v fits (fun _ _ _ => True)

lemma exists_racked : ∃ z, Racked U v z := by
  let z (a : Display.Band (chart p)) : a.End := ⟨_,a.ae.exists.choose_spec⟩
  let R : Rack p := {
    set := fun a _ => {(z a).val}
    compact := fun _ _ => isCompact_singleton
    lies := fun a _ x hx => (Set.mem_singleton_iff.mp hx).symm ▸ (z a).prop
  }
  exact ⟨fun i => z _, R, .of_forall fun _ => Set.mem_singleton _⟩

variable {U f v fits} {P : Reach v} {J : Type} {V : UFrame J}

lemma Delight.reindex (h : Delight U f v fits P) (e : V.Reindex U) :
    Delight V f (v ∘ e) fits (fun j => P (e j)) where
  tunes s hs := e.tendsto.eventually (h.tunes s hs)
  trap r := h.trap (e.comp r)

lemma Delight.balmy (h : Delight U f v fits P) {fits'} (le : fits ≤ fits') :
    Balmy U f v fits' where
  tunes := h.tunes
  trap e z hz := by
    obtain ⟨w,t,hw,ht,-⟩ := h.trap e z hz
    exact ⟨w,t,hw,le _ ht,.of_forall fun _ => trivial⟩

lemma Delight.has (h : Delight U f v fits P) :
    ∃ z w t, Welcomes U f v z w t ∧ fits t ∧ ∀ᶠ i in U.f, P i (z i) (w i) := by
  obtain ⟨z,hz⟩ := exists_racked U v
  exact ⟨z,h.trap (.id _) z hz⟩

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Vesper
