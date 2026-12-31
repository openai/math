module

public import OAI.NumberTheory.Langlands.DoorWindow

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Island
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Host
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Chrono
import OAI.NumberTheory.Langlands.UFrame.EpochBind

/-!
# The geography of a D world

One fixed campaign geometry on one frame, archived before choosing stations.
Contains one island per year. The island can vary over families (yearbook)
or be fixed (one year's wedge). `Permit` expresses the climate/continuity
test after freezing deck designs; it is not required at every subera,
just at the inner epochs used by a station.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
open LatticeModifications Supply Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

structure Base (l : S.Scope p) (y : ℕ → S.QuakeShape) (I : Type) where
  isle : I → Island l y
  cabin : I → Cabin

variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I J K : Type}

def Islet (z : Island l y) (f : Face) : Prop :=
  ∀ {I : Type} (U : UFrame I), Island.Corner U f (fun _ => z)

namespace Base
variable (b : Base l y I)

abbrev window (i : I) := Cloud.normalize (b.isle i).W

abbrev width (i : I) : ℝ := (b.window i).val

abbrev host (i : I) : Host l y := ((b.isle i).v, b.cabin i)

/-- Lifting along frames. -/
def pre (r : J → I) : Base l y J := ⟨b.isle ∘ r, b.cabin ∘ r⟩

/-- One fixed island. -/
def ofIsland (z : Island l y) (c : I → Cabin) : Base l y I :=
  ⟨fun _ => z,c⟩

variable (U : UFrame I)

abbrev Good (f : Face) := Island.Corner U f b.isle

structure Permit (d : Deck U) (f : Face) : Prop where
  outer : b.Good U f
  atCard (a) : a ∈ d → ∀ᶠ i in U.f, b.Good (a.tempo.regime.lo.inn i) f

/-- Legal paid height H. Required only with constant island (= after geometric choice). -/
structure High (d : Deck U) (H : I → ℝ) : Prop where
  tall (i) : b.width i ≤ H i
  deep : Tendsto H U.f atTop
  frozen : d.epoch.Frozen H

lemma width_pos (i : I) : 0 < b.width i := (b.window i).property

variable {b U} {f : Face}

/-- A change of core frame at the same islands. -/
def recore (b : Base l y I) (c : I → Cabin) : Base l y I :=
  ⟨b.isle,c⟩

lemma Permit.recore {d : Deck U} (h : b.Permit U d f)
    (c : I → Cabin) : (b.recore c).Permit U d f :=
  ⟨h.outer,h.atCard⟩

end Base


variable {U : UFrame I} {V : UFrame J} {W : UFrame K}
variable {f : Face} {z : Island l y}

lemma Islet.mono (h : Islet z f) {g} (hg : g ⊆ f) : Islet z g :=
  fun U => (h U).mono hg

lemma Islet.permit (h : Islet z f) (c : I → Cabin) (d : Deck U) :
    (Base.ofIsland z c).Permit U d f :=
  ⟨h U,fun _ _ => Eventually.of_forall fun _ => h _⟩

namespace Base
variable {b : Base l y I} {d : Deck U} {H H' : I → ℝ}

lemma Permit.sub (h : b.Permit U d f) {d' : Deck U} (s : d' ⊆ d) :
    b.Permit U d' f :=
  ⟨h.outer,fun a ha => h.atCard a (s ha)⟩

lemma Permit.mono (h : b.Permit U d f) {g} (hg : g ⊆ f) :
    b.Permit U d g :=
  ⟨h.outer.mono hg,fun a ha => (h.atCard a ha).mono fun _ e => e.mono hg⟩

lemma Permit.inner (h : b.Permit U d f) (v : d.Valid) (n : d.Nonempty) :
    ∀ᶠ i in U.f, b.Good (d.epoch.inn i) f :=
  h.atCard _ (v.first_mem n)

lemma High.sub (h : b.High U d H) (v : d.Valid) {d' : Deck U}
    (s : d' ⊆ d) (n : d'.Nonempty) :
    b.High U d' H :=
  ⟨h.tall,h.deep,h.frozen.mono (v.epoch_mono s n)⟩

lemma High.max (h : b.High U d H) (h' : b.High U d H') :
    b.High U d (fun i => max (H i) (H' i)) :=
  ⟨fun i => le_trans (h.tall i) (le_max_left ..),
    tendsto_atTop_mono (fun _ => le_max_left ..) h.deep,
    (h.frozen.pair h'.frozen).comp (fun p => Max.max p.1 p.2)⟩


lemma High.min (h : b.High U d H) (h' : b.High U d H') :
    b.High U d (fun i => min (H i) (H' i)) :=
  ⟨fun i => le_min (h.tall i) (h'.tall i),
    tendsto_atTop.2 fun z =>
      ((tendsto_atTop.1 h.deep z).and (tendsto_atTop.1 h'.deep z)).mono fun _ h => le_min h.1 h.2,
    (h.frozen.pair h'.frozen).comp (fun p => Min.min p.1 p.2)⟩

lemma exists_high (z : Island l y) (c : I → Cabin)
    (v : d.Valid) (n : d.Nonempty) :
    ∃ H : I → ℝ, (ofIsland z c).High U d H := by
  obtain ⟨a,ha⟩ := n
  refine ⟨fun i => max ((Cloud.normalize z.W).val) (a.tempo.design.seq i).n,
    fun i => le_max_left _ _, ?_, (v.design_frozen ha).comp (fun r => max ((Cloud.normalize z.W).val) r.n)⟩
  exact tendsto_atTop_mono (fun _ => le_max_right ..)
    (tendsto_natCast_atTop_atTop.comp (v.tempo _ ha).design.tendsto)

end Base

/-- Geography input for a wedge comparison.

There is one island for each year on the branch. A designated set of fine
years, at which the cross inequalities hold. Its points can be used
as constant islands. Families supported here can also use the weather
law, provided the inner radius (mining depth) tends to infinity.
-/
structure Channel (l : S.Scope p) (y : ℕ → S.QuakeShape) (U : UFrame I) (V : UFrame J) where
  isle : J → Island l y
  leg : U.Branch V
  fine : J → Prop

namespace Channel

variable (x : Channel l y U V) (f : Face)

@[instance_reducible]
def base (c : J → Cabin) : Base l y J :=
  ⟨x.isle,c⟩

abbrev Deep (W : UFrame K) (r : K → J) :=
  Tendsto (fun k => (x.isle (r k)).mining) W.f atTop

structure Open : Prop where
  filled : ∀ᶠ j in V.f, x.fine j
  span (j) : x.fine j → (x.isle j).Span
  descends : ∀ᶠ i in U.f, x.Deep (x.leg.over i) id
  weather {K : Type} (W : UFrame K) (r : K → J) :
    (∀ᶠ k in W.f, x.fine (r k)) →
    ((∃ j, ∀ᶠ k in W.f, r k = j) ∨ x.Deep W r) →
    Island.Corner W f (x.isle ∘ r)

variable {x f}

namespace Open
variable (h : x.Open f)
include h


lemma islet {j} (hj : x.fine j) : Islet (x.isle j) f :=
  fun _ => h.weather _ (fun _ => j) (.of_forall fun _ => hj)
    (.inl ⟨j,.of_forall fun _ => rfl⟩)

lemma mono {g} (hg : g ⊆ f) : x.Open g :=
  ⟨h.filled,h.span,h.descends, fun W r t k => (h.weather W r t k).mono hg⟩

lemma deep : x.Deep V id :=
  tendsto_atTop.2 fun r =>
    x.leg.eventually_iff.mpr (h.descends.mono fun _ e => tendsto_atTop.1 e r)

lemma corner : Island.Corner V f x.isle :=
  h.weather V id h.filled (.inr h.deep)

end Open
end Channel

end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
