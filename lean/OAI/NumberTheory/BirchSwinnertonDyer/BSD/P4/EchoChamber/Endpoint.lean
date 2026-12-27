module

public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Realize
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Ban.VolCost
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.P3.Vol.Tame
public import OAI.NumberTheory.BirchSwinnertonDyer.BSD.SumFrame
public import OAI.NumberTheory.BirchSwinnertonDyer.CategoryTheory.ExactPair


@[expose] public section
noncomputable section

set_option maxHeartbeats 20000

namespace OAI.NumberTheory.BirchSwinnertonDyer

open _root_.CategoryTheory CategoryTheory Limits Filter
open BSD.P3.Vol

namespace BSD.P4.EchoChamber

open Probe Probe.RAb SharedCat

attribute [local irreducible] Adic.Hat Frac.functor

variable {P : Probe.{0}} [P.Saturated]

variable {X Y W : Lat P} {N : Type}

/-- Data of an external factor acting on `X`: arithmetic projector
on N copies, with rank-one trivialization at every place.
Equations in `Token.Valid` below. -/
@[ext]
structure Token (N : Type) (X : Lat P) where
  mat : N → N → (X ⟶ X)
  col : (v : Place ℚ) → N → (X.realize v ⟶ X.realize v)
  row : (v : Place ℚ) → N → (X.realize v ⟶ X.realize v)

namespace Token

instance : Zero (Token N X) := ⟨⟨0, fun _ => 0, fun _ => 0⟩⟩

structure Valid [Fintype N] (t : Token N X) : Prop where
  cr (v i j) : t.row v j ≫ t.col v i = (t.mat i j).realize v
  rc (v) : ∑ i, t.col v i ≫ t.row v i = 𝟙 _

/-- Intertwining at all places; implies intertwining of the arithmetic
matrices too when valid. -/
structure Tracks (a : Token N X) (b : Token N Y) (f : X ⟶ Y) : Prop where
  col (v i) : f.realize v ≫ b.col v i = a.col v i ≫ f.realize v
  row (v i) : f.realize v ≫ b.row v i = a.row v i ≫ f.realize v

attribute [reassoc] Valid.cr Tracks.col Tracks.row

end Token

/-- A candidate external factor, packed. -/
structure Voice (W : Lat P) where
  index : Type
  [finite : Fintype index]
  token : Token index W

attribute [instance] Voice.finite

/-- Bounded denominator on adic chart. -/
def ClearAdic (X : Lat P) (p : Nat.Primes) (x : X.adic p ⟶ X.adic p) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ a : X.unit p ⟶ X.unit p,
    X.unitι p ≫ (n • x) = a ≫ X.unitι p

/-- One of the relevant local entries. -/
def Voice.Emits (s : Voice W) (v : Place ℚ) (x : W.realize v ⟶ W.realize v) : Prop :=
  ∃ i, x = s.token.col v i ∨ x = s.token.row v i

structure Voice.Audible (s : Voice W) : Prop where
  valid : s.token.Valid
  integral (i j) : (s.token.mat i j).Integral
  arch (x) : s.Emits (.infinite default) x →
    Tame (Ban.homOf x : W.arch ⟶ W.arch)
  adic (p x) : s.Emits (.finite p) x → ClearAdic W p x

/-- Audible voices tracking any specified countable set of integral arrows.
The ability to enlarge this exceptional set is crucial. -/
def fresh (W : Lat P) : Filter (Voice W) :=
  Filter.ofCountableInter
    {u | ∃ t : Set (W ⟶ W), t.Countable ∧ (∀ f ∈ t, f.Integral) ∧
      ∀ s : Voice W, s.Audible → (∀ f ∈ t, s.token.Tracks s.token f) → s ∈ u}
    (by
      intro S hs h
      simp only [Set.subset_def, _root_.Set.mem_ofPred_eq] at h
      choose t hc hi ht using fun i : S => h _ i.2
      have := hs.to_subtype
      refine ⟨⋃ i, t i, Set.countable_iUnion hc, ?_, ?_⟩
      · intro f hf
        obtain ⟨i, hfi⟩ := Set.mem_iUnion.mp hf
        exact hi i f hfi
      · intro s a b u hu
        exact ht ⟨u, hu⟩ s a (fun f hf => b f (Set.mem_iUnion.mpr ⟨_, hf⟩)))
    (by
      rintro _ _ ⟨t, hc, hi, h⟩ sub
      exact ⟨t, hc, hi, fun s a b => sub (h s a b)⟩)

instance : CountableInterFilter (fresh W) := by unfold fresh; infer_instance

lemma eventually_fresh {u : Voice W → Prop} : (∀ᶠ s in fresh W, u s) ↔
    ∃ t : Set (W ⟶ W), t.Countable ∧ (∀ f ∈ t, f.Integral) ∧
      ∀ s : Voice W, s.Audible → (∀ f ∈ t, s.token.Tracks s.token f) → u s :=
  Iff.rfl

lemma eventually_audible (W : Lat P) : ∀ᶠ s in fresh W, s.Audible :=
  eventually_fresh.mpr ⟨∅, Set.countable_empty, by simp, fun _ h _ => h⟩

lemma eventually_tracks {f : W ⟶ W} (h : f.Integral) :
    ∀ᶠ s in fresh W, s.token.Tracks s.token f :=
  eventually_fresh.mpr ⟨{f}, Set.countable_singleton _, by simpa, fun _ _ t => t f rfl⟩

/-- Presentation data, also with joint embedding data.
Columns integrally jointly epic, rows jointly monic on realizations. -/
structure Console (W X : Lat P) where
  ports : Type
  [ports_countable : Countable ports]
  col : ports → (W ⟶ X)
  ci (i : ports) : (col i).Integral
  disc_ext {Y : P.RAb} {f g : X.disc ⟶ Y} :
    (∀ i, (col i).disc (ci i) ≫ f = (col i).disc (ci i) ≫ g) → f = g
  taps : Type
  [taps_countable : Countable taps]
  row : taps → (X ⟶ W)
  ri (i : taps) : (row i).Integral
  row_ext {v : Place ℚ} {Y : P.RAb} {f g : Y ⟶ X.realize v} :
    (∀ i, f ≫ (row i).realize v = g ≫ (row i).realize v) → f = g

attribute [instance] Console.ports_countable Console.taps_countable

def Console.Hears (c : Console W X) (v : Place ℚ) (x : W.realize v ⟶ W.realize v)
    (y : X.realize v ⟶ X.realize v) : Prop :=
  ∀ i, (c.col i).realize v ≫ y = x ≫ (c.col i).realize v

variable {I : Type} {F : I → Lat P}

def Tuned (u : I → ℝ) (c : ∀ i, Console W (F i)) : Prop :=
  ∀ᶠ s in fresh W, ∀ x, s.Emits (.infinite default) x →
    ∃ y : ∀ i, (F i).arch ⟶ (F i).arch, Weight u (fun _ => 0) y ∧
      ∀ i, (c i).Hears (.infinite default) x (y i).hom

/-- The family has consoles such that each archimedean entry of
each sufficiently fresh voice extends throughout (intertwining columns)
with weight zero. The weight estimate lets us pass through countable boxes.
Other places will follow for free. -/
def Resonates (W : Lat P) (u : I → ℝ) (F : I → Lat P) : Prop :=
  ∃ c : ∀ i, Console W (F i), Tuned u c

def CanRing (W X : Lat P) : Prop :=
  Resonates W (fun _ : Unit => 0) (fun _ => X)

def CanRing.console (h : CanRing W X) : Console W X :=
  Exists.choose h ()

/-- Up to freshness, this defines the action of the external factor
on any ringing lattice. -/
def Voice.play (s : Voice W) (X : Lat P) : Token s.index X := by
  classical
  exact if h : CanRing W X then
    if ht : ∃ t : Token s.index X, t.Valid ∧
        ∀ i, s.token.Tracks t (h.console.col i) then
      ht.choose
    else 0
  else 0

def Natural (W : Lat P) (f : X ⟶ Y) : Prop :=
  ∀ᶠ s in fresh W, (s.play X).Tracks (s.play Y) f

structure Duet (W : Lat P) {T U A : Lat P} (b : SumFrame T U A) : Prop where
  inl : Natural W b.inl
  inr : Natural W b.inr
  fst : Natural W b.fst
  snd : Natural W b.snd

/-- A cyclic arithmetic diagram compatible with tensoring. -/
structure Reel (W U J : Lat P) where
  T : Lat P
  A : Lat P
  B : Lat P
  ringT : CanRing W T
  ringU : CanRing W U
  ringJ : CanRing W J
  ringA : CanRing W A
  ringB : CanRing W B
  even : SumFrame T U A
  odd : SumFrame T J B
  even_duet : Duet W even
  odd_duet : Duet W odd
  d : A ⟶ B
  e : B ⟶ A
  natD : Natural W d
  natE : Natural W e
  de : ExactPair d.toQ e.toQ
  ed : ExactPair e.toQ d.toQ

def Tether (W U J : Lat P) : Prop := Nonempty (Reel W U J)

@[reassoc] lemma Token.Tracks.mat [Fintype N] {a : Token N X} {b : Token N Y} {f : X ⟶ Y}
    (h : a.Tracks b f) (ha : a.Valid) (hb : b.Valid) (i j) :
    f ≫ b.mat i j = a.mat i j ≫ f := by
  apply Lat.realize_injective (.infinite default)
  dsimp only
  rw [Lat.comp_realize, Lat.comp_realize, ← ha.cr, ← hb.cr,
    h.row_assoc, h.col, Category.assoc]

end BSD.P4.EchoChamber

end OAI.NumberTheory.BirchSwinnertonDyer
